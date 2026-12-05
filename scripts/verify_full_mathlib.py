#!/usr/bin/env python3
"""Pre-submission verifier: enforces strict LF, simulates full `import Mathlib`, and prints axioms.

Why this exists:
  Files compiled against a lightweight stub may pass locally but hit heartbeat limits or
  typeclass ambiguities when CI imports full `Mathlib` via real `Main.lean`. This verifier
  injects `import Mathlib` and `#print axioms <theorem>` into a temporary copy and checks
  strict axiom hygiene before submission.

Independently authored.
"""
from __future__ import annotations

import argparse
import io
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from lean_project import find_exe, lake_lean_path, project_env


def stub_axioms() -> set[str]:
    """Names `build_grh_stub.py` declares as axioms (upstream proves them as theorems)."""
    from build_grh_stub import STUB_MODULES

    names: set[str] = set()
    for _, src in STUB_MODULES:
        ns = ""
        for line in src.splitlines():
            if m := re.match(r"namespace (\S+)", line):
                ns = m.group(1) + "."
            elif line.startswith("end "):
                ns = ""
            elif m := re.match(r"axiom (\S+)", line):
                names.add(ns + m.group(1))
    return names


def read_audit_output(output: str, source: Path, audit_line: int) -> list[tuple[str, set[str]]]:
    """Display Lean diagnostics and collect reports from the appended command."""
    reports = []
    for line in output.splitlines():
        try:
            message = json.loads(line)
        except ValueError:
            print(line)
            continue
        if not isinstance(message, dict) or not isinstance(message.get("data"), str):
            print(line)
            continue
        data = message["data"]
        pos = message.get("pos", {})
        filename = message.get("fileName", "")
        if message.get("severity") != "information":
            print(f"{filename}:{pos.get('line')}:{pos.get('column')}: {message.get('severity')}: {data}")
            continue
        print(data)
        if Path(filename) != source or pos.get("line") != audit_line:
            continue
        report = re.fullmatch(r"'(.+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", data)
        if report:
            axioms = {item.strip() for item in (report[2] or "").split(",") if item.strip()}
            reports.append((report[1], axioms))
    return reports


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Verify Lean file under full `import Mathlib` + #print axioms")
    ap.add_argument("file", type=Path, help="Assembled Lean proof file to verify")
    ap.add_argument("theorem", help="Fully-qualified theorem name (e.g., Conjectures.Goldbach.MyTheorem)")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--stub-dir", type=Path, default=None, help="Optional GRH stub dir (omit to use real repo Main.olean)")
    ap.add_argument("--cache-lean-path", type=Path, default=None, help="Optional cached LEAN_PATH file")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    ap.add_argument("--inject-mathlib", action="store_true", help="Insert `import Mathlib` after `import Main` if not already present")
    ap.add_argument("--allowed-axioms", default="propext,Classical.choice,Quot.sound,LFunction_eq_zero_re",
                    help="Comma-separated allowlist of axioms (use propext,Classical.choice,Quot.sound for pure Mathlib)")
    args = ap.parse_args()

    src = args.file.resolve()
    raw = src.read_bytes()
    if b"\r" in raw:
        print(f"ERROR: CRLF line endings detected in {src}", file=sys.stderr)
        return 2

    text = raw.decode("utf-8")
    if args.inject_mathlib and "import Mathlib\n" not in text:
        if text.startswith("import Main\n"):
            mod_text = "import Main\nimport Mathlib\n" + text[len("import Main\n"):]
        else:
            mod_text = "import Mathlib\n" + text
    else:
        mod_text = text
    mod_text = mod_text.rstrip() + "\n\n"
    audit_line = mod_text.count("\n") + 1
    mod_text += f"#print axioms {args.theorem}\n"

    lean_dir = args.repo.resolve() / "lean"
    env = project_env(lean_dir, args.elan_home)
    lake_exe = find_exe("lake", args.elan_home)
    lean_exe = find_exe("lean", args.elan_home)
    base_lean_path = lake_lean_path(
        lean_dir, env, lake_exe, args.cache_lean_path
    )

    parts = []
    if args.stub_dir:
        parts.append(str(args.stub_dir.resolve()))
    parts.append(str(src.parent))
    parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td) / f"_verify_{src.stem}.lean"
        tmp.write_bytes(mod_text.encode("utf-8"))
        print(f"Verifying {src.name} (theorem={args.theorem}, inject_mathlib={args.inject_mathlib}) ...")
        res = subprocess.run(
            [lean_exe, "--json", "-R", str(td), str(tmp)],
            cwd=lean_dir,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    reports = read_audit_output(res.stdout, tmp, audit_line)
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    if res.returncode != 0:
        print(f"FAILED (exit code {res.returncode})", file=sys.stderr)
        return res.returncode

    allowed = {a.strip() for a in args.allowed_axioms.split(",") if a.strip()}
    if args.stub_dir is not None:
        # the scratch stub states upstream's GRH theorems as axioms; they are not escapes
        allowed |= stub_axioms()
    if len(reports) != 1:
        print(f"ERROR: Expected one axiom report for {args.theorem}, got {len(reports)}. "
              "Use the fully qualified declaration name.", file=sys.stderr)
        return 3
    name, found = reports[0]

    disallowed = found - allowed
    if disallowed:
        print(f"ERROR: Disallowed axioms found: {sorted(disallowed)} (allowed: {sorted(allowed)})", file=sys.stderr)
        return 4

    print(f"PASS! Axioms verified for {name}: {sorted(found)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
