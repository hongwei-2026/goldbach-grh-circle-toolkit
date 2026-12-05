#!/usr/bin/env python3
"""One-command standalone verifier for the pure-Mathlib Lean 4.36.0 circle-method toolkit.

Rebuilds all pure-Mathlib modules in `GoldbachCircleToolkit` and `Examples.lean` into a
temporary directory using the repository's pinned Lean + Mathlib cache, checks strict LF
line endings, and audits the axioms of every declaration in those modules, the same check
as `#print axioms` (strictly standard axioms only: `propext`, `Classical.choice`, `Quot.sound`).

Usage (from goldbach-proofs repo root):
  python research/grh-circle-toolkit/verify.py

Or from a standalone clone of goldbach-grh-circle-toolkit:
  python verify.py --project /path/to/goldbach-proofs/lean
"""
from __future__ import annotations

import argparse
import io
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

# Shared Tier-1 pure-Mathlib axiom allowlist (zero GRH or external axioms).
# Tier-2 modules under `lean/TwistedPrimeSumGRH/` depend on the upstream GRH closure
# (`New.grh`) and are audited separately via `scripts/verify_full_mathlib.py` +
# `scripts/check_guards.py` against an upstream `goldbach-proofs` checkout.
STANDARD_MATHLIB_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_AXIOMS = STANDARD_MATHLIB_AXIOMS

# Lean meta program run after the build. It enumerates every constant of the modules named in
# the comma-separated AUDIT_MODULES environment variable and prints one "AXIOMS" line per
# constant (module, kind, name, comma-separated axioms) plus a final "AUDIT" line with the totals.
# Kind is "public" for declarations written by hand and "aux" for private or compiler-generated
# ones (`foo._proof_1`, ...); both kinds are audited, the kind only splits the summary.
AUDIT_PROGRAM = r"""
import Lean

open Lean in
#eval show CoreM Unit from do
  let some spec ← IO.getEnv "AUDIT_MODULES" | throwError "AUDIT_MODULES is not set"
  let targets := spec.splitOn ","
  let env ← getEnv
  for t in targets do
    unless env.header.moduleNames.toList.map toString |>.contains t do
      throwError "module {t} is not imported"
  let isAux (name : Name) : Bool :=
    name.toString.contains "_private." ||
      (match name with | .str _ last => last.startsWith "_" | _ => false)
  let mut decls : Array (Name × String × String) := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!.toString
    unless targets.contains modName do continue
    decls := decls.push (name, if isAux name then "aux" else "public", modName)
  let sorted := decls.qsort (fun a b => a.1.toString < b.1.toString)
  for (name, kind, modName) in sorted do
    let axioms ← Lean.collectAxioms name
    IO.println s!"AXIOMS\t{modName}\t{kind}\t{name}\t{String.intercalate "," (axioms.toList.map toString)}"
  IO.println s!"AUDIT\tdeclarations={sorted.size}\tmodules={targets.length}"
"""


def find_exe(name: str, explicit: Path | None, elan_home: Path | None) -> str:
    if explicit:
        return str(explicit)
    if elan_home:
        ext = ".exe" if os.name == "nt" else ""
        cand = elan_home / "bin" / f"{name}{ext}"
        if cand.exists():
            return str(cand)
    return name


def discover_ordered_modules(lean_root: Path) -> list[tuple[str, Path]]:
    """Discover all pure-Mathlib toolkit modules under ``lean/GoldbachCircleToolkit``
    in topological import order, followed by ``Examples``.

    Single-source-of-truth discovery prevents ``verify.py`` build and axiom-audit
    lists from drifting when new toolkit modules are added.
    """
    kit_dir = lean_root / "GoldbachCircleToolkit"
    if not kit_dir.is_dir():
        raise FileNotFoundError(f"Toolkit directory not found: {kit_dir}")

    files = {p.stem: p for p in sorted(kit_dir.glob("*.lean")) if p.is_file()}
    if not files:
        raise RuntimeError(f"No .lean modules found under {kit_dir}")

    import_re = re.compile(r"^\s*import\s+GoldbachCircleToolkit\.([A-Za-z0-9_']+)\b")
    deps: dict[str, set[str]] = {name: set() for name in files}
    dependents: dict[str, set[str]] = {name: set() for name in files}

    for name, src in files.items():
        in_block = 0
        for raw_line in src.read_text(encoding="utf-8").splitlines():
            line = raw_line
            if in_block > 0:
                in_block += line.count("/-") - line.count("-/")
                if in_block < 0:
                    in_block = 0
                continue
            stripped = line.lstrip()
            if stripped.startswith("/-"):
                in_block += line.count("/-") - line.count("-/")
                if in_block < 0:
                    in_block = 0
                continue
            if not stripped or stripped.startswith("--"):
                continue
            m = import_re.match(line)
            if m:
                dep = m.group(1)
                if dep in files and dep != name and dep not in deps[name]:
                    deps[name].add(dep)
                    dependents[dep].add(name)
            elif not stripped.startswith("import "):
                break

    # Deterministic Kahn topological sort (alphabetical tie-break).
    in_degree = {name: len(d) for name, d in deps.items()}
    ready = sorted(name for name, deg in in_degree.items() if deg == 0)
    ordered: list[str] = []
    while ready:
        cur = ready.pop(0)
        ordered.append(cur)
        for nxt in sorted(dependents[cur]):
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                ready.append(nxt)
        ready.sort()

    if len(ordered) != len(files):
        cycle_nodes = sorted(set(files) - set(ordered))
        raise RuntimeError(f"Cyclic GoldbachCircleToolkit imports detected: {cycle_nodes}")

    mods: list[tuple[str, Path]] = [
        (f"GoldbachCircleToolkit.{name}", files[name]) for name in ordered
    ]
    examples_dir = lean_root / "Examples"
    if examples_dir.is_dir():
        for ex_file in sorted(examples_dir.glob("*.lean")):
            if ex_file.is_file():
                mods.append((f"Examples.{ex_file.stem}", ex_file))
    examples_path = lean_root / "Examples.lean"
    if examples_path.is_file():
        mods.append(("Examples", examples_path))
    return mods


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    here = Path(__file__).resolve().parent
    default_project = here.parent.parent / "lean"
    ap = argparse.ArgumentParser(description="Verify all GoldbachCircleToolkit modules and Examples with strict axiom audit")
    ap.add_argument("--project", type=Path, default=default_project, help="Lean project directory containing lean-toolchain & .lake")
    ap.add_argument("--lake", type=Path, default=None, help="Optional explicit path to lake executable")
    ap.add_argument("--lean", type=Path, default=None, help="Optional explicit path to lean executable")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    ap.add_argument(
        "--coexistence-check",
        action="store_true",
        help="Run an extra standalone simultaneous-import probe across all discovered modules before `_AxiomAudit.lean` (#162; omitted by default to avoid a second multi-module import pass)",
    )
    args = ap.parse_args()

    project_dir = args.project.resolve()
    if not (project_dir / "lean-toolchain").exists():
        print(f"ERROR: lean-toolchain not found in {project_dir}. Pass --project <path/to/lean>.", file=sys.stderr)
        return 2

    lean_root = here / "lean"
    mods = discover_ordered_modules(lean_root)
    tier2_dir = lean_root / "TwistedPrimeSumGRH"
    tier2_files = sorted(tier2_dir.glob("*.lean")) if tier2_dir.is_dir() else []
    print(
        f"[scope] Discovered {len(mods)} Tier-1 pure-Mathlib module(s); "
        f"skipped {len(tier2_files)} Tier-2 GRH-dependent file(s) under lean/TwistedPrimeSumGRH/ "
        "(audit Tier-2 via scripts/verify_full_mathlib.py against upstream goldbach-proofs)."
    )
    for _, src in mods:
        raw = src.read_bytes()
        if b"\r" in raw:
            print(f"ERROR: CRLF found in {src}", file=sys.stderr)
            return 2

    toolchain = (project_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    env = os.environ.copy()
    if args.elan_home:
        env["ELAN_HOME"] = str(args.elan_home)
        env["PATH"] = str(args.elan_home / "bin") + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = toolchain

    lake_exe = find_exe("lake", args.lake, args.elan_home)
    lean_exe = find_exe("lean", args.lean, args.elan_home)

    base_lean_path = subprocess.check_output(
        [lake_exe, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
        cwd=project_dir,
        env=env,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()

    with tempfile.TemporaryDirectory() as td:
        build_dir = Path(td)
        (build_dir / "GoldbachCircleToolkit").mkdir(parents=True, exist_ok=True)
        env["LEAN_PATH"] = str(build_dir) + os.pathsep + base_lean_path

        for mod_name, src in mods:
            out_olean = build_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            print(f"[build] {mod_name} ...")
            res = subprocess.run(
                [lean_exe, "-R", str(lean_root), "-o", str(out_olean), str(src)],
                cwd=project_dir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if res.stdout:
                print(res.stdout, end="")
            if res.stderr:
                print(res.stderr, end="", file=sys.stderr)
            if res.returncode != 0:
                print(f"FAILED building {mod_name} (exit {res.returncode})", file=sys.stderr)
                return res.returncode

        # Optional standalone kernel-level cross-module coexistence probe (#162):
        # imports all discovered modules (including `lean/Examples/*.lean`) together
        # without `import Lean`. Gated behind `--coexistence-check` to avoid adding
        # a second multi-Mathlib peak RSS step by default on <12 GiB hosts.
        if args.coexistence_check and mods:
            coexist_src = build_dir / "_AllToolkitCoexistence.lean"
            coexist_imports = [f"import {mod_name}" for mod_name, _ in mods]
            coexist_src.write_bytes(("\n".join(coexist_imports) + "\n").encode("utf-8"))
            print(f"[coexistence] Importing all {len(coexist_imports)} discovered modules simultaneously ...")
            co_res = subprocess.run(
                [lean_exe, "-R", str(build_dir), str(coexist_src)],
                cwd=project_dir,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if co_res.returncode != 0:
                if co_res.stdout:
                    print(co_res.stdout, end="")
                if co_res.stderr:
                    print(co_res.stderr, end="", file=sys.stderr)
                print("FAILED cross-module coexistence check (#162)", file=sys.stderr)
                return co_res.returncode

        audit_src = build_dir / "_AxiomAudit.lean"
        audit_lines = [f"import {mod_name}" for mod_name, _ in mods] + [""] + [AUDIT_PROGRAM]
        audit_src.write_bytes(("\n".join(audit_lines) + "\n").encode("utf-8"))
        audit_env = dict(env, AUDIT_MODULES=",".join(mod_name for mod_name, _ in mods))

        print("[audit] Enumerating every declaration of the built modules and checking axioms ...")
        res = subprocess.run(
            [lean_exe, "-R", str(build_dir), str(audit_src)],
            cwd=project_dir,
            env=audit_env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

        found_map: dict[str, tuple[str, str, set[str]]] = {}
        reported: list[int] = []
        for line in res.stdout.splitlines():
            parts = line.split("\t")
            if parts[0] == "AXIOMS" and len(parts) == 5:
                found_map[parts[3]] = (parts[1], parts[2], {a for a in parts[4].split(",") if a})
            elif parts[0] == "AUDIT" and len(parts) == 3:
                reported = [int(p.split("=")[1]) for p in parts[1:]]
        per_module = {
            mod_name: sum(1 for mod, _, _ in found_map.values() if mod == mod_name) for mod_name, _ in mods
        }
        if res.returncode != 0 or reported != [len(found_map), len(mods)] or 0 in per_module.values():
            print(res.stdout, end="")
            print(res.stderr, end="", file=sys.stderr)
            print("FAILED axiom audit (incomplete report)", file=sys.stderr)
            return 3
        for mod_name, count in per_module.items():
            public = sum(1 for mod, kind, _ in found_map.values() if mod == mod_name and kind == "public")
            print(f"[audit] {mod_name}: {public} public declarations, {count - public} auxiliary")

        bad = {name: axioms - ALLOWED_AXIOMS for name, (_, _, axioms) in found_map.items() if axioms - ALLOWED_AXIOMS}
        for decl, extra in sorted(bad.items()):
            print(f"ERROR: Disallowed axioms in {decl}: {sorted(extra)}", file=sys.stderr)
        if bad:
            return 4

    n_public = sum(1 for _, kind, _ in found_map.values() if kind == "public")
    total = len(found_map)
    print(
        f"ALL CHECKS PASSED ({n_public} public declarations + {total - n_public} auxiliary declarations "
        f"verified; standard axioms only; toolchain={toolchain})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
