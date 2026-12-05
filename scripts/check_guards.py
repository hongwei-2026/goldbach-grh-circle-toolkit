#!/usr/bin/env python3
"""Batch pre-submission guard checker wrapping upstream goldbach-proofs CI guard scripts.

Attribution:
  This wrapper invokes upstream `tools/goldbach.py` (`local_check_proof`) and
  `.github/scripts/outside-guard.mjs` (`imports` and `closure`), both authored and
  maintained by the `CGandGameEngineLearner/goldbach-proofs` repository.
  Only this CLI wrapper was written independently.
"""
from __future__ import annotations

import argparse
import io
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


def _resolve_node(node_arg: str) -> str | None:
    candidate = Path(node_arg)
    if candidate.is_file():
        return str(candidate.resolve())
    return shutil.which(node_arg)


def _print_failure(step_label: str, res: subprocess.CompletedProcess[str]) -> None:
    print(f"{step_label} FAILED (exit code {res.returncode}):", file=sys.stderr)
    if res.stdout.strip():
        print(res.stdout.rstrip(), file=sys.stderr)
    if res.stderr.strip():
        print(res.stderr.rstrip(), file=sys.stderr)


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Run upstream local_check_proof + outside-guard.mjs (imports & closure)")
    ap.add_argument("file", type=Path, help="Proof .lean file to check")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout")
    ap.add_argument("--module", required=True, help="Target Lean module (e.g., Conjectures.Goldbach.MyModule)")
    ap.add_argument("--rel-path", required=True, help="Repo-relative path (e.g., lean/Conjectures/Goldbach/MyModule.lean)")
    ap.add_argument("--community-imports", default="", help="Comma-separated allowed community module imports (e.g., Conjectures.Goldbach.FrontierGrhMediumZones)")
    ap.add_argument("--node", default="node", help="Path to node executable")
    args = ap.parse_args()

    repo = args.repo.resolve()
    proof = args.file.resolve()
    raw = proof.read_bytes()
    if b"\r" in raw:
        print(f"ERROR: CRLF line endings in {proof}", file=sys.stderr)
        return 2

    sys.path.insert(0, str(repo / "tools"))
    import goldbach  # type: ignore  # Upstream CGandGameEngineLearner/goldbach-proofs tool

    comm_imports = [x.strip() for x in args.community_imports.split(",") if x.strip()]
    goldbach.local_check_proof(raw, {"module": args.module, "imports": comm_imports}, repo)
    print(f"[1/3] goldbach.local_check_proof PASS: {proof.name} ({len(raw):,d} bytes)")

    guard_js = repo / ".github" / "scripts" / "outside-guard.mjs"
    node_exe = _resolve_node(args.node)
    if node_exe is None:
        print(
            f"ERROR: Node.js executable {args.node!r} not found in PATH "
            "(required for [2/3] and [3/3] outside-guard.mjs).",
            file=sys.stderr,
        )
        return 127

    with tempfile.TemporaryDirectory() as td:
        tdp = Path(td)
        imp_json = tdp / "imports.json"
        imp_json.write_text(json.dumps(comm_imports), encoding="utf-8", newline="\n")
        bimp_json = tdp / "build_imports.json"

        r1 = subprocess.run(
            [node_exe, str(guard_js), "imports", str(proof), str(imp_json), str(bimp_json)],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if r1.returncode != 0:
            _print_failure("[2/3] outside-guard.mjs imports", r1)
            return r1.returncode
        print("[2/3] outside-guard.mjs imports PASS:", r1.stdout.strip())

        outdir = tdp / "closure_out"
        outdir.mkdir()
        r2 = subprocess.run(
            [node_exe, str(guard_js), "closure", str(repo), str(bimp_json), args.rel_path, str(outdir)],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
        )
        if r2.returncode != 0:
            _print_failure("[3/3] outside-guard.mjs closure", r2)
            return r2.returncode
        print("[3/3] outside-guard.mjs closure PASS:")
        for line in r2.stdout.strip().splitlines():
            print("     ", line)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
