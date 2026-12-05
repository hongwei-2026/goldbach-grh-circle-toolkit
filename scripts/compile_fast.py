#!/usr/bin/env python3
"""Fast incremental Lean 4 typechecker using cached LEAN_PATH and optional local stub/module layers.

Independently authored for rapid Lean 4.36.0 development iteration.
"""
from __future__ import annotations

import argparse
import io
import os
import subprocess
import sys
from pathlib import Path

from lean_project import find_exe, lake_lean_path, project_env


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Fast incremental Lean typechecker")
    ap.add_argument("file", type=Path, help="Lean file to typecheck")
    ap.add_argument("--repo", required=True, type=Path, help="Path to local goldbach-proofs checkout (for lean-toolchain & .lake)")
    ap.add_argument("--stub-dir", type=Path, default=None, help="Optional scratch GRH stub directory (prepended to LEAN_PATH)")
    ap.add_argument("--cache-lean-path", type=Path, default=None, help="Optional cached LEAN_PATH file")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    ap.add_argument("-L", "--lib-dir", type=Path, action="append", default=[],
                    help="Additional library directory prepended to LEAN_PATH (repeatable, e.g. -L ./work for layered .oleans)")
    ap.add_argument("--root", type=Path, default=None,
                    help="Module root passed to `lean -R` (defaults to file's parent directory)")
    ap.add_argument("--olean-out", type=Path, default=None, help="Optional -o output path to emit an .olean for layered compilation")
    ap.epilog = "Pass additional Lean arguments after --."
    argv = sys.argv[1:]
    extra = []
    if "--" in argv:
        split = argv.index("--")
        argv, extra = argv[:split], argv[split + 1:]
    args, legacy_extra = ap.parse_known_args(argv)
    extra = legacy_extra + extra

    caller_lean_path = os.environ.get("LEAN_PATH", "")
    src = args.file.resolve()
    root_dir = args.root.resolve() if args.root else src.parent
    lean_dir = args.repo.resolve() / "lean"
    env = project_env(lean_dir, args.elan_home)
    lake_exe = find_exe("lake", args.elan_home)
    lean_exe = find_exe("lean", args.elan_home)
    base_lean_path = lake_lean_path(
        lean_dir, env, lake_exe, args.cache_lean_path, write_cache=True
    )

    parts: list[str] = []
    if args.stub_dir:
        parts.append(str(args.stub_dir.resolve()))
    for lib_dir in args.lib_dir:
        parts.append(str(lib_dir.resolve()))
    parts.append(str(root_dir))
    if src.parent != root_dir:
        parts.append(str(src.parent))
    if caller_lean_path:
        parts.append(caller_lean_path)
    if base_lean_path:
        parts.append(base_lean_path)
    env["LEAN_PATH"] = os.pathsep.join(parts)

    cmd = [lean_exe, "-R", str(root_dir)]
    if args.olean_out:
        olean_out = args.olean_out.resolve()
        olean_out.parent.mkdir(parents=True, exist_ok=True)
        cmd.extend(["-o", str(olean_out)])
    cmd.extend(extra)
    cmd.append(str(src))

    print(f"Typechecking {src.name} ...")
    res = subprocess.run(cmd, cwd=lean_dir, env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if res.stdout:
        print(res.stdout, end="")
    if res.stderr:
        print(res.stderr, end="", file=sys.stderr)
    print(f"Exit code: {res.returncode}")
    return res.returncode


if __name__ == "__main__":
    raise SystemExit(main())
