"""Shared Lean environment setup for the upstream project CLIs."""
from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path


def find_exe(name: str, elan_home: Path | None) -> str:
    if elan_home:
        suffix = ".exe" if os.name == "nt" else ""
        candidate = elan_home / "bin" / (name + suffix)
        if candidate.exists():
            return str(candidate.resolve())
    return name


def project_env(lean_dir: Path, elan_home: Path | None) -> dict[str, str]:
    env = os.environ.copy()
    if elan_home:
        elan_home = elan_home.resolve()
        env["ELAN_HOME"] = str(elan_home)
        env["PATH"] = str(elan_home / "bin") + os.pathsep + env.get("PATH", "")
    env["ELAN_TOOLCHAIN"] = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    return env


def lake_lean_path(
    lean_dir: Path,
    env: dict[str, str],
    lake: str,
    cache: Path | None,
    *,
    read_cache: bool = True,
    write_cache: bool = False,
) -> str:
    if read_cache and cache and cache.exists():
        return cache.read_text(encoding="utf-8").strip()
    lean_path = subprocess.check_output(
        [lake, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
        cwd=lean_dir,
        env=env,
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()
    if write_cache and cache:
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_text(lean_path, encoding="utf-8", newline="\n")
    return lean_path


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser(description="Shared Lean environment setup helper module (`import lean_project`).")
    ap.parse_args()
    print("lean_project helper module OK")
