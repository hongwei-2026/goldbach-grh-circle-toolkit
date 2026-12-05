#!/usr/bin/env python3
"""Probe a Windows / sandboxed host for the environment problems that break
Lean 4.36.0 local Fast-Track verification (see docs/tooling/WINDOWS_WORKFLOW.md).

The probe is read-only: it inspects PATH, the directories each tool writes to,
TEMP/TMP, and the process ANSI code page. It prints a JSON report with a
`suggested_exports` list and exits 0 when everything looks usable, 1 when at
least one check needs a fix.

Independently authored, standard library only, no network, no writes outside
the directories it is asked to inspect.
"""
from __future__ import annotations

import argparse
import io
import json
import locale
import os
import shutil
import sys
import tempfile
from pathlib import Path

CHECKS = (
    ("lake", "lake 可执行文件在 PATH 上（elan 提供的 Lean/lake 工具链）"),
    ("git", "git 在 PATH 上（lake 物化依赖时需要）"),
    ("elan_home", "ELAN_HOME 目录存在且可写"),
    ("cache_home", "XDG_CACHE_HOME 可写（lake exe cache get 的 Mathlib 缓存）"),
    ("state_home", "XDG_STATE_HOME 可写（研究台贡献凭证/租约缓存）"),
    ("gh_config", "GH_CONFIG_DIR 可写（gh 的 hosts.yml）"),
    ("temp", "TEMP/TMP 可写（checklemma --export-kproof 的临时产物）"),
    ("encoding", "进程 ANSI 代码页为 UTF-8，或已设 PYTHONUTF8=1"),
)


def _writable_dir(path: Path) -> tuple[bool, str]:
    """True when a probe file can be created and removed inside `path`."""
    try:
        if not path.is_dir():
            return False, "directory does not exist"
        fd, name = tempfile.mkstemp(dir=str(path), prefix=".probe-")
        os.close(fd)
        os.unlink(name)
        return True, "writable"
    except OSError as exc:
        return False, str(exc)


def _first_env(env: dict, names: tuple[str, ...], default: str) -> str:
    for name in names:
        value = env.get(name)
        if value:
            return value
    return default


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def probe(env: dict | None = None, which=None, home: Path | None = None,
          encoding: str | None = None, utf8_mode: int | bool | None = None) -> dict:
    """Run every check and return the report as a dict."""
    env = dict(os.environ if env is None else env)
    which = shutil.which if which is None else which
    home = Path(home if home is not None else env.get("USERPROFILE") or Path.home())

    elan_home = Path(_first_env(env, ("ELAN_HOME",), str(home / ".elan")))
    cache_home = Path(_first_env(env, ("XDG_CACHE_HOME",), str(home / ".cache")))
    state_home = Path(_first_env(env, ("XDG_STATE_HOME",), str(home / ".local" / "state")))
    gh_config = Path(_first_env(env, ("GH_CONFIG_DIR",), str(home / "AppData" / "Roaming" / "GitHub CLI")))
    temp_dir = Path(_first_env(env, ("TEMP", "TMP", "TMPDIR"), str(home / "AppData" / "Local" / "Temp")))

    results = []

    def add(ident: str, ok: bool, detail: str, fix: str = "") -> None:
        results.append({"id": ident, "ok": ok, "detail": detail, "fix": fix})

    for tool, hint in CHECKS[:2]:
        found = which(tool)
        add(tool, bool(found), found or "not found on PATH",
            "" if found else f"把 {tool} 所在目录前置到 PATH（例如 $env:ELAN_HOME\\bin 或 C:\\Program Files\\Git\\cmd）")

    for ident, path, hint in (
        ("elan_home", elan_home, "ELAN_HOME"),
        ("cache_home", cache_home, "XDG_CACHE_HOME"),
        ("state_home", state_home, "XDG_STATE_HOME"),
        ("gh_config", gh_config, "GH_CONFIG_DIR"),
        ("temp", temp_dir, "TEMP/TMP"),
    ):
        ok, detail = _writable_dir(path) if path.exists() else (False, "directory does not exist")
        if ident in ("elan_home", "cache_home") and not path.exists():
            detail = "directory not created yet (elan / cache get will try to create it)"
        fix = "" if ok else f"把 {hint} 指到工作区内可写目录，例如 $env:{hint} = \"$ws\\.{ident}\""
        add(ident, ok, f"{path}: {detail}", fix)

    explicit_encoding = encoding is not None
    resolved_encoding = locale.getencoding() if encoding is None else encoding
    if utf8_mode is None:
        resolved_utf8_mode = 0 if explicit_encoding else int(getattr(sys.flags, "utf8_mode", 0))
    else:
        resolved_utf8_mode = int(bool(utf8_mode))
    utf8_ok = (
        resolved_encoding.lower().replace("-", "") in ("utf8", "utf8mode")
        or bool(resolved_utf8_mode)
    )
    add("encoding", utf8_ok,
        f"locale.getencoding() = {resolved_encoding}, utf8_mode = {resolved_utf8_mode}",
        "" if utf8_ok else "捕获子进程输出时显式 encoding=\"utf-8\", errors=\"replace\"，或设 PYTHONUTF8=1")

    exports = [r["fix"] for r in results if r["fix"]]
    return {
        "ok": all(r["ok"] for r in results),
        "platform": sys.platform,
        "checks": results,
        "suggested_exports": exports,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Probe a Windows/sandbox Lean/gh environment")
    parser.add_argument("--root", type=Path, default=None,
                        help="workspace root to suggest for relocated directories (default: USERPROFILE)")
    parser.add_argument("--quiet", action="store_true", help="print only the summary line")
    args = parser.parse_args(argv)

    env = dict(os.environ)
    if args.root is not None:
        root = args.root
        for name, sub in (("ELAN_HOME", ".elan"), ("XDG_CACHE_HOME", ".cache"),
                          ("XDG_STATE_HOME", ".state"), ("GH_CONFIG_DIR", ".ghconfig")):
            env.setdefault(name, str(root / sub))
        env.setdefault("TEMP", str(root / ".tmp"))
        env.setdefault("TMP", str(root / ".tmp"))

    report = probe(env=env)
    _configure_utf8_stdio()
    if args.quiet:
        bad = [c["id"] for c in report["checks"] if not c["ok"]]
        print("windows_env_probe: " + ("ok" if report["ok"] else "needs fix: " + ", ".join(bad)))
    else:
        print(json.dumps(report, ensure_ascii=False, indent=1))
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
