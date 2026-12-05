"""Query the repository's offline agent tool catalog (monolith + docs/catalog.d/*.json). Output is a JSON array."""
from __future__ import annotations

import argparse
import io
import json
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
REQUIRED_SHARD_STR_FIELDS = ("id", "kind", "stage", "summary", "path")


def load_valid_shard(shard_path: Path) -> dict | None:
    """Parse and minimally validate one docs/catalog.d/*.json shard.

    Returns None (and logs a warning to stderr) if the shard is unreadable,
    invalid JSON, or missing required top-level string fields, so a single
    malformed shard cannot crash catalog consumers before CI runs check_tool_catalog.py.
    """
    try:
        obj = json.loads(shard_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        print(f"warning: skipping unreadable catalog shard {shard_path}: {exc}", file=sys.stderr)
        return None
    if not isinstance(obj, dict) or "entries" in obj:
        print(
            f"warning: skipping malformed catalog shard {shard_path}: expected a single entry object",
            file=sys.stderr,
        )
        return None
    missing = [k for k in REQUIRED_SHARD_STR_FIELDS if not isinstance(obj.get(k), str) or not obj.get(k)]
    if missing:
        print(
            f"warning: skipping malformed catalog shard {shard_path}: missing {', '.join(missing)}",
            file=sys.stderr,
        )
        return None
    return obj


def load_merged_entries(root: Path = REPO_ROOT) -> list[dict]:
    """Load catalog entries from docs/tool_catalog.json plus sorted docs/catalog.d/*.json shards."""
    entries: list[dict] = []
    monolith = root / "docs" / "tool_catalog.json"
    if monolith.is_file():
        entries.extend(json.loads(monolith.read_text(encoding="utf-8"))["entries"])
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for shard_path in sorted(shard_dir.glob("*.json")):
            if shard_path.is_file():
                parsed = load_valid_shard(shard_path)
                if parsed is not None:
                    entries.append(parsed)
    return entries


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> None:
    _configure_utf8_stdio()
    pre = argparse.ArgumentParser(add_help=False)
    pre.add_argument("--root", type=Path, default=REPO_ROOT)
    known, _ = pre.parse_known_args(argv)
    entries = load_merged_entries(known.root.resolve())

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPO_ROOT, help="repository root (default: this repository)")
    for field in ("kind", "stage"):
        parser.add_argument("--" + field, choices=sorted({row[field] for row in entries}))
    parser.add_argument("--id", help="exact, case-sensitive catalog id")
    parser.add_argument("--query", default="", help="case-insensitive substring across record fields")
    args = parser.parse_args(argv)
    filters = {"kind": args.kind, "stage": args.stage, "id": args.id}
    matches = [
        row for row in entries
        if all(value is None or row[field] == value for field, value in filters.items())
        and args.query.casefold() in json.dumps(row, ensure_ascii=False).casefold()
    ]
    print(json.dumps(matches, indent=2))


if __name__ == "__main__":
    main()
