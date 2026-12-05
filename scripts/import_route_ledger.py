#!/usr/bin/env python3
"""Turn an external ledger of failed proof routes into a searchable route-barrier shard.

The input is a Markdown ledger in the format of goldbach-frontier's
`ledger/LEDGER-FAILED-ROUTES.md`: one `### ID · name <a id="anchor"></a>` heading per
route, followed by bullets such as

    - track: exponent | status: FALSE | claim: ...
    - killed-by: [proved] ...
    - scope: ...
    - open: ... | tags: a, b

plus addendum sections that only list `- ID · name · entry` lines. The output is a
JSON shard for `docs/route_barriers.d/` that `scripts/route_barriers.py` searches next
to `docs/route_barriers_2026.json`.

The shard is an advisory pointer, not a copy. Each record keeps the ID, name, track,
status, evidence label, claim, the ledger's "open" line and tags, plus a permalink
pinned to a commit. The prose of the refutation stays in the source ledger. Nothing is
fetched over the network; download the ledger at the commit you pin and pass its path.

Usage:
  python scripts/import_route_ledger.py convert LEDGER.md --source-id goldbach-frontier \
      --repo-url https://github.com/OWNER/REPO --path ledger/LEDGER-FAILED-ROUTES.md \
      --commit <40-hex sha> --license Apache-2.0 --notice "REPO, Copyright 2026 the authors" \
      --out docs/route_barriers.d/goldbach-frontier.json
  python scripts/import_route_ledger.py convert LEDGER.md --like docs/route_barriers.d/goldbach-frontier.json \
      --commit <new sha> --out docs/route_barriers.d/goldbach-frontier.json
  python scripts/import_route_ledger.py check LEDGER.md docs/route_barriers.d/goldbach-frontier.json
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
import re
import sys
import unicodedata
from pathlib import Path

SCHEMA_VERSION = 1
SHARD_KIND = "external-route-ledger"
TEXT_MAX = 600
LISTED = "LISTED"

STATUS_LEGEND = {
    "FALSE": "The ledger records a counterexample to the stated claim (the claim, not the question behind it).",
    "BARRIER": "The ledger records a limitation of the specified method.",
    "UNPROVED": "The ledger records a missing estimate or a witness that did not work.",
    "SUPERSEDED": "The ledger records a claim or implementation that was replaced.",
    "LOSS": "Status used by the ledger without a definition in its legend; read the entry.",
    "NOT APPLICABLE AS STATED": "The ledger records that the cited results do not apply as stated; read the entry.",
    LISTED: "Named in an addendum index of the ledger; the public file has no entry for it.",
}

_HEADING = re.compile(r"^### (?P<id>[A-Z][A-Z0-9]*(?:-[A-Z0-9]+)+) · (?P<name>.*?)\s*<a id=\"(?P<anchor>[^\"]+)\"></a>\s*$")
_LISTED = re.compile(r"^- (?P<id>[A-Z][A-Z0-9]*(?:-[A-Z0-9]+)+) · (?P<name>.*?)(?: · entry)?\s*$")
_FIELD = re.compile(r"^- (?P<key>[a-z][a-z -]*?): ?(?P<value>.*)$")
_INDEX_ROW = re.compile(r"^\| \[(?P<id>[^\]]+)\]\(#[^)]*\) \| (?P<name>.*) \| (?P<track>[^|]+) \| (?P<status>[^|]+) \|$")
_MD_LINK = re.compile(r"\[([^\]]+)\]\(#[^)]*\)")
_EVIDENCE = re.compile(r"^\[(?P<label>[^\]]*)\]\s*")
_SHA = re.compile(r"^[0-9a-f]{40}$")
_ID_REF = re.compile(r"\b[A-Z][A-Z0-9]*(?:-[A-Z0-9]+)+\b")
_PATH_REF = re.compile(r"\S+\.(?:md|py|lean|sh|json|gz|hex)\b\S*|§+\S*")
_PROPER = re.compile(r"\b[A-Z][a-zà-öø-ÿ]+(?:[–-][A-Z][a-zà-öø-ÿ]+)*\b|\b[A-Z]{2,4}\b")
_WORD = re.compile(r"[^\W\d_][\w'’]*")
KNOWN_STATUSES = ("FALSE", "BARRIER", "UNPROVED", "SUPERSEDED", "LOSS")
ACRONYMS = frozenset({"GRH", "RH", "CRT", "GUE", "PNT", "EH", "PFR", "GPY"})
TERM_STOP = frozenset({"Thm", "Thms", "Prop", "Lemma", "Theorem", "Corollary", "Section", "GPT", "Gemini", "Claude"})
TERMS_MAX = 20


def clean(text: str, limit: int = TEXT_MAX) -> str:
    """Single-line text: drop control and format characters, unlink in-page links, cap length."""
    text = "".join(
        " " if unicodedata.category(ch) == "Cc" else ch
        for ch in text
        if unicodedata.category(ch) not in ("Cf", "Co", "Cs")
    )
    text = _MD_LINK.sub(r"\1", text)
    text = re.sub(r"\s+", " ", text).strip()
    if len(text) > limit:
        cut = text[: limit - 1].rsplit(" ", 1)[0]
        text = cut + "…"
    return text


def normalize_status(raw: str) -> tuple[str, str]:
    """`FALSE LOCAL FORMULA, POSITIVITY REPAIRED` -> (`FALSE`, `local formula, positivity repaired`)."""
    raw = clean(raw, 200)
    for status in KNOWN_STATUSES:
        if raw == status:
            return status, ""
        if raw.startswith(status + " ") or raw.startswith(status + ","):
            return status, raw[len(status) :].lstrip(" ,").lower()
    return raw, ""


def proper_terms(prose: str, lowercase_vocab: set[str]) -> list[str]:
    """Names of people and named results in refutation prose, for search only.

    A capitalized word counts when it never occurs in lower case anywhere in the ledger
    (so `Ramanujan` and `Kim–Sarnak` count, sentence-initial `The` does not). Route IDs,
    file references and a short stoplist are removed first.
    """
    prose = _PATH_REF.sub(" ", _ID_REF.sub(" ", prose))
    out: set[str] = set()
    for word in _PROPER.findall(prose):
        if word in TERM_STOP:
            continue
        if word.isupper():
            if word in ACRONYMS:
                out.add(word)
            continue
        if word.endswith("ing") or word.lower() in lowercase_vocab:
            continue
        out.add(word)
    return sorted(out)[:TERMS_MAX]


def _split_first(value: str) -> dict[str, str]:
    """Parse `track: X | status: Y | claim: Z` (or `track: X · status: Y`)."""
    out: dict[str, str] = {}
    parts = re.split(r" \| | · (?=status:)", "track: " + value)
    for part in parts:
        key, sep, rest = part.partition(":")
        if not sep:
            continue
        key = key.strip().lower()
        if key == "claim":
            # A claim may itself contain " | "; keep everything after "claim:".
            idx = ("track: " + value).find("claim:")
            out["claim"] = ("track: " + value)[idx + len("claim:") :].strip()
            break
        out[key] = rest.strip()
    return out


def _tag_list(text: str) -> list[str]:
    return [clean(t, 80) for t in text.split(",") if t.strip()]


def _split_tags(value: str) -> tuple[str, list[str]]:
    """`body | tags: a, b` -> (`body`, [`a`, `b`])."""
    head, sep, tail = value.rpartition(" | tags:")
    if not sep:
        return value, []
    return head, _tag_list(tail)


def _merge_tags(entry: dict[str, object], tags: list[str]) -> None:
    """Tags may sit on several bullets of one entry; keep all of them, first occurrence first."""
    have = entry["tags"]
    assert isinstance(have, list)
    for tag in tags:
        if tag and tag not in have:
            have.append(tag)


def parse_ledger(text: str) -> dict[str, object]:
    """Parse the ledger into entries, the top index table and consistency warnings."""
    lines = text.splitlines()
    lowercase_vocab = {w for w in _WORD.findall(text) if w[0].islower()}
    prose: dict[int, list[str]] = {}
    index: dict[str, dict[str, str]] = {}
    entries: list[dict[str, object]] = []
    warnings: list[str] = []
    section = ""
    current: dict[str, object] | None = None
    seen: set[str] = set()

    for lineno, line in enumerate(lines, 1):
        row = _INDEX_ROW.match(line)
        if row and not entries:
            index[row["id"]] = {
                "title": row["name"].strip(),
                "category": row["track"].strip(),
                "status": row["status"].strip(),
            }
            continue
        if line.startswith("## "):
            section = clean(line[3:], 200)
            current = None
            continue
        head = _HEADING.match(line)
        if head:
            current = {
                "id": head["id"],
                "title": clean(head["name"], 300),
                "category": "",
                "status": "",
                "claim": "",
                "evidence": "",
                "open": "",
                "tags": [],
                "terms": [],
                "section": section,
                "anchor": head["anchor"],
                "line": lineno,
            }
            prose[id(current)] = []
            if head["id"] in seen:
                warnings.append(f"line {lineno}: duplicate heading for {head['id']}")
            seen.add(head["id"])
            entries.append(current)
            continue
        if current is not None:
            field = _FIELD.match(line)
            if not field:
                continue
            key, value = field["key"], field["value"]
            if key == "track":
                first = _split_first(value)
                current["category"] = clean(first.get("track", ""), 40)
                status, note = normalize_status(first.get("status", ""))
                current["status"] = status
                if note:
                    current["status_note"] = note
                # Tags before the claim arrive as their own field; tags after it end
                # the claim text, which runs to the end of the line.
                claim, claim_tags = _split_tags(first.get("claim", ""))
                current["claim"] = clean(claim)
                _merge_tags(current, _tag_list(first.get("tags", "")) + claim_tags)
            elif key == "open":
                body, tags = _split_tags(value)
                current["open"] = clean(body)
                _merge_tags(current, tags)
            elif key == "tags":
                _merge_tags(current, _tag_list(value))
            else:
                if key == "killed-by":
                    ev = _EVIDENCE.match(value)
                    current["evidence"] = clean(ev["label"], 120) if ev else ""
                    value = value[ev.end() :] if ev else value
                if " | tags:" in value:
                    value, tags = _split_tags(value)
                    _merge_tags(current, tags)
                prose[id(current)].append(value)
            continue
        listed = _LISTED.match(line)
        if listed and section.lower().startswith("addendum"):
            if listed["id"] in seen:
                continue  # an index line for an entry that the file does contain
            seen.add(listed["id"])
            entries.append(
                {
                    "id": listed["id"],
                    "title": clean(listed["name"], 300),
                    "category": "",
                    "status": LISTED,
                    "claim": "",
                    "evidence": "",
                    "open": "",
                    "tags": [],
                    "terms": [],
                    "section": section,
                    "anchor": "",
                    "line": lineno,
                }
            )

    for entry in entries:
        if id(entry) in prose:
            entry["terms"] = proper_terms(" ".join(prose[id(entry)]), lowercase_vocab)
        if entry["status"] != LISTED and not entry["status"]:
            warnings.append(f"line {entry['line']}: {entry['id']} has no status")
        ref = index.get(str(entry["id"]))
        if ref is None:
            continue
        for key in ("status", "category"):
            if ref[key] and entry[key] and ref[key] != entry[key]:
                warnings.append(f"{entry['id']}: index says {key} {ref[key]!r}, entry says {entry[key]!r}")
    missing = sorted(set(index) - seen)
    for ident in missing:
        warnings.append(f"{ident}: listed in the index table but has no entry")
    return {"entries": entries, "index": index, "warnings": warnings}


def permalink(source: dict[str, object], entry: dict[str, object]) -> str:
    base = f"{str(source['repo']).rstrip('/')}/blob/{source['commit']}/{source['path']}"
    if entry.get("anchor"):
        return f"{base}#{entry['anchor']}"
    return f"{base}?plain=1#L{entry['line']}"


def ledger_digest(data: bytes) -> str:
    """SHA-256 of the ledger file exactly as stored (no newline or encoding normalization)."""
    return hashlib.sha256(data).hexdigest()


def build_shard(data: bytes | str, source: dict[str, object]) -> tuple[dict[str, object], list[str]]:
    """Build a shard from the ledger's raw bytes (a str is taken as already-decoded file content)."""
    raw = data.encode("utf-8") if isinstance(data, str) else data
    text = raw.decode("utf-8")
    commit = str(source.get("commit", ""))
    if not _SHA.match(commit):
        raise ValueError(f"--commit must be a full 40-character lowercase SHA, got {commit!r}")
    for key in ("id", "repo", "path"):
        if not str(source.get(key, "")).strip():
            raise ValueError(f"source {key} is required")
    parsed = parse_ledger(text)
    entries = parsed["entries"]
    if not entries:
        raise ValueError("no ledger entries found; is this the right file?")
    records = []
    counts: dict[str, int] = {}
    for entry in entries:
        rec = {key: entry[key] for key in ("id", "title", "category", "status", "claim", "evidence", "open", "tags", "terms", "section")}
        if entry.get("status_note"):
            rec["status_note"] = entry["status_note"]
        rec["url"] = permalink(source, entry)
        records.append(rec)
        counts[str(entry["status"])] = counts.get(str(entry["status"]), 0) + 1
    unknown = sorted(s for s in counts if s not in STATUS_LEGEND)
    legend = {s: STATUS_LEGEND[s] for s in STATUS_LEGEND if s in counts}
    for status in unknown:
        legend[status] = "Status used by the ledger; not in this importer's legend. Read the entry."
    src = {
        "id": str(source["id"]),
        "title": str(source.get("title") or ""),
        "repo": str(source["repo"]).rstrip("/"),
        "path": str(source["path"]),
        "commit": commit,
        "sha256": ledger_digest(raw),
        "license": str(source.get("license") or ""),
        "notice": str(source.get("notice") or ""),
        "refereed": bool(source.get("refereed", False)),
        "caveat": str(source.get("caveat") or ""),
    }
    shard = {
        "schema_version": SCHEMA_VERSION,
        "kind": SHARD_KIND,
        "source": src,
        "status_legend": legend,
        "counts": dict(sorted(counts.items())),
        "entries": records,
    }
    return shard, list(parsed["warnings"])


def dumps(shard: dict[str, object]) -> str:
    """Header pretty-printed, one entry per line, so a refresh diffs entry by entry."""
    head = {key: value for key, value in shard.items() if key != "entries"}
    text = json.dumps(head, ensure_ascii=False, indent=1)
    rows = ",\n".join("  " + json.dumps(entry, ensure_ascii=False) for entry in shard["entries"])
    return text[: -len("\n}")] + ',\n "entries": [\n' + rows + "\n ]\n}\n"


def _source_from_args(args: argparse.Namespace) -> dict[str, object]:
    source: dict[str, object] = {}
    if args.like:
        like = json.loads(Path(args.like).read_text(encoding="utf-8"))
        source.update(like.get("source", {}))
    for key, attr in (
        ("id", "source_id"),
        ("title", "title"),
        ("repo", "repo_url"),
        ("path", "path"),
        ("commit", "commit"),
        ("license", "license"),
        ("notice", "notice"),
        ("caveat", "caveat"),
    ):
        value = getattr(args, attr)
        if value is not None:
            source[key] = value
    if args.refereed:
        source["refereed"] = True
    return source


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Convert an external failed-routes ledger into a route_barriers shard.")
    sub = ap.add_subparsers(dest="cmd", required=True)

    conv = sub.add_parser("convert", help="write a shard from a ledger file")
    conv.add_argument("ledger", type=Path, help="local copy of the ledger at the pinned commit")
    conv.add_argument("--out", type=Path, required=True, help="shard path, e.g. docs/route_barriers.d/<source-id>.json")
    conv.add_argument("--like", help="copy source metadata from an existing shard (for a refresh)")
    conv.add_argument("--source-id")
    conv.add_argument("--title")
    conv.add_argument("--repo-url")
    conv.add_argument("--path", help="path of the ledger inside the source repository")
    conv.add_argument("--commit", help="full SHA of the source commit the ledger was read at")
    conv.add_argument("--license")
    conv.add_argument("--notice", help="attribution line from the source's NOTICE file")
    conv.add_argument("--caveat", help="one sentence on how far the source's evidence can be trusted")
    conv.add_argument("--refereed", action="store_true", help="mark the source as refereed (default: not)")

    chk = sub.add_parser("check", help="regenerate a shard from the ledger and compare")
    chk.add_argument("ledger", type=Path)
    chk.add_argument("shard", type=Path)

    args = ap.parse_args(argv)
    # Bytes, not read_text(): universal-newline decoding would turn CRLF into LF before hashing.
    raw = args.ledger.read_bytes()

    if args.cmd == "check":
        current = json.loads(args.shard.read_text(encoding="utf-8"))
        source = dict(current.get("source", {}))
        digest = ledger_digest(raw)
        if digest != source.get("sha256"):
            print(f"ledger sha256 {digest} differs from the shard's {source.get('sha256')}", file=sys.stderr)
            return 1
        fresh, warnings = build_shard(raw, source)
        if dumps(fresh) != args.shard.read_text(encoding="utf-8"):
            print(f"{args.shard} is not what this importer produces from {args.ledger}; rerun convert", file=sys.stderr)
            return 1
        print(f"OK: {args.shard} matches {args.ledger} ({len(fresh['entries'])} entries, {len(warnings)} warnings)")
        return 0

    try:
        shard, warnings = build_shard(raw, _source_from_args(args))
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(dumps(shard), encoding="utf-8", newline="\n")
    for warning in warnings:
        print(f"warning: {warning}", file=sys.stderr)
    counts = ", ".join(f"{k} {v}" for k, v in shard["counts"].items())
    print(f"wrote {args.out}: {len(shard['entries'])} entries ({counts}); {len(warnings)} warnings")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
