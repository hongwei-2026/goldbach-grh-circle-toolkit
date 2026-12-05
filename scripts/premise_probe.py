#!/usr/bin/env python3
"""Resolve claimable desk tasks to their frozen Lean statements, offline.

The research desk publishes only a one-line prose summary per claimable task
(``plain_statement``).  The exact frozen Lean statement is produced from the
cut that created the task, and every merged cut proof in
``lean/Conjectures/Cuts/Cut*.lean`` carries those premises as hypotheses
(``h₁ : ...``) plus the ``-- child N zh:`` comments that the desk turned into
the prose summary.  Parsing those two pieces recovers the statement of a task
*before* claiming it, without touching any task API.

Optional probing compiles the recovered statements against a local Lean project
with a fixed tactic battery (``omega | linarith | norm_num | simp``) so that
trivially provable premises can be told apart from open analytic inputs.

Every statement recovered this way is the desk's public premise text; this tool
never reads, stores or emits any proof body.

Independently authored; the premise format is read from
CGandGameEngineLearner/goldbach-proofs.
"""
from __future__ import annotations

import argparse
import io
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
from bisect import bisect_right
from pathlib import Path

CHILD_RE = re.compile(r"--\s*child\s*(\d+)\s*zh:\s*(.+)")
HYP_RE = re.compile(r"\((h[\u2080-\u2089]+)\s*:\s")
SUB = str.maketrans("\u2080\u2081\u2082\u2083\u2084\u2085\u2086\u2087\u2088\u2089", "0123456789")
ERROR_RE = re.compile(r"^(?:(?P<file>.+?):(?P<line>\d+):\d+:[ \t]*)?error:", re.MULTILINE)
TACTICS = "first | omega | linarith | norm_num | simp"


def extract_hypotheses(text: str) -> dict[str, str]:
    """Map ``h<n>`` (subscript digits normalised) to its parenthesised type."""
    out: dict[str, str] = {}
    for m in HYP_RE.finditer(text):
        depth, i = 1, m.end()
        while i < len(text) and depth > 0:
            ch = text[i]
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
            i += 1
        out[m.group(1).translate(SUB)[1:]] = text[m.end():i - 1].strip()
    return out


def parse_cuts(repo: Path) -> dict[str, list[dict]]:
    """Collect ``child summary -> premise statement`` records from cut proofs."""
    cuts_dir = repo / "lean" / "Conjectures" / "Cuts"
    if not cuts_dir.is_dir():
        raise SystemExit("ERROR: %s not found; pass --repo <goldbach-proofs root>" % cuts_dir)
    by_summary: dict[str, list[dict]] = {}
    for path in sorted(cuts_dir.glob("Cut*.lean")):
        try:
            text = path.read_text(encoding="utf-8")
        except OSError as exc:
            print("WARNING: cannot read %s (%s)" % (path, exc), file=sys.stderr)
            continue
        summaries = {k: v.strip() for k, v in CHILD_RE.findall(text)}
        if not summaries:
            continue
        hyps = extract_hypotheses(text)
        for child, summary in summaries.items():
            statement = hyps.get(child.translate(SUB))
            if statement:
                by_summary.setdefault(summary, []).append(
                    {"cut": path.name, "child": child, "statement": statement}
                )
    return by_summary


def load_tasks(path: Path) -> list[dict]:
    try:
        data = json.loads(path.read_text(encoding="utf-8-sig"))
    except (OSError, json.JSONDecodeError) as exc:
        raise SystemExit("ERROR: cannot read task snapshot %s (%s)" % (path, exc))
    if isinstance(data, dict):
        data = data.get("tasks", [])
    if not isinstance(data, list):
        raise SystemExit("ERROR: %s does not contain a task array" % path)
    return data


def resolve(tasks: list[dict], by_summary: dict[str, list[dict]]) -> list[dict]:
    rows = []
    for task in tasks:
        summary = (task.get("plain_statement") or {}).get("zh", "").strip()
        matches = by_summary.get(summary, [])
        row = {
            "id": task.get("id"),
            "points": task.get("points"),
            "active_claims": task.get("active_claims"),
            "pending_verifications": task.get("pending_verifications"),
            "summary": summary,
            "matched": bool(matches),
            "ambiguous": len(matches) > 1,
            "candidates": matches,
        }
        if len(matches) == 1:
            row["statement"] = matches[0]["statement"]
        rows.append(row)
    return rows


def split_cmd(text: str) -> list[str]:
    """Split a command line, keeping Windows path separators intact."""
    parts = shlex.split(text, posix=os.name != "nt")
    return [p.strip('"') for p in parts]


def _compile(statements: list[str], starts: list[int], lines: list[str],
             tmpdir: Path, lean_dir: Path, lean_cmd: str) -> list[dict]:
    """Write the probe file into ``tmpdir``, compile it and attribute diagnostics."""
    probe_file = tmpdir / "Probe.lean"
    probe_file.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    cmd = split_cmd(lean_cmd) + ["-DmaxErrors=20000", str(probe_file)]
    try:
        proc = subprocess.run(
            cmd, cwd=str(lean_dir), capture_output=True, text=True,
            encoding="utf-8", errors="replace",
        )
    except OSError as exc:
        raise SystemExit("ERROR: cannot run %s (%s)" % (lean_cmd, exc))

    output = "\n".join(part.strip() for part in (proc.stdout, proc.stderr) if part.strip())
    failed = set()
    for error in ERROR_RE.finditer(output):
        source = error["file"]
        line = int(error["line"]) if source else 0
        if not source or Path(source).name != probe_file.name or not starts[0] <= line <= len(lines):
            break
        failed.add(bisect_right(starts, line) - 1)
    else:
        # Lean exits nonzero for ordinary failed examples as well as process-level failures.
        if proc.returncode == 0 or (proc.returncode > 0 and failed):
            return [
                {"index": idx, "closed": idx not in failed, "statement": stmt}
                for idx, stmt in enumerate(statements)
            ]

    message = f"ERROR: Lean probe failed (exit {proc.returncode})"
    if output:
        message += f"\n{output}"
    raise SystemExit(message)


def probe(rows: list[dict], repo: Path, lean_cmd: str, keep: bool) -> list[dict]:
    """Compile every distinct statement and report which ones the battery closes."""
    statements: list[str] = []
    for row in rows:
        stmt = row.get("statement")
        if stmt and stmt not in statements:
            statements.append(stmt)
    if not statements:
        return []

    lean_dir = repo / "lean"
    if not lean_dir.is_dir():
        raise SystemExit("ERROR: %s not found; probe needs a Lean project" % lean_dir)

    lines = ["import Mathlib", ""]
    starts: list[int] = []
    for idx, stmt in enumerate(statements):
        lines.append("-- probe %d" % idx)
        starts.append(len(lines) + 1)
        lines.extend(f"example : {stmt} := by".split("\n"))
        lines.append("  " + TACTICS)
        lines.append("")

    if keep:
        tmpdir = Path(tempfile.mkdtemp(prefix="premise_probe_"))
        print("probe file kept at %s" % (tmpdir / "Probe.lean"), file=sys.stderr)
        return _compile(statements, starts, lines, tmpdir, lean_dir, lean_cmd)
    with tempfile.TemporaryDirectory(prefix="premise_probe_") as td:
        return _compile(statements, starts, lines, Path(td), lean_dir, lean_cmd)


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    parser = argparse.ArgumentParser(
        description="Resolve claimable desk tasks to their frozen Lean statements (offline)."
    )
    parser.add_argument("--repo", required=True, help="path to a goldbach-proofs checkout")
    parser.add_argument("--tasks", help="JSON snapshot of `tools/goldbach.py tasks`, required unless --statement")
    parser.add_argument("--statement", metavar="TASK_ID", help="print the recovered statement of one task (needs --tasks)")
    parser.add_argument("--probe", action="store_true", help="compile recovered statements with a tactic battery")
    parser.add_argument("--lean-cmd", default="lake env lean", help="compile command (default: lake env lean)")
    parser.add_argument("--keep", action="store_true", help="keep the generated probe file")
    args = parser.parse_args()

    repo = Path(args.repo).expanduser().resolve()
    by_summary = parse_cuts(repo)

    if args.statement:
        if not args.tasks:
            parser.error("--statement needs the --tasks snapshot to look up the task summary")
        rows = resolve(load_tasks(Path(args.tasks).expanduser()), by_summary)
        row = next((r for r in rows if r["id"] == args.statement), None)
        if row is None:
            print("ERROR: %s is not in the task snapshot" % args.statement, file=sys.stderr)
            return 2
        if not row["matched"]:
            print("ERROR: no premise statement found for %s" % args.statement, file=sys.stderr)
            return 2
        for cand in row["candidates"]:
            print("%s child %s: %s" % (cand["cut"], cand["child"], cand["statement"]))
        return 0

    if not args.tasks:
        parser.error("--tasks is required unless --statement is used")
    rows = resolve(load_tasks(Path(args.tasks).expanduser()), by_summary)
    if args.probe:
        results = probe(rows, repo, args.lean_cmd, args.keep)
        closed = {r["statement"] for r in results if r["closed"]}
        for row in rows:
            row["probe_closed"] = row.get("statement") in closed
        payload = {
            "tasks": len(rows),
            "matched": sum(1 for r in rows if r["matched"]),
            "ambiguous": sum(1 for r in rows if r["ambiguous"]),
            "statements": len(results),
            "closed": len(closed),
            "closed_tasks": [r["id"] for r in rows if r.get("probe_closed")],
            "rows": rows,
        }
    else:
        payload = {
            "tasks": len(rows),
            "matched": sum(1 for r in rows if r["matched"]),
            "ambiguous": sum(1 for r in rows if r["ambiguous"]),
            "rows": rows,
        }
    json.dump(payload, sys.stdout, ensure_ascii=False, indent=1)
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
