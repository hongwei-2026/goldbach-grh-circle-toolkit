#!/usr/bin/env python3
"""Declaration-level dead-code pruner for single-file Lean deliveries.

Desk submissions are one file of at most 2 MiB. Inlining toolkit kits or vendored
community code usually drags in many declarations the target theorem never uses, and
people trim them by hand. This tool does it mechanically:

1. compile the file as a throwaway module and ask Lean, for every declaration of that
   module, for its source range and the constants its type and value mention;
2. keep the source blocks reachable from the root declarations (transitively, a whole
   block is kept if any constant it defines is reachable), drop every other block,
   together with a dangling `open ... in` / `set_option ... in` prefix;
3. recompile the pruned file and check that every root still exists with the same
   type hash and the same axioms.

Text outside declarations (`namespace`, `section`, `open`, `variable`, comments) is
kept as is. `example` blocks create no constant, so they are kept; drop them by hand
if they mention pruned names (the recompile step reports it).

Usage:
  python scripts/prune_decls.py IN.lean --root Foo.main_theorem --project <goldbach-proofs>/lean -o OUT.lean
  # extra olean directories for community imports that are not built in the project:
  python scripts/prune_decls.py IN.lean --root X -L /path/to/olean --project ... -o OUT.lean

Independently authored for goldbach-grh-circle-toolkit.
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

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lean_project import find_exe, lake_lean_path, project_env  # noqa: E402

MOD = "PruneTarget"

# Lean program that dumps one JSON object per declaration of module PruneTarget.
QUERY = """import Lean
import PruneTarget
open Lean

#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `PruneTarget | throwError "module not loaded"
  let mut out : Array String := #[]
  for ci in (env.header.moduleData[idx.toNat]!).constants do
    let n := ci.name
    let deps := ci.getUsedConstantsAsSet.toList.map (·.toString)
    let rng ← findDeclarationRanges? n
    let r : Json := match rng with
      | some d => toJson [d.range.pos.line, d.range.pos.column, d.range.endPos.line, d.range.endPos.column]
      | none => Json.null
    let ax ← collectAxioms n
    let kind := match ci with
      | .thmInfo _ => "thm"
      | .defnInfo _ => "def"
      | _ => "other"
    out := out.push (Json.mkObj [("n", toJson n.toString), ("r", r), ("h", toJson ci.type.hash.toNat),
      ("ax", toJson (ax.map (·.toString))), ("d", toJson deps), ("k", toJson kind),
      ("t", toJson (ci.type.getUsedConstants.map (·.toString)))]).compress
  IO.FS.writeFile (System.FilePath.mk (__OUT__)) (String.intercalate (String.singleton (Char.ofNat 10)) out.toList)
"""

PREFIX_CMD = re.compile(r"^\s*(open|set_option|variable|include|omit)\b.*\bin\s*$")
EMPTY_SECTION = re.compile(r"^section( \S+)?\n(?:[ \t]*(?:open [^\n]*)?\n)*end\1?[ \t]*\n", re.M)


def run_lean(args: list[str], env: dict[str, str], cwd: Path) -> None:
    r = subprocess.run(args, env=env, cwd=cwd, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        errs = [ln for ln in (r.stdout + r.stderr).splitlines() if ": error" in ln or "error:" in ln]
        sys.stderr.write("\n".join(errs or (r.stdout + r.stderr).splitlines()[-40:]) + "\n")
        raise SystemExit(f"lean failed: {' '.join(args[-1:])}")


def dump(src: str, lean: str, env: dict[str, str], work: Path) -> list[dict]:
    """Compile `src` as module PruneTarget in `work` and return the declaration records."""
    (work / f"{MOD}.lean").write_text(src, encoding="utf-8", newline="\n")
    run_lean([lean, f"--root={work}", "-o", str(work / f"{MOD}.olean"), str(work / f"{MOD}.lean")], env, work)
    out = work / "dump.jsonl"
    (work / "Query.lean").write_text(QUERY.replace("__OUT__", json.dumps(str(out))), encoding="utf-8", newline="\n")
    run_lean([lean, str(work / "Query.lean")], env, work)
    return [json.loads(line) for line in out.read_text(encoding="utf-8").splitlines() if line.strip()]


def owner_map(recs: list[dict]) -> tuple[dict[str, tuple], list[tuple]]:
    """Map each declaration to the outermost source block containing it.

    A block is (start_line, start_col, end_line, end_col). Declarations without a range
    (auxiliary `foo.proof_1`, `foo.eq_1`, `Foo.rec`, ...) inherit the block of their longest
    named prefix that has one.
    """
    ranged = {r["n"]: tuple(r["r"]) for r in recs if r["r"]}
    blocks: list[tuple] = []
    for rg in sorted(set(ranged.values()), key=lambda t: (t[0], t[1], -t[2], -t[3])):
        if blocks and (rg[0], rg[1]) >= (blocks[-1][0], blocks[-1][1]) and (rg[2], rg[3]) <= (blocks[-1][2], blocks[-1][3]):
            continue  # nested in the previous outermost block
        blocks.append(rg)

    def block_of(rg: tuple) -> tuple:
        for b in blocks:
            if (b[0], b[1]) <= (rg[0], rg[1]) and (rg[2], rg[3]) <= (b[2], b[3]):
                return b
        raise AssertionError(rg)

    owner: dict[str, tuple] = {}
    for r in recs:
        name = r["n"]
        probe = name
        while probe and probe not in ranged:
            probe = probe.rsplit(".", 1)[0] if "." in probe else ""
        if probe:
            owner[name] = block_of(ranged[probe])
    return owner, blocks


def block_text(src_lines: list[str], b: tuple) -> str:
    sl, sc, el, ec = b
    if sl == el:
        return src_lines[sl - 1][sc:ec]
    return "\n".join([src_lines[sl - 1][sc:], *src_lines[sl:el - 1], src_lines[el - 1][:ec]])


def reachable_blocks(recs: list[dict], roots: list[str], src: str | None = None) -> set[tuple]:
    """Blocks reachable from `roots` through the constants their terms use.

    Proof terms do not record everything elaboration relied on: `dsimp`/`simp` with `rfl`
    lemmas and plain `simp` with the file's `@[simp]` set leave no trace. So, given `src`,
    a kept block also keeps every block whose declaration it names in its text (any dotted
    suffix of a declaration name counts), and `@[simp]` and `instance` blocks are always kept.
    """
    owner, blocks = owner_map(recs)
    deps = {r["n"]: r["d"] for r in recs}
    members: dict[tuple, list[str]] = {}
    for n, b in owner.items():
        members.setdefault(b, []).append(n)
    missing = [x for x in roots if x not in owner]
    if missing:
        raise SystemExit(f"root not found in file: {missing}")
    lines = src.split("\n") if src is not None else []
    by_suffix: dict[str, set[tuple]] = {}
    seeds = [owner[x] for x in roots]
    if src is not None:
        for r in recs:
            if r["r"] and r["n"] in owner:
                parts = r["n"].split(".")
                for k in range(len(parts)):
                    by_suffix.setdefault(".".join(parts[k:]), set()).add(owner[r["n"]])
        for b in blocks:
            head = block_text(lines, b).lstrip()
            if head.startswith(("@[simp", "instance", "@[instance")) or re.match(r"^(@\[[^\]]*\]\s*)*(private\s+|protected\s+|noncomputable\s+)*instance\b", head):
                seeds.append(b)
    keep: set[tuple] = set()
    todo = seeds
    while todo:
        b = todo.pop()
        if b in keep:
            continue
        keep.add(b)
        for n in members[b]:
            for d in deps[n]:
                if d in owner and owner[d] not in keep:
                    todo.append(owner[d])
        if src is not None:
            for tok in set(re.findall(r"[A-Za-z_][\w'.]*", block_text(lines, b))):
                parts = [p for p in tok.split(".") if p]
                for i in range(len(parts)):
                    for j in range(i + 1, len(parts) + 1):
                        for c in by_suffix.get(".".join(parts[i:j]), ()):
                            if c not in keep:
                                todo.append(c)
    return keep


def cut(src: str, drop: list[tuple]) -> str:
    """Remove the given blocks (1-based lines, 0-based codepoint columns) from `src`."""
    lines = src.split("\n")
    starts = [0]
    for ln in lines:
        starts.append(starts[-1] + len(ln) + 1)
    spans = []
    for sl, sc, el, ec in drop:
        a, b = starts[sl - 1] + sc, starts[el - 1] + ec
        # swallow the rest of the end line if it is blank, and dangling `... in` prefixes
        if src[b:starts[el]].strip() == "":
            b = starts[el]
        if src[starts[sl - 1]:a].strip() == "":
            a = starts[sl - 1]
            k = sl - 1
            while k > 0 and PREFIX_CMD.match(lines[k - 1]):
                k -= 1
                a = starts[k]
        spans.append((a, b))
    out, pos = [], 0
    for a, b in sorted(spans):
        if a < pos:
            a = pos
        out.append(src[pos:a])
        pos = max(pos, b)
    out.append(src[pos:])
    text = "".join(out)
    # ponytail: only empty `section` shells (optionally holding `open` lines) are removed
    while (t := EMPTY_SECTION.sub("", text)) != text:
        text = t
    return re.sub(r"\n{3,}", "\n\n", text)


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main() -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description="Drop declarations a Lean file's root theorems do not use")
    ap.add_argument("file", type=Path)
    ap.add_argument("--root", action="append", required=True, help="fully qualified root declaration (repeatable)")
    ap.add_argument("--project", type=Path, required=True, help="Lean project with lean-toolchain and built .lake")
    ap.add_argument("-L", "--lib-dir", type=Path, action="append", default=[], help="extra olean dir, searched first")
    ap.add_argument("-o", "--out", type=Path, required=True)
    ap.add_argument("--work", type=Path, default=None, help="keep intermediate files here (default: temp dir)")
    ap.add_argument("--elan-home", type=Path, default=Path(os.environ["ELAN_HOME"]) if "ELAN_HOME" in os.environ else None)
    args = ap.parse_args()

    project = args.project.resolve()
    env = project_env(project, args.elan_home)
    base = lake_lean_path(project, env, find_exe("lake", args.elan_home), None)
    lean = find_exe("lean", args.elan_home)
    src = args.file.read_text(encoding="utf-8").replace("\r\n", "\n")

    with tempfile.TemporaryDirectory(prefix="prune_") as tmp:
        work = args.work.resolve() if args.work else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        env["LEAN_PATH"] = os.pathsep.join([str(work)] + [str(p.resolve()) for p in args.lib_dir] + [base])
        recs = dump(src, lean, env, work)
        print(f"dumped {len(recs)} declarations", flush=True)
        owner, blocks = owner_map(recs)
        keep = reachable_blocks(recs, args.root, src)
        pruned = cut(src, [b for b in blocks if b not in keep])
        (work / "pruned.lean").write_text(pruned, encoding="utf-8", newline="\n")
        print(f"kept {len(keep)}/{len(blocks)} blocks, {len(pruned.encode())} bytes; recompiling", flush=True)

        before = {r["n"]: r for r in recs}
        after = {r["n"]: r for r in dump(pruned, lean, env, work)}
        for x in args.root:
            if x not in after or after[x]["h"] != before[x]["h"] or after[x]["ax"] != before[x]["ax"]:
                raise SystemExit(f"check failed for root {x}")

    args.out.write_text(pruned, encoding="utf-8", newline="\n")
    b0, b1 = len(src.encode()), len(pruned.encode())
    print(f"blocks kept {len(keep)}/{len(blocks)}; bytes {b0} -> {b1} ({100 * b1 / max(b0, 1):.1f}%)")
    for x in args.root:
        print(f"{x}: type hash unchanged, axioms {after[x]['ax']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
