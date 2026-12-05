#!/usr/bin/env python3
"""Searchable index of importable Lean lemmas (standard library only).

It indexes either a goldbach-proofs checkout (the desk) or a checkout of this
toolkit; `build` detects which one it was given (`--include` overrides it).

Desk proofs may import accepted community modules (`Conjectures.*`) and the GRH
library (`Main`, `New.*`), but there is no way to search them: 100,000+ public
theorems in 6,000+ files, mixed with cut assumptions, refutations and vacuous
statements. On the toolkit side, new kits keep restating results that are
already on main under another name or another formulation. This tool indexes
every public theorem with:

* its full name, module, `import` line and permalink;
* what kind of result it is: theorem, refutation (`¬ …`), cut (its premises are
  assumptions), vacuous (empty quantifier range, rules V1/V2 of audit_statements),
  junk-value HIGH, or one that assumes RH/GRH;
* whether its quantified variables range over a bounded constant interval (a
  finite-range certificate) or are unbounded;
* the import cost: the community modules and bytes the import brings along, and
  whether it pulls in the GRH library (75-minute verification lane);
* how many modules already import its module;
* the definitions local to its own file that the statement uses.

Usage:
  lemma_index.py build ROOT [--out lemma-index.json.gz] [--commit SHA]
                            [--include auto|desk|toolkit|ROOT,ROOT,...] [--repo-url URL]
      index a goldbach-proofs checkout (about two minutes) or a toolkit checkout (seconds)
  lemma_index.py search INDEX [--uses NAME ...] [--text REGEX] [--name REGEX]
                              [--kinds theorem,refutation] [--no-grh] [--max-kb N]
                              [--unbounded] [--limit N] [--json]
      find lemmas; ranked by: unbounded first, then most-imported module, then cheapest import
  lemma_index.py related INDEX (--statement TEXT | --name NAME | --file DRAFT.lean | --keys NAME ...)
                               [--defs] [--limit N] [--min-score X] [--exclude REGEX] [--json]
      existing theorems that use the same concepts as a draft, however it is phrased
  lemma_index.py dupcheck BASE HEAD [PATH ...] [--flag X] [--json | --md]
      for each public theorem HEAD adds to a toolkit module, the closest theorems already
      in BASE (the report pr-auto-gate prints; see docs/tooling/RELATED_DUPLICATE_CHECK.md)
  lemma_index.py canonical INDEX (--name FULLNAME | --statement TEXT)
      every copy of one statement, cheapest public copy first
  lemma_index.py stats INDEX
      totals, most-imported modules, re-proved statements, private lemmas worth publishing

`search` and `canonical` match text and constants. `related` compares the
constants and definitions two statements use, so it also finds a result restated
with other variable names, another range type or a renamed definition; it still
does not prove anything equal (`exact?` does). Import cost is measured in source
bytes, not seconds.
"""

from __future__ import annotations

import argparse
import gzip
import io
import json
import math
import re
import sys
from collections import Counter, defaultdict
from os import fsdecode
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import audit_statements as A  # noqa: E402

INDEX_VERSION = 2
DEFAULT_REPO_URL = "https://github.com/CGandGameEngineLearner/goldbach-proofs"
TOOLKIT_REPO_URL = "https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit"
DEFAULT_INCLUDE = ("Conjectures.", "Main", "New.")
TOOLKIT_INCLUDE = ("GoldbachCircleToolkit.", "TwistedPrimeSumGRH.", "Examples", "Examples.")
PROFILES = {"desk": (DEFAULT_INCLUDE, DEFAULT_REPO_URL), "toolkit": (TOOLKIT_INCLUDE, TOOLKIT_REPO_URL)}
GRH_MODULES = ("Main", "New.")
DEF_TEXT_MAX = 2000  # characters of a definition's body kept for `related`
KINDS = ("theorem", "refutation", "cut", "vacuous")

DECL = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"((?:(?:private|protected|noncomputable|unsafe|nonrec|partial)[ \t]+)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)[ \t]+([^\s:(\[{]+)")
SCOPE = re.compile(r"(?m)^[ \t]*(?:noncomputable[ \t]+|private[ \t]+|public[ \t]+)?(namespace|section|mutual|end)\b[ \t]*([^\s-]*)")
IMPORT = re.compile(r"(?m)^import\s+(\S+)")
IDENT = re.compile(r"[A-Za-z_][\w'.]*[\w']|[A-Za-z_]")
KEYWORDS = {"fun", "let", "have", "show", "from", "by", "in", "if", "then", "else", "match",
            "with", "do", "at", "Type", "Prop", "Sort", "True", "False", "theorem", "lemma"}
NOTATION = {"√": "Real.sqrt", "π": "Real.pi", "∑'": "tsum", "∏'": "tprod", "∑": "Finset.sum",
            "∏": "Finset.prod", "∫": "MeasureTheory.integral", "‖": "norm", "Λ": "ArithmeticFunction.vonMangoldt",
            "φ": "Nat.totient", "μ": "ArithmeticFunction.moebius", "⌊": "Nat.floor", "⌈": "Nat.ceil"}
ASSUMPTIONS = {"RiemannHypothesis": "RH", "DirichletLZerosOnLine": "GRH",
               "DirichletLNonvanishingRightOfHalf": "GRH", "GeneralizedRiemannHypothesis": "GRH"}


# ---------------------------------------------------------------------------
# Building

def source_roots(root):
    """(lean dir, extra source dirs named by `srcDir` in lean/lakefile.toml)."""
    lean = root / "lean"
    extra = []
    lake = lean / "lakefile.toml"
    if lake.is_file():
        for m in re.finditer(r'(?m)^\s*srcDir\s*=\s*"([^"]+)"', lake.read_text(encoding="utf-8")):
            d = (lean / m.group(1)).resolve()
            if d.is_dir() and d.is_relative_to(lean.resolve()):
                extra.append(d)
    return lean, extra


def discover_modules(root):
    """{module name: path} for every .lean file under the source roots, skipping
    `.lake` (build output and the Mathlib checkout) and `.git`."""
    import os
    lean, extra = source_roots(root)
    found = {}
    for base in [*extra, lean]:
        for dirpath, dirnames, filenames in os.walk(base):
            dirnames[:] = [d for d in dirnames if d not in (".lake", ".git")]
            for f in filenames:
                if f.endswith(".lean"):
                    p = Path(dirpath) / f
                    rel = p.relative_to(base).with_suffix("")
                    found.setdefault(".".join(rel.parts), p)
    return found


def is_included(mod, include):
    """`include` entries ending in `.` are prefixes; the others are exact names."""
    return any(mod.startswith(i) if i.endswith(".") else mod == i for i in include)


def detect_profile(root):
    """`desk` for a goldbach-proofs checkout, `toolkit` for a checkout of this repository."""
    lean = Path(root) / "lean"
    if (lean / "Conjectures").is_dir():
        return "desk"
    if (lean / "GoldbachCircleToolkit").is_dir() or (lean / "TwistedPrimeSumGRH").is_dir():
        return "toolkit"
    return "desk"


def resolve_include(spec, root):
    """(profile, include roots) for `--include`: `auto` (the default), a profile name,
    or comma-separated module roots (`Foo.` is a prefix, `Bar` an exact module)."""
    spec = (spec or "auto").strip()
    if spec == "auto":
        spec = detect_profile(root)
    if spec in PROFILES:
        return spec, PROFILES[spec][0]
    roots = tuple(r.strip() for r in spec.split(",") if r.strip())
    if not roots:
        raise SystemExit("--include: give auto, desk, toolkit or a comma-separated list of module roots")
    return "custom", roots


def _git_ref_path(ref):
    if sys.platform != "win32":
        return fsdecode(ref)
    # Git for Windows' xutftowcsn preserves UTF-8 (including UTF-16 surrogates).
    # Invalid bytes 80..9f become two hex digits; a0..ff map to the same code point.
    parts = []
    while ref:
        try:
            parts.append(ref.decode("utf-8", "surrogatepass"))
            break
        except UnicodeDecodeError as err:
            parts.append(ref[:err.start].decode("utf-8", "surrogatepass"))
            for byte in ref[err.start:err.end]:
                parts.append(chr(byte) if byte >= 0xa0 else f"{byte:02x}")
            ref = ref[err.end:]
    return "".join(parts)


def git_commit(root):
    """HEAD commit of a checkout, read from .git without running git; None if unknown."""
    g = root / ".git"
    try:
        gitdir = g
        if g.is_file():
            pointer = g.read_bytes().rstrip(b"\r\n")
            prefix = b"gitdir: "
            if not pointer.startswith(prefix):
                return None
            gitdir = root / fsdecode(pointer[len(prefix):])
        head = (gitdir / "HEAD").read_bytes().strip()
        common = gitdir
        commondir = gitdir / "commondir"
        if head.startswith(b"ref:") and commondir.is_file():
            common = gitdir / fsdecode(commondir.read_bytes().rstrip(b"\r\n"))

        seen = set()
        while head.startswith(b"ref:"):
            ref = head.removeprefix(b"ref:").strip()
            if not ref or ref in seen:
                return None
            seen.add(ref)
            name = _git_ref_path(ref)
            per_worktree = ref.startswith((b"refs/worktree/", b"refs/bisect/", b"refs/rewritten/"))
            loose = (gitdir if per_worktree else common) / name
            if loose.is_file():
                head = loose.read_bytes().strip()
                continue
            for line in (common / "packed-refs").read_bytes().splitlines():
                oid, _, packed_ref = line.partition(b" ")
                if packed_ref == ref:
                    head = oid
                    break
            else:
                return None
        if len(head) in (40, 64) and re.fullmatch(rb"[0-9a-fA-F]+", head):
            return head.decode("ascii")
    except OSError:
        pass
    return None


def type_part(stmt):
    """The theorem's type: the text after the first depth-0 `:` (not `:=`)."""
    depth = 0
    for i, c in enumerate(stmt):
        if c in A.OPEN:
            depth += 1
        elif c in A.CLOSE:
            depth -= 1
        elif c == ":" and depth == 0 and not stmt.startswith(":=", i):
            return stmt[i + 1:].strip()
    return stmt


def _type_start(stmt):
    depth = 0
    for i, c in enumerate(stmt):
        if c in A.OPEN:
            depth += 1
        elif c in A.CLOSE:
            depth -= 1
        elif c == ":" and depth == 0 and not stmt.startswith(":=", i):
            return i + 1
    return 0


def _top_arrows(s, a, b):
    """Positions of depth-0 `→` in s[a:b]."""
    depth, out = 0, []
    for k in range(a, b):
        c = s[k]
        if c in A.OPEN:
            depth += 1
        elif c in A.CLOSE:
            depth -= 1
        elif c == "→" and depth == 0:
            out.append(k)
    return out


def split_statement(stmt):
    """(conclusion offset, premises): where the conclusion starts in `stmt`, and the
    hypotheses before it (binder hypotheses and `→` premises), skipping `∀` binders."""
    premises = []
    head, pos = stmt[:max(_type_start(stmt) - 1, 0)], _type_start(stmt)
    g = 0
    while g < len(head):
        if head[g] in "({[⦃":
            e = A._close_of(head, g)
            names, sep, typ = head[g + 1:e].partition(":")
            if sep and head[g] == "(" and not re.fullmatch(r"[ℕℤℚℝℂ]|Type\*?|Prop", typ.strip()):
                premises.append(typ.strip())
            g = e
        g += 1
    end = len(stmt)
    for _ in range(50):
        while pos < end and stmt[pos] == " ":
            pos += 1
        if pos < end and stmt[pos] == "(" and A._close_of(stmt, pos) == end - 1:
            pos, end = pos + 1, end - 1
            continue
        if pos < end and stmt[pos] == "∀":
            B = A._binder_at(stmt, pos)
            if B is None:
                break
            premises += B["atoms"]
            pos = B["body"][0]
            continue
        arrows = _top_arrows(stmt, pos, end)
        start, moved = pos, False
        for k in arrows:
            part = stmt[start:k].strip()
            if part.startswith(("∀", "∃")):
                break
            premises.append(A._unwrap(part))
            start = k + 1
            while start < end and stmt[start] == " ":
                start += 1
            if stmt[start:start + 1] == "∀":
                pos, moved = start, True
                break
        if moved:
            continue
        return start, premises
    return pos, premises


def used_names(stmt):
    names = set()
    for sym, full in NOTATION.items():
        if sym in stmt:
            names.add(full)
    for n in IDENT.findall(stmt):
        if n in KEYWORDS or len(n) < 2 or re.fullmatch(r"x\d+|h\w*|[a-zA-Z]\d*'*", n):
            continue
        names.add(n)
    return sorted(names)


def bounded_ranges(stmt):
    """[(variable, lo, hi)] for quantified variables with constant lower and upper bounds."""
    s = A._leading_binders_as_forall(" ".join(stmt.split()))
    out = []
    for i, c in enumerate(s):
        if c != "∀":
            continue
        B = A._binder_at(s, i)
        if not B:
            continue
        atoms = A._chain_atoms(s, B)
        for v, typ in B["vars"].items():
            lo, hi = A._bounds(atoms, v)
            nat = typ.strip() == "ℕ"
            los = [x for x in (A.const_value(e, nat) for e, _ in lo) if x is not None]
            his = [x for x in (A.const_value(e, nat) for e, _ in hi) if x is not None]
            if los and his:
                out.append((v, fmt_num(max(los)), fmt_num(min(his))))
    return out


def fmt_num(x):
    """Readable text for an exact rational bound, including ones beyond float range."""
    if x.denominator == 1 and abs(x) < 10 ** 15:
        return str(x.numerator)
    try:
        return f"{float(x):.6g}"
    except OverflowError:
        # No str() on huge integers: Python 3.11+ caps int-to-str at 4300 digits.
        # math.log10 accepts arbitrarily large ints directly.
        e = math.floor(math.log10(abs(x.numerator)) - math.log10(x.denominator) + 1e-9)
        return f"{'-' if x < 0 else ''}≈10^{e}"


def blank_comments(src):
    """`audit_statements.strip_comments` that keeps every line break of a removed
    block comment, so positions in the result map to source line numbers."""
    out, i, depth, n, start = [], 0, 0, len(src), 0
    while i < n:
        m = (A._TOK_INSIDE if depth else A._TOK_OUTSIDE).search(src, i)
        if m is None:
            out.append("\n" * src.count("\n", start, n) if depth else src[i:])
            break
        if depth:
            depth += 1 if m.group(0) == "/-" else -1
            i = m.end()
            if depth == 0:
                out.append("\n" * src.count("\n", start, i))
            continue
        j = m.start()
        if m.group(0) == '"':
            if src[j - 1:j] == "'" and src[j + 1:j + 2] == "'":
                out.append(src[i:j + 1])
                i = j + 1
                continue
            k = j + 1
            while k < n and src[k] != '"':
                k += 2 if src[k] == "\\" else 1
            out.append(src[i:k + 1])
            i = k + 1
            continue
        out.append(src[i:j])
        if m.group(0) == "/-":
            depth, start, i = 1, j, m.end()
        else:
            k = src.find("\n", j)
            i = n if k < 0 else k
    return "".join(out)


def scan_module(mod, src):
    """Declarations of one module: dicts with name, kind, private, line, statement;
    plus the short names of the definitions, structures and classes the file declares."""
    decls, local_defs, _ = scan_module_defs(mod, src)
    return decls, local_defs


def scan_module_defs(mod, src):
    """`scan_module`, plus the file's definitions: dicts with name, kind, private, line
    and text (the header and at most DEF_TEXT_MAX characters of the body)."""
    clean = blank_comments(src)
    events = [(m.start(), "scope", m.group(1), m.group(2)) for m in SCOPE.finditer(clean)]
    events += [(m.start(), "decl", m) for m in DECL.finditer(clean)]
    events.sort(key=lambda e: e[0])
    stack, decls, local_defs, defs = [], [], set(), []
    line_starts = [0] + [i + 1 for i, c in enumerate(clean) if c == "\n"]

    def line_of(pos):
        lo, hi = 0, len(line_starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if line_starts[mid] <= pos:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    for k, ev in enumerate(events):
        if ev[1] == "scope":
            kw, arg = ev[2], ev[3]
            if kw == "namespace" and arg:
                stack.append(("ns", arg))
            elif kw == "section":
                stack.append(("sec", arg))
            elif kw == "mutual":  # its `end` must not close the enclosing namespace
                stack.append(("mut", ""))
            elif kw == "end" and stack:
                stack.pop()
            continue
        m = ev[2]
        mods, kind, name = m.group(1), m.group(2), m.group(3)
        short = name.split(".")[-1]
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            full = ".".join([a for k2, a in stack if k2 == "ns"] + [name])
        if kind not in ("theorem", "lemma"):
            if kind != "instance":
                local_defs.add(short)
                nxt = events[k + 1][0] if k + 1 < len(events) else len(clean)
                defs.append({"name": full, "kind": kind, "private": "private" in mods,
                             "line": line_of(m.start()),
                             "text": " ".join(clean[m.end():min(nxt, m.end() + DEF_TEXT_MAX)].split())})
            continue
        j = A.statement_end(clean, m.end())
        if j < 0:
            continue
        decls.append({"name": full, "private": "private" in mods, "line": line_of(m.start()),
                      "statement": " ".join(clean[m.end():j].split())})
    return decls, local_defs, defs


def classify(decl, mod, local_defs):
    stmt = decl["statement"]
    tags = []
    if mod.split(".")[-1].startswith("Cut") and decl["name"] == mod:
        kind = "cut"
    elif type_part(stmt).startswith("¬"):
        kind = "refutation"
    else:
        kind = "theorem"
    fs = A.scan_statement(stmt)
    if any(f["rule"] in ("V1", "V2") for f in fs):
        kind = "vacuous"
    if any(f["severity"] == A.HIGH and f["rule"].startswith("J") for f in fs):
        tags.append("junk-value")
    for word, tag in ASSUMPTIONS.items():
        if re.search(r"(?<![\w.])%s(?![\w'])" % word, stmt) and tag not in tags:
            tags.append(tag)
    concl, premises = split_statement(stmt)
    if kind == "theorem" and any(A._unwrap(p).startswith(("∀", "∃")) for p in premises):
        tags.append("conditional")
    used = used_names(stmt)
    local = sorted(set(used) & local_defs)
    rng = bounded_ranges(stmt) if kind == "theorem" else []
    return kind, tags, used, local, rng, concl


def build(root, include=None, commit=None, profile=None, repo_url=None):
    """Index the modules of `root` named by `include` (default: the roots of `profile`,
    which is detected from the checkout when not given)."""
    root = Path(root)
    if profile is None:
        profile = detect_profile(root) if include is None else "custom"
    if include is None:
        include = PROFILES.get(profile, PROFILES["desk"])[0]
    if repo_url is None:
        repo_url = PROFILES.get(profile, PROFILES["desk"])[1]
    paths = discover_modules(root)
    texts, imports = {}, {}

    def load_module(m):
        t = paths[m].read_text(encoding="utf-8", errors="replace")
        texts[m] = t
        imports[m] = [i for i in IMPORT.findall(A.strip_comments(t)) if i in paths]

    indexed = sorted(m for m in paths if is_included(m, include))
    for m in indexed:
        load_module(m)
    todo = [i for m in indexed for i in imports[m]]
    while todo:
        x = todo.pop()
        if x not in texts:
            load_module(x)
            todo.extend(imports[x])
    memo = {}

    def closure(m):
        if m in memo:
            return memo[m]
        memo[m] = set()
        out, todo = set(), list(imports.get(m, []))
        while todo:
            x = todo.pop()
            if x in out:
                continue
            out.add(x)
            if x in memo and memo[x]:
                out |= memo[x]
            else:
                todo.extend(imports.get(x, []))
        memo[m] = out
        return out

    importers = Counter(i for m in texts for i in set(imports[m]))
    size = {m: len(t.encode()) for m, t in texts.items()}
    lean = (root / "lean").resolve()
    position = {mod: mi for mi, mod in enumerate(indexed)}
    modules, decls, defs = [], [], []
    for mi, mod in enumerate(indexed):
        c = closure(mod)
        modules.append({
            "name": mod,
            "path": paths[mod].resolve().relative_to(lean.parent).as_posix(),
            "bytes": size[mod],
            "closure_modules": len(c),
            "closure_bytes": size[mod] + sum(size[x] for x in c),
            "grh": any(x == "Main" or x.startswith("New.") for x in c) or mod.startswith(GRH_MODULES),
            "importers": importers.get(mod, 0),
            "imports": sorted({position[x] for x in imports[mod] if x in position}),
        })
        ds, local_defs, dfs = scan_module_defs(mod, texts[mod])
        for d in ds:
            rec = {"name": d["name"], "module": mi, "line": d["line"], "private": d["private"],
                   "statement": d["statement"]}
            if not d["private"]:
                kind, tags, used, local, rng, concl = classify(d, mod, local_defs)
                rec.update({"kind": kind, "tags": tags, "uses": used, "local_defs": local,
                            "ranges": [[v, lo, hi] for v, lo, hi in rng], "concl": concl})
            else:
                rec["local_defs"] = sorted(set(used_names(d["statement"])) & local_defs)
                concl = split_statement(d["statement"])[0]
            rec["feats"] = statement_features(d["statement"], concl)
            decls.append(rec)
        for d in dfs:
            feats, unfold = def_features(d["text"], d["name"])
            defs.append({"name": d["name"], "module": mi, "line": d["line"], "private": d["private"],
                         "kind": d["kind"], "signature": def_signature(d["text"]),
                         "feats": feats, "unfold": unfold})
    return {"version": INDEX_VERSION, "commit": commit or git_commit(root), "profile": profile,
            "include": list(include), "repo_url": repo_url,
            "modules": modules, "decls": decls, "defs": defs}


def save(index, out):
    data = json.dumps(index, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    if str(out).endswith(".gz"):
        data = gzip.compress(data, compresslevel=6)
    Path(out).write_bytes(data)


def load(path):
    raw = Path(path).read_bytes()
    if raw[:2] == b"\x1f\x8b":
        raw = gzip.decompress(raw)
    index = json.loads(raw.decode("utf-8"))
    if index.get("version") != INDEX_VERSION:
        raise SystemExit(f"{path}: index version {index.get('version')}, expected {INDEX_VERSION}; rebuild it")
    return index


# ---------------------------------------------------------------------------
# Querying

def name_matches(term, used):
    for u in used:
        if u == term or u.endswith("." + term) or ("." in term and u.endswith(term)):
            return True
    return False


def search(index, uses=(), text=None, name=None, kinds=("theorem", "refutation"), no_grh=False,
           max_kb=None, unbounded=False, include_private=False):
    mods = index["modules"]
    text_re = re.compile(text) if text else None
    name_re = re.compile(name) if name else None
    hits = []
    for d in index["decls"]:
        if d["private"] and not include_private:
            continue
        if not d["private"] and d.get("kind") not in kinds:
            continue
        m = mods[d["module"]]
        if no_grh and m["grh"]:
            continue
        if max_kb is not None and m["closure_bytes"] > max_kb * 1000:
            continue
        if unbounded and d.get("ranges"):
            continue
        if uses and not all(name_matches(u, d.get("uses") or used_names(d["statement"])) for u in uses):
            continue
        if text_re and not text_re.search(d["statement"]):
            continue
        if name_re and not name_re.search(d["name"]):
            continue
        concl = d["statement"][d.get("concl", 0):]
        in_concl = ((not uses or all(name_matches(u, used_names(concl)) for u in uses))
                    and (not text_re or bool(text_re.search(concl))))
        short_hit = bool(name_re and name_re.search(d["name"].split(".")[-1]))
        hits.append((rank_key(d, mods[d["module"]], in_concl, short_hit), d))
    hits.sort(key=lambda kd: kd[0])
    return [d for _, d in hits]


def rank_key(d, m, in_concl=True, short_hit=False):
    """Order of search results:
    1. real theorems, then refutations, cuts and vacuous statements;
    2. the searched names and text occur in the conclusion, not only in a hypothesis;
    3. not conditional on a whole ∀/∃ statement;
    4. unbounded before finite-range certificates;
    5. the name itself (not only its namespace) matches `--name`;
    6. more-imported modules, then cheaper imports;
    7. later in the file (main results tend to come last)."""
    order = {"theorem": 0, "refutation": 1, "cut": 2, "vacuous": 3}
    return (order.get(d.get("kind"), 4), not in_concl, "conditional" in d.get("tags", []),
            bool(d.get("ranges")), not short_hit, -m["importers"], m["closure_bytes"], -d["line"])


def permalink(index, m, line, repo_url=None):
    ref = index.get("commit") or "main"
    repo_url = repo_url or index.get("repo_url") or DEFAULT_REPO_URL
    return f"{repo_url}/blob/{ref}/{m['path']}#L{line}"


def describe(index, d, width=200):
    m = index["modules"][d["module"]]
    bits = [d.get("kind", "private") if not d["private"] else "private"] + d.get("tags", [])
    if d.get("ranges"):
        bits.append("range " + ", ".join(f"{v} ∈ [{lo}, {hi}]" for v, lo, hi in d["ranges"]))
    if d.get("local_defs"):
        bits.append("uses its file's own " + ", ".join(d["local_defs"][:4]))
    deps = f"{m['closure_modules']} community imports" if m["closure_modules"] else "no community imports"
    cost = (f"replays {m['closure_bytes'] // 1000} KB of source, {deps}"
            f"{', pulls in GRH Main/New' if m['grh'] else ''}; imported by {m['importers']} modules")
    stmt = d["statement"] if len(d["statement"]) <= width else d["statement"][:width] + " …"
    hint = ""
    if index.get("profile", "desk") == "desk" and ("RH" in d.get("tags", []) or "GRH" in d.get("tags", [])):
        hint = ("\n    note: the hypothesis is proved on main (`riemannHypothesis`, `LFunction_eq_zero_re` "
                "in `Main`); importing Main puts the proof in the GRH lane")
    return (f"{d['name']}  [{'; '.join(bits)}]\n"
            f"    import {m['name']}    ({cost})\n"
            f"    {stmt}\n"
            f"    {permalink(index, m, d['line'])}{hint}")


def canonical(index, name=None, statement=None):
    by_stmt = defaultdict(list)
    target = statement and " ".join(statement.split())
    for d in index["decls"]:
        if name and d["name"] == name:
            target = d["statement"]
        by_stmt[d["statement"]].append(d)
    if target is None:
        return []
    copies = by_stmt.get(target, [])
    mods = index["modules"]
    return sorted(copies, key=lambda d: (d["private"], d.get("kind") != "theorem",
                                         mods[d["module"]]["closure_bytes"], -mods[d["module"]]["importers"]))


def stats(index, top=10):
    mods, decls = index["modules"], index["decls"]
    public = [d for d in decls if not d["private"]]
    kinds = Counter(d["kind"] for d in public)
    by_stmt = defaultdict(list)
    for d in decls:
        if len(d["statement"]) >= 25:
            by_stmt[d["statement"]].append(d)
    reproved = {s: v for s, v in by_stmt.items() if len({d["module"] for d in v}) >= 2}
    importable = [s for s, v in reproved.items()
                  if not any(d["local_defs"] for d in v)
                  and any(not d["private"] and d.get("kind") == "theorem" and not mods[d["module"]]["grh"]
                          for d in v)]
    publish = sorted(((s, v) for s, v in reproved.items()
                      if all(d["private"] for d in v) and not any(d["local_defs"] for d in v)),
                     key=lambda kv: -len({d["module"] for d in kv[1]}))
    return {
        "commit": index.get("commit"),
        "modules": len(mods), "public": len(public), "private": len(decls) - len(public),
        "kinds": dict(kinds),
        "assume_rh_or_grh": sum(1 for d in public if {"RH", "GRH"} & set(d["tags"])),
        "finite_range": sum(1 for d in public if d.get("ranges")),
        "grh_modules": sum(1 for m in mods if m["grh"]),
        "most_imported": [(m["name"], m["importers"]) for m in sorted(mods, key=lambda m: -m["importers"])[:top]],
        "reproved_statements": len(reproved),
        "reproved_with_importable_public_copy": len(importable),
        "publish_candidates": [(len({d["module"] for d in v}), v[0]["name"], s[:140]) for s, v in publish[:top]],
    }


# ---------------------------------------------------------------------------
# Related results: overlap in the concepts two statements use
#
# A statement is reduced to the set of constants it mentions ("features"), with
# notation and dot notation read as the constant they stand for (`Λ`, `∑`,
# `q.primeFactors.card`), variable names dropped and namespaces ignored, so
# `Nat.Coprime k q` and `k.Coprime q` agree. A feature found in the conclusion
# weighs twice as much as one found only in a hypothesis, and each feature is
# weighted by how rare it is in the index (inverse document frequency).
# Definitions are unfolded two levels: a statement about `poly` also mentions
# what `poly` is built from (`phase`, then `exp`, `pi`, `I`), at half weight
# per level, so two kits that define the same object under different names
# still meet. Words of the theorem name and of the definitions it uses add a
# smaller second signal. The score is the weighted Jaccard overlap of the
# feature weights (shared weight over total weight, so one rare constant in
# common is not enough), mixed with the cosine of the name words.

SYMBOL_FEATURES = tuple((re.compile(p), f) for p, f in (
    (r"∑'", "tsum"), (r"∑(?!')", "sum"), (r"∏'", "tprod"), (r"∏(?!')", "prod"),
    (r"∫⁻", "lintegral"), (r"∫(?!⁻)", "integral"), (r"√", "sqrt"), (r"‖", "norm"),
    (r"(?<!\|)\|(?!\|)", "abs"), (r"∣", "dvd"), (r"⌊", "floor"), (r"⌈", "ceil"),
    (r"⁻¹", "inv"), (r"•", "smul"), (r"ˣ", "units"), (r"≡|\[Z?MOD", "modeq"),
    (r"\^", "pow"), (r"%", "mod"), (r"∘", "comp")))
# One-letter identifiers that stand for a constant when they are not bound.
LETTER_FEATURES = {"Λ": "vonmangoldt", "μ": "moebius", "φ": "totient", "ω": "carddistinctfactors",
                   "Ω": "cardfactors", "σ": "sigma", "ζ": "riemannzeta", "π": "pi", "ψ": "psi",
                   "θ": "theta", "ϑ": "theta", "I": "complex.i",
                   "ℕ": "ℕ", "ℤ": "ℤ", "ℚ": "ℚ", "ℝ": "ℝ", "ℂ": "ℂ"}
FEATURE_ALIASES = {"real": "ℝ", "nat": "ℕ", "int": "ℤ", "rat": "ℚ", "complex": "ℂ",
                   "cexp": "exp", "rexp": "exp", "nnreal": "ℝ≥0"}
# Keywords and tactic names that can appear in a definition body.
FEATURE_STOP = KEYWORDS | {
    "def", "where", "noncomputable", "private", "protected", "open", "scoped", "namespace", "section",
    "end", "instance", "structure", "class", "inductive", "abbrev", "variable", "universe", "calc",
    "this", "exact", "simp", "rw", "intro", "intros", "apply", "refine", "omega", "linarith", "nlinarith",
    "ring", "norm_num", "decide", "rfl", "constructor", "use", "obtain", "rcases", "rintro", "cases",
    "induction", "positivity", "field_simp", "push_cast", "exact_mod_cast", "simpa", "unfold",
    "classical", "infer_instance", "inferInstance", "gcongr", "congr", "ext", "funext", "specialize",
    "by_cases", "contradiction", "exfalso", "trivial", "aesop", "tauto", "linear_combination",
    "norm_cast", "subst", "change", "sorry", "only", "using", "rwa", "simp_all", "dsimp", "split_ifs",
    "interval_cases", "push_neg", "nth_rewrite", "nth_rw", "set", "lift", "mono", "filter_upwards",
    "conv", "deriving", "Repr", "DecidableEq", "else", "then", "if", "mut", "return", "for", "unless"}
WORD_STOP = {"of", "eq", "le", "lt", "ge", "gt", "ne", "iff", "and", "or", "the", "to", "is", "at", "on",
             "in", "mk", "def", "aux", "demo", "thm", "lemma", "theorem", "apply", "self", "coe"}
# Mathlib constants are not in the index, so a few standard reformulations are
# unfolded by hand: the additive character written with `fourier` or `exp`, unit
# residues written `(ZMod q)ˣ` or as a coprimality filter, `Icc`/`Ico` ranges
# against `range`, `HasSum` against `∑'`, ω(q) against `q.primeFactors.card`.
MATHLIB_UNFOLD = {
    "fourier": ("exp", "pi", "complex.i"), "fouriercoeff": ("integral", "exp", "pi", "complex.i"),
    "fourierchar": ("exp", "pi", "complex.i"), "stdaddchar": ("exp", "pi", "complex.i", "zmod"),
    "units": ("coprime",), "coprime": ("gcd",), "iscoprime": ("coprime", "gcd"),
    "icc": ("range",), "ico": ("range",), "ioc": ("range",),
    "hassum": ("tsum",), "summable": ("tsum",), "normsq": ("norm", "pow"), "hasderivat": ("deriv",),
    "carddistinctfactors": ("primefactors", "card"), "cardfactors": ("primefactorslist", "card"),
}
# Short names too generic for an equal name to mean anything.
# Namespaces whose constants are Mathlib's: never unfolded through a project definition.
MATHLIB_NAMESPACES = {
    "Real", "Nat", "Int", "Rat", "Complex", "NNReal", "ENNReal", "EReal", "Finset", "Set", "Multiset",
    "List", "Fin", "ZMod", "Function", "ArithmeticFunction", "Chebyshev", "MeasureTheory",
    "intervalIntegral", "Filter", "Asymptotics", "Topology", "Metric", "Polynomial", "Matrix", "Module",
    "Submodule", "Ideal", "Units", "DirichletCharacter", "MulChar", "AddChar", "Equiv", "Summable",
    "HasSum", "HasDerivAt", "Differentiable", "DifferentiableAt", "ContinuousOn", "Continuous",
    "Integrable", "IntervalIntegrable", "AddCircle", "LSeries", "Mathlib", "PNat", "Finsupp", "Prod",
    "Subtype", "Option", "Classical", "Decidable", "Squarefree", "IsPrimePow", "Prime", "Irreducible",
    "Algebra", "NumberField", "Monotone", "Antitone", "StrictMono", "MonotoneOn", "AntitoneOn",
    "ConvexOn", "ConcaveOn", "Bool", "String", "Array", "Std", "Lean", "Order", "OrderDual", "Ordinal",
    "Cardinal", "Fintype", "Finite", "Infinite", "Countable", "Encodable", "Zsqrtd", "GaussianInt",
    "PadicInt", "Padic", "padicValNat", "padicValInt", "Monoid", "Group", "AddMonoid", "AddGroup",
    "Ring", "CommRing", "Field", "LinearMap", "ContinuousLinearMap", "Basis", "InnerProductSpace",
    "Orthonormal", "fourierCoeff", "Real.Angle", "Circle", "MeasurableSet", "Measurable", "volume"}
GENERIC_NAMES = {"main", "key", "aux", "bound", "result", "final", "step", "helper", "basic", "simple",
                 "test", "example", "demo", "claim", "goal", "lemma", "theorem", "spec", "this"}
ROLE_CONCLUSION, ROLE_HYPOTHESIS = 1.0, 0.5
UNFOLD_FACTOR, UNFOLD_DEPTH = 0.5, 2
WORD_SHARE = 0.25
SAME_NAME_BONUS = 0.5  # an equal short name closes half the gap to 1
RANGE_FACTOR = 0.9  # a finite-range certificate is a weaker match for an unbounded draft
# A fingerprint (see `fingerprints`) shared with a candidate counts FP_RARE / (number of
# indexed theorems with that fingerprint), at most 1, times its role weight; together the
# shared fingerprints close up to FP_SHARE of the gap between the concept score and 1.
FP_RARE = 3
FP_SHARE = 0.5
FP_FULL_SIZE = 6  # a shorter fingerprint (`‖ _ ‖ ≤ 1`) counts size / FP_FULL_SIZE of its share

_SIMPLE = re.compile(r"[^\W\d][\w'₀-₉]*")
_TOKEN = re.compile(r"[^\W\d][\w'.₀-₉]*[\w'₀-₉]|[^\W\d]")
_QUANT = re.compile(r"∀|∃!?|∑'?|∏'?|∫⁻?|⨆|⨅|⋃|⋂|(?<![\w'.])(?:fun|λ)(?![\w'])")
_NAMES_ONLY = re.compile(r"\s*(?:[^\W\d][\w'₀-₉]*\s*)+")
_WORD = re.compile(r"[A-Z]+(?![a-z])|[A-Z]?[a-z]+")
_HYP_NAME = re.compile(r"h[\w'₀-₉]{0,3}")  # hx, hpq, h₁: hypothesis names, never constants
_LEMMA_NAME = re.compile(r"[a-z0-9]_[a-zA-Z]")  # snake_case: a lemma used inside a body


def _group_names(text, out):
    """Add the names declared by the depth-0 bracket groups `(x y : T)` of `text`."""
    g = 0
    while g < len(text):
        if text[g] in "({[⦃":
            e = A._close_of(text, g)
            inner = text[g + 1:e]
            names, sep, rest = inner.partition(":")
            if sep and not rest.startswith("=") and _NAMES_ONLY.fullmatch(names):
                out.update(names.split())
            g = e
        g += 1


def _drop_groups(text):
    out, g = [], 0
    while g < len(text):
        if text[g] in A.OPEN:
            g = A._close_of(text, g) + 1
            out.append(" ")
            continue
        out.append(text[g])
        g += 1
    return "".join(out)


def bound_names(stmt):
    """Variable names a statement declares: its binders and the variables of its
    ∀, ∃, fun, ∑, ∏ and ∫ (they are not constants)."""
    out = set()
    _group_names(stmt[:max(_type_start(stmt) - 1, 0)], out)
    for m in _QUANT.finditer(stmt):
        depth, k = 0, m.end()
        while k < len(stmt):
            c = stmt[k]
            if c in A.OPEN:
                depth += 1
            elif c in A.CLOSE:
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and (c in ",↦" or stmt.startswith("=>", k)):
                break
            k += 1
        seg = stmt[m.end():k]
        _group_names(seg, out)
        bare = re.split(r"[:∈∉<>≤≥≠⊆=]|\bin\b", _drop_groups(seg), maxsplit=1)[0]
        out.update(_SIMPLE.findall(bare))
    return out


def _token_features(tok, bound, lemma_names=True):
    """[(feature, unfoldable)] for one identifier. A feature is unfoldable when it was
    written as a plain name or under a namespace that is not Mathlib's, so it may be a
    definition of the same project; notation and `Real.log`-style names never are."""
    parts = tok.split(".")
    if len(parts) == 1:
        if tok in bound or tok in FEATURE_STOP or _HYP_NAME.fullmatch(tok) or re.fullmatch(r"x\d+", tok):
            return ()
        if len(tok) == 1:
            return ((LETTER_FEATURES[tok], False),) if tok in LETTER_FEATURES else ()
        if not lemma_names and _LEMMA_NAME.search(tok):
            return ()
        low = tok.lower()
        return ((FEATURE_ALIASES[low], False),) if low in FEATURE_ALIASES else ((low, True),)
    if parts[0] in bound or parts[0][:1].islower() or len(parts[0]) == 1:
        # dot notation on a variable: `q.primeFactors.card`, `D.totient`
        fields, local = [f for f in parts[1:] if len(f) > 1], False
    else:
        fields = [parts[-1] if len(parts[-1]) > 1 else ".".join(parts[-2:])]  # `Real.log`, `Complex.I`
        local = parts[0] not in MATHLIB_NAMESPACES
    out = []
    for f in fields:
        if not f or f[0].isdigit() or f in FEATURE_STOP or (not lemma_names and _LEMMA_NAME.search(f)):
            continue
        low = f.lower()
        out.append((FEATURE_ALIASES[low], False) if low in FEATURE_ALIASES else (low, local))
    return out


def text_features(text, bound=frozenset(), unfoldable=None, lemma_names=True):
    """The constants `text` mentions, lower-cased and without namespaces. The ones that
    may name a project definition are also added to `unfoldable` when it is given."""
    out = {f for pat, f in SYMBOL_FEATURES if pat.search(text)}
    for m in _TOKEN.finditer(text):
        tok = m.group(0)
        if text[m.start() - 1:m.start()] == ".":
            tok = "x." + tok  # a field of an expression: `(Finset.range n).filter`
        for f, local in _token_features(tok, bound, lemma_names):
            out.add(f)
            if local and unfoldable is not None:
                unfoldable.add(f)
    return out


# Relation symbols, but not the `=>` of `fun x =>`, `:=`, `<;>`, `<|` or `|>`.
_SHAPE = re.compile(r"∫⁻?|∑'?|∏'?|‖|(?<![|<])\|(?![|>])|\^\s*\d+|\^|(?<![:<>=!])=(?![>=])|≤|≥"
                    r"|(?<![<=-])<(?![;|=-])|(?<![=;|-])>(?!=)|≠|↔|√|∣|⁻¹|•")
_SHAPE_NORMAL = {"≥": "≤", ">": "<"}


def shape_features(text):
    """Consecutive pairs of the notation a conclusion is built from, so that
    `(∫ ‖f‖ ^ 2) = ∑ ‖a‖ ^ 2` gives `~∫‖`, `~‖^2`, `~^2=`, `~=∑`, `~∑‖`: a Parseval
    identity looks like another Parseval identity whatever its constants are."""
    syms = [_SHAPE_NORMAL.get(s, s) for s in (re.sub(r"\s+", "", t) for t in _SHAPE.findall(text))]
    return {f"~{a}{b}" for a, b in zip(syms, syms[1:])}


# ---------------------------------------------------------------------------
# Fingerprints: the shape of a statement with its names abstracted
#
# Two kits that prove the same fact seldom use the same constants: one counts
# `(dyadicQuadDiag L).card`, the other `zeroShiftCount (Finset.Icc 1 L)`. What they
# share is the shape of the conclusion, here `= 2 * L ^ 2 - L`. A fingerprint is a
# piece of a statement written as tokens, in which variables and the project's own
# definitions become `_` (a project function applied to arguments is one `_`),
# Mathlib names keep their last component, casts and type ascriptions are dropped,
# and numerals are kept. The pieces are the whole conclusion (`C:`), each conjunct of
# it (`R:`), each side of a relation in it (`S:`) and each hypothesis (`H:`).

_FP_TOKEN = re.compile(r"⁻¹|\d+(?:\.\d+)?|[^\W\d][\w'.₀-₉!?]*[\w'₀-₉!?]|[^\W\d]|\.\.|:=|=>|[^\s\w]")
_FP_BINDER_HEAD = re.compile(r"[∀∃∫∑∏⨆⨅⋃⋂λ]|(?<![\w'.])fun(?![\w'])")
_FP_QUANT = re.compile(r"(?<![\w'.])(∀|∃!?)\s[^,]*,")
_FP_BIG = {"∑", "∏", "∑'", "∏'", "∫", "∫⁻", "⨆", "⨅", "⋃", "⋂"}
_FP_OPEN, _FP_CLOSE = ("(", "[", "{", "⟨"), (")", "]", "}", "⟩")
_FP_RELATIONS = ("=", "≠", "≤", "<", "≥", ">", "↔", "∣")
FP_MIN_TOKENS = 3  # a fingerprint needs this many tokens besides `_` and brackets
# Tokens that say nothing about the mathematics on their own: a fingerprint made only
# of these and `_` (`_ ≤ _ ∧ _ ≤ _`) is skipped, and a hypothesis must contain one of
# the relations or connectives (a data binder such as `Fin 4 → ℤ` is not a hypothesis).
_FP_PLAIN = {"_", ",", "=", "≠", "≤", "<", "≥", ">", "↔", "∧", "∨", "¬", "→", "∀", "∃", "∃!",
             "+", "-", "*", "/", "^", "•", "∘", ":=", "=>", "↦", "fun", "in", ".."}
_FP_PROP = {"=", "≠", "≤", "<", "≥", ">", "↔", "∣", "∈", "∉", "⊆", "⊂", "¬", "∧", "∨", "∀", "∃", "∃!"}
FP_ROLES = {"C": 1.0, "R": 1.0, "S": 1.0, "H": 0.5}


def _drop_ascriptions(s):
    """`(e : T)` becomes `(e)` at every depth; a group that starts a binder
    (`(∫ t : ℝ in a..b, f t)`, `(∀ x : ℕ, P x)`) is kept whole."""
    out, i = [], 0
    while i < len(s):
        if s[i] != "(":
            out.append(s[i])
            i += 1
            continue
        e = A._close_of(s, i)
        if e < 0:
            out.append(s[i:])
            break
        inner, depth = s[i + 1:e], 0
        for k, ch in enumerate(inner):
            if ch in A.OPEN:
                depth += 1
            elif ch in A.CLOSE:
                depth -= 1
            elif ch == ":" and depth == 0 and inner[k + 1:k + 2] != "=" and inner[k - 1:k] != ":":
                if not _FP_BINDER_HEAD.search(inner[:k]):
                    inner = inner[:k]
                break
        out.append("(" + _drop_ascriptions(inner) + ")")
        i = e + 1
    return "".join(out)


def _match_back(toks, end):
    """Index of the bracket that opens the group closed at `toks[end]`."""
    depth = 0
    for k in range(end, -1, -1):
        if toks[k] in _FP_CLOSE:
            depth += 1
        elif toks[k] in _FP_OPEN:
            depth -= 1
            if depth == 0:
                return k
    return -1


def _fp_unwrap(toks):
    """`toks` without brackets around the whole of it."""
    while len(toks) >= 2 and toks[-1] in _FP_CLOSE and _match_back(toks, len(toks) - 1) == 0:
        toks = toks[1:-1]
    return toks


def _fp_tokens(text, bound, project):
    """`text` as fingerprint tokens (see above)."""
    text = _FP_QUANT.sub(lambda m: m.group(1) + " ,", _drop_ascriptions(text.replace("↑", " ")))
    toks = []
    for m in _FP_TOKEN.finditer(text):
        t = m.group(0)
        if t == "ˣ" or t == "⁻¹" or t[0].isdigit():
            toks.append(t)
        elif t[0].isalpha() or t[0] == "_":
            parts = [p for p in t.split(".") if p]
            if not parts:
                continue
            if text[m.start() - 1:m.start()] == ".":  # a field: `(s.filter p).card`
                toks.append("." + parts[-1])
            elif (parts[0] in bound or parts[0][:1].islower() and len(parts) > 1
                  or len(parts) == 1 and (_HYP_NAME.fullmatch(t) or len(t) == 1 and t not in LETTER_FEATURES)):
                toks.append("_")  # a variable, possibly with dot notation: `P.card`
                toks.extend("." + p for p in parts[1:])
            elif parts[-1] in project:
                toks.append("_")
            else:
                toks.append(FEATURE_ALIASES.get(parts[-1].lower(), parts[-1]))
        elif t != ".":
            toks.append(t)
    out, i = [], 0  # big operators lose their binders, integrals keep their interval
    while i < len(toks):
        t = toks[i]
        if t in _FP_BIG:
            depth, j = 0, i + 1
            while j < len(toks) and not (toks[j] == "," and depth == 0):
                depth += (toks[j] in _FP_OPEN) - (toks[j] in _FP_CLOSE)
                j += 1
            if j < len(toks):
                seg = toks[i + 1:j]
                out.append(t)
                if t.startswith("∫") and "in" in seg:
                    out.extend(seg[seg.index("in"):] + [","])
                i = j + 1
                continue
        out.append(t)
        i += 1
    changed = True
    while changed:  # `_ _` and `_ (…)` are one `_`; `(x)` and `((…))` lose a bracket pair
        changed, toks, out = False, out, []
        for t in toks:
            if t == "_" and out and out[-1] == "_":
                changed = True
                continue
            if t.startswith(".") and len(t) > 1 and out and out[-1].startswith("_"):
                out[-1] += t
                changed = True
                continue
            out.append(t)
            if t in _FP_CLOSE:
                k = _match_back(out, len(out) - 1)
                if k >= 1 and out[k - 1] == "_":
                    del out[k:]
                    changed = True
                elif k >= 0 and len(out) - k == 3:
                    out[k:] = [out[k + 1]]
                    changed = True
                elif k >= 1 and out[k - 1] == "¬" and len(_fp_split(out[k + 1:-1], ("∧", "∨", "→", "↔"))) == 1:
                    out[k:] = out[k + 1:-1]  # `¬ (a ∣ b)` is `¬ a ∣ b`
                    changed = True
                elif k >= 0 and out[k + 1] in _FP_OPEN and _match_back(out, len(out) - 2) == k + 1:
                    out[k:] = out[k + 1:-1]
                    changed = True
    return out


def _fp_split(toks, seps):
    """`toks` cut at its depth-0 tokens in `seps`."""
    depth, parts, cur = 0, [], []
    for t in toks:
        depth += (t in _FP_OPEN or t == "if") - (t in _FP_CLOSE or t == "then")  # `if a = b then`
        if depth == 0 and t in seps:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    parts.append(cur)
    return parts


def _fp_size(toks):
    return sum(1 for t in toks if t not in ("_", ",") and t not in _FP_OPEN and t not in _FP_CLOSE)


def fingerprints(stmt, project=frozenset()):
    """{fingerprint: role weight} of a statement; `project` holds the short names of
    the project's definitions (they are abstracted like variables)."""
    concl, premises = split_statement(stmt)
    bound = bound_names(stmt)
    out = {}

    def add(tag, toks):
        toks = _fp_unwrap(toks)
        if (_fp_size(toks) >= FP_MIN_TOKENS
                and any(t not in _FP_PLAIN and t not in _FP_OPEN and t not in _FP_CLOSE for t in toks)
                and (tag != "H" or any(t in _FP_PROP for t in toks))):
            out.setdefault(f"{tag}:{' '.join(toks)}", FP_ROLES[tag])

    c = _fp_unwrap(_fp_tokens(stmt[concl:], bound, project))
    while len(c) >= 2 and c[0] in ("∀", "∃", "∃!") and c[1] == ",":
        c = _fp_unwrap(c[2:])
    parts = []
    for conj in _fp_split(c, ("∧",)):
        conj = _fp_unwrap(conj)
        sides = _fp_split(conj, _FP_RELATIONS)
        if len(sides) == 2:  # brackets around a whole side are optional: `(∑ …) = x` is `∑ … = x`
            rel = conj[len(sides[0])]
            sides = [_fp_unwrap(x) for x in sides]
            conj = sides[0] + [rel] + sides[1]
            for side in sides:
                add("S", side)
        parts.append(conj)
    if len(parts) > 1:
        for conj in parts:
            add("R", conj)
    add("C", [t for k, conj in enumerate(parts) for t in (["∧"] if k else []) + conj])
    for p in premises:
        add("H", _fp_tokens(p, bound, project))
    return out


def statement_features(stmt, concl=None):
    """[conclusion features, features found only in the hypotheses, the features that
    may name a project definition] of a statement. The conclusion also carries its
    shape features (see `shape_features`)."""
    if concl is None:
        concl = split_statement(stmt)[0]
    bound, unfold = bound_names(stmt), set()
    c = text_features(stmt[concl:], bound, unfold) | shape_features(stmt[concl:])
    return [sorted(c), sorted(text_features(stmt[:concl], bound, unfold) - c), sorted(unfold)]


def def_signature(text, width=240):
    """A definition's header: its text up to the depth-0 `:=` (or `where`, `|`)."""
    depth = 0
    for k, c in enumerate(text):
        if c in A.OPEN:
            depth += 1
        elif c in A.CLOSE:
            depth -= 1
        elif depth == 0 and (text.startswith(":=", k) or text.startswith(" where", k) or c == "|"):
            text = text[:k]
            break
    text = text.strip()
    return text if len(text) <= width else text[:width] + " …"


def def_features(text, name):
    """(features, unfoldable features) of a definition: what its header and term body
    mention, minus itself. A tactic body (after `by`) and lemma names are left out."""
    own = name.split(".")[-1].lower()
    text = re.split(r"(?<![\w'.])by(?![\w'])", text, maxsplit=1)[0]
    unfold = set()
    feats = text_features(text, bound_names(text), unfold, lemma_names=False) - {own}
    return sorted(feats), sorted(unfold & feats)


def name_words(name):
    """Words of an identifier: `vonMangoldt_noncoprime_sum` gives von, mangoldt, noncoprime, sum."""
    out = set()
    for part in re.split(r"[_.'₀-₉0-9]", name):
        for w in _WORD.findall(part):
            w = w.lower()
            if len(w) >= 2 and w not in WORD_STOP:
                out.add(w)
    return out


def normalize_statement(text):
    """A draft statement as `search` stores one: the text after the theorem's name and
    before `:=`. A bare proposition (no binders, no leading `:`) gets a leading `: `."""
    s = " ".join(text.split())
    m = re.match(r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
                 r"(?:theorem|lemma|example)\s*([^\s:(\[{⦃]*)\s*", s)
    if m:
        s = s[m.end():]
    j = A.statement_end(s, 0)
    if j >= 0:
        s = s[:j].strip()
    if not s.startswith(("(", "{", "[", "⦃", ":")):
        s = ": " + s
    return s


class Related:
    """Ranks indexed theorems (or, with `defs=True`, definitions) by concept overlap."""

    def __init__(self, index, kinds=("theorem", "refutation"), include_private=False, defs=False):
        from array import array
        if "defs" not in index:
            raise SystemExit("this index predates `related`; rebuild it with `lemma_index.py build`")
        self.index, self.mods, self.defs_mode = index, index["modules"], defs
        self.by_key = defaultdict(list)
        for d in index["defs"]:
            self.by_key[d["name"].split(".")[-1].lower()].append(d)
        self._closures = {}
        if defs:
            self.cands = [d for d in index["defs"] if include_private or not d["private"]]
        else:
            self.cands = [d for d in index["decls"] if (include_private or not d["private"])
                          and (d["private"] or d.get("kind") in kinds)]
        df = Counter()
        for c in self.cands:
            base = self._base(c)
            df.update(set(base[0]) | set(base[1]))
        n = len(self.cands)
        self._df = df
        self._rare = max(20, n // 100)  # a draft's name this rare may be looked up anywhere
        self._idf = {f: math.log((n + 1) / (k + 1)) + 1.0 for f, k in df.items()}
        self._idf_unseen = math.log(n + 1) + 1.0
        self.words, wdf = [], Counter()
        ids, weights = defaultdict(lambda: array("i")), defaultdict(lambda: array("d"))
        self.l1 = []
        for ci, c in enumerate(self.cands):
            vec, concepts = self.vector(*self._base(c), self.lookup_in_module(c["module"]))
            for f, w in vec.items():
                ids[f].append(ci)
                weights[f].append(w)
            self.l1.append(sum(vec.values()))
            ws = name_words(c["name"].split(".")[-1]) | {w for x in concepts for w in name_words(x)}
            self.words.append(ws)
            wdf.update(ws)
        self.postings = {f: (ids[f], weights[f]) for f in ids}
        self._widf = {w: math.log((n + 1) / (k + 1)) + 1.0 for w, k in wdf.items()}
        self.project = frozenset(d["name"].split(".")[-1] for d in index["defs"])
        self.fps, self.fp_postings = [], defaultdict(list)
        if not defs:
            for ci, c in enumerate(self.cands):
                fp = fingerprints(c["statement"], self.project)
                self.fps.append(fp)
                for f in fp:
                    self.fp_postings[f].append(ci)
        self._position = {id(c): ci for ci, c in enumerate(self.cands)}

    def fingerprints_of(self, stmt=None, extra_project=(), candidate=None):
        """Fingerprints of a draft statement (whose file defines `extra_project`), or of
        an indexed candidate."""
        if candidate is not None and id(candidate) in self._position and self.fps:
            return self.fps[self._position[id(candidate)]]
        if stmt is None:
            return {}
        return fingerprints(stmt, self.project | set(extra_project))

    def _base(self, c):
        """(conclusion features, hypothesis features, unfoldable features) of a candidate."""
        if self.defs_mode:
            return c["feats"], [], c.get("unfold", [])
        return tuple(c["feats"]) if len(c["feats"]) == 3 else (*c["feats"], [])

    def idf(self, f):
        return self._idf.get(f, self._idf_unseen)

    def closure(self, mi):
        if mi not in self._closures:
            seen, todo = set(), list(self.mods[mi].get("imports", []))
            while todo:
                x = todo.pop()
                if x not in seen:
                    seen.add(x)
                    todo.extend(self.mods[x].get("imports", []))
            self._closures[mi] = seen
        return self._closures[mi]

    def lookup_in_module(self, mi):
        """Definition lookup for a statement of module `mi`: its own file, then its imports."""
        def look(key):
            found = self.by_key.get(key)
            if not found:
                return None
            for d in found:
                if d["module"] == mi:
                    return d
            vis = self.closure(mi)
            for d in found:
                if d["module"] in vis:
                    return d
            return None
        return look

    def lookup_for_draft(self, file_defs=None, imports=()):
        """Definition lookup for a draft: its own definitions, then the indexed modules it
        imports, then a definition whose short name is unique in the index and rare in
        its statements (a common name like `exp` is Mathlib's, whoever else defines it)."""
        names = {m["name"]: i for i, m in enumerate(self.mods)}
        vis = set()
        for imp in imports:
            if imp in names:
                vis.add(names[imp])
                vis |= self.closure(names[imp])

        def look(key):
            if file_defs and key in file_defs:
                return file_defs[key]
            found = self.by_key.get(key) or []
            for d in found:
                if d["module"] in vis:
                    return d
            return found[0] if len(found) == 1 and self._df.get(key, 0) <= self._rare else None
        return look

    def vector(self, concl, hyps, unfold, look):
        """({feature: weight}, names of the unfolded definitions). Only `unfold` features
        are looked up as definitions; the table MATHLIB_UNFOLD applies to all."""
        roles = {f: ROLE_HYPOTHESIS for f in hyps}
        roles.update({f: ROLE_CONCLUSION for f in concl})
        frontier, seen, concepts = [(f, r, f in unfold) for f, r in roles.items()], set(), set()
        for _ in range(UNFOLD_DEPTH):
            nxt = []
            for f, r, local in frontier:
                d = look(f) if local else None
                if d is not None:
                    key = (d["name"], d.get("module"))
                    body, inner = d["feats"], set(d.get("unfold", ()))
                elif f in MATHLIB_UNFOLD:
                    key, body, inner = ("mathlib", f), MATHLIB_UNFOLD[f], set()
                else:
                    continue
                if key in seen:
                    continue
                seen.add(key)
                if d is not None:
                    concepts.add(d["name"].split(".")[-1])
                for g in body:
                    if r * UNFOLD_FACTOR > roles.get(g, 0.0):
                        roles[g] = r * UNFOLD_FACTOR
                        nxt.append((g, roles[g], g in inner))
            frontier = nxt
        return {f: r * self.idf(f) for f, r in roles.items()}, concepts

    def rank(self, concl, hyps, unfold, look, name="", exclude=None, limit=10, min_score=0.0, keys=False,
             bounded=True, fps=None):
        """[(score, candidate, shared features)] best first; the score is in [0, 1].
        With `keys` the query is a handful of names, and the score is mostly how much
        of their weight a candidate contains (Jaccard only breaks ties). When the query
        is not `bounded`, finite-range certificates are scaled by RANGE_FACTOR. `fps` are
        the query's fingerprints; shared ones raise the score (FP_RARE, FP_SHARE)."""
        qv, concepts = self.vector(concl, hyps, unfold, look)
        # Weighted Jaccard: shared weight / total weight. Features no indexed statement
        # uses (typically the draft's own definition names, already unfolded above)
        # cannot match; leaving them out of the total keeps scores comparable between
        # drafts that do and do not define their own objects.
        q1 = sum(w for f, w in qv.items() if f in self.postings)
        mins = defaultdict(float)
        for f, w in qv.items():
            if f in self.postings:
                ids, weights = self.postings[f]
                for ci, cw in zip(ids, weights):
                    mins[ci] += min(w, cw)
        qwords = name_words(name) | {w for x in concepts for w in name_words(x)}
        qw = {w: self._widf.get(w, self._idf_unseen) for w in qwords}
        qwn = math.sqrt(sum(v * v for v in qw.values())) or 1.0
        qshort = name.lower() if meaningful_name(name) else None
        misses, fp_hits = {}, defaultdict(list)  # per candidate: product of (1 - share), shared fingerprints
        for f, role in (fps or {}).items():
            post = self.fp_postings.get(f)
            if post:
                share = role * min(1.0, FP_RARE / len(post)) * min(1.0, _fp_size(f[2:].split()) / FP_FULL_SIZE)
                for ci in post:
                    misses[ci] = misses.get(ci, 1.0) * (1.0 - share)
                    fp_hits[ci].append((share, f))
        scored = []
        for ci in set(mins) | set(misses):
            shared = mins.get(ci, 0.0)
            c = self.cands[ci]
            if exclude and exclude(c):
                continue
            s = shared / ((q1 + self.l1[ci] - shared) or 1.0)
            if keys:
                s = 0.8 * shared / (q1 or 1.0) + 0.2 * s
            if qw:
                cws = self.words[ci]
                cwn = math.sqrt(sum(self._widf[w] ** 2 for w in cws)) or 1.0
                s = (1 - WORD_SHARE) * s + WORD_SHARE * sum(qw[w] * self._widf[w] for w in qw if w in cws) / (qwn * cwn)
            if ci in misses:
                s += FP_SHARE * (1.0 - misses[ci]) * (1 - s)
            same = qshort is not None and c["name"].split(".")[-1].lower() == qshort
            if same:
                s += SAME_NAME_BONUS * (1 - s)
            if not bounded and c.get("ranges"):
                s *= RANGE_FACTOR
            if s >= min_score:
                scored.append((s, ci, same))
        scored.sort(key=lambda t: (-t[0], self.cands[t[1]]["name"]))
        out = []
        for s, ci, same in scored[:limit]:
            c = self.cands[ci]
            cv, _ = self.vector(*self._base(c), self.lookup_in_module(c["module"]))
            shared = sorted((f for f in qv if f in cv), key=lambda f: -qv[f] * cv[f])[:8]
            shapes = [f"shape {f[2:]}" for _, f in sorted(fp_hits.get(ci, ()), key=lambda t: (-t[0], t[1]))[:2]]
            out.append((round(s, 3), c, (["same name"] if same else []) + shapes + shared))
        return out


def meaningful_name(short):
    """Whether two declarations sharing this short name is worth a bonus."""
    words = name_words(short) - GENERIC_NAMES
    return bool(words) and (len(words) >= 2 or len(short) >= 8)


def find_decl(index, name, defs=False):
    """The declaration (or definition) with this full name, or the only one whose full
    name ends with `.name`."""
    pool = index["defs"] if defs else index["decls"]
    exact = [d for d in pool if d["name"] == name]
    if exact:
        return exact[0]
    tail = [d for d in pool if d["name"].endswith("." + name)]
    return tail[0] if len(tail) == 1 else None


def related(index, statement=None, name=None, path=None, keys=None, defs=False, limit=10,
            min_score=0.0, exclude=None, include_private=False, kinds=("theorem", "refutation")):
    """Related results for one query. Returns a list of groups
    {"query": label, "line": line or None, "kind": theorem|def, "hits": [(score, record, shared)]}.
    A file gives one group per public theorem, and with `defs` one per definition too."""
    excl_re = re.compile(exclude) if exclude else None
    engines = {}

    def engine(want_defs):
        if want_defs not in engines:
            engines[want_defs] = Related(index, kinds=kinds, include_private=include_private, defs=want_defs)
        return engines[want_defs]

    def excluder(skip=None, skip_modules=()):
        def ex(c):
            if skip is not None and c is skip:
                return True
            m = index["modules"][c["module"]]
            return m["name"] in skip_modules or bool(excl_re and excl_re.search(m["name"]))
        return ex

    if path is not None:
        p = Path(path)
        src = p.read_text(encoding="utf-8", errors="replace")
        ds, _, dfs = scan_module_defs(p.stem, src)
        imports = IMPORT.findall(A.strip_comments(src))
        here = p.resolve().as_posix()
        own = {m["name"] for m in index["modules"] if here.endswith("/" + m["path"])}
        file_defs = {}
        for d in dfs:
            feats, unfold = def_features(d["text"], d["name"])
            file_defs[d["name"].split(".")[-1].lower()] = {"name": d["name"], "feats": feats, "unfold": unfold}
        groups = []
        for d in ds:
            if d["private"] and not include_private:
                continue
            e = engine(False)
            fc, fh, fu = statement_features(d["statement"])
            hits = e.rank(fc, fh, fu, e.lookup_for_draft(file_defs, imports), name=d["name"].split(".")[-1],
                          exclude=excluder(skip_modules=own), limit=limit, min_score=min_score,
                          bounded=bool(bounded_ranges(d["statement"])),
                          fps=e.fingerprints_of(d["statement"], {x["name"].split(".")[-1] for x in dfs}))
            groups.append({"query": d["name"], "line": d["line"], "kind": "theorem", "hits": hits})
        if defs:
            for d in dfs:
                if d["private"] and not include_private:
                    continue
                e = engine(True)
                fd = file_defs[d["name"].split(".")[-1].lower()]
                hits = e.rank(fd["feats"], [], fd["unfold"], e.lookup_for_draft(file_defs, imports),
                              name=d["name"].split(".")[-1], exclude=excluder(skip_modules=own),
                              limit=limit, min_score=min_score)
                groups.append({"query": d["name"], "line": d["line"], "kind": "def", "hits": hits})
        return groups
    e = engine(defs)
    if name is not None:
        target = find_decl(index, name, defs=defs)
        if target is None:
            raise SystemExit(f"no {'definition' if defs else 'theorem'} named {name} in the index "
                             "(give the full name, or a suffix that is unique)")
        hits = e.rank(*e._base(target), e.lookup_in_module(target["module"]), name=target["name"].split(".")[-1],
                      exclude=excluder(skip=target), limit=limit, min_score=min_score,
                      bounded=bool(target.get("ranges")),
                      fps=None if defs else e.fingerprints_of(target["statement"], candidate=target))
        return [{"query": target["name"], "line": target["line"], "kind": "def" if defs else "theorem", "hits": hits}]
    if statement is not None:
        stmt = normalize_statement(statement)
        fc, fh, fu = statement_features(stmt)
        label, bounded = statement, bool(bounded_ranges(stmt))
        fps = None if defs else e.fingerprints_of(stmt)
    else:
        fc, label = sorted(text_features(" ".join(keys or []))), " ".join(keys or [])
        fh, fu, bounded = [], fc, True  # the user named these keys: look each one up
        fps = None
    hits = e.rank(fc, fh, fu, e.lookup_for_draft(), exclude=excluder(), limit=limit, min_score=min_score,
                  keys=statement is None, bounded=bounded, fps=fps)
    return [{"query": label, "line": None, "kind": "def" if defs else "theorem", "hits": hits}]


def related_record(index, score, c, shared):
    """One `related` hit as JSON."""
    m = index["modules"][c["module"]]
    return {"score": score, "name": c["name"], "module": m["name"], "line": c["line"],
            "kind": c.get("kind", "private" if c["private"] else "theorem"),
            "statement": c.get("signature", c.get("statement")), "shared": shared,
            "permalink": permalink(index, m, c["line"])}


def describe_related(index, score, c, shared, width=200):
    m = index["modules"][c["module"]]
    if "signature" in c:
        kind, stmt = c["kind"], c["signature"]
    else:
        kind, stmt = ("private" if c["private"] else c.get("kind", "theorem")), c["statement"]
    tags = [kind] + c.get("tags", []) + (["demo"] if m["name"].split(".")[0] == "Examples" else [])
    if c.get("ranges"):
        tags.append("range " + ", ".join(f"{v} ∈ [{lo}, {hi}]" for v, lo, hi in c["ranges"]))
    stmt = stmt if len(stmt) <= width else stmt[:width] + " …"
    return (f"{score:.2f}  {c['name']}  [{'; '.join(tags)}]\n"
            f"      import {m['name']}\n"
            f"      {stmt}\n"
            f"      shared: {', '.join(shared) if shared else '-'}\n"
            f"      {permalink(index, m, c['line'])}")


# ---------------------------------------------------------------------------
# Duplicate check for a pull request
#
# For every public theorem that a pull request adds to a toolkit module, or whose
# statement it changes, `duplicate_check` lists the DUP_TOP theorems already on the
# base branch that `related` ranks highest, outside the theorem's own module and
# outside Examples. A theorem is flagged when its best neighbour scores at least
# DUP_FLAG. The cutoff was calibrated on pull requests that restated results already
# on main (see docs/tooling/RELATED_DUPLICATE_CHECK.md). A flag means "read these two
# side by side", not "duplicate". `lean_confirmation_source` writes a Lean file that
# tries to prove each flagged theorem from its neighbour with a few cheap tactics; a
# proof is evidence of a restatement, a failure is no evidence of anything.

DUP_FLAG = 0.45
DUP_TOP = 3
DUP_ROOTS = ("lean/GoldbachCircleToolkit/", "lean/TwistedPrimeSumGRH/")
DUP_INCLUDE = ("GoldbachCircleToolkit.", "TwistedPrimeSumGRH.")
DUP_CONFIRM_MAX = 6  # flagged pairs sent to Lean per pull request
DUP_CONFIRM_HEARTBEATS = 200000  # per attempt
DUP_CONFIRM_ATTEMPTS = ("exact", "simpa", "simpa-unfold", "exact?")


def _defs_in(stmt, by_short):
    """Full names of the definitions (from `by_short`, short name -> full name) that
    `stmt` mentions; bound variables and hypothesis names are not definitions."""
    out, bound = [], bound_names(stmt)
    for tok in _TOKEN.findall(stmt):
        if tok in bound or tok.split(".")[0] in bound or _HYP_NAME.fullmatch(tok):
            continue
        full = by_short.get(tok.split(".")[-1])
        if full and full not in out:
            out.append(full)
    return out


def module_of_path(rel):
    """`lean/GoldbachCircleToolkit/Foo.lean` -> `GoldbachCircleToolkit.Foo`."""
    parts = Path(rel).with_suffix("").parts
    return ".".join(parts[1:] if parts and parts[0] == "lean" else parts)


def changed_theorems(base_src, pr_src, mod="M"):
    """Public theorems of `pr_src` that `base_src` does not have with the same statement
    (a new name, or an old name whose statement changed)."""
    old = {d["name"]: d["statement"] for d in scan_module(mod, base_src or "")[0] if not d["private"]}
    return [d for d in scan_module(mod, pr_src)[0]
            if not d["private"] and old.get(d["name"]) != d["statement"]]


def duplicate_check(base_root, pr_root, paths, index=None, flag=DUP_FLAG, top=DUP_TOP):
    """Related-results report for the toolkit modules `paths` (relative to the roots)
    of a pull request. Returns [{path, module, name, line, statement, flagged, hits}],
    one record per new or changed public theorem, where `hits` are `related_record`s.
    `index` defaults to a fresh index of `base_root`'s toolkit modules."""
    base_root, pr_root = Path(base_root), Path(pr_root)
    paths = [p for p in paths if p.startswith(DUP_ROOTS) and p.endswith(".lean") and (pr_root / p).is_file()]
    if not paths:
        return []
    if index is None:
        index = build(base_root, include=DUP_INCLUDE, commit=git_commit(base_root) or "main", profile="toolkit")
    pr_defs = {}  # definitions of every changed file, so a new kit that imports another new kit unfolds it
    for p in paths:
        for d in scan_module_defs(module_of_path(p), (pr_root / p).read_text(encoding="utf-8", errors="replace"))[2]:
            feats, unfold = def_features(d["text"], d["name"])
            pr_defs.setdefault(d["name"].split(".")[-1].lower(), {"name": d["name"], "feats": feats, "unfold": unfold})
    engine = Related(index)
    names = {m["name"]: i for i, m in enumerate(index["modules"])}
    index_defs = defaultdict(list)
    for d in index["defs"]:
        index_defs[d["name"].split(".")[-1]].append(d)

    def defs_of_module(mi, stmt):
        vis = {mi} | engine.closure(mi)
        by_short = {k: next((d["name"] for d in v if d["module"] == mi), None)
                    or next((d["name"] for d in v if d["module"] in vis), None) for k, v in index_defs.items()}
        return _defs_in(stmt, {k: v for k, v in by_short.items() if v})
    out = []
    for p in paths:
        mod = module_of_path(p)
        src = (pr_root / p).read_text(encoding="utf-8", errors="replace")
        base_file = base_root / p
        base_src = base_file.read_text(encoding="utf-8", errors="replace") if base_file.is_file() else ""
        own = names.get(mod)
        _, _, dfs = scan_module_defs(mod, src)
        file_defs = dict(pr_defs)
        for d in dfs:
            feats, unfold = def_features(d["text"], d["name"])
            file_defs[d["name"].split(".")[-1].lower()] = {"name": d["name"], "feats": feats, "unfold": unfold}
        look = engine.lookup_for_draft(file_defs, IMPORT.findall(A.strip_comments(src)))
        local = {x["name"].split(".")[-1] for x in dfs} | {v["name"].split(".")[-1] for v in pr_defs.values()}
        new_short = {d["name"].split(".")[-1]: d["name"] for d in index["defs"]}
        new_short.update({v["name"].split(".")[-1]: v["name"] for v in pr_defs.values()})
        new_short.update({x["name"].split(".")[-1]: x["name"] for x in dfs})
        for d in changed_theorems(base_src, src, mod):
            stmt = d["statement"]
            fc, fh, fu = statement_features(stmt)
            hits = engine.rank(fc, fh, fu, look, name=d["name"].split(".")[-1], limit=top,
                               exclude=lambda c: c["module"] == own
                               or index["modules"][c["module"]]["name"].startswith("Examples"),
                               bounded=bool(bounded_ranges(stmt)), fps=engine.fingerprints_of(stmt, local))
            recs = [dict(related_record(index, *h), defs=defs_of_module(h[1]["module"], h[1]["statement"]))
                    for h in hits]
            out.append({"path": p, "module": mod, "name": d["name"], "line": d["line"], "statement": stmt,
                        "defs": _defs_in(stmt, new_short),
                        "flagged": bool(recs) and recs[0]["score"] >= flag, "hits": recs})
    return out


def changed_toolkit_files(base_root, pr_root):
    """Toolkit `.lean` files (under DUP_ROOTS) that are new in `pr_root` or differ from `base_root`."""
    out = []
    for root in DUP_ROOTS:
        d = Path(pr_root) / root
        for f in sorted(d.glob("*.lean")) if d.is_dir() else ():
            rel = (root + f.name)
            old = Path(base_root) / rel
            if not old.is_file() or old.read_bytes() != f.read_bytes():
                out.append(rel)
    return out


# A plain dotted Lean name. Names read from a pull request go into a generated Lean file,
# so anything else (guillemets, spaces, `;`, newlines) keeps a pair out of the Lean step.
_LEAN_NAME = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*")


def confirmation_pairs(report, limit=DUP_CONFIRM_MAX, roots=("GoldbachCircleToolkit.",)):
    """The flagged (new theorem, best neighbour) pairs to send to Lean, best first:
    [{new, new_module, old, old_module, score, unfold}], where `unfold` holds the project
    definitions the two statements use (for `simpa [..]`). Only modules under `roots`
    (the ones the gate compiles) and plain Lean names qualify."""
    pairs = []
    for rec in sorted((r for r in report if r["flagged"]), key=lambda r: -r["hits"][0]["score"]):
        top = rec["hits"][0]
        if not (rec["module"].startswith(roots) and top["module"].startswith(roots)):
            continue
        names = (rec["name"], rec["module"], top["name"], top["module"])
        if not all(_LEAN_NAME.fullmatch(n) for n in names):
            continue
        unfold = [d for d in dict.fromkeys(rec.get("defs", []) + top.get("defs", [])) if _LEAN_NAME.fullmatch(d)]
        pairs.append({"new": rec["name"], "new_module": rec["module"], "old": top["name"],
                      "old_module": top["module"], "score": top["score"], "unfold": unfold})
    return pairs[:limit]


def lean_confirmation_source(pairs, heartbeats=DUP_CONFIRM_HEARTBEATS):
    """(Lean source, layout) trying to prove each new theorem from its neighbour. Every
    attempt is its own `example` with its own heartbeat limit, so one slow attempt does
    not stop the others. The cheap attempts of all pairs come before any `exact?`, and
    each block ends in `#print "related-check k"`, so the output of a run cut short by a
    timeout still says which blocks Lean finished. `layout[k]` = (first line, last line,
    pair index, attempt) of block k."""
    imports = sorted({p[k] for p in pairs for k in ("new_module", "old_module")})
    lines = [f"import {m}" for m in imports] + [""]
    layout = []
    for attempt in DUP_CONFIRM_ATTEMPTS:
        for i, p in enumerate(pairs):
            old = "@" + p["old"]
            unfold = ", ".join(p.get("unfold") or ())
            tac = {"exact": f"exact {old}", "simpa": f"simpa using {old}",
                   "simpa-unfold": f"simpa [{unfold}] using {old}" if unfold else None,
                   # `using h`: the proof must use the old theorem (the new one is imported too)
                   "exact?": f"intros; have h := {old}; exact? using h"}[attempt]
            if tac is None:
                continue
            start = len(lines) + 1
            lines += [f"set_option maxHeartbeats {heartbeats} in",
                      f"example : type_of% @{p['new']} := by", f"  {tac}",
                      f'#print "related-check {len(layout)}"', ""]
            layout.append((start, len(lines), i, attempt))
    return "\n".join(lines) + "\n", layout


def parse_confirmation(messages, layout, npairs):
    """Per pair, the first attempt that proved it: {"attempt", "detail"} or None.
    `messages` are Lean's `--json` diagnostics (dicts with severity, pos, data), possibly
    from a run cut short: a block counts only if its `related-check` marker was printed
    and it has no error."""
    errors, infos = defaultdict(list), defaultdict(list)
    for msg in messages:
        line = (msg.get("pos") or {}).get("line")
        for k, (start, end, i, attempt) in enumerate(layout):
            if line is not None and start <= line <= end:
                (errors if msg.get("severity") == "error" else infos)[k].append(str(msg.get("data", "")))
    out = [None] * npairs
    for k, (start, end, i, attempt) in enumerate(layout):
        if out[i] is not None or errors.get(k) or f"related-check {k}" not in [t.strip() for t in infos.get(k, ())]:
            continue
        detail = ""
        for text in infos.get(k, ()):
            m = re.search(r"Try this:\s*(.+)", text)
            if m:
                detail = " ".join(m.group(1).split())[:300]
        if attempt == "exact?" and not detail:
            continue  # `exact?` closes nothing without a suggestion
        out[i] = {"attempt": attempt, "detail": detail}
    return out


def _md_code(text):
    """`text` as inline code inside a Markdown table cell (names come from pull requests)."""
    return "`" + str(text).replace("`", "'").replace("|", "\\|").replace("\n", " ") + "`"


def render_duplicate_markdown(report, confirmations=None, flag=DUP_FLAG):
    """A Markdown section for the gate's job summary."""
    if not report:
        return ""
    conf = {(c["new"], c["old"]): c for c in (confirmations or []) if c.get("result")}
    # Lean-confirmed first, then by score, so a long table starts with what to read first
    flagged = sorted((r for r in report if r["flagged"]),
                     key=lambda r: ((r["name"], r["hits"][0]["name"]) not in conf, -r["hits"][0]["score"]))
    lines = ["### Related results already on main (advisory, never blocks)", "",
             f"{len(report)} new or changed public theorem(s); {len(flagged)} with an existing theorem "
             f"scoring ≥ {flag:.2f} outside their module. A high score means: read the two side by side. "
             "A Lean proof of the new statement from the old one is strong evidence of a restatement; "
             "no proof is no evidence either way.", ""]
    if flagged:
        lines += ["| New theorem | Closest existing theorems | Lean |", "| :--- | :--- | :--- |"]
        for r in flagged:
            near = "<br>".join(f"{h['score']:.2f} [{_md_code(h['name'])}]({h['permalink']})" for h in r["hits"])
            c = conf.get((r["name"], r["hits"][0]["name"]))
            lean = f"proved from the first by `{c['result']['attempt']}`" if c else "-"
            if c and c["result"].get("detail"):
                lean += f": {_md_code(c['result']['detail'])}"
            loc = _md_code(f"{r['path']}:{r['line']}")
            lines.append(f"| {_md_code(r['name'])} ({loc}) | {near} | {lean} |")
    rest = [r for r in report if not r["flagged"]]
    if rest:
        lines += ["", "<details><summary>Theorems below the cutoff</summary>", ""]
        for r in rest:
            best = r["hits"][0] if r["hits"] else None
            lines.append(f"- {_md_code(r['name'])}: " + (f"{best['score']:.2f} {_md_code(best['name'])}" if best else "no neighbour"))
        lines += ["", "</details>"]
    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Command line

def _configure_utf8_stdio():
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv=None):
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build", help="index a goldbach-proofs or toolkit checkout")
    b.add_argument("root")
    b.add_argument("--out", default="lemma-index.json.gz")
    b.add_argument("--commit", help="commit to use in permalinks (default: read from .git)")
    b.add_argument("--include", default="auto",
                   help="modules to index: auto (detect from the checkout), desk (Conjectures., Main, New.), "
                        "toolkit (GoldbachCircleToolkit., TwistedPrimeSumGRH., Examples, Examples.), or "
                        "comma-separated roots where `Foo.` is a prefix and `Bar` an exact module")
    b.add_argument("--repo-url", help="repository URL for permalinks (default: from the profile)")
    s = sub.add_parser("search", help="find lemmas")
    s.add_argument("index")
    s.add_argument("--uses", nargs="+", default=[], metavar="NAME",
                   help="constants the statement must mention, e.g. Chebyshev.psi sqrt")
    s.add_argument("--text", help="regular expression on the statement")
    s.add_argument("--name", help="regular expression on the full name")
    s.add_argument("--kinds", default="theorem,refutation",
                   help=f"comma-separated subset of {','.join(KINDS)} (default theorem,refutation)")
    s.add_argument("--no-grh", action="store_true", help="skip modules whose import pulls in GRH Main/New")
    s.add_argument("--max-kb", type=float, help="skip imports that bring more than this many KB of source")
    s.add_argument("--unbounded", action="store_true", help="skip finite-range certificates")
    s.add_argument("--private", action="store_true", help="also list private lemmas (not importable)")
    s.add_argument("--limit", type=int, default=10)
    s.add_argument("--json", action="store_true")
    r = sub.add_parser("related", help="existing results that use the same concepts as a draft")
    r.add_argument("index")
    q = r.add_mutually_exclusive_group(required=True)
    q.add_argument("--statement", help="a draft statement: binders and type, or a bare proposition")
    q.add_argument("--name", help="an indexed theorem (full name or unique suffix); lists its neighbours")
    q.add_argument("--file", help="a draft Lean file; every public theorem in it is a query")
    q.add_argument("--keys", nargs="+", metavar="NAME", help="a few key constants, e.g. ramanujanSum totient")
    r.add_argument("--defs", action="store_true",
                   help="rank definitions instead of theorems (with --file: also compare the draft's definitions)")
    r.add_argument("--kinds", default="theorem,refutation",
                   help=f"comma-separated subset of {','.join(KINDS)} (default theorem,refutation)")
    r.add_argument("--private", action="store_true", help="also rank private lemmas")
    r.add_argument("--exclude", metavar="REGEX", help="skip modules whose name matches")
    r.add_argument("--limit", type=int, help="hits per query (default 10; 3 with --file)")
    r.add_argument("--min-score", type=float, help="hide hits below this score (default 0; 0.45 with --file)")
    r.add_argument("--json", action="store_true")
    k = sub.add_parser("dupcheck", help="related results for the theorems a branch adds (the CI report)")
    k.add_argument("base", help="checkout of the base branch, e.g. a worktree of upstream/main")
    k.add_argument("head", help="checkout of the branch to check")
    k.add_argument("paths", nargs="*",
                   help="changed modules (default: every toolkit .lean file that differs between the two)")
    k.add_argument("--flag", type=float, default=DUP_FLAG, help=f"cutoff for a flag (default {DUP_FLAG})")
    k.add_argument("--json", action="store_true")
    k.add_argument("--md", action="store_true", help="print the Markdown table the CI job summary shows")
    c = sub.add_parser("canonical", help="every copy of one statement")
    c.add_argument("index")
    g = c.add_mutually_exclusive_group(required=True)
    g.add_argument("--name")
    g.add_argument("--statement")
    t = sub.add_parser("stats", help="summary of an index")
    t.add_argument("index")
    t.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    if args.cmd == "build":
        root = Path(args.root)
        if not (root / "lean").is_dir():
            raise SystemExit(f"{root} has no lean/ directory; pass a goldbach-proofs or toolkit checkout")
        profile, include = resolve_include(args.include, root)
        index = build(root, include=include, commit=args.commit, profile=profile, repo_url=args.repo_url)
        save(index, args.out)
        pub = sum(1 for d in index["decls"] if not d["private"])
        print(f"indexed {len(index['modules'])} modules ({profile}: {', '.join(include)}), {pub} public and "
              f"{len(index['decls']) - pub} private theorems, {len(index['defs'])} definitions "
              f"at {index['commit']} into {args.out}")
        return 0
    if args.cmd == "dupcheck":
        base, head = Path(args.base), Path(args.head)
        paths = args.paths or changed_toolkit_files(base, head)
        report = duplicate_check(base, head, paths, flag=args.flag)
        if args.json:
            print(json.dumps(report, ensure_ascii=False, indent=1))
        elif args.md:
            print(render_duplicate_markdown(report, flag=args.flag), end="")
        else:
            flagged = [r for r in report if r["flagged"]]
            print(f"{len(report)} new or changed public theorems in {len(paths)} module(s); "
                  f"{len(flagged)} with an existing theorem scoring ≥ {args.flag:g}")
            for r in report:
                if not r["flagged"]:
                    continue
                print(f"\n== {r['name']} ({r['path']}:{r['line']})")
                for h in r["hits"]:
                    print(f"  {h['score']:.2f}  {h['name']}  ({h['module']}:{h['line']})\n"
                          f"        shared: {', '.join(h['shared']) or '-'}\n        {h['permalink']}")
        return 0
    index = load(args.index)
    if args.cmd == "related":
        kinds = tuple(k.strip() for k in args.kinds.split(",") if k.strip())
        bad = set(kinds) - set(KINDS)
        if bad:
            raise SystemExit(f"unknown kinds: {', '.join(sorted(bad))}")
        is_file = args.file is not None
        limit = args.limit if args.limit is not None else (3 if is_file else 10)
        min_score = args.min_score if args.min_score is not None else (0.45 if is_file else 0.0)
        if is_file and not Path(args.file).is_file():
            raise SystemExit(f"{args.file}: no such file")
        groups = related(index, statement=args.statement, name=args.name, path=args.file, keys=args.keys,
                         defs=args.defs, limit=limit, min_score=min_score, exclude=args.exclude,
                         include_private=args.private, kinds=kinds)
        if args.json:
            print(json.dumps([{**g, "hits": [related_record(index, *h) for h in g["hits"]]} for g in groups],
                             ensure_ascii=False, indent=1))
            return 0
        if is_file:
            groups.sort(key=lambda g: -(g["hits"][0][0] if g["hits"] else 0))
            flagged = [g for g in groups if g["hits"]]
            print(f"{len(flagged)} of {len(groups)} draft declarations have a related result scoring "
                  f"≥ {min_score:g} (index at {index.get('commit')})")
            for g in flagged:
                print(f"\n== {g['kind']} {g['query']} (line {g['line']})")
                for s, c, sh in g["hits"]:
                    print("  " + describe_related(index, s, c, sh))
            return 0
        for g in groups:
            print(f"{len(g['hits'])} related {'definitions' if g['kind'] == 'def' else 'results'} for {g['query']}")
            for s, c, sh in g["hits"]:
                print("\n" + describe_related(index, s, c, sh))
        return 0
    if args.cmd == "search":
        kinds = tuple(k.strip() for k in args.kinds.split(",") if k.strip())
        bad = set(kinds) - set(KINDS)
        if bad:
            raise SystemExit(f"unknown kinds: {', '.join(sorted(bad))}")
        hits = search(index, uses=args.uses, text=args.text, name=args.name, kinds=kinds,
                      no_grh=args.no_grh, max_kb=args.max_kb, unbounded=args.unbounded,
                      include_private=args.private)
        if args.json:
            mods = index["modules"]
            print(json.dumps([{**d, "module": mods[d["module"]]["name"],
                               "permalink": permalink(index, mods[d["module"]], d["line"])}
                              for d in hits[:args.limit]], ensure_ascii=False, indent=1))
        else:
            print(f"{len(hits)} matches" + (f"; showing {args.limit}" if len(hits) > args.limit else ""))
            for d in hits[:args.limit]:
                print("\n" + describe(index, d))
        return 0
    if args.cmd == "canonical":
        copies = canonical(index, name=args.name, statement=args.statement)
        if not copies:
            print("no declaration with that name or statement")
            return 1
        print(f"{len(copies)} copies in {len({d['module'] for d in copies})} modules")
        for d in copies:
            print("\n" + describe(index, d))
        return 0
    st = stats(index)
    if args.json:
        print(json.dumps(st, ensure_ascii=False, indent=1))
        return 0
    print(f"commit {st['commit']}: {st['modules']} modules, {st['public']} public and {st['private']} private theorems")
    print(f"public kinds: {st['kinds']}; assume RH/GRH: {st['assume_rh_or_grh']}; "
          f"finite-range certificates: {st['finite_range']}; modules pulling GRH: {st['grh_modules']}")
    print("most imported modules:")
    for n, k in st["most_imported"]:
        print(f"  {k:5d}  {n}")
    print(f"statements proved in two or more modules: {st['reproved_statements']}; "
          f"of these, with an importable public copy outside GRH: {st['reproved_with_importable_public_copy']}")
    print("private lemmas re-proved most often (candidates to publish):")
    for n, name, s in st["publish_candidates"]:
        print(f"  {n:4d}  {name} :: {s}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BrokenPipeError:  # output piped into `head` and the like
        sys.stderr.close()
        sys.exit(0)
