#!/usr/bin/env python3
"""Periodic objective S-to-D utility & citation ranking engine for Lean toolkit modules.

Computes a deterministic, reproducible snapshot (`JSON` + `Markdown`) grading every
Lean module under `lean/` into five tiers (`S`, `A`, `B`, `C`, `D`) across four axes:

  1. Verified Upstream Usage (`0–50` pts):
     Scans an upstream `goldbach-proofs` checkout (`--upstream`) using `lemma_index.py`'s
     declaration & statement parser rather than bare identifier tokens (which would
     otherwise false-match shared Mathlib or helper names such as `mul_conj` or `phase_add`):
       - `direct_imports`: files importing `GoldbachCircleToolkit.<Mod>` / `TwistedPrimeSumGRH.<Mod>`
         or referencing its explicit toolkit namespace;
       - `statement_copies`: upstream `Conjectures.*` modules declaring a headline catalog
         theorem (exact short name + normalized statement) or a significant share
         (`>= max(2, ceil(0.25 * N))`) of a kit's module-unique theorem statements;
       - `copy_importers`: upstream `Conjectures.*` modules importing one of `statement_copies`.
  2. Internal Toolkit Reuse (`0–20` pts):
     In-degree in the toolkit's own `import` DAG (`lean/GoldbachCircleToolkit/*`,
     `lean/TwistedPrimeSumGRH/*`).
  3. Non-Inflatable Theorem Diversity (`0–20` pts):
     Counts distinct, unbounded public theorem type signatures (`lemma_index.type_part`
     filtered via `lemma_index.bounded_ranges`) plus reusable local definitions —
     giving zero bonus for raw line counts, verbose tactics, constant-range toy lemmas,
     or duplicate alias theorems.
  4. Statement & Catalog Hygiene (`0–10` pts):
     Strict LF line endings, catalog registration, worked-example coverage in `Examples`,
     and real `audit_statements.statements_in_file` + `audit_statements.scan_statement`
     (`HIGH` / `MEDIUM` junk-value and vacuity checks).

Archive Rule & Frontier Exemption:
  Modules with zero verified upstream usage and zero internal dependents across two
  consecutive snapshots (and diversity score `< 12`) are flagged `archive_candidate`,
  UNLESS exempted as untested frontier infrastructure via `"frontier_exempt": true`
  in the catalog or `--exempt-frontier <ID ...>` on the CLI.
"""
from __future__ import annotations

import argparse
import io
import json
import math
import re
import subprocess
import sys
import time
from collections import defaultdict
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import audit_statements as A  # noqa: E402
import lemma_index as L  # noqa: E402


def _git_short_head(path: Path | None) -> str | None:
    if path is None or not path.is_dir():
        return None
    commit = L.git_commit(path)
    if commit:
        return commit[:10]
    res = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "--short=10", "HEAD"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    return res.stdout.strip() if res.returncode == 0 else None


def _load_catalog_entries(root: Path) -> list[dict]:
    entries: list[dict] = []
    mono = root / "docs" / "tool_catalog.json"
    if mono.is_file():
        data = json.loads(mono.read_text(encoding="utf-8"))
        if isinstance(data, dict) and isinstance(data.get("entries"), list):
            entries.extend(e for e in data["entries"] if isinstance(e, dict))
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            if not sp.is_file():
                continue
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
            except (OSError, json.JSONDecodeError):
                continue
            if isinstance(obj, dict) and "entries" not in obj:
                entries.append(obj)
    return entries


def _norm_stmt(stmt: str) -> str:
    return " ".join(stmt.split())


def _scan_upstream_verified_usage(
    upstream_root: Path | None,
    toolkit_mods: dict[str, dict[str, object]],
    unique_pairs_by_mod: dict[str, set[tuple[str, str]]],
    headline_pairs_by_mod: dict[str, set[tuple[str, str]]],
    all_candidate_short_names: set[str],
) -> dict[str, dict[str, list[str]]]:
    """Scan upstream `Conjectures/` for direct imports, statement-verified copies, and copy importers."""
    empty = {
        m: {"direct_imports": [], "statement_copies": [], "copy_importers": [], "copied_theorems": []}
        for m in toolkit_mods
    }
    if upstream_root is None or not upstream_root.is_dir():
        return empty, 0  # type: ignore[return-value]

    conj_dir = upstream_root / "lean" / "Conjectures"
    lean_base = upstream_root / "lean"
    if not conj_dir.is_dir():
        conj_dir = upstream_root / "Conjectures"
        lean_base = upstream_root
    if not conj_dir.is_dir():
        return empty, 0  # type: ignore[return-value]

    tok_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    toolkit_stems = {str(info["id"]) for info in toolkit_mods.values()}
    toolkit_imports = set(toolkit_mods.keys())

    upstream_imports: dict[str, tuple[str, set[str]]] = {}  # u_mod -> (rel_path, imports)
    copy_modules_by_kit: dict[str, set[str]] = defaultdict(set)
    result: dict[str, dict[str, list[str]]] = {
        m: {"direct_imports": [], "statement_copies": [], "copy_importers": [], "copied_theorems": []}
        for m in toolkit_mods
    }

    lean_files = sorted(p for p in conj_dir.rglob("*.lean") if p.is_file())
    for lf in lean_files:
        rel = lf.relative_to(lean_base).as_posix()
        u_mod = ".".join(lf.relative_to(lean_base).with_suffix("").parts)
        try:
            raw = lf.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue

        u_imps = set(L.IMPORT.findall(raw))
        upstream_imports[u_mod] = (rel, u_imps)

        # Fast C-level token set check before stripping comments or scanning declarations
        raw_tokens = set(tok_re.findall(raw))
        has_ns_or_imp = bool(u_imps & toolkit_imports) or ("GoldbachCircleToolkit" in raw_tokens) or ("TwistedPrimeSumGRH" in raw_tokens)
        has_cand_name = bool(raw_tokens & all_candidate_short_names)
        if not has_ns_or_imp and not has_cand_name:
            continue

        cleaned = A.strip_comments(raw)
        u_imps = set(L.IMPORT.findall(cleaned))
        upstream_imports[u_mod] = (rel, u_imps)

        # 1. Check direct toolkit module import or explicit toolkit namespace qualification
        if has_ns_or_imp:
            for mod_import, info in toolkit_mods.items():
                mod_id = str(info["id"])
                if rel.endswith(f"/{mod_id}.lean"):
                    continue
                if mod_import in u_imps or f"{mod_import}." in cleaned:
                    result[mod_import]["direct_imports"].append(rel)

        # 2. Parse declarations only when at least one candidate theorem short name is present
        if not has_cand_name:
            continue

        u_decls, _ = L.scan_module(u_mod, raw)
        u_pairs = {
            (d["name"].split(".")[-1], _norm_stmt(d["statement"]))
            for d in u_decls
            if not d["private"]
        }
        if not u_pairs:
            continue

        for mod_import, info in toolkit_mods.items():
            mod_id = str(info["id"])
            if rel.endswith(f"/{mod_id}.lean") or rel in result[mod_import]["direct_imports"]:
                continue
            uniq = unique_pairs_by_mod[mod_import]
            if not uniq:
                continue
            matched_pairs = uniq & u_pairs
            if not matched_pairs:
                continue
            headline_hit = bool(matched_pairs & headline_pairs_by_mod[mod_import])
            threshold = min(3, max(2, math.ceil(0.25 * len(uniq)))) if len(uniq) >= 2 else 1
            if headline_hit or len(matched_pairs) >= threshold:
                result[mod_import]["statement_copies"].append(rel)
                copy_modules_by_kit[mod_import].add(u_mod)
                existing_thms = set(result[mod_import]["copied_theorems"])
                for s_name, _ in sorted(matched_pairs):
                    if s_name not in existing_thms:
                        result[mod_import]["copied_theorems"].append(s_name)
                        existing_thms.add(s_name)

    # 3. Second pass: find upstream modules importing a verified copy module
    for u_mod, (rel, u_imps) in upstream_imports.items():
        for mod_import, copy_mods in copy_modules_by_kit.items():
            if not copy_mods:
                continue
            if (
                u_mod not in copy_mods
                and rel not in result[mod_import]["direct_imports"]
                and (u_imps & copy_mods)
            ):
                result[mod_import]["copy_importers"].append(rel)

    return result, len(lean_files)  # type: ignore[return-value]


def compute_snapshot(
    root: Path,
    upstream_root: Path | None = None,
    previous_snapshot: dict | None = None,
    exempt_frontier: set[str] | None = None,
) -> dict[str, object]:
    root = root.resolve()
    exempt_ids = set(exempt_frontier or ())
    catalog_entries = _load_catalog_entries(root)
    cat_by_path = {str(e.get("path", "")).replace("\\", "/"): e for e in catalog_entries}
    for e in catalog_entries:
        if e.get("frontier_exempt") is True and isinstance(e.get("id"), str):
            exempt_ids.add(e["id"])

    module_paths: list[Path] = []
    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH"):
        d = root / sub
        if d.is_dir():
            for p in sorted(d.glob("*.lean")):
                if p.is_file() and p.name != "Examples.lean":
                    module_paths.append(p)

    # Collect tokens in Examples.lean and lean/Examples/*.lean to check worked-example coverage
    tok_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
    example_tokens: set[str] = set()
    ex_main = root / "lean" / "Examples.lean"
    if ex_main.is_file():
        example_tokens.update(tok_re.findall(A.strip_comments(ex_main.read_text(encoding="utf-8"))))
    ex_dir = root / "lean" / "Examples"
    if ex_dir.is_dir():
        for ep in sorted(ex_dir.glob("*.lean")):
            if ep.is_file():
                example_tokens.update(tok_re.findall(A.strip_comments(ep.read_text(encoding="utf-8"))))

    parsed: dict[str, dict[str, object]] = {}
    in_degree: dict[str, int] = {}
    pair_owners: dict[tuple[str, str], list[str]] = defaultdict(list)

    for mp in module_paths:
        rel = mp.relative_to(root).as_posix()
        mod_import = ".".join(mp.relative_to(root / "lean").with_suffix("").parts)
        raw_bytes = mp.read_bytes()
        has_crlf = b"\r" in raw_bytes
        raw_text = raw_bytes.decode("utf-8", errors="replace")
        cleaned = A.strip_comments(raw_text)

        decls, local_defs = L.scan_module(mod_import, raw_text)
        pub_decls = [d for d in decls if not d["private"]]

        # Distinct non-trivial, unbounded public theorem type signatures (anti-inflation)
        unbounded_types: set[str] = set()
        mod_pairs: set[tuple[str, str]] = set()
        pub_short_names: set[str] = set()
        for d in pub_decls:
            short = d["name"].split(".")[-1]
            pub_short_names.add(short)
            stmt_norm = _norm_stmt(d["statement"])
            tpart = L.type_part(stmt_norm)
            if len(tpart) >= 16 and tpart != "True":
                pair = (short, stmt_norm)
                mod_pairs.add(pair)
                pair_owners[pair].append(mod_import)
            if tpart != "True" and len(tpart) >= 12 and not L.bounded_ranges(stmt_norm):
                unbounded_types.add(tpart)

        cat_entry = cat_by_path.get(rel)
        cat_short_syms: set[str] = set()
        if cat_entry and isinstance(cat_entry.get("symbols"), list):
            for s in cat_entry["symbols"]:
                cat_short_syms.add(str(s).split(".")[-1])

        # Statement hygiene audit via `audit_statements.statements_in_file` + `scan_statement`
        audit_high = 0
        audit_medium = 0
        if mp.stem != "JunkValueKit":  # JunkValueKit intentionally proves Mathlib junk-value conventions
            for _, stmt in A.statements_in_file(raw_text):
                for finding in A.scan_statement(stmt):
                    sev = finding.get("severity")
                    if sev == A.HIGH:
                        audit_high += 1
                    elif sev == A.MEDIUM:
                        audit_medium += 1

        imports = L.IMPORT.findall(cleaned)
        parsed[mod_import] = {
            "id": mp.stem,
            "path": rel,
            "tier_group": "pure-mathlib" if rel.startswith("lean/GoldbachCircleToolkit/") else "grh-bridge",
            "has_crlf": has_crlf,
            "public_theorem_count": len(pub_decls),
            "distinct_unbounded_theorems": len(unbounded_types),
            "reusable_defs_count": len(local_defs),
            "pub_short_names": pub_short_names | set(local_defs),
            "mod_pairs": mod_pairs,
            "cat_short_syms": cat_short_syms,
            "imports": imports,
            "in_catalog": cat_entry is not None,
            "audit_high": audit_high,
            "audit_medium": audit_medium,
        }
        in_degree[mod_import] = 0

    for mod_import, info in parsed.items():
        for imp in info["imports"]:  # type: ignore[index]
            if imp in in_degree and imp != mod_import:
                in_degree[imp] += 1

    unique_pairs_by_mod: dict[str, set[tuple[str, str]]] = {}
    headline_pairs_by_mod: dict[str, set[tuple[str, str]]] = {}
    all_candidate_short_names: set[str] = set()
    for mod_import, info in parsed.items():
        mpairs: set[tuple[str, str]] = info["mod_pairs"]  # type: ignore[assignment]
        cat_syms: set[str] = info["cat_short_syms"]  # type: ignore[assignment]
        uniq = {p for p in mpairs if len(pair_owners[p]) == 1 and len(p[0]) >= 6}
        unique_pairs_by_mod[mod_import] = uniq
        headline_pairs_by_mod[mod_import] = {p for p in uniq if p[0] in cat_syms and len(p[1]) >= 24}
        all_candidate_short_names.update(p[0] for p in uniq)

    upstream_usage, upstream_files_scanned = _scan_upstream_verified_usage(
        upstream_root.resolve() if upstream_root else None,
        parsed,
        unique_pairs_by_mod,
        headline_pairs_by_mod,
        all_candidate_short_names,
    )

    prev_zero_set: set[str] = set()
    if isinstance(previous_snapshot, dict) and isinstance(previous_snapshot.get("rankings"), list):
        for row in previous_snapshot["rankings"]:
            if (
                isinstance(row, dict)
                and int(row.get("upstream_total_files", 0)) == 0
                and int(row.get("internal_dependents", 0)) == 0
            ):
                prev_zero_set.add(str(row.get("id", "")))

    rankings: list[dict[str, object]] = []
    for mod_import, info in parsed.items():
        mod_id = str(info["id"])
        u_info = upstream_usage[mod_import]
        direct_files = u_info["direct_imports"]
        copy_files = u_info["statement_copies"]
        importer_files = u_info["copy_importers"]
        all_up_files = list(dict.fromkeys([*direct_files, *copy_files, *importer_files]))

        def _is_task_path(rel_p: str) -> bool:
            stem = Path(rel_p).stem
            return stem.startswith(("Task", "Refute", "Cut"))

        up_tasks = sum(1 for p in all_up_files if _is_task_path(p))
        up_backbone = len(all_up_files) - up_tasks
        up_total = len(all_up_files)

        # Verified upstream usage score (0-50 pts)
        upstream_score = min(
            50.0,
            20.0 * len(direct_files) + 14.0 * len(copy_files) + 10.0 * len(importer_files) + 4.0 * up_tasks,
        )

        # Internal toolkit DAG reuse (0-20 pts)
        int_deps = in_degree[mod_import]
        internal_score = min(20.0, 8.0 * int_deps)

        # Anti-inflation substance score (0-20 pts): distinct unbounded theorem signatures + reusable defs
        distinct_unbounded = int(info["distinct_unbounded_theorems"])  # type: ignore[arg-type]
        reusable_defs = int(info["reusable_defs_count"])  # type: ignore[arg-type]
        substance_score = round(
            min(16.0, 2.5 * distinct_unbounded) + min(4.0, 1.0 * reusable_defs),
            2,
        )

        # Hygiene score (0-10 pts)
        hygiene_pts = 10.0
        hygiene_warnings = 0
        if bool(info["has_crlf"]):
            hygiene_pts -= 4.0
            hygiene_warnings += 1
        if not bool(info["in_catalog"]):
            hygiene_pts -= 3.0
            hygiene_warnings += 1
        demo_syms: set[str] = set(info["pub_short_names"]) | {mod_id}  # type: ignore[arg-type]
        has_demo = bool(demo_syms & example_tokens) or info["tier_group"] == "grh-bridge"
        if not has_demo:
            hygiene_pts -= 2.0
            hygiene_warnings += 1
        audit_high = int(info["audit_high"])  # type: ignore[arg-type]
        audit_med = int(info["audit_medium"])  # type: ignore[arg-type]
        if audit_high or audit_med:
            hygiene_pts -= min(6.0, 3.0 * audit_high + 1.5 * audit_med)
            hygiene_warnings += audit_high + audit_med
        hygiene_score = max(0.0, round(hygiene_pts, 2))

        total_score = round(upstream_score + internal_score + substance_score + hygiene_score, 2)
        is_frontier_exempt = mod_id in exempt_ids
        archive_candidate = (
            not is_frontier_exempt
            and (mod_id in prev_zero_set)
            and up_total == 0
            and int_deps == 0
            and substance_score < 12.0
        )

        if archive_candidate or (not is_frontier_exempt and audit_high > 0 and total_score < 15.0):
            tier = "D"
        elif up_total >= 3 or (up_total >= 1 and int_deps >= 2) or total_score >= 68.0:
            tier = "S"
        elif up_total >= 1 or int_deps >= 2 or total_score >= 38.0:
            tier = "A"
        elif total_score >= 24.0 and audit_high == 0:
            tier = "B"
        else:
            tier = "C"

        rankings.append(
            {
                "id": mod_id,
                "path": info["path"],
                "tier_group": info["tier_group"],
                "tier": tier,
                "total_score": total_score,
                "upstream_score": round(upstream_score, 2),
                "internal_score": round(internal_score, 2),
                "substance_score": substance_score,
                "hygiene_score": hygiene_score,
                "upstream_direct_imports": len(direct_files),
                "upstream_statement_copies": len(copy_files),
                "upstream_copy_importers": len(importer_files),
                "upstream_task_hits": up_tasks,
                "upstream_backbone_hits": up_backbone,
                "upstream_total_files": up_total,
                "upstream_sample_files": all_up_files[:5],
                "upstream_copied_theorems": u_info["copied_theorems"][:8],
                "internal_dependents": int_deps,
                "public_theorem_count": info["public_theorem_count"],
                "distinct_unbounded_theorems": distinct_unbounded,
                "reusable_defs_count": reusable_defs,
                "audit_high": audit_high,
                "audit_medium": audit_med,
                "hygiene_warnings": hygiene_warnings,
                "frontier_exempt": is_frontier_exempt,
                "archive_candidate": archive_candidate,
            }
        )

    tier_rank = {"S": 0, "A": 1, "B": 2, "C": 3, "D": 4}
    rankings.sort(key=lambda r: (tier_rank[str(r["tier"])], -float(r["total_score"]), str(r["id"])))  # type: ignore[arg-type]

    tier_counts = {t: sum(1 for r in rankings if r["tier"] == t) for t in ("S", "A", "B", "C", "D")}
    return {
        "schema_version": 2,
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "toolkit_commit": _git_short_head(root),
        "upstream_scanned": upstream_root is not None and upstream_files_scanned > 0,
        "upstream_commit": _git_short_head(upstream_root.resolve()) if upstream_root else None,
        "upstream_files_scanned": upstream_files_scanned,
        "tier_counts": tier_counts,
        "rankings": rankings,
    }


def render_markdown(snapshot: dict[str, object]) -> str:
    lines: list[str] = []
    lines.append("# 工具库模块周期性客观引用与效用分级快照（S–D 五级）")
    lines.append("")
    lines.append(f"- **生成时间（UTC）**：`{snapshot['generated_utc']}`")
    lines.append(f"- **工具库基线提交**：`{snapshot.get('toolkit_commit') or 'unknown'}`")
    if snapshot.get("upstream_scanned"):
        lines.append(
            f"- **上游实战仓扫描**：已按完整定理名+归一化陈述签名扫描 `{snapshot['upstream_files_scanned']}` 个 `Conjectures/` Lean 文件"
            f"（基线 `{snapshot.get('upstream_commit') or 'local'}`，剔除裸标识符重名误报）"
        )
    else:
        lines.append("- **上游实战仓扫描**：未传入 `--upstream`（仅按仓内依赖入度、无界定理多样性与陈述规范度评分）")
    tc = snapshot["tier_counts"]  # type: ignore[assignment]
    lines.append(
        f"- **分级分布**：`S={tc['S']}` · `A={tc['A']}` · `B={tc['B']}` · `C={tc['C']}` · `D={tc['D']}`"  # type: ignore[index]
    )
    lines.append("")
    lines.append("| 排名 | 等级 | 模块 ID | 总分 | 上游核实复用（直引/拷贝/间接） | 仓内被依赖 | 独立无界定理 | 陈述审计 (H/M) | 状态备注 |")
    lines.append("| ---: | :---: | :--- | ---: | :---: | ---: | ---: | :---: | :---: |")
    for idx, r in enumerate(snapshot["rankings"], start=1):  # type: ignore[arg-type]
        if r["archive_candidate"]:
            note = "建议归档"
        elif r["frontier_exempt"]:
            note = "前沿储备豁免"
        else:
            note = "—"
        lines.append(
            f"| {idx} | **{r['tier']}** | `{r['id']}` | `{r['total_score']:.2f}` | "
            f"`{r['upstream_total_files']}` (`{r['upstream_direct_imports']}/{r['upstream_statement_copies']}/{r['upstream_copy_importers']}`) | "
            f"`{r['internal_dependents']}` | `{r['distinct_unbounded_theorems']}` | "
            f"`{r['audit_high']}/{r['audit_medium']}` | {note} |"
        )
    lines.append("")
    return "\n".join(lines)


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(
        description="Compute objective S-to-D module rankings from statement-verified citations and DAG reuse."
    )
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="Toolkit repository root")
    ap.add_argument("--upstream", type=Path, default=None, help="Optional upstream goldbach-proofs repository root")
    ap.add_argument(
        "--previous-snapshot",
        type=Path,
        default=None,
        help="Optional previous JSON snapshot for 2-cycle archive detection",
    )
    ap.add_argument(
        "--exempt-frontier",
        nargs="*",
        default=[],
        metavar="MODULE_ID",
        help="Module IDs exempted from archive-candidate flagging as untested frontier infrastructure",
    )
    ap.add_argument("--format", choices=("json", "markdown"), default="json", help="Stdout report format")
    ap.add_argument("--out-json", type=Path, default=None, help="Optional file path to write JSON snapshot")
    ap.add_argument("--out-md", type=Path, default=None, help="Optional file path to write Markdown leaderboard")
    args = ap.parse_args(argv)

    prev = (
        json.loads(args.previous_snapshot.resolve().read_text(encoding="utf-8"))
        if args.previous_snapshot
        else None
    )
    snap = compute_snapshot(
        args.root,
        upstream_root=args.upstream,
        previous_snapshot=prev,
        exempt_frontier=set(args.exempt_frontier),
    )
    md = render_markdown(snap)

    if args.out_json is not None:
        out_j = args.out_json.resolve()
        out_j.parent.mkdir(parents=True, exist_ok=True)
        out_j.write_text(json.dumps(snap, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    if args.out_md is not None:
        out_m = args.out_md.resolve()
        out_m.parent.mkdir(parents=True, exist_ok=True)
        out_m.write_text(md, encoding="utf-8", newline="\n")

    if args.format == "markdown":
        print(md, end="")
    else:
        print(json.dumps(snap, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
