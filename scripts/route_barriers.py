#!/usr/bin/env python3
"""Offline CLI to query Goldbach route barriers / 2026 parity-breaking targets and verify exact identities.

Provides two deterministic, zero-network capabilities for agents and contributors:
  1. Search `docs/route_barriers_2026.json` by keyword, category, or status before claiming
     or splitting tasks so dead-end strategies (parity barrier, fixed-residue level > 1/2,
     Frey-curve reciprocity cancellation, single-log minor-arc gap) are spotted immediately.
     The search also covers external ledgers of failed routes imported as shards under
     `docs/route_barriers.d/` (see `scripts/import_route_ledger.py`). Their entries carry a
     `source`, a pinned `url` and `refereed: false`; they are pointers to read, not verdicts.
  2. Numerically verify and profile the exact identities formalized in
     `GoldbachCircleToolkit.RamareParityIdentityKit` on any target even integer `N >= 4`
     (Pan Chengdong double-Moebius Part I / Region Q split, marked/unmarked binary
     cancellation, reflected Liouville dilation invariance, and 1 * lambda = 1_{IsSquare}).

Usage:
  python scripts/route_barriers.py --query "Kloosterman"
  python scripts/route_barriers.py --query "Kloosterman" --brief
  python scripts/route_barriers.py --source goldbach-frontier --category lean --status FALSE --brief
  python scripts/route_barriers.py --status candidate-new
  python scripts/route_barriers.py --verify-identities 200
"""
from __future__ import annotations

import argparse
import io
import json
import math
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DB = REPO_ROOT / "docs" / "route_barriers_2026.json"
DEFAULT_SHARDS = REPO_ROOT / "docs" / "route_barriers.d"
TOOLKIT_SOURCE = "toolkit"
SHARD_KIND = "external-route-ledger"
MAX_VERIFY_N = 5000


def load_entries(db_path: Path) -> list[dict[str, object]]:
    data = json.loads(db_path.read_text(encoding="utf-8"))
    if int(data.get("schema_version", 0)) != 1 or not isinstance(data.get("entries"), list):
        raise ValueError(f"Invalid route_barriers schema in {db_path}")
    return list(data["entries"])


def load_shards(shard_dir: Path) -> list[dict[str, object]]:
    """Entries of every `*.json` shard in `shard_dir`, each tagged with its source.

    A shard is written by `scripts/import_route_ledger.py`. Each returned entry gets
    `source` (the shard's source id) and `refereed` (from the shard's source block).
    """
    out: list[dict[str, object]] = []
    if not shard_dir.is_dir():
        return out
    for path in sorted(shard_dir.glob("*.json")):
        data = json.loads(path.read_text(encoding="utf-8"))
        if (
            int(data.get("schema_version", 0)) != 1
            or data.get("kind") != SHARD_KIND
            or not isinstance(data.get("entries"), list)
            or not isinstance(data.get("source"), dict)
        ):
            raise ValueError(f"Invalid route ledger shard {path}")
        source = data["source"]
        source_id = str(source.get("id") or path.stem)
        refereed = bool(source.get("refereed", False))
        for item in data["entries"]:
            out.append({**item, "source": source_id, "refereed": refereed})
    return out


def filter_entries(
    entries: list[dict[str, object]],
    query: str | None = None,
    category: str | None = None,
    status: str | None = None,
    source: str | None = None,
) -> list[dict[str, object]]:
    out: list[dict[str, object]] = []
    q = query.lower().strip() if query else None
    for item in entries:
        if category and str(item.get("category", "")) != category:
            continue
        if status and str(item.get("status", "")).lower() != status.lower():
            continue
        if source and str(item.get("source", TOOLKIT_SOURCE)) != source:
            continue
        if q:
            haystack = " ".join(
                [
                    str(item.get("id", "")),
                    str(item.get("title", "")),
                    str(item.get("summary", "")),
                    str(item.get("quantitative_barrier", "")),
                    str(item.get("claim", "")),
                    str(item.get("open", "")),
                    " ".join(str(t) for t in item.get("tags", [])),
                    " ".join(str(t) for t in item.get("terms", [])),
                    " ".join(str(s) for s in item.get("toolkit_symbols", [])),
                ]
            ).lower()
            if q not in haystack:
                continue
        out.append(item)
    return out


def _sieve_arithmetic(limit: int) -> tuple[list[int], list[int], list[float]]:
    """Compute Moebius mu[n], Liouville lambda[n], and von Mangoldt Lambda[n] up to `limit`."""
    is_prime = [True] * (limit + 1)
    if limit >= 0:
        is_prime[0] = False
    if limit >= 1:
        is_prime[1] = False
    mu = [0] * (limit + 1)
    omega_big = [0] * (limit + 1)
    lam_vm = [0.0] * (limit + 1)
    if limit >= 1:
        mu[1] = 1

    primes: list[int] = []
    for i in range(2, limit + 1):
        if is_prime[i]:
            primes.append(i)
            mu[i] = -1
            omega_big[i] = 1
        for p in primes:
            ip = i * p
            if ip > limit:
                break
            is_prime[ip] = False
            omega_big[ip] = omega_big[i] + 1
            if i % p == 0:
                mu[ip] = 0
                break
            mu[ip] = -mu[i]

    for p in primes:
        lp = math.log(p)
        pk = p
        while pk <= limit:
            lam_vm[pk] = lp
            pk *= p

    liouville = [0] + [(-1 if (omega_big[n] & 1) else 1) for n in range(1, limit + 1)]
    return mu, liouville, lam_vm


def verify_identities(n_target: int, dilation_d: int = 3) -> dict[str, object]:
    if n_target < 4 or n_target % 2 != 0:
        raise ValueError("N must be an even integer >= 4")
    if dilation_d < 1:
        raise ValueError("dilation_d must be >= 1")

    limit = dilation_d * n_target
    mu, liouville, lam_vm = _sieve_arithmetic(limit)

    # 1. Pan Chengdong double-Moebius identity + Part I / Region Q split at D = isqrt(N)
    cutoff_d = math.isqrt(n_target)
    divisors: list[list[int]] = [[] for _ in range(n_target)]
    for d in range(1, n_target):
        for mult in range(d, n_target, d):
            divisors[mult].append(d)

    g_weighted = sum(lam_vm[k] * lam_vm[n_target - k] for k in range(1, n_target))
    part_i = 0.0
    region_q = 0.0
    for k in range(1, n_target):
        nk = n_target - k
        for d in divisors[k]:
            if mu[d] == 0:
                continue
            gd = mu[d] * math.log(d)
            for d2 in divisors[nk]:
                if mu[d2] == 0:
                    continue
                term = gd * (mu[d2] * math.log(d2))
                if d <= cutoff_d or d2 <= cutoff_d:
                    part_i += term
                else:
                    region_q += term

    pan_err = abs(g_weighted - (part_i + region_q))

    # 2. Marked / unmarked binary cancellation with toy block divisors in [2, isqrt(isqrt(N))]
    block_bound = max(2, math.isqrt(math.isqrt(n_target)))
    marked = [False] * n_target
    for k in range(1, n_target):
        marked[k] = any(1 < d <= block_bound for d in divisors[k])
    f_m = [lam_vm[k] if marked[k] else 0.0 for k in range(n_target)]
    f_u = [lam_vm[k] if not marked[k] else 0.0 for k in range(n_target)]
    marked_cross = sum(f_m[k] * lam_vm[n_target - k] + f_u[k] * f_m[n_target - k] for k in range(1, n_target))
    unmarked_pair = sum(f_u[k] * f_u[n_target - k] for k in range(1, n_target))
    cancel_err = abs((g_weighted - marked_cross) - unmarked_pair)

    # 3. Reflected Liouville dilation identity C(dN; d | m) == C(N)
    c_base = sum(liouville[a] * liouville[n_target - a] for a in range(1, n_target))
    c_dilated = sum(
        liouville[m] * liouville[dilation_d * n_target - m]
        for m in range(dilation_d, dilation_d * n_target, dilation_d)
    )

    # 4. (1 * lambda) shifted von Mangoldt convolution == sum over squares
    lhs_sq = 0.0
    for k in range(1, n_target):
        div_sum = sum(liouville[d] for d in divisors[k])
        lhs_sq += div_sum * lam_vm[n_target - k]
    rhs_sq = 0.0
    x = 1
    while x * x < n_target:
        rhs_sq += lam_vm[n_target - x * x]
        x += 1
    sq_err = abs(lhs_sq - rhs_sq)

    ok = (pan_err <= 1e-9 * max(1.0, g_weighted)) and (cancel_err <= 1e-9 * max(1.0, g_weighted)) and (c_base == c_dilated) and (sq_err <= 1e-9 * max(1.0, rhs_sq))
    return {
        "N": n_target,
        "dilation_d": dilation_d,
        "ok": ok,
        "G_weighted": round(g_weighted, 6),
        "pan_part_I": round(part_i, 6),
        "pan_region_Q": round(region_q, 6),
        "pan_region_Q_over_G": round(region_q / g_weighted, 6) if g_weighted > 0 else None,
        "pan_abs_err": pan_err,
        "marked_cancellation_abs_err": cancel_err,
        "liouville_C_N": c_base,
        "liouville_C_dN_divisible": c_dilated,
        "squares_conv_abs_err": sq_err,
    }


def format_brief(matched: list[dict[str, object]]) -> str:
    lines = []
    external = 0
    for item in matched:
        source = str(item.get("source", TOOLKIT_SOURCE))
        where = str(item.get("url") or item.get("category", ""))
        if source != TOOLKIT_SOURCE and not item.get("refereed", False):
            external += 1
            source += " (unrefereed)"
        lines.append(f"{item.get('id', '')}  {item.get('status', '')}  {source}  {item.get('title', '')}  {where}")
    lines.append(f"{len(matched)} hit(s)")
    if external:
        lines.append(
            f"{external} hit(s) come from external ledgers that are not refereed: a pointer to read "
            "before relying on a route, not a verdict on it."
        )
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
        description="Search Goldbach route barriers / 2026 parity-breaking candidates or verify exact identities."
    )
    ap.add_argument("--db", type=Path, default=DEFAULT_DB, help="Path to route_barriers_2026.json")
    ap.add_argument(
        "--shards",
        type=Path,
        default=DEFAULT_SHARDS,
        help="Directory of external ledger shards to search as well (default docs/route_barriers.d)",
    )
    ap.add_argument(
        "--query",
        default=None,
        help="Case-insensitive substring search across title/summary/barrier/claim/open/tags/terms",
    )
    ap.add_argument(
        "--category",
        default=None,
        help="Filter by category (e.g. parity-sieve, provable-target; for ledger shards the track: exponent, k3, single-n, lean)",
    )
    ap.add_argument(
        "--status",
        default=None,
        help="Filter by status, case-insensitive (blocked, candidate-new, ...; ledger shards: FALSE, BARRIER, UNPROVED, SUPERSEDED, LISTED)",
    )
    ap.add_argument(
        "--source",
        default=None,
        help=f"Only entries from this source: {TOOLKIT_SOURCE} (route_barriers_2026.json) or a shard's source id",
    )
    ap.add_argument("--brief", action="store_true", help="One line per hit instead of JSON")
    ap.add_argument(
        "--verify-identities",
        type=int,
        default=None,
        metavar="EVEN_N",
        help=f"Verify exact identities at even N >= 4 (default cap {MAX_VERIFY_N}; O(N * d(N)^2) work)",
    )
    ap.add_argument(
        "--allow-large",
        action="store_true",
        help=f"Allow --verify-identities above the {MAX_VERIFY_N} safety cap",
    )
    args = ap.parse_args(argv)

    if args.verify_identities is not None:
        if args.verify_identities > MAX_VERIFY_N and not args.allow_large:
            print(
                f"error: --verify-identities {args.verify_identities} exceeds default cap {MAX_VERIFY_N} "
                "(O(N * d(N)^2) divisor-pair work); pass --allow-large to override",
                file=sys.stderr,
            )
            return 2
        report = verify_identities(args.verify_identities)
        print(json.dumps(report, ensure_ascii=False, indent=2))
        return 0 if bool(report["ok"]) else 1

    entries = [{**item, "source": TOOLKIT_SOURCE} for item in load_entries(args.db.resolve())]
    entries += load_shards(args.shards.resolve())
    matched = filter_entries(
        entries, query=args.query, category=args.category, status=args.status, source=args.source
    )
    if args.brief:
        print(format_brief(matched))
    else:
        print(json.dumps(matched, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
