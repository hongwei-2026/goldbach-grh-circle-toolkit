#!/usr/bin/env python3
"""Deterministic Zero-LLM PR Auto-Gate & JEV Auxiliary Classifier (`ci_pr_gate.py`).

Implements a 100% deterministic, zero-LLM pull-request verification pipeline and
open-PR queue planner so routine PR review does not depend on high-end LLM reasoning:
even a lightweight/weak model or deterministic script only needs to inspect the
single machine-readable verdict (`READY_TO_CONFIRM_MERGE`, `ESCALATE_TO_HUMAN_OWNER`,
`PENDING_LEAN_KERNEL_CI`, or `BLOCKED_DETERMINISTIC_FAIL`).

Six deterministic gates (`evaluate` subcommand):
  - `G1_STATIC_SECURITY`:
      Executes the *trusted base* `.github/scripts/main_guard.py` in-memory against
      the candidate PR tree (zero file mutation, strict LF), plus Trojan Source
      bidirectional/zero-width Unicode rejection and Lean metaprogramming/elaborator
      override blocking (`elab`, `macro`, `syntax`, `run_elab`, `command_elab`, `Qq`).
  - `G2_LANE_TRIAGE`:
      Pure SHA-256 tree diff classifying every added/modified/deleted file into:
        * `SAFE_DOC_SHARD` (`docs/catalog.d/*.json`, `docs/attribution.d/*.md`, docs)
        * `SAFE_MATH_SHARD` (`lean/GoldbachCircleToolkit/*.lean`, `lean/Examples*`)
        * `RESEARCH_HANDOFF` (`research_handoff/**`, `docs/attempts/**`)
        * `PRIVILEGED_INFRA` (`.github/**`, `scripts/**`, `skills/**`, `tests/**`,
          `verify.py`, governance root files, or file deletions of existing modules/shards)
      Weak-model auto-confirm (`weak_model_can_approve_and_merge: true`) is strictly
      restricted to `SAFE_DOC_SHARD` and `SAFE_MATH_SHARD`.
  - `G3_GOVERNANCE_AND_TESTS`:
      Runs trusted `check_tool_catalog.py`, `check_links.py`, SSOT topological import
      cycle check (`verify.discover_ordered_modules`), and isolated `unittest` suite
      (with `GIT_CONFIG_COUNT=0` and `VerifierSandbox` support).
  - `G4_MATH_QUALITY_AND_DEDUP` ("JEV" Non-LLM Classical Auxiliary):
      * Deterministic vacuity & junk-value gate (`audit_statements.py`: hard-blocks
        `V1`, `V2`, `P1`, `J13`, `True` conclusion, `False` premise, premise-restated
        conclusions, trivial syntactic reflexivity, and bounded-toy-only kits).
      * Worked-example & catalog registration gate for new toolkit modules.
      * Alpha-canonicalized AST type deduplicator (catches binder-renamed exact
        duplicates in `O(1)` hash lookup) + fast IDF-weighted token-shingle cosine
        near-duplicate classifier (`~5 ms`, zero LLM tokens).
  - `G5_LEAN_KERNEL_REPLAY`:
      Computes the minimal incremental topological closure of changed Lean modules,
      compiles with `lean` (enforcing zero compiler warnings on changed modules),
      inspects all constants via pure-kernel `Lean.importModules (trustLevel := 0)
      (loadExts := false)` + `Core.CoreM.toIO (Lean.collectAxioms)` (immune to
      `#print axioms` elaborator spoofing), and replays every target `.olean` with
      `leanchecker -v`.
  - `G6_MERGE_CLEAN`:
      Verifies clean mergeability (`git merge-tree --write-tree`) when git refs are given.

Independently authored for `goldbach-proofs-resources/goldbach-grh-circle-toolkit` (Apache-2.0).
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import io
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parent
for _p in (str(REPO_ROOT), str(SCRIPT_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

SCHEMA_ID = "goldbach_pr_gate_verdict.v1"

VERDICT_READY = "READY_TO_CONFIRM_MERGE"
VERDICT_ESCALATE = "ESCALATE_TO_HUMAN_OWNER"
VERDICT_PENDING_LEAN = "PENDING_LEAN_KERNEL_CI"
VERDICT_BLOCKED = "BLOCKED_DETERMINISTIC_FAIL"

LANE_DOC = "SAFE_DOC_SHARD"
LANE_MATH = "SAFE_MATH_SHARD"
LANE_HANDOFF = "RESEARCH_HANDOFF"
LANE_INFRA = "PRIVILEGED_INFRA"

LANE_PRIORITY = {
    LANE_DOC: 1,
    LANE_MATH: 2,
    LANE_HANDOFF: 3,
    LANE_INFRA: 4,
}

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# CVE-2021-42574 Trojan Source bidirectional / invisible control codepoints
TROJAN_UNICODE_RE = re.compile(
    r"[\u202a-\u202e\u2066-\u2069\u200b-\u200f\u2060\ufeff]"
)

# Lean metaprogramming / elaborator override tokens forbidden in verified math shards
LEAN_METAPROGRAMMING_RE = re.compile(
    r"(?:@\s*\[[^\]]*\b(?:command_elab|term_elab|tactic|macro|elab|simproc|app_unexpander|csimp)\b[^\]]*\])"
    r"|\b(?:public\s+|meta\s+)*import\s+Lean(?:\.[A-Za-z0-9_']+)*\b"
    r"|\b(?:elab_rules|elab|macro_rules|macro|syntax|infixl|infixr|infix|prefix|postfix|notation"
    r"|run_elab|run_meta|Lean\.Elab|Lean\.Meta|Lean\.Parser|Qq)\b"
)

GOVERNANCE_DOC_ROOTS = {
    "AGENTS.md",
    "CLAUDE.md",
    "CONTRIBUTING.md",
    "SECURITY.md",
    "ATTRIBUTION.md",
    "README.md",
    "LICENSE",
    ".gitattributes",
    ".gitignore",
    "verify.py",
}

SKIP_WALK_DIRS = {".git", "__pycache__", ".lake", ".pytest_cache", ".mypy_cache", "node_modules"}

LEAN_TOKEN_RE = re.compile(
    r"[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*"
    r"|\d+(?:\.\d+)?"
    r"|[ℕℤℚℝℂ]"
    r"|≤|≥|≠|↔|→|↦|∑'|∏'|∑|∏|∫|‖|∣|∈|∉|⊆|⊂|∩|∪|∧|∨|¬"
    r"|[+\-*/^=<>]"
)

LEAN_STOPWORDS = {
    "theorem", "lemma", "def", "fun", "let", "in", "by", "forall", "exists",
    "Type", "Prop", "Sort", "of", "to", "iff", "and", "or", "not",
}

BINDER_GROUP_RE = re.compile(r"[({\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:\s*([^()\[\]{}⦃⦄]+?)[)}\]⦄]")
FORALL_VARS_RE = re.compile(r"(?:∀|∃)\s+([A-Za-z_α-ωΑ-Ω][\w'₀-₉]*(?:\s+[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*)*)\s*(?:[:,])")


def _load_module_from(path: Path, mod_name: str) -> Any:
    spec = importlib.util.spec_from_file_location(mod_name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Unable to load module {mod_name} from {path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def walk_repo_files(root: Path) -> dict[str, Path]:
    """Return `{posix_rel_path: abs_path}` for every tracked-style file under `root`."""
    root = root.resolve()
    out: dict[str, Path] = {}
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_WALK_DIRS)
        for fname in sorted(filenames):
            if fname == ".git":
                continue
            fpath = Path(dirpath) / fname
            if fpath.is_symlink() or fpath.is_file():
                rel = fpath.relative_to(root).as_posix()
                out[rel] = fpath
    return out


def diff_trees(base_root: Path, pr_root: Path) -> list[dict[str, str]]:
    """Compute a deterministic SHA-256 tree diff without relying on git path quoting."""
    base_files = walk_repo_files(base_root)
    pr_files = walk_repo_files(pr_root)
    all_paths = sorted(set(base_files) | set(pr_files))
    changes: list[dict[str, str]] = []
    for rel in all_paths:
        in_base = rel in base_files
        in_pr = rel in pr_files
        if not in_base and in_pr:
            changes.append({"path": rel, "status": "A"})
        elif in_base and not in_pr:
            changes.append({"path": rel, "status": "D"})
        else:
            b_p, p_p = base_files[rel], pr_files[rel]
            if b_p.is_symlink() != p_p.is_symlink() or _sha256_file(b_p) != _sha256_file(p_p):
                changes.append({"path": rel, "status": "M"})
    return changes


def classify_change_lane(rel: str, status: str) -> tuple[str, str]:
    """Return `(lane, reason)` for a single changed repo-relative POSIX path."""
    if rel in GOVERNANCE_DOC_ROOTS or rel.startswith((".github/", "scripts/", "skills/", "tests/")):
        return LANE_INFRA, f"{rel} ({status}) touches executable or governance infrastructure"

    # Deleting any existing file outside research drafts requires owner confirmation
    if status == "D":
        return LANE_INFRA, f"{rel} is deleted (file deletions require human owner review)"

    if rel.startswith(("research_handoff/", "docs/attempts/")):
        return LANE_HANDOFF, f"{rel} ({status}) is in research handoff / attempts"

    if rel.startswith("lean/TwistedPrimeSumGRH/") and rel.endswith(".lean"):
        return LANE_INFRA, f"{rel} ({status}) touches GRH-dependent TwistedPrimeSumGRH (requires upstream GRH build)"

    if (
        (rel.startswith("lean/GoldbachCircleToolkit/") and rel.endswith(".lean") and rel.count("/") == 2)
        or (rel.startswith("lean/Examples/") and rel.endswith(".lean") and rel.count("/") == 2)
        or rel == "lean/Examples.lean"
    ):
        return LANE_MATH, f"{rel} ({status}) is a verified pure-Mathlib Lean module/example"

    if rel.startswith("docs/") and (rel.endswith(".md") or rel.endswith(".json")):
        return LANE_DOC, f"{rel} ({status}) is a documentation or catalog shard"

    return LANE_INFRA, f"{rel} ({status}) is outside safe shard directories"


# ---------------------------------------------------------------------------
# Gate 1: Static Security, Trojan Unicode, & Trusted Base `main_guard.py`
# ---------------------------------------------------------------------------

def _collect_tree_paths(pr_root: Path) -> list[str]:
    """Collect repo-relative file paths from the Git tree (if present) and working tree.

    Reading ``git ls-tree -r -z --name-only HEAD`` preserves exact case-sensitive
    tree entries even when auditing on case-insensitive filesystems (Windows/macOS).
    """
    paths: set[str] = set()
    git_exe = shutil.which("git")
    if git_exe and (pr_root / ".git").exists():
        try:
            res = subprocess.run(
                [git_exe, "-C", str(pr_root), "ls-tree", "-r", "-z", "--name-only", "HEAD"],
                capture_output=True,
                check=False,
            )
            if res.returncode == 0 and res.stdout:
                for raw_entry in res.stdout.split(b"\x00"):
                    if not raw_entry:
                        continue
                    rel = raw_entry.decode("utf-8", errors="replace").replace("\\", "/")
                    if not rel.startswith((".git/", ".lake/")):
                        paths.add(rel)
        except OSError:
            pass
    for p in pr_root.rglob("*"):
        if p.is_file():
            rel = p.relative_to(pr_root).as_posix()
            if not rel.startswith((".git/", ".lake/")):
                paths.add(rel)
    return sorted(paths)


def find_case_collisions(rel_paths: list[str] | set[str]) -> list[tuple[str, str]]:
    """Return sorted pairs of distinct repo-relative paths that collide on case-insensitive filesystems.

    Checks every directory entry prefix (files and ancestor directories) so that:
    - file-vs-file collisions (`a/Foo.json` vs `a/foo.json`),
    - file-vs-directory collisions (`a/Foo` vs `a/foo/bar.md`), and
    - directory-vs-directory casing collisions (`a/Foo/x.md` vs `a/foo/y.md`)
    are all detected deterministically.
    """
    # Map folded prefix -> (exact_prefix, is_dir, representative_file_path)
    seen: dict[str, tuple[str, bool, str]] = {}
    collisions: set[tuple[str, str]] = set()
    for raw in sorted(set(rel_paths)):
        rel = raw.replace("\\", "/").strip("/")
        if not rel:
            continue
        parts = rel.split("/")
        for depth in range(1, len(parts) + 1):
            prefix = "/".join(parts[:depth])
            is_dir = depth < len(parts)
            key = prefix.casefold()
            prev = seen.get(key)
            if prev is None:
                seen[key] = (prefix, is_dir, rel)
            else:
                prev_prefix, prev_is_dir, prev_rel = prev
                if prev_prefix != prefix or prev_is_dir != is_dir:
                    pair = (prev_rel, rel) if prev_rel <= rel else (rel, prev_rel)
                    if pair[0] != pair[1]:
                        collisions.add(pair)
    return sorted(collisions)


def run_gate1_static_security(
    base_root: Path,
    pr_root: Path,
    changes: list[dict[str, str]],
) -> dict[str, Any]:
    problems: list[str] = []
    warnings: list[str] = []

    guard_script = base_root / ".github" / "scripts" / "main_guard.py"
    if not guard_script.is_file():
        guard_script = REPO_ROOT / ".github" / "scripts" / "main_guard.py"

    mg = _load_module_from(guard_script, "_trusted_main_guard")
    mg.ROOT = pr_root.resolve()

    out_buf = io.StringIO()
    err_buf = io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        rc = mg.main()

    if rc != 0:
        for line in err_buf.getvalue().splitlines():
            s = line.strip()
            if s.startswith("- "):
                problems.append(f"main_guard: {s[2:]}")
            elif s and not s.startswith("FAILED with"):
                problems.append(f"main_guard: {s}")
        if not problems:
            problems.append("main_guard exited with non-zero status")

    # Scan all added/modified files for symlinks, Trojan Source Unicode, and Lean metaprogramming
    for item in changes:
        if item["status"] == "D":
            continue
        rel = item["path"]
        fpath = pr_root / rel
        if fpath.is_symlink():
            problems.append(f"[SYMLINK_FORBIDDEN] {rel}: symbolic links are forbidden in PRs")
            continue
        raw = fpath.read_bytes()
        if b"\x00" in raw[:8192]:
            continue
        text = raw.decode("utf-8", errors="replace")

        # Allow UTF-8 BOM only if not present; BOM at char 0 or mid-file is flagged
        for m in TROJAN_UNICODE_RE.finditer(text):
            line_no = text.count("\n", 0, m.start()) + 1
            cp = f"U+{ord(m.group(0)):04X}"
            problems.append(f"[TROJAN_UNICODE] {rel}:{line_no} contains hidden/bidi control character {cp}")

        if rel.endswith(".lean") and mg.is_verified_lean(rel):
            cleaned = mg.strip_lean_comments_and_strings(text)
            for m in LEAN_METAPROGRAMMING_RE.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                tok = m.group(0).strip()
                problems.append(
                    f"[LEAN_METAPROGRAMMING] {rel}:{line_no} uses forbidden elaborator/macro syntax {tok!r}"
                )

    # Check for case-insensitive path collisions using Git tree + working-tree paths
    # (prevents Windows/macOS checkout overwrites for file/file, file/dir, and dir/dir).
    tree_paths = _collect_tree_paths(pr_root)
    for first, second in find_case_collisions(tree_paths):
        problems.append(
            f"[CASE_COLLISION] {first!r} and {second!r} collide on case-insensitive filesystems (Windows/macOS)"
        )

    return {
        "gate": "G1_STATIC_SECURITY",
        "status": "PASS" if not problems else "FAIL",
        "problems": problems,
        "warnings": warnings,
    }


# ---------------------------------------------------------------------------
# Gate 2: Deterministic Lane Triage
# ---------------------------------------------------------------------------

def run_gate2_lane_triage(changes: list[dict[str, str]]) -> dict[str, Any]:
    if not changes:
        return {
            "gate": "G2_LANE_TRIAGE",
            "status": "PASS",
            "overall_lane": LANE_DOC,
            "file_lanes": [],
            "escalation_reasons": [],
            "touches_lean": False,
        }

    file_lanes: list[dict[str, str]] = []
    escalation_reasons: list[str] = []
    max_prio = 0
    overall_lane = LANE_DOC
    touches_lean = False

    for item in changes:
        rel, status = item["path"], item["status"]
        lane, reason = classify_change_lane(rel, status)
        file_lanes.append({"path": rel, "status": status, "lane": lane, "reason": reason})
        if LANE_PRIORITY[lane] > max_prio:
            max_prio = LANE_PRIORITY[lane]
            overall_lane = lane
        if lane in (LANE_INFRA, LANE_HANDOFF):
            escalation_reasons.append(reason)
        if rel.startswith("lean/") and rel.endswith(".lean") and status != "D":
            touches_lean = True

    return {
        "gate": "G2_LANE_TRIAGE",
        "status": "PASS",
        "overall_lane": overall_lane,
        "file_lanes": file_lanes,
        "escalation_reasons": escalation_reasons,
        "touches_lean": touches_lean,
    }


# ---------------------------------------------------------------------------
# Gate 3: Governance, Catalog, Links, Topological Order & Unit Tests
# ---------------------------------------------------------------------------

# Legacy monolithic index files that cause concurrent merge conflicts when appended by feature PRs.
LEGACY_HOTSPOT_REPLACEMENTS: dict[str, str] = {
    "docs/tool_catalog.json": "docs/catalog.d/<CatalogId>.json",
    "ATTRIBUTION.md": "docs/attribution.d/<CatalogId>.md",
    "docs/attempts/README.md": "docs/attempts/index.d/YYYY-MM-DD-<slug>.md",
    "README.md": "docs/catalog.d/<CatalogId>.json & docs/attribution.d/<CatalogId>.md",
    "docs/tooling/COMMUNITY_TOOLS_CATALOG.md": "docs/catalog.d/<CatalogId>.json",
    "docs/tooling/TOOLKIT_GUIDE.md": "docs/catalog.d/<CatalogId>.json",
}


def check_shared_hotspot_coupling(changes: list[dict[str, str]]) -> tuple[list[str], list[str]]:
    """Detect feature/attempt PRs that append to legacy shared monoliths instead of drop-in shards.

    - Adding a new `lean/GoldbachCircleToolkit/*.lean` while modifying shared `lean/Examples.lean`
      is a hard failure (`[HOTSPOT_MONOLITH]`): put demos in `lean/Examples/<Module>Demo.lean`.
    - Adding a new module, script, or attempt note while modifying other frozen shared monoliths
      emits a `[HOTSPOT_WARNING]` directing contributors to the drop-in shard directory.
    """
    problems: list[str] = []
    warnings: list[str] = []

    added_kits = [
        c["path"] for c in changes
        if c["status"] == "A"
        and c["path"].startswith("lean/GoldbachCircleToolkit/")
        and c["path"].endswith(".lean")
    ]
    added_scripts = [
        c["path"] for c in changes
        if c["status"] == "A"
        and c["path"].startswith("scripts/")
        and c["path"].endswith(".py")
    ]
    added_attempts = [
        c["path"] for c in changes
        if c["status"] == "A"
        and c["path"].startswith("docs/attempts/")
        and c["path"] != "docs/attempts/README.md"
        and not c["path"].startswith("docs/attempts/index.d/")
    ]
    modified_paths = {c["path"] for c in changes if c["status"] == "M"}

    if added_kits and "lean/Examples.lean" in modified_paths:
        problems.append(
            "[HOTSPOT_MONOLITH] lean/Examples.lean: PR adds new module(s) "
            f"({', '.join(added_kits)}) and modifies shared lean/Examples.lean; "
            "place worked examples in drop-in lean/Examples/<Module>Demo.lean instead"
        )

    if added_kits or added_scripts or added_attempts:
        for monolith, shard_hint in sorted(LEGACY_HOTSPOT_REPLACEMENTS.items()):
            if monolith in modified_paths:
                warnings.append(
                    f"[HOTSPOT_WARNING] {monolith}: PR adds new artifact(s) and modifies shared "
                    f"legacy index {monolith}; prefer zero-conflict drop-in shard {shard_hint}"
                )

    return problems, warnings


def run_gate3_governance_and_tests(
    base_root: Path,
    pr_root: Path,
    sandbox_mode: str = "auto",
    skip_tests: bool = False,
    changes: list[dict[str, str]] | None = None,
) -> dict[str, Any]:
    problems: list[str] = []
    warnings: list[str] = []

    if changes:
        h_probs, h_warns = check_shared_hotspot_coupling(changes)
        problems.extend(h_probs)
        warnings.extend(h_warns)

    # 3a. Trusted check_tool_catalog
    cat_script = base_root / "scripts" / "check_tool_catalog.py"
    if not cat_script.is_file():
        cat_script = REPO_ROOT / "scripts" / "check_tool_catalog.py"
    cat_mod = _load_module_from(cat_script, "_trusted_check_catalog")
    cat_problems = cat_mod.check_catalog(pr_root.resolve())
    for p in cat_problems:
        problems.append(f"tool_catalog: {p}")

    # 3b. Trusted check_links
    links_script = base_root / "scripts" / "check_links.py"
    if not links_script.is_file():
        links_script = REPO_ROOT / "scripts" / "check_links.py"
    links_mod = _load_module_from(links_script, "_trusted_check_links")
    out_buf, err_buf = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out_buf), contextlib.redirect_stderr(err_buf):
        l_rc = links_mod.main(["--root", str(pr_root.resolve())])
    if l_rc != 0:
        for line in out_buf.getvalue().splitlines():
            if line.strip() and not line.startswith("checked "):
                problems.append(f"broken_link: {line.strip()}")
        if not any(p.startswith("broken_link:") for p in problems):
            problems.append("check_links reported broken relative links")

    # 3c. SSOT topological Lean module discovery check
    verify_script = base_root / "verify.py"
    if not verify_script.is_file():
        verify_script = REPO_ROOT / "verify.py"
    verify_mod = _load_module_from(verify_script, "_trusted_verify")
    lean_dir = pr_root / "lean"
    if (lean_dir / "GoldbachCircleToolkit").is_dir():
        try:
            verify_mod.discover_ordered_modules(lean_dir)
        except Exception as exc:
            problems.append(f"lean_module_dag: {exc}")

    # 3d. Unit tests (sandboxed when available or in CI)
    sandbox_used = "skipped"
    if not skip_tests and (pr_root / "tests").is_dir():
        dv_script = base_root / "scripts" / "decentralized_verifier.py"
        if not dv_script.is_file():
            dv_script = REPO_ROOT / "scripts" / "decentralized_verifier.py"
        dv_mod = _load_module_from(dv_script, "_trusted_dv")

        chosen_sb = sandbox_mode
        if chosen_sb == "auto":
            detected = dv_mod.detect_default_sandbox()
            if detected:
                chosen_sb = detected
            elif os.environ.get("GITHUB_ACTIONS") == "true":
                chosen_sb = "isolated"
            else:
                chosen_sb = "local-scrubbed"

        git_bin_dirs: list[str] = []
        git_exe = shutil.which("git")
        if git_exe:
            git_bin_dirs.append(str(Path(git_exe).resolve().parent))
        ssh_kg = shutil.which("ssh-keygen")
        if ssh_kg:
            d_str = str(Path(ssh_kg).resolve().parent)
            if d_str not in git_bin_dirs:
                git_bin_dirs.append(d_str)

        with tempfile.TemporaryDirectory(prefix="gate-ut-") as td:
            work = Path(td)
            read_allow = [
                pr_root.resolve(),
                Path(sys.base_prefix).resolve(),
                *(Path(p) for p in git_bin_dirs),
            ]
            # Filter out any read_allow path that equals or encloses HOME on macos
            home_real = Path(os.path.realpath(Path.home()))
            safe_reads = [
                p for p in read_allow
                if Path(os.path.realpath(p)) != home_real
                and not (chosen_sb == "macos" and Path(os.path.realpath(p)) in home_real.parents)
            ]

            if chosen_sb in ("macos", "bwrap", "isolated"):
                sb = dv_mod.VerifierSandbox(chosen_sb, work, read_paths=safe_reads)
                st = sb.selftest(sys.executable)
                if not st["ok"] and chosen_sb == "isolated":
                    # Ephemeral CI runner may still carry env/token files outside $HOME; fall back to scrubbed subprocess
                    warnings.append("sandbox selftest note: " + "; ".join(st["problems"]))
                    chosen_sb = "local-scrubbed"
                elif not st["ok"]:
                    problems.append("unittest_sandbox_selftest_failed: " + "; ".join(st["problems"]))
                    return {
                        "gate": "G3_GOVERNANCE_AND_TESTS",
                        "status": "FAIL",
                        "sandbox_used": chosen_sb,
                        "problems": problems,
                        "warnings": warnings,
                    }
                else:
                    sandbox_used = chosen_sb
                    base_path = sb.scrubbed_env()["PATH"]
                    extra_path = os.pathsep.join([*git_bin_dirs, base_path]) if git_bin_dirs else base_path
                    res = sb.run(
                        [sys.executable, "-m", "unittest", "discover", "-s", "tests"],
                        cwd=pr_root.resolve(),
                        extra_env={"PATH": extra_path, "GIT_CONFIG_COUNT": "0"},
                        timeout=300,
                    )
                    if res.returncode != 0:
                        tail = "\n".join((res.stderr or res.stdout).strip().splitlines()[-12:])
                        problems.append(f"unittest_failed (exit {res.returncode}): {tail}")

            if chosen_sb == "local-scrubbed":
                sandbox_used = "local-scrubbed"
                sb = dv_mod.VerifierSandbox("isolated", work, read_paths=[])
                env = sb.scrubbed_env({"GIT_CONFIG_COUNT": "0"})
                if git_bin_dirs:
                    env["PATH"] = os.pathsep.join([*git_bin_dirs, env["PATH"]])
                res = subprocess.run(
                    [sys.executable, "-m", "unittest", "discover", "-s", "tests"],
                    cwd=pr_root.resolve(),
                    env=env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=300,
                )
                if res.returncode != 0:
                    tail = "\n".join((res.stderr or res.stdout).strip().splitlines()[-12:])
                    problems.append(f"unittest_failed (exit {res.returncode}): {tail}")

    return {
        "gate": "G3_GOVERNANCE_AND_TESTS",
        "status": "PASS" if not problems else "FAIL",
        "sandbox_used": sandbox_used,
        "problems": problems,
        "warnings": warnings,
    }


# ---------------------------------------------------------------------------
# Gate 4: Mathematical Anti-Vacuity & Non-LLM "JEV" Similarity Classifier
# ---------------------------------------------------------------------------

def alpha_canonical_type(stmt: str, lemma_mod: Any) -> str:
    """Alpha-normalize bound variable names (`_v0, _v1, ...`) in a Lean theorem statement
    while preserving numeric literals and bound-variable types, so renaming `(N d : ℕ)`
    to `(M q : ℕ)` yields the exact same canonical signature, whereas `(n : ℕ)` vs `(n : ℤ)`
    and distinct constants (`5 / 4` vs `3 / 2`) remain distinct.
    """
    bound_set: set[str] = set()
    bound_types: dict[str, str] = {}

    for m in BINDER_GROUP_RE.finditer(stmt):
        names_part = m.group(1).strip()
        type_part_raw = m.group(2).strip()
        if any(ch in names_part for ch in "≤≥=<>+-*/^‖∑∏∫()"):
            continue
        is_prop_binder = any(ch in type_part_raw for ch in "≤≥=<>≠↔∧∨¬∣∈∉⊆⊂")
        for cand in names_part.split():
            if re.fullmatch(r"[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*", cand) and cand not in lemma_mod.KEYWORDS:
                bound_set.add(cand)
                if not is_prop_binder and cand not in bound_types:
                    bound_types[cand] = type_part_raw

    for m in FORALL_VARS_RE.finditer(stmt):
        for cand in m.group(1).split():
            if re.fullmatch(r"[A-Za-z_α-ωΑ-Ω][\w'₀-₉]*", cand) and cand not in lemma_mod.KEYWORDS:
                bound_set.add(cand)

    # Canonicalize the mathematical proposition (`type_part`) plus non-trivial binder hypotheses,
    # numbering bound variables strictly by first-occurrence order inside `combined` so unused
    # hypothesis names `(h : P)` vs arrow `P →` or reordered binder declarations stay invariant!
    concl_idx, premises = lemma_mod.split_statement(stmt)
    concl_raw = stmt[concl_idx:].strip() if concl_idx < len(stmt) else lemma_mod.type_part(stmt)
    combined = " -> ".join([*premises, concl_raw])
    for sym, repl in lemma_mod.NOTATION.items():
        combined = combined.replace(sym, f" {repl} ")

    tokens = LEAN_TOKEN_RE.findall(combined)
    var_map: dict[str, str] = {}
    canon_tokens: list[str] = []
    for t in tokens:
        if t in bound_set:
            if t not in var_map:
                var_map[t] = f"_v{len(var_map)}"
            canon_tokens.append(var_map[t])
        else:
            canon_tokens.append(t)

    # Append normalized types for bound data variables that actually appear in `combined`
    # (alpha-renaming any referenced type variables consistently) so `ℕ` vs `ℤ` / `ℝ` vs `ℂ`
    # parallel theorems never collide as false-positive duplicates.
    type_tags: list[str] = []
    for orig_name, v_name in list(var_map.items()):
        raw_ty = bound_types.get(orig_name)
        if not raw_ty:
            continue
        ty_norm = raw_ty
        for sym, repl in lemma_mod.NOTATION.items():
            ty_norm = ty_norm.replace(sym, f" {repl} ")
        ty_toks: list[str] = []
        for tt in LEAN_TOKEN_RE.findall(ty_norm):
            if tt in bound_set:
                if tt not in var_map:
                    var_map[tt] = f"_v{len(var_map)}"
                ty_toks.append(var_map[tt])
            else:
                ty_toks.append(tt)
        if ty_toks:
            type_tags.append(f"{v_name}:{' '.join(ty_toks)}")

    prop_sig = " ".join(canon_tokens)
    if type_tags:
        return f"{prop_sig} | {' ; '.join(type_tags)}"
    return prop_sig


def jev_feature_counter(canon_sig: str) -> Counter[str]:
    """Extract fast classical JEV features (unigram math identifiers + token 2/3-shingles)."""
    prop_sig = canon_sig.split(" | ", 1)[0]
    toks = [
        t for t in prop_sig.split()
        if not t.startswith("_v") and t not in LEAN_STOPWORDS and len(t) > 1
    ]
    feats: Counter[str] = Counter()
    for t in toks:
        feats[f"1:{t}"] += 1
    all_toks = prop_sig.split()
    for i in range(len(all_toks) - 1):
        feats[f"2:{all_toks[i]}|{all_toks[i + 1]}"] += 1
    for i in range(len(all_toks) - 2):
        feats[f"3:{all_toks[i]}|{all_toks[i + 1]}|{all_toks[i + 2]}"] += 1
    return feats


def weighted_cosine(
    fa: Counter[str],
    fb: Counter[str],
    idf: dict[str, float],
) -> float:
    if not fa or not fb:
        return 0.0
    dot = 0.0
    na = 0.0
    nb = 0.0
    for k, va in fa.items():
        w = idf.get(k, 1.5)
        wa = va * w
        na += wa * wa
        if k in fb:
            dot += wa * (fb[k] * w)
    if dot == 0.0:
        return 0.0
    for k, vb in fb.items():
        wb = vb * idf.get(k, 1.5)
        nb += wb * wb
    denom = math.sqrt(na * nb)
    return (dot / denom) if denom > 0 else 0.0


def detect_structural_tautology(stmt: str, audit_mod: Any, lemma_mod: Any) -> str | None:
    """Deterministic syntactic vacuity checks beyond V1/V2 (`True`, `False →`, `P → P`, `X = X`)."""
    concl_idx, premises = lemma_mod.split_statement(stmt)
    concl = audit_mod._unwrap(stmt[concl_idx:].strip()) if concl_idx < len(stmt) else ""
    norm_concl = " ".join(concl.split())
    if norm_concl == "True":
        return "TAUTOLOGY_TRUE_CONCLUSION"

    norm_premises = {" ".join(audit_mod._unwrap(p).split()) for p in premises if p.strip()}
    if "False" in norm_premises:
        return "VACUOUS_FALSE_PREMISE"
    if norm_concl and norm_concl in norm_premises:
        return "TAUTOLOGY_CONCLUSION_IN_PREMISES"

    for op in (" = ", " ↔ ", " ≤ ", " ≥ "):
        if op in norm_concl and norm_concl.count(op) == 1 and "→" not in norm_concl and "∧" not in norm_concl:
            lhs, rhs = (audit_mod._unwrap(x.strip()) for x in norm_concl.split(op, 1))
            if lhs and lhs == rhs:
                return f"TAUTOLOGY_REFLEXIVE({op.strip()})"
    return None


_SCOPE_SCAN_RE = re.compile(
    r"(?m)^[ \t]*(?:noncomputable[ \t]+|private[ \t]+|public[ \t]+)?(namespace|section|mutual|end)\b(?:[ \t]+([^\s-]+))?"
)
_DECL_SCAN_RE = re.compile(
    r"(?m)^[ \t]*((?:@\[[^\]]*\]\s*|(?:private|protected|noncomputable|unsafe|nonrec|partial|scoped|local)\b\s*)*)"
    r"\b(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)[ \t]+([^\s:(\[{]+)"
)
_ATTR_STRIP_RE = re.compile(r"@\[[^\]]*\]")
_PRIVATE_MOD_RE = re.compile(r"\bprivate\b")


def scan_public_decl_names(raw_src: str, lemma_mod: Any) -> list[tuple[str, int]]:
    """Return `[(qualified_name, line_no)]` for every non-private kernel declaration (`def`,
    `abbrev`, `theorem`, `lemma`, `structure`, `inductive`, `class`, `opaque`) in `raw_src`.

    Tracks `namespace A.B`, `section [A.B]`, `mutual`, bare `end` (which closes only unnamed
    `section` / `mutual` blocks and never pops enclosing `namespace` segments), and named
    `end A.B` segments accurately. Note that `protected def bar` inside `namespace Foo` still
    elaborates to kernel constant `Foo.bar`, so it is intentionally included in collision checks.
    """
    clean = lemma_mod.blank_comments(raw_src)
    events: list[tuple[Any, ...]] = [
        (m.start(), "scope", m.group(1), m.group(2) or "")
        for m in _SCOPE_SCAN_RE.finditer(clean)
    ]
    events += [(m.start(), "decl", m) for m in _DECL_SCAN_RE.finditer(clean)]
    events.sort(key=lambda e: e[0])
    stack: list[tuple[str, str]] = []
    out: list[tuple[str, int]] = []
    line_starts = [0] + [i + 1 for i, c in enumerate(clean) if c == "\n"]

    for ev in events:
        if ev[1] == "scope":
            kw, arg = ev[2], ev[3]
            if kw == "namespace" and arg:
                for seg in arg.split("."):
                    stack.append(("ns", seg))
            elif kw == "section":
                if arg:
                    for seg in arg.split("."):
                        stack.append(("sec", seg))
                else:
                    stack.append(("sec", ""))
            elif kw == "mutual":
                stack.append(("mutual", ""))
            elif kw == "end":
                if not arg:
                    if stack and stack[-1][0] in ("sec", "mutual") and stack[-1][1] == "":
                        stack.pop()
                else:
                    for seg in reversed(arg.split(".")):
                        if stack and stack[-1][1] == seg:
                            stack.pop()
            continue
        m = ev[2]
        mods, kind, name = m.group(1), m.group(2), m.group(3)
        mods_no_attrs = _ATTR_STRIP_RE.sub(" ", mods)
        if _PRIVATE_MOD_RE.search(mods_no_attrs) or kind == "instance":
            continue
        if name.startswith("_root_."):
            full = name[len("_root_."):]
        else:
            full = ".".join([a for k, a in stack if k == "ns"] + [name])
        line_no = 1 + sum(1 for ls in line_starts[1:] if ls <= m.start())
        out.append((full, line_no))
    return out


def _load_all_catalog_paths(root: Path) -> set[str]:
    paths: set[str] = set()
    mono = root / "docs" / "tool_catalog.json"
    if mono.is_file():
        try:
            data = json.loads(mono.read_text(encoding="utf-8"))
            for e in data.get("entries", []):
                if isinstance(e, dict) and isinstance(e.get("path"), str):
                    paths.add(e["path"].replace("\\", "/").strip())
        except (OSError, json.JSONDecodeError):
            pass
    shard_dir = root / "docs" / "catalog.d"
    if shard_dir.is_dir():
        for sp in sorted(shard_dir.glob("*.json")):
            try:
                obj = json.loads(sp.read_text(encoding="utf-8"))
                if isinstance(obj, dict) and isinstance(obj.get("path"), str):
                    paths.add(obj["path"].replace("\\", "/").strip())
            except (OSError, json.JSONDecodeError):
                pass
    return paths


RELATED_WARN_MAX = 5  # per-theorem related-results warnings; the rest are counted, all are in the table


def run_gate4_math_quality_and_dedup(
    base_root: Path,
    pr_root: Path,
    changes: list[dict[str, str]],
    near_dup_warn: float = 0.80,
    near_dup_block_ratio: float = 0.60,
) -> dict[str, Any]:
    audit_script = base_root / "scripts" / "audit_statements.py"
    if not audit_script.is_file():
        audit_script = REPO_ROOT / "scripts" / "audit_statements.py"
    lemma_script = base_root / "scripts" / "lemma_index.py"
    if not lemma_script.is_file():
        lemma_script = REPO_ROOT / "scripts" / "lemma_index.py"

    A = _load_module_from(audit_script, "_trusted_audit_statements")
    L = _load_module_from(lemma_script, "_trusted_lemma_index")

    changed_kits = [
        c for c in changes
        if c["status"] in ("A", "M")
        and (
            c["path"].startswith("lean/GoldbachCircleToolkit/")
            or c["path"].startswith("lean/TwistedPrimeSumGRH/")
        )
        and c["path"].endswith(".lean")
    ]
    changed_examples = [
        c for c in changes
        if c["status"] in ("A", "M")
        and (
            c["path"] == "lean/Examples.lean"
            or (c["path"].startswith("lean/Examples/") and c["path"].endswith(".lean"))
        )
    ]
    if not changed_kits and not changed_examples:
        return {
            "gate": "G4_MATH_QUALITY_AND_DEDUP",
            "status": "PASS",
            "checked_modules": 0,
            "problems": [],
            "warnings": [],
            "near_duplicates": [],
            "substance_metrics": {},
        }

    problems: list[str] = []
    warnings: list[str] = []
    near_duplicates: list[dict[str, Any]] = []
    substance_metrics: dict[str, Any] = {}

    # Cross-module exported declaration collision check (#162): index all non-private
    # declarations across `GoldbachCircleToolkit/*.lean`, `TwistedPrimeSumGRH/*.lean`,
    # `Examples.lean`, and `Examples/*.lean` in `pr_root`, checking changed files against
    # both unchanged files and other files changed in the same PR.
    changed_collision_items = changed_kits + changed_examples
    changed_collision_set = {c["path"] for c in changed_collision_items}
    all_collision_files: list[Path] = []
    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH", "lean/Examples"):
        sdir = pr_root / sub
        if sdir.is_dir():
            all_collision_files.extend(sorted(sdir.glob("*.lean")))
    if (pr_root / "lean" / "Examples.lean").is_file():
        all_collision_files.append(pr_root / "lean" / "Examples.lean")

    existing_decl_owners: dict[str, tuple[str, int]] = {}
    for lf in all_collision_files:
        rel_lf = lf.relative_to(pr_root).as_posix()
        if rel_lf in changed_collision_set:
            continue
        for qname, lno in scan_public_decl_names(lf.read_text(encoding="utf-8", errors="replace"), L):
            existing_decl_owners.setdefault(qname, (rel_lf, lno))

    for item in changed_collision_items:
        rel_c = item["path"]
        raw_c = (pr_root / rel_c).read_text(encoding="utf-8", errors="replace")
        for qname, lno in scan_public_decl_names(raw_c, L):
            if qname in existing_decl_owners and existing_decl_owners[qname][0] != rel_c:
                prev_rel, prev_lno = existing_decl_owners[qname]
                problems.append(
                    f"[CROSS_MODULE_NAME_COLLISION] {rel_c}:{lno} declares `{qname}`, colliding with {prev_rel}:{prev_lno} (#162)"
                )
            else:
                existing_decl_owners[qname] = (rel_c, lno)

    if not changed_kits:
        return {
            "gate": "G4_MATH_QUALITY_AND_DEDUP",
            "status": "PASS" if not problems else "FAIL",
            "checked_modules": len(changed_examples),
            "problems": problems,
            "warnings": warnings,
            "near_duplicates": near_duplicates,
            "substance_metrics": substance_metrics,
        }

    # 1. Index existing public theorems in `base_root` (excluding modules modified/deleted in this PR
    #    when comparing cross-module duplicates, while retaining base declarations of other modules).
    changed_rel_set = {
        c["path"] for c in changes
        if c["path"].startswith(("lean/GoldbachCircleToolkit/", "lean/TwistedPrimeSumGRH/"))
        and c["path"].endswith(".lean")
    }
    base_corpus: list[dict[str, Any]] = []
    df_counter: Counter[str] = Counter()

    for sub in ("lean/GoldbachCircleToolkit", "lean/TwistedPrimeSumGRH"):
        bdir = base_root / sub
        if not bdir.is_dir():
            continue
        for lf in sorted(bdir.glob("*.lean")):
            rel = lf.relative_to(base_root).as_posix()
            if rel in changed_rel_set:
                continue
            mod_name = ".".join(lf.relative_to(base_root / "lean").with_suffix("").parts)
            raw = lf.read_text(encoding="utf-8", errors="replace")
            decls, _ = L.scan_module(mod_name, raw)
            for d in decls:
                if d["private"]:
                    continue
                canon = alpha_canonical_type(d["statement"], L)
                feats = jev_feature_counter(canon)
                for fk in feats:
                    df_counter[fk] += 1
                base_corpus.append(
                    {
                        "module": mod_name,
                        "path": rel,
                        "name": d["name"],
                        "line": d["line"],
                        "canon": canon,
                        "feats": feats,
                    }
                )

    total_docs = max(len(base_corpus), 1)
    idf = {fk: math.log(1.0 + total_docs / (1.0 + df)) for fk, df in df_counter.items()}
    exact_index: dict[str, dict[str, Any]] = {}
    for entry in base_corpus:
        if len(entry["canon"]) >= 12:
            exact_index.setdefault(entry["canon"], entry)

    # Collect Examples imports & tokens in `pr_root` for worked-example coverage check
    tok_re = re.compile(r"[A-Za-z_][\w']*")
    examples_imports: set[str] = set()
    examples_tokens: set[str] = set()
    ex_files: list[Path] = []
    if (pr_root / "lean" / "Examples.lean").is_file():
        ex_files.append(pr_root / "lean" / "Examples.lean")
    if (pr_root / "lean" / "Examples").is_dir():
        ex_files.extend(sorted((pr_root / "lean" / "Examples").glob("*.lean")))
    for ef in ex_files:
        clean_ex = A.strip_comments(ef.read_text(encoding="utf-8", errors="replace"))
        examples_imports.update(L.IMPORT.findall(clean_ex))
        examples_tokens.update(tok_re.findall(clean_ex))

    catalog_paths = _load_all_catalog_paths(pr_root)

    # 2. Inspect each added/modified kit in `pr_root`
    for item in changed_kits:
        rel = item["path"]
        status = item["status"]
        fpath = pr_root / rel
        mod_name = ".".join(fpath.relative_to(pr_root / "lean").with_suffix("").parts)
        raw = fpath.read_text(encoding="utf-8", errors="replace")

        decls, local_defs = L.scan_module(mod_name, raw)
        pub_decls = [d for d in decls if not d["private"]]

        if not pub_decls:
            problems.append(f"[EMPTY_MODULE] {rel}: declares zero public theorems/lemmas")
            continue

        # Check worked-example & catalog registration on newly added pure-Mathlib kits
        if status == "A" and rel.startswith("lean/GoldbachCircleToolkit/"):
            if rel not in catalog_paths:
                problems.append(
                    f"[UNREGISTERED_MODULE] {rel}: newly added module must have a catalog shard in docs/catalog.d/"
                )
            if mod_name not in examples_imports:
                problems.append(
                    f"[MISSING_WORKED_EXAMPLE] {rel}: newly added module `{mod_name}` is not imported in lean/Examples/ or lean/Examples.lean"
                )
            else:
                short_names = {d["name"].split(".")[-1] for d in pub_decls} | set(local_defs)
                if not (short_names & examples_tokens):
                    problems.append(
                        f"[UNUSED_IN_EXAMPLES] {rel}: `{mod_name}` is imported in Examples, but none of its declarations are exercised"
                    )

        unbounded_count = 0
        high_sim_count = 0
        seen_intra_canon: dict[str, str] = {}

        for d in pub_decls:
            d_name = d["name"]
            d_line = d["line"]
            stmt = d["statement"]

            # 2a. Vacuity & junk-value scan
            findings = A.scan_statement(stmt)
            for f in findings:
                rule = f["rule"]
                sev = f["severity"]
                if rule in ("V1", "V2", "J13"):
                    problems.append(
                        f"[VACUOUS_OR_UNSPECIFIED:{rule}] {rel}:{d_line} `{d_name}`: {f['excerpt']}"
                    )
                elif sev == A.HIGH:
                    warnings.append(
                        f"[JUNK_VALUE_HIGH:{rule}] {rel}:{d_line} `{d_name}`: {f['excerpt']}"
                    )

            taut = detect_structural_tautology(stmt, A, L)
            if taut:
                problems.append(f"[{taut}] {rel}:{d_line} `{d_name}` has degenerate/vacuous conclusion")

            # 2b. Unbounded vs finite-range toy check
            if not L.bounded_ranges(stmt):
                unbounded_count += 1

            # 2c. Exact alpha-canonicalized duplicate check (cross-module & intra-module)
            canon = alpha_canonical_type(stmt, L)
            if canon in exact_index:
                prev = exact_index[canon]
                problems.append(
                    f"[EXACT_DUPLICATE_THEOREM] {rel}:{d_line} `{d_name}` has the exact same alpha-normalized statement as `{prev['name']}` in {prev['path']}:{prev['line']}"
                )
                continue
            if len(canon) >= 12 and canon in seen_intra_canon:
                problems.append(
                    f"[INTRA_MODULE_DUPLICATE] {rel}:{d_line} `{d_name}` duplicates `{seen_intra_canon[canon]}` in the same file"
                )
                continue
            seen_intra_canon[canon] = d_name

            # 2d. JEV fast non-LLM near-duplicate similarity check
            feats = jev_feature_counter(canon)
            best_score = 0.0
            best_match: dict[str, Any] | None = None
            for cand in base_corpus:
                sim = weighted_cosine(feats, cand["feats"], idf)
                if sim > best_score:
                    best_score = sim
                    best_match = cand
            if best_match is not None and best_score >= near_dup_warn:
                near_duplicates.append(
                    {
                        "new_path": rel,
                        "new_theorem": d_name,
                        "new_line": d_line,
                        "existing_path": best_match["path"],
                        "existing_theorem": best_match["name"],
                        "similarity": round(best_score, 4),
                    }
                )
                warnings.append(
                    f"[JEV_NEAR_DUPLICATE:{best_score:.2f}] {rel}:{d_line} `{d_name}` closely resembles `{best_match['name']}` ({best_match['path']})"
                )
                if best_score >= 0.92:
                    high_sim_count += 1

        # 2e. Proof-body vacuous closure check (`P1` + junk-value proof lemmas)
        for ph in A.scan_proof(raw, refutation=False):
            if ph["rule"] == "P1":
                problems.append(
                    f"[VACUOUS_PROOF_CLOSURE:P1] {rel}:{ph['line']} `{ph['lemma']}`: {ph['excerpt']}"
                )
            elif ph["kind"] == "review":
                warnings.append(
                    f"[PROOF_JUNK_LEMMA:{ph['rule']}] {rel}:{ph['line']} uses `{ph['lemma']}`"
                )

        if status == "A" and unbounded_count == 0:
            problems.append(
                f"[TOY_ONLY_MODULE] {rel}: all {len(pub_decls)} public theorems are finite-constant-range checks; reusable toolkit modules require at least one general unbounded theorem"
            )

        clone_ratio = high_sim_count / len(pub_decls) if pub_decls else 0.0
        if status == "A" and len(pub_decls) >= 2 and clone_ratio >= near_dup_block_ratio:
            problems.append(
                f"[REDUNDANT_MODULE_CLONE] {rel}: {high_sim_count}/{len(pub_decls)} public theorems have >=0.92 JEV similarity to existing toolkit theorems"
            )

        substance_metrics[rel] = {
            "public_theorems": len(pub_decls),
            "unbounded_theorems": unbounded_count,
            "local_definitions": len(local_defs),
            "high_similarity_theorems": high_sim_count,
        }

    # 3. Advisory related-results report (never blocks): for each new or changed public
    #    theorem, the closest existing theorems by concept overlap and statement shape
    #    (`lemma_index.duplicate_check`); flagged pairs go to G5 for a Lean confirmation.
    related_report: list[dict[str, Any]] = []
    related_pairs: list[dict[str, Any]] = []
    if hasattr(L, "duplicate_check"):
        try:
            related_report = L.duplicate_check(base_root, pr_root, [c["path"] for c in changed_kits])
            related_pairs = L.confirmation_pairs(related_report)
        except Exception as exc:  # an advisory check must not take the gate down
            warnings.append(f"[RELATED_CHECK_ERROR] {type(exc).__name__}: {exc}")
        flagged = sorted((r for r in related_report if r["flagged"]), key=lambda r: -r["hits"][0]["score"])
        for rec in flagged[:RELATED_WARN_MAX]:
            top = rec["hits"][0]
            warnings.append(
                f"[RELATED_EXISTING:{top['score']:.2f}] {rec['path']}:{rec['line']} `{rec['name']}` "
                f"may restate `{top['name']}` ({top['module']}:{top['line']}); see the related-results table"
            )
        if len(flagged) > RELATED_WARN_MAX:
            warnings.append(
                f"[RELATED_EXISTING] {len(flagged) - RELATED_WARN_MAX} more of {len(related_report)} new theorems "
                "have a close existing theorem; see the related-results table"
            )

    return {
        "gate": "G4_MATH_QUALITY_AND_DEDUP",
        "status": "PASS" if not problems else "FAIL",
        "checked_modules": len(changed_kits),
        "problems": problems,
        "warnings": warnings,
        "near_duplicates": near_duplicates,
        "substance_metrics": substance_metrics,
        "related_report": related_report,
        "related_pairs": related_pairs,
    }


# ---------------------------------------------------------------------------
# Gate 5: Incremental Topological Pure-Kernel Lean 4 + `leanchecker -v` Replay
# ---------------------------------------------------------------------------

def compute_lean_build_plan(
    lean_root: Path,
    changed_lean_rels: set[str],
    verify_mod: Any,
) -> tuple[list[tuple[str, Path]], set[str]]:
    """Return `(ordered_compile_plan, target_modules_to_audit)`.

    `target_modules_to_audit` = changed modules + all transitive dependents.
    `ordered_compile_plan` = all transitive toolkit ancestors of `target_modules_to_audit`
    + `target_modules_to_audit`, in topological order so every `.olean` dependency exists.
    """
    ordered = verify_mod.discover_ordered_modules(lean_root)
    mod_to_path = {m: p for m, p in ordered}
    import_re = re.compile(
        r"^\s*(?:public\s+|meta\s+)*import\s+((?:GoldbachCircleToolkit|Examples)(?:\.[A-Za-z0-9_']+)?)\b"
    )

    deps: dict[str, set[str]] = {m: set() for m, _ in ordered}
    rev_deps: dict[str, set[str]] = {m: set() for m, _ in ordered}

    for mod_name, src in ordered:
        for line in src.read_text(encoding="utf-8", errors="replace").splitlines():
            m = import_re.match(line)
            if m:
                dep = m.group(1)
                if dep in mod_to_path and dep != mod_name:
                    deps[mod_name].add(dep)
                    rev_deps[dep].add(mod_name)

    direct_targets: set[str] = set()
    for mod_name, src in ordered:
        rel = "lean/" + src.relative_to(lean_root).as_posix()
        if rel in changed_lean_rels:
            direct_targets.add(mod_name)

    if not direct_targets:
        return [], set()

    # Forward closure: all modules depending on `direct_targets`
    targets = set(direct_targets)
    queue = list(direct_targets)
    while queue:
        cur = queue.pop()
        for nxt in rev_deps.get(cur, ()):
            if nxt not in targets:
                targets.add(nxt)
                queue.append(nxt)

    # Backward closure: all toolkit ancestors required to compile `targets`
    compile_set = set(targets)
    bqueue = list(targets)
    while bqueue:
        cur = bqueue.pop()
        for anc in deps.get(cur, ()):
            if anc not in compile_set:
                compile_set.add(anc)
                bqueue.append(anc)

    plan = [(m, p) for m, p in ordered if m in compile_set]
    return plan, targets


RELATED_COMPILE_BUDGET_S = 300  # extra base modules compiled for the related-results confirmation
RELATED_CONFIRM_TIMEOUT_S = 300
# The confirmation only uses what is left of G5's first 15 minutes (the job times out at 25),
# and starts only if at least RELATED_MIN_CONFIRM_S of that is left.
RELATED_GATE5_DEADLINE_S = 900
RELATED_MIN_CONFIRM_S = 60


def _confirm_related_pairs(
    pairs: list[dict[str, Any]],
    ordered: list[tuple[str, Path]],
    lean_root: Path,
    build_dir: Path,
    compiled: list[str],
    lean_exe: str,
    lean_project: Path,
    run_env: dict[str, str],
    deadline: float | None = None,
) -> dict[str, Any]:
    """Advisory, never a problem: try to prove each flagged new theorem from its closest
    existing theorem (`lemma_index.lean_confirmation_source`). The base modules a pair
    needs that G5 did not compile are compiled first, within RELATED_COMPILE_BUDGET_S.
    Nothing runs past `deadline` (a `time.perf_counter()` value)."""
    t0 = time.perf_counter()
    if deadline is None:
        deadline = t0 + RELATED_COMPILE_BUDGET_S + RELATED_CONFIRM_TIMEOUT_S
    if deadline - t0 < RELATED_MIN_CONFIRM_S:
        return {"status": "SKIPPED", "elapsed_seconds": 0.0, "results": [],
                "notes": [f"less than {RELATED_MIN_CONFIRM_S}s of the G5 time budget left"]}
    compile_end = min(t0 + RELATED_COMPILE_BUDGET_S, deadline - RELATED_MIN_CONFIRM_S)
    L = _load_module_from(SCRIPT_DIR / "lemma_index.py", "_gate5_lemma_index")
    mod_to_path = dict(ordered)
    import_re = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+(GoldbachCircleToolkit(?:\.[A-Za-z0-9_']+)?)\b")
    deps: dict[str, set[str]] = {}
    for mod_name, src in ordered:
        deps[mod_name] = {
            m.group(1)
            for line in src.read_text(encoding="utf-8", errors="replace").splitlines()
            if (m := import_re.match(line)) and m.group(1) in mod_to_path
        }
    have = set(compiled)
    usable: list[dict[str, Any]] = []
    notes: list[str] = []
    for pair in pairs:
        need: set[str] = set()
        todo = [pair["new_module"], pair["old_module"]]
        while todo:
            cur = todo.pop()
            if cur not in need:
                need.add(cur)
                todo.extend(deps.get(cur, ()))
        if not need <= set(mod_to_path):
            notes.append(f"{pair['new']}: module not in the compile plan")
            continue
        ok = True
        for mod_name, src in ordered:
            if mod_name not in need or mod_name in have:
                continue
            remaining = compile_end - time.perf_counter()
            if remaining <= 5:
                notes.append(f"{pair['new']}: compile budget used up")
                ok = False
                break
            out_olean = build_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            try:
                res = subprocess.run(
                    [lean_exe, "-R", str(lean_root), "-o", str(out_olean), str(src)],
                    cwd=lean_project, env=run_env, capture_output=True, text=True,
                    encoding="utf-8", errors="replace", timeout=remaining,
                )
            except subprocess.TimeoutExpired:
                notes.append(f"{pair['new']}: compiling {mod_name} exceeded the budget")
                ok = False
                break
            if res.returncode != 0:
                notes.append(f"{pair['new']}: {mod_name} did not compile")
                ok = False
                break
            have.add(mod_name)
        if ok:
            usable.append(pair)
    results: list[Any] = []
    confirm_timeout = min(RELATED_CONFIRM_TIMEOUT_S, deadline - time.perf_counter())
    if usable and confirm_timeout < 10:
        notes.append("no time left for the confirmation file")
        usable = []
    if usable:
        src_text, layout = L.lean_confirmation_source(usable)
        confirm_file = build_dir / "_RelatedConfirm.lean"
        confirm_file.write_text(src_text, encoding="utf-8", newline="\n")
        try:
            out: Any = subprocess.run(
                [lean_exe, "--json", str(confirm_file)],
                cwd=lean_project, env=run_env, capture_output=True, text=True,
                encoding="utf-8", errors="replace", timeout=confirm_timeout,
            ).stdout
        except subprocess.TimeoutExpired as exc:
            # keep what Lean printed before the cut: blocks are only counted with their marker
            notes.append(f"confirmation file exceeded {round(confirm_timeout)}s; partial output used")
            out = exc.stdout or ""
        if isinstance(out, bytes):
            out = out.decode("utf-8", errors="replace")
        messages = []
        for line in out.splitlines():
            try:
                msg = json.loads(line)
            except ValueError:
                continue
            if isinstance(msg, dict):
                messages.append(msg)
        results = L.parse_confirmation(messages, layout, len(usable))
    return {
        "status": "DONE" if usable else "SKIPPED",
        "elapsed_seconds": round(time.perf_counter() - t0, 2),
        "results": [dict(p, result=r) for p, r in zip(usable, results)],
        "notes": notes,
    }


def _compute_module_ancestors(plan: list[tuple[str, Path]]) -> dict[str, set[str]]:
    """Return `{mod_name: transitive_ancestor_modules_in_plan}` from `import` headers."""
    import_re = re.compile(
        r"^\s*(?:public\s+|meta\s+)*import\s+((?:GoldbachCircleToolkit|Examples)(?:\.[A-Za-z0-9_']+)?)\b"
    )
    plan_mods = {m for m, _ in plan}
    direct_deps: dict[str, set[str]] = {m: set() for m, _ in plan}
    for mod_name, src in plan:
        in_block = 0
        for raw_line in src.read_text(encoding="utf-8", errors="replace").splitlines():
            if in_block > 0:
                in_block += raw_line.count("/-") - raw_line.count("-/")
                if in_block < 0:
                    in_block = 0
                continue
            stripped = raw_line.lstrip()
            if stripped.startswith("/-"):
                in_block += raw_line.count("/-") - raw_line.count("-/")
                if in_block < 0:
                    in_block = 0
                continue
            if not stripped or stripped.startswith("--"):
                continue
            m = import_re.match(raw_line)
            if m:
                dep = m.group(1)
                if dep in plan_mods and dep != mod_name:
                    direct_deps[mod_name].add(dep)

    ancestors: dict[str, set[str]] = {}
    for mod_name in plan_mods:
        seen: set[str] = set()
        stack = list(direct_deps[mod_name])
        while stack:
            cur = stack.pop()
            if cur not in seen:
                seen.add(cur)
                stack.extend(direct_deps.get(cur, ()))
        ancestors[mod_name] = seen
    return ancestors


def _stage_olean_closure(build_dir: Path, iso_dir: Path, keep_mods: set[str]) -> None:
    """Stage only the `.olean` files for `keep_mods` into `iso_dir` (hardlink or copy)."""
    iso_dir.mkdir(parents=True, exist_ok=True)
    for m in sorted(keep_mods):
        rel_olean = Path(*m.split(".")).with_suffix(".olean")
        src_olean = build_dir / rel_olean
        if not src_olean.is_file():
            continue
        dst_olean = iso_dir / rel_olean
        dst_olean.parent.mkdir(parents=True, exist_ok=True)
        if dst_olean.exists():
            continue
        try:
            os.link(src_olean, dst_olean)
        except OSError:
            shutil.copy2(src_olean, dst_olean)


def run_gate5_lean_kernel_replay(
    pr_root: Path,
    changes: list[dict[str, str]],
    lean_project: Path | None,
    elan_home: Path | None = None,
    strict_warnings: bool = True,
    related_pairs: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    changed_lean_rels = {
        c["path"]
        for c in changes
        if c["status"] in ("A", "M")
        and (
            (c["path"].startswith("lean/GoldbachCircleToolkit/") and c["path"].endswith(".lean"))
            or (c["path"].startswith("lean/Examples/") and c["path"].endswith(".lean"))
            or c["path"] == "lean/Examples.lean"
        )
    }
    if not changed_lean_rels:
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "NOT_APPLICABLE",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [],
            "warnings": [],
        }

    if lean_project is None:
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "SKIPPED",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [],
            "warnings": ["Lean project not supplied; kernel replay deferred to CI lean-kernel-gate"],
        }

    lean_project = lean_project.resolve()
    tc_file = lean_project / "lean-toolchain"
    if not tc_file.is_file():
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "FAIL",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [f"lean-toolchain not found in {lean_project}"],
            "warnings": [],
        }

    verify_mod = _load_module_from(REPO_ROOT / "verify.py", "_gate5_verify")
    lean_root = (pr_root / "lean").resolve()
    ordered = verify_mod.discover_ordered_modules(lean_root)
    discovered_rels = {"lean/" + p.relative_to(lean_root).as_posix() for _, p in ordered}
    missing_rels = sorted(changed_lean_rels - discovered_rels)
    if missing_rels:
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "FAIL",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [
                f"[UNTRACKED_LEAN_TARGET] {r}: not discovered by verify.discover_ordered_modules"
                for r in missing_rels
            ],
            "warnings": [],
        }
    plan, target_mods = compute_lean_build_plan(lean_root, changed_lean_rels, verify_mod)
    if not plan:
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "FAIL",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": ["[EMPTY_BUILD_PLAN] changed Lean modules produced an empty build plan"],
            "warnings": [],
        }

    toolchain = tc_file.read_text(encoding="utf-8").strip()
    tc_dir_name = toolchain.replace("/", "--").replace(":", "---")
    resolved_elan = elan_home or Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
    tc_bin = resolved_elan / "toolchains" / tc_dir_name / "bin"
    ext = ".exe" if os.name == "nt" else ""

    lean_exe = str(tc_bin / f"lean{ext}") if (tc_bin / f"lean{ext}").is_file() else shutil.which("lean") or "lean"
    lake_exe = str(tc_bin / f"lake{ext}") if (tc_bin / f"lake{ext}").is_file() else shutil.which("lake") or "lake"
    leanchecker_exe = (
        str(tc_bin / f"leanchecker{ext}")
        if (tc_bin / f"leanchecker{ext}").is_file()
        else shutil.which("leanchecker") or "leanchecker"
    )

    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = toolchain
    if resolved_elan.is_dir():
        env["ELAN_HOME"] = str(resolved_elan)
        env["PATH"] = str(resolved_elan / "bin") + os.pathsep + env.get("PATH", "")

    try:
        base_lean_path = subprocess.check_output(
            [lake_exe, "env", sys.executable, "-c", "import os; print(os.environ.get('LEAN_PATH', ''))"],
            cwd=lean_project,
            env=env,
            text=True,
            encoding="utf-8",
            errors="replace",
        ).strip()
    except subprocess.CalledProcessError as exc:
        return {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "FAIL",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [f"lake env failed in {lean_project} (exit {exc.returncode})"],
            "warnings": [],
        }

    problems: list[str] = []
    warnings: list[str] = []
    compiled_mods: list[str] = []
    total_verified_consts = 0
    t0 = time.perf_counter()

    with tempfile.TemporaryDirectory(prefix="gate-lean-") as td:
        build_dir = Path(td)
        (build_dir / "GoldbachCircleToolkit").mkdir(parents=True, exist_ok=True)
        (build_dir / "Examples").mkdir(parents=True, exist_ok=True)
        run_env = dict(env, LEAN_PATH=str(build_dir) + os.pathsep + base_lean_path)

        for mod_name, src in plan:
            out_olean = build_dir.joinpath(*mod_name.split(".")).with_suffix(".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            rel_src = "lean/" + src.relative_to(lean_root).as_posix()
            try:
                res = subprocess.run(
                    [lean_exe, "--json", "-R", str(lean_root), "-o", str(out_olean), str(src)],
                    cwd=lean_project,
                    env=run_env,
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                    timeout=900,
                )
            except subprocess.TimeoutExpired:
                problems.append(f"[LEAN_COMPILE_TIMEOUT] {mod_name}: timed out after 900s")
                break
            diag_warnings: list[str] = []
            diag_errors: list[str] = []
            for line in res.stdout.splitlines():
                try:
                    msg = json.loads(line)
                except ValueError:
                    continue
                if not isinstance(msg, dict):
                    continue
                sev = msg.get("severity")
                pos = msg.get("pos") or {}
                loc = f"{rel_src}:{pos.get('line', '?')}:{pos.get('column', '?')}"
                data = str(msg.get("data", "")).strip()
                if sev == "error":
                    diag_errors.append(f"{loc}: {data}")
                elif sev == "warning":
                    diag_warnings.append(f"{loc}: {data}")

            if res.returncode != 0:
                detail = "; ".join(diag_errors[:4]) or (res.stderr or res.stdout).strip()[-300:]
                oom_hint = " (likely OOM / SIGKILL)" if res.returncode in (-9, 137) else ""
                problems.append(f"[LEAN_COMPILE_FAIL] {mod_name} (exit={res.returncode}{oom_hint}): {detail}")
                break

            if diag_warnings and rel_src in changed_lean_rels:
                if strict_warnings:
                    for w in diag_warnings[:5]:
                        problems.append(f"[LEAN_COMPILER_WARNING] {w}")
                else:
                    warnings.extend(diag_warnings[:5])

            compiled_mods.append(mod_name)

        # Order PR-direct modules and drop-in demos BEFORE shared legacy monolith `Examples`
        # so PR modules are always audited and kernel-replayed first.
        audited_mods = sorted(
            (m for m in compiled_mods if m in target_mods),
            key=lambda m: (m == "Examples", m),
        )
        replayed_ok: list[str] = []

        # Pure-kernel `importModules (trustLevel := 0) (loadExts := false)` + `collectAxioms`
        # Run per module to bound peak memory and avoid 300s timeouts on multi-module PRs.
        # Candidate elaborators NEVER run during this check!
        if not problems and audited_mods:
            inspector = build_dir / "_PureKernelAxiomGate.lean"
            for mod_name in audited_mods:
                inspector.write_text(
                    "import Lean\n"
                    "open Lean in\n"
                    "#eval show IO Unit from do\n"
                    f"  let env ← importModules #[{{ module := `{mod_name} }}] {{}} (trustLevel := 0) (loadExts := false)\n"
                    '  let allowed : List String := ["propext", "Classical.choice", "Quot.sound"]\n'
                    f'  let target : String := "{mod_name}"\n'
                    "  let mut totalConsts := 0\n"
                    "  for idx in [:env.header.moduleNames.size] do\n"
                    "    let mName := env.header.moduleNames[idx]!.toString\n"
                    "    if mName == target then\n"
                    "      let cNames := env.header.moduleData[idx]!.constNames\n"
                    "      if cNames.isEmpty then\n"
                    '        throw <| IO.userError s!"EMPTY_COMPILED_MODULE:{mName}"\n'
                    "      for name in cNames do\n"
                    '        let (axs, _) ← Core.CoreM.toIO (Lean.collectAxioms name) { fileName := "<gate>", fileMap := default } { env := env }\n'
                    "        let bad := axs.toList.map toString |>.filter (fun a => !allowed.contains a)\n"
                    "        if !bad.isEmpty then\n"
                    '          throw <| IO.userError s!"DISALLOWED_AXIOMS:{mName}:{name}:{bad}"\n'
                    "        totalConsts := totalConsts + 1\n"
                    '  IO.println s!"PURE_KERNEL_VERIFIED_CONSTS={totalConsts}"\n',
                    encoding="utf-8",
                    newline="\n",
                )
                try:
                    a_res = subprocess.run(
                        [lean_exe, str(inspector)],
                        cwd=lean_project,
                        env=run_env,
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        timeout=300,
                    )
                except subprocess.TimeoutExpired:
                    problems.append(f"[PURE_KERNEL_AXIOM_AUDIT_TIMEOUT] {mod_name}: timed out after 300s")
                    continue
                if a_res.returncode != 0:
                    tail = (a_res.stderr or a_res.stdout).strip()[-320:]
                    oom_hint = " (likely OOM / SIGKILL)" if a_res.returncode in (-9, 137) else ""
                    problems.append(
                        f"[PURE_KERNEL_AXIOM_AUDIT_FAIL] {mod_name} (exit={a_res.returncode}{oom_hint}): {tail}"
                    )
                else:
                    m_cnt = re.search(r"^PURE_KERNEL_VERIFIED_CONSTS=(\d+)\s*$", a_res.stdout, re.M)
                    if not m_cnt:
                        problems.append(f"[PURE_KERNEL_AXIOM_AUDIT_FAIL] {mod_name}: missing constant count marker")
                    else:
                        total_verified_consts += int(m_cnt.group(1))

        # Independent `leanchecker -v` fresh C++ kernel replay on every audited module
        # (PR modules run before legacy `Examples`; do not break early so every PR module gets a receipt).
        # Note: `leanchecker -v <mod_name>` matches modules by `Name.isPrefixOf` across `LEAN_PATH`,
        # so if `build_dir` also holds unimported `<mod_name>.*` child `.olean`s (e.g. `Examples/*.olean`
        # alongside `Examples.olean`), stage only `mod_name` + its transitive ancestors into an isolated
        # `LEAN_PATH` directory so `leanchecker -v Examples` does not replay every `Examples/*` shard!
        if not problems and audited_mods:
            ancestors_map = _compute_module_ancestors(plan)
            compiled_set = set(compiled_mods)
            for mod_name in audited_mods:
                req_mods = ({mod_name} | ancestors_map.get(mod_name, set())) & compiled_set
                prefix_sub_dir = build_dir.joinpath(*mod_name.split("."))
                has_prefix_collision = any(
                    other.startswith(mod_name + ".") and other not in req_mods
                    for other in compiled_mods
                ) or (
                    prefix_sub_dir.is_dir()
                    and any(
                        p.is_file()
                        and ".".join(p.relative_to(build_dir).with_suffix("").parts) not in req_mods
                        for p in prefix_sub_dir.rglob("*.olean")
                    )
                )
                lc_env = run_env
                if has_prefix_collision:
                    iso_dir = build_dir / f"_lc_iso_{mod_name.replace('.', '_')}"
                    _stage_olean_closure(build_dir, iso_dir, req_mods)
                    lc_env = dict(env, LEAN_PATH=str(iso_dir) + os.pathsep + base_lean_path)
                try:
                    lc_res = subprocess.run(
                        [leanchecker_exe, "-v", mod_name],
                        cwd=lean_project,
                        env=lc_env,
                        capture_output=True,
                        text=True,
                        encoding="utf-8",
                        errors="replace",
                        timeout=600,
                    )
                except subprocess.TimeoutExpired:
                    problems.append(f"[LEANCHECKER_REPLAY_TIMEOUT] {mod_name}: timed out after 600s")
                    continue
                if lc_res.returncode != 0:
                    tail = (lc_res.stderr or lc_res.stdout).strip()[-300:]
                    oom_hint = " (likely OOM / SIGKILL)" if lc_res.returncode in (-9, 137) else ""
                    problems.append(
                        f"[LEANCHECKER_REPLAY_FAIL] {mod_name} (exit={lc_res.returncode}{oom_hint}): {tail}"
                    )
                else:
                    replayed_ok.append(mod_name)

        # Advisory related-results confirmation (G4 pairs), reusing this build directory.
        related_confirmation: dict[str, Any] = {"status": "NOT_APPLICABLE", "results": [], "notes": []}
        if related_pairs and not problems:
            try:
                related_confirmation = _confirm_related_pairs(
                    related_pairs, ordered, lean_root, build_dir, compiled_mods,
                    lean_exe, lean_project, run_env, deadline=t0 + RELATED_GATE5_DEADLINE_S,
                )
            except Exception as exc:  # advisory: never turn into a problem
                related_confirmation = {"status": "ERROR", "results": [], "notes": [f"{type(exc).__name__}: {exc}"]}
            for item in related_confirmation["results"]:
                if item.get("result"):
                    warnings.append(
                        f"[LEAN_CONFIRMED_RESTATEMENT] `{item['new']}` follows from `{item['old']}` "
                        f"by `{item['result']['attempt']}`"
                    )

    elapsed_s = round(time.perf_counter() - t0, 2)
    return {
        "gate": "G5_LEAN_KERNEL_REPLAY",
        "status": "PASS" if not problems else "FAIL",
        "elapsed_seconds": elapsed_s,
        "compiled_modules": compiled_mods,
        "audited_modules": replayed_ok,
        "verified_constants": total_verified_consts,
        "problems": problems,
        "warnings": warnings,
        "related_confirmation": related_confirmation,
    }


# ---------------------------------------------------------------------------
# Gate 6: Git Merge-Tree Cleanliness Check
# ---------------------------------------------------------------------------

def run_gate6_merge_clean(repo_git_dir: Path | None, base_ref: str | None, pr_ref: str | None) -> dict[str, Any]:
    if not repo_git_dir or not base_ref or not pr_ref:
        return {
            "gate": "G6_MERGE_CLEAN",
            "status": "NOT_APPLICABLE",
            "problems": [],
            "conflicting_files": [],
        }
    res = subprocess.run(
        ["git", "-C", str(repo_git_dir), "-c", "core.quotepath=false", "merge-tree", "--write-tree", base_ref, pr_ref],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if res.returncode == 0:
        return {
            "gate": "G6_MERGE_CLEAN",
            "status": "PASS",
            "problems": [],
            "conflicting_files": [],
        }
    if res.returncode == 1:
        conflicts: list[str] = []
        for line in res.stdout.splitlines():
            if line.startswith("CONFLICT "):
                conflicts.append(line.strip())
        return {
            "gate": "G6_MERGE_CLEAN",
            "status": "FAIL",
            "problems": [f"PR conflicts with {base_ref}: {len(conflicts) or 1} conflict(s)"],
            "conflicting_files": conflicts[:20],
        }
    return {
        "gate": "G6_MERGE_CLEAN",
        "status": "WARN",
        "problems": [],
        "conflicting_files": [],
        "note": f"git merge-tree exited {res.returncode} (requires git >= 2.38)",
    }


# ---------------------------------------------------------------------------
# Unified Evaluation & Zero-Reasoning Verdict Formatter
# ---------------------------------------------------------------------------

def evaluate_pr_trees(
    base_root: Path,
    pr_root: Path,
    *,
    lean_project: Path | None = None,
    elan_home: Path | None = None,
    sandbox_mode: str = "auto",
    skip_tests: bool = False,
    pr_number: int | None = None,
    base_sha: str | None = None,
    pr_sha: str | None = None,
    repo_git_dir: Path | None = None,
) -> dict[str, Any]:
    base_root = base_root.resolve()
    pr_root = pr_root.resolve()
    changes = diff_trees(base_root, pr_root)

    g1 = run_gate1_static_security(base_root, pr_root, changes)
    g2 = run_gate2_lane_triage(changes)
    # Fail-fast RCE defense: never execute candidate Python tests or candidate Lean files if G1 failed
    g1_failed = g1["status"] == "FAIL"
    g3 = run_gate3_governance_and_tests(
        base_root,
        pr_root,
        sandbox_mode=sandbox_mode,
        skip_tests=(skip_tests or g1_failed),
        changes=changes,
    )
    if g1_failed:
        g3.setdefault("warnings", []).append("Candidate unittest execution skipped due to G1_STATIC_SECURITY failure")
    g4 = run_gate4_math_quality_and_dedup(base_root, pr_root, changes)
    if g1_failed:
        g5: dict[str, Any] = {
            "gate": "G5_LEAN_KERNEL_REPLAY",
            "status": "SKIPPED",
            "compiled_modules": [],
            "audited_modules": [],
            "verified_constants": 0,
            "problems": [],
            "warnings": ["Candidate Lean compilation skipped due to G1_STATIC_SECURITY failure"],
        }
    else:
        g5 = run_gate5_lean_kernel_replay(
            pr_root, changes, lean_project=lean_project, elan_home=elan_home,
            related_pairs=g4.get("related_pairs") or None,
        )
    g6 = run_gate6_merge_clean(repo_git_dir, base_sha, pr_sha)
    related_markdown = ""
    if g4.get("related_report"):
        lemma_script = base_root / "scripts" / "lemma_index.py"
        L = _load_module_from(lemma_script if lemma_script.is_file() else SCRIPT_DIR / "lemma_index.py",
                              "_trusted_lemma_index_render")
        if hasattr(L, "render_duplicate_markdown"):
            related_markdown = L.render_duplicate_markdown(
                g4["related_report"], (g5.get("related_confirmation") or {}).get("results"))

    gates = [g1, g2, g3, g4, g5, g6]
    failed_gates = [g["gate"] for g in gates if g["status"] == "FAIL"]
    all_problems: list[str] = []
    all_warnings: list[str] = []
    for g in gates:
        all_problems.extend(g.get("problems", []))
        all_warnings.extend(g.get("warnings", []))

    lane = g2["overall_lane"]
    if failed_gates:
        verdict = VERDICT_BLOCKED
        weak_ok = False
        operator_action = (
            "REJECT / REQUEST_CHANGES: One or more deterministic verification gates failed. "
            "Do NOT merge; return the exact deterministic error list to the author."
        )
    elif lane in (LANE_INFRA, LANE_HANDOFF):
        verdict = VERDICT_ESCALATE
        weak_ok = False
        operator_action = (
            "HOLD / ESCALATE_TO_HUMAN_OWNER: All deterministic gates passed, but this PR touches "
            f"{lane} paths. Weak models / bots MUST NOT auto-merge; assign a human Organization Owner."
        )
    elif g2["touches_lean"] and g5["status"] != "PASS":
        verdict = VERDICT_PENDING_LEAN
        weak_ok = False
        operator_action = (
            "WAIT_FOR_LEAN_KERNEL_CI: Static, governance, and JEV anti-vacuity checks passed, "
            "but SAFE_MATH_SHARD requires G5_LEAN_KERNEL_REPLAY == PASS before weak-model confirmation."
        )
    else:
        verdict = VERDICT_READY
        weak_ok = True
        operator_action = (
            "APPROVE_AND_MERGE_ALLOWED: 100% of applicable deterministic security, governance, "
            "anti-vacuity, deduplication, and pure-kernel Lean checks PASSED on safe shard paths. "
            "Operator or lightweight model may directly click Approve and Merge."
        )

    return {
        "schema": SCHEMA_ID,
        "pr_number": pr_number,
        "base_sha": base_sha,
        "pr_head_sha": pr_sha,
        "changed_files_count": len(changes),
        "lane": lane,
        "final_decision": verdict,
        "weak_model_can_approve_and_merge": weak_ok,
        "required_operator_action": operator_action,
        "failed_gates": failed_gates,
        "problems": all_problems,
        "warnings": all_warnings,
        "gates": {g["gate"]: g for g in gates},
        "related_markdown": related_markdown,
    }


def render_verdict_markdown(report: dict[str, Any]) -> str:
    """Render a zero-ambiguity Markdown card for `$GITHUB_STEP_SUMMARY` and CLI output."""
    decision = report["final_decision"]
    badge = {
        VERDICT_READY: "PASS — READY_TO_CONFIRM_MERGE",
        VERDICT_ESCALATE: "HOLD — ESCALATE_TO_HUMAN_OWNER",
        VERDICT_PENDING_LEAN: "WAIT — PENDING_LEAN_KERNEL_CI",
        VERDICT_BLOCKED: "FAIL — BLOCKED_DETERMINISTIC_FAIL",
    }.get(decision, decision)

    lines = [
        f"## Deterministic PR Auto-Gate Verdict: `{badge}`",
        "",
        "| Field | Value |",
        "| :--- | :--- |",
        f"| `SCHEMA` | `{report['schema']}` |",
        f"| `PR_NUMBER` | `{report['pr_number'] if report['pr_number'] is not None else 'local'}` |",
        f"| `PR_HEAD_SHA` | `{report['pr_head_sha'] or 'working-tree'}` |",
        f"| `LANE` | `{report['lane']}` |",
        f"| `FINAL_DECISION` | **`{decision}`** |",
        f"| `WEAK_MODEL_CAN_APPROVE_AND_MERGE` | **`{str(report['weak_model_can_approve_and_merge']).lower()}`** |",
        "",
        f"> **Operator / Lightweight-Bot Action**: {report['required_operator_action']}",
        "",
        "### Gate Breakdown",
        "",
        "| Gate | Status | Notes |",
        "| :--- | :--- | :--- |",
    ]

    for g_name, g in report["gates"].items():
        st = g["status"]
        note = ""
        if g_name == "G2_LANE_TRIAGE":
            note = f"lane=`{g['overall_lane']}`, files={report['changed_files_count']}"
        elif g_name == "G3_GOVERNANCE_AND_TESTS":
            note = f"sandbox=`{g.get('sandbox_used', 'n/a')}`"
        elif g_name == "G4_MATH_QUALITY_AND_DEDUP":
            note = f"checked_modules={g.get('checked_modules', 0)}, near_dups={len(g.get('near_duplicates', []))}"
        elif g_name == "G5_LEAN_KERNEL_REPLAY":
            if st == "PASS":
                note = (
                    f"compiled={len(g.get('compiled_modules', []))}, "
                    f"audited={len(g.get('audited_modules', []))}, "
                    f"consts={g.get('verified_constants', 0)} ({g.get('elapsed_seconds', 0)}s)"
                )
            else:
                note = "; ".join(g.get("warnings", []))[:100]
        if g.get("problems"):
            note = f"{len(g['problems'])} blocking issue(s)"
        lines.append(f"| `{g_name}` | `{st}` | {note} |")

    if report["problems"]:
        lines += ["", "### Blocking Deterministic Issues (`MUST FIX`)", ""]
        for p in report["problems"]:
            lines.append(f"- {p}")

    if report["warnings"]:
        lines += ["", "### Non-Blocking Warnings & JEV Near-Duplicate Alerts", ""]
        for w in report["warnings"]:
            lines.append(f"- {w}")

    if report.get("related_markdown"):
        lines += ["", report["related_markdown"].rstrip("\n")]

    return "\n".join(lines) + "\n"


# ---------------------------------------------------------------------------
# Git PR Checkout Helper & Open-PR Queue Batch Scanner (`queue` subcommand)
# ---------------------------------------------------------------------------

def _gh_json_with_retry(cmd: list[str], retries: int = 3) -> Any:
    last_err = ""
    for attempt in range(retries):
        res = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace")
        if res.returncode == 0:
            return json.loads(res.stdout)
        last_err = (res.stderr or res.stdout).strip()
        if any(code in last_err for code in ("502", "503", "504")) and attempt + 1 < retries:
            time.sleep(1.5 * (attempt + 1))
            continue
        break
    raise RuntimeError(f"gh command failed: {last_err}")


def _git_ephemeral_env() -> dict[str, str]:
    env = os.environ.copy()
    env.update(
        {
            "GIT_CONFIG_COUNT": "0",
            "GIT_AUTHOR_NAME": "ci-pr-gate",
            "GIT_AUTHOR_EMAIL": "ci-pr-gate@noreply.local",
            "GIT_COMMITTER_NAME": "ci-pr-gate",
            "GIT_COMMITTER_EMAIL": "ci-pr-gate@noreply.local",
        }
    )
    return env


def _Synthesize_pr_checkout_commit(repo_root: Path, base_sha: str, head_sha: str) -> tuple[str, str, bool]:
    """Synthesize `(effective_base_sha_for_diff, checkout_sha_for_pr, merge_clean)`.

    - If `head_sha` merges cleanly into `base_sha` (`git merge-tree --write-tree` == 0),
      creates an ephemeral in-object-db merge commit so `diff_trees(base_sha, merged_sha)`
      isolates the PR's exact changes while testing the true post-merge tree against
      all latest `main` additions.
    - If `head_sha` conflicts with `base_sha`, uses `git merge-base base_sha head_sha` as
      `effective_base_sha_for_diff` so stale branches are still classified into their true
      lane rather than appearing to delete newer `main` files.
    """
    git_env = _git_ephemeral_env()
    mt = subprocess.run(
        ["git", "-C", str(repo_root), "-c", "core.quotepath=false", "merge-tree", "--write-tree", base_sha, head_sha],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=git_env,
    )
    if mt.returncode == 0:
        tree_oid = mt.stdout.strip().splitlines()[0].strip()
        ct = subprocess.run(
            ["git", "-C", str(repo_root), "commit-tree", tree_oid, "-p", base_sha, "-p", head_sha, "-m", "ci-pr-gate-ephemeral-merge"],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            check=True,
            env=git_env,
        )
        return base_sha, ct.stdout.strip(), True

    mb = subprocess.run(
        ["git", "-C", str(repo_root), "merge-base", base_sha, head_sha],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=git_env,
    )
    eff_base = mb.stdout.strip() if mb.returncode == 0 and mb.stdout.strip() else base_sha
    return eff_base, head_sha, False


def evaluate_github_pr(
    repo_root: Path,
    pr_number: int,
    *,
    remote: str = "origin",
    repo_slug: str | None = None,
    lean_project: Path | None = None,
    elan_home: Path | None = None,
    sandbox_mode: str = "auto",
    skip_tests: bool = False,
) -> dict[str, Any]:
    """Fetch `main` and `pull/<N>/head` into isolated worktrees, guarding against TOCTOU head movement."""
    gh_cmd = ["gh", "pr", "view", str(pr_number), "--json", "number,headRefOid,baseRefName,state"]
    if repo_slug:
        gh_cmd.extend(["-R", repo_slug])
    meta_before = _gh_json_with_retry(gh_cmd)
    expected_head = str(meta_before["headRefOid"])
    base_branch = str(meta_before.get("baseRefName") or "main")

    subprocess.run(
        ["git", "-C", str(repo_root), "fetch", "--quiet", remote, base_branch, f"pull/{pr_number}/head"],
        check=True,
    )
    fetched_head = subprocess.check_output(
        ["git", "-C", str(repo_root), "rev-parse", "FETCH_HEAD"],
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()
    base_sha = subprocess.check_output(
        ["git", "-C", str(repo_root), "rev-parse", f"{remote}/{base_branch}"],
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()

    if fetched_head != expected_head:
        raise RuntimeError(
            f"TOCTOU head movement detected on PR #{pr_number}: metadata reported {expected_head[:10]}, "
            f"but git fetch retrieved {fetched_head[:10]}. Re-run to certify a stable commit."
        )

    eff_base_sha, checkout_pr_sha, _ = _Synthesize_pr_checkout_commit(repo_root, base_sha, fetched_head)

    with tempfile.TemporaryDirectory(prefix=f"pr-gate-{pr_number}-") as td:
        td_path = Path(td)
        base_wt = td_path / "base"
        pr_wt = td_path / "pr"
        try:
            subprocess.run(
                ["git", "-C", str(repo_root), "-c", "core.autocrlf=false", "worktree", "add", "--detach", "--quiet", str(base_wt), eff_base_sha],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(repo_root), "-c", "core.autocrlf=false", "worktree", "add", "--detach", "--quiet", str(pr_wt), checkout_pr_sha],
                check=True,
            )
            return evaluate_pr_trees(
                base_wt,
                pr_wt,
                lean_project=lean_project,
                elan_home=elan_home,
                sandbox_mode=sandbox_mode,
                skip_tests=skip_tests,
                pr_number=pr_number,
                base_sha=base_sha,
                pr_sha=fetched_head,
                repo_git_dir=repo_root,
            )
        finally:
            subprocess.run(["git", "-C", str(repo_root), "worktree", "remove", "--force", str(base_wt)], capture_output=True)
            subprocess.run(["git", "-C", str(repo_root), "worktree", "remove", "--force", str(pr_wt)], capture_output=True)


def scan_open_pr_queue(
    repo_root: Path,
    *,
    remote: str = "origin",
    repo_slug: str | None = None,
    limit: int = 30,
) -> dict[str, Any]:
    """Fast zero-LLM open-PR queue triage + conflict-free batch merge planner.

    Deliberately omits the heavy GraphQL `files` field from `gh pr list` to avoid
    GitHub `HTTP 502` timeouts on large PRs, computing exact paths locally via `git`.
    """
    gh_cmd = [
        "gh", "pr", "list",
        "--state", "open",
        "--limit", str(limit),
        "--json", "number,title,author,headRefOid,baseRefName,isDraft,mergeable,reviewDecision,statusCheckRollup",
    ]
    if repo_slug:
        gh_cmd.extend(["-R", repo_slug])
    prs = _gh_json_with_retry(gh_cmd)

    subprocess.run(["git", "-C", str(repo_root), "fetch", "--quiet", remote, "main"], check=True)
    base_sha = subprocess.check_output(
        ["git", "-C", str(repo_root), "rev-parse", f"{remote}/main"],
        text=True,
        encoding="utf-8",
        errors="replace",
    ).strip()

    items: list[dict[str, Any]] = []
    mergeable_refs: list[tuple[int, str]] = []

    with tempfile.TemporaryDirectory(prefix="pr-queue-") as td:
        base_wt = Path(td) / "base"
        subprocess.run(
            ["git", "-C", str(repo_root), "-c", "core.autocrlf=false", "worktree", "add", "--detach", "--quiet", str(base_wt), base_sha],
            check=True,
        )
        try:
            for pr in prs:
                num = int(pr["number"])
                if pr.get("isDraft"):
                    items.append({
                        "number": num,
                        "title": pr["title"],
                        "author": (pr.get("author") or {}).get("login", ""),
                        "bucket": "DRAFT",
                        "lane": None,
                        "weak_model_can_approve_and_merge": False,
                    })
                    continue

                f_res = subprocess.run(
                    ["git", "-C", str(repo_root), "fetch", "--quiet", remote, f"pull/{num}/head"],
                    capture_output=True,
                )
                if f_res.returncode != 0:
                    continue
                head_sha = subprocess.check_output(
                    ["git", "-C", str(repo_root), "rev-parse", "FETCH_HEAD"],
                    text=True,
                    encoding="utf-8",
                    errors="replace",
                ).strip()
                eff_base_sha, checkout_pr_sha, _ = _Synthesize_pr_checkout_commit(repo_root, base_sha, head_sha)
                pr_wt = Path(td) / f"pr-{num}"
                alt_base_wt: Path | None = None
                subprocess.run(
                    ["git", "-C", str(repo_root), "-c", "core.autocrlf=false", "worktree", "add", "--detach", "--quiet", str(pr_wt), checkout_pr_sha],
                    check=True,
                )
                try:
                    use_base_wt = base_wt
                    if eff_base_sha != base_sha:
                        alt_base_wt = Path(td) / f"base-{num}"
                        subprocess.run(
                            ["git", "-C", str(repo_root), "-c", "core.autocrlf=false", "worktree", "add", "--detach", "--quiet", str(alt_base_wt), eff_base_sha],
                            check=True,
                        )
                        use_base_wt = alt_base_wt
                    rep = evaluate_pr_trees(
                        use_base_wt,
                        pr_wt,
                        skip_tests=True,
                        pr_number=num,
                        base_sha=base_sha,
                        pr_sha=head_sha,
                        repo_git_dir=repo_root,
                    )
                finally:
                    subprocess.run(["git", "-C", str(repo_root), "worktree", "remove", "--force", str(pr_wt)], capture_output=True)
                    if alt_base_wt is not None:
                        subprocess.run(["git", "-C", str(repo_root), "worktree", "remove", "--force", str(alt_base_wt)], capture_output=True)

                checks = pr.get("statusCheckRollup") or []
                ci_all_green = bool(checks) and all(
                    (c.get("conclusion") in ("SUCCESS", "NEUTRAL", "SKIPPED")) for c in checks
                )
                lean_ci_green = any(
                    c.get("name") == "lean-kernel-gate" and c.get("conclusion") in ("SUCCESS", "SKIPPED")
                    for c in checks
                )

                decision = rep["final_decision"]
                weak_ok = rep["weak_model_can_approve_and_merge"]
                if decision == VERDICT_PENDING_LEAN and lean_ci_green:
                    decision = VERDICT_READY
                    weak_ok = True

                items.append(
                    {
                        "number": num,
                        "title": pr["title"],
                        "author": (pr.get("author") or {}).get("login", ""),
                        "head_sha": head_sha[:10],
                        "lane": rep["lane"],
                        "bucket": decision,
                        "ci_all_green": ci_all_green,
                        "review_decision": pr.get("reviewDecision"),
                        "weak_model_can_approve_and_merge": weak_ok and ci_all_green,
                        "problems_count": len(rep["problems"]),
                        "warnings_count": len(rep["warnings"]),
                    }
                )
                if rep["gates"]["G6_MERGE_CLEAN"]["status"] == "PASS" and decision != VERDICT_BLOCKED:
                    mergeable_refs.append((num, head_sha))
        finally:
            subprocess.run(["git", "-C", str(repo_root), "worktree", "remove", "--force", str(base_wt)], capture_output=True)

    # Greedy conflict-free batch merge sequence using `git merge-tree --write-tree`
    conflict_free_batch: list[int] = []
    acc_tree_commit: str | None = base_sha
    for num, sha in mergeable_refs:
        assert acc_tree_commit is not None
        mt = subprocess.run(
            ["git", "-C", str(repo_root), "merge-tree", "--write-tree", acc_tree_commit, sha],
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=_git_ephemeral_env(),
        )
        if mt.returncode == 0:
            tree_oid = mt.stdout.strip().splitlines()[0].strip()
            ct = subprocess.run(
                ["git", "-C", str(repo_root), "commit-tree", tree_oid, "-p", acc_tree_commit, "-p", sha, "-m", f"sim-{num}"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                env=_git_ephemeral_env(),
            )
            if ct.returncode == 0:
                acc_tree_commit = ct.stdout.strip()
                conflict_free_batch.append(num)

    return {
        "schema": "goldbach_pr_queue_snapshot.v1",
        "base_sha": base_sha[:10],
        "total_open_prs": len(items),
        "conflict_free_merge_batch": conflict_free_batch,
        "prs": items,
    }


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Deterministic Zero-LLM PR Auto-Gate & JEV Auxiliary Classifier"
    )
    sub = ap.add_subparsers(dest="command", required=True)

    p_eval = sub.add_parser("evaluate", help="Evaluate a PR checkout or GitHub PR number deterministically")
    p_eval.add_argument("--base-root", type=Path, default=None, help="Trusted base branch checkout directory")
    p_eval.add_argument("--pr-root", type=Path, default=None, help="Candidate PR checkout directory")
    p_eval.add_argument("--pr", type=int, default=None, help="GitHub PR number to fetch and evaluate in temporary worktrees")
    p_eval.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="Local git repository for --pr fetching")
    p_eval.add_argument("--remote", default="origin", help="Git remote name for --pr mode (default: origin)")
    p_eval.add_argument("--repo-slug", default=None, help="Optional owner/repo slug for gh CLI")
    p_eval.add_argument("--lean-project", type=Path, default=None, help="Lean project with lean-toolchain & Mathlib .lake")
    p_eval.add_argument("--elan-home", type=Path, default=None, help="Optional ELAN_HOME override")
    p_eval.add_argument("--sandbox", default="auto", choices=("auto", "macos", "bwrap", "isolated", "local-scrubbed"))
    p_eval.add_argument("--skip-tests", action="store_true", help="Skip unittest execution (static + math audit only)")
    p_eval.add_argument("--pr-number", type=int, default=None, help="Optional PR number label in --base-root/--pr-root mode")
    p_eval.add_argument("--base-sha", default=None, help="Optional base commit SHA for G6 merge check")
    p_eval.add_argument("--pr-sha", default=None, help="Optional PR head commit SHA for G6 merge check")
    p_eval.add_argument("--git-dir", type=Path, default=None, help="Optional git repo dir for G6 merge check")
    p_eval.add_argument("--json-out", type=Path, default=None, help="Write machine-readable JSON verdict to file")
    p_eval.add_argument("--md-out", type=Path, default=None, help="Write zero-reasoning Markdown verdict card to file")
    p_eval.add_argument(
        "--fail-on-blocked",
        action="store_true",
        help="Exit 1 when final_decision == BLOCKED_DETERMINISTIC_FAIL (CI gate mode)",
    )

    p_queue = sub.add_parser("queue", help="Scan open PR queue without LLM calls and compute conflict-free batch")
    p_queue.add_argument("--repo-root", type=Path, default=REPO_ROOT)
    p_queue.add_argument("--remote", default="origin")
    p_queue.add_argument("--repo-slug", default=None)
    p_queue.add_argument("--limit", type=int, default=30)
    p_queue.add_argument("--json", action="store_true", help="Print JSON output")

    return ap


def _configure_utf8_stdio() -> None:
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def main(argv: list[str] | None = None) -> int:
    _configure_utf8_stdio()
    args = build_parser().parse_args(argv)

    if args.command == "evaluate":
        if args.pr is not None:
            report = evaluate_github_pr(
                args.repo_root.resolve(),
                args.pr,
                remote=args.remote,
                repo_slug=args.repo_slug,
                lean_project=args.lean_project,
                elan_home=args.elan_home,
                sandbox_mode=args.sandbox,
                skip_tests=args.skip_tests,
            )
        else:
            if args.base_root is None or args.pr_root is None:
                print("ERROR: evaluate requires either --pr <N> or both --base-root and --pr-root", file=sys.stderr)
                return 2
            report = evaluate_pr_trees(
                args.base_root,
                args.pr_root,
                lean_project=args.lean_project,
                elan_home=args.elan_home,
                sandbox_mode=args.sandbox,
                skip_tests=args.skip_tests,
                pr_number=args.pr_number,
                base_sha=args.base_sha,
                pr_sha=args.pr_sha,
                repo_git_dir=args.git_dir,
            )

        if args.json_out:
            args.json_out.parent.mkdir(parents=True, exist_ok=True)
            args.json_out.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
        md_text = render_verdict_markdown(report)
        if args.md_out:
            args.md_out.parent.mkdir(parents=True, exist_ok=True)
            args.md_out.write_text(md_text, encoding="utf-8", newline="\n")

        print(md_text, end="")
        if args.fail_on_blocked and report["final_decision"] in (VERDICT_BLOCKED, VERDICT_PENDING_LEAN):
            return 1
        return 0

    if args.command == "queue":
        q = scan_open_pr_queue(
            args.repo_root.resolve(),
            remote=args.remote,
            repo_slug=args.repo_slug,
            limit=args.limit,
        )
        if args.json:
            print(json.dumps(q, indent=2, ensure_ascii=False))
            return 0
        print(f"# Open PR Deterministic Queue (base `{q['base_sha']}`, total={q['total_open_prs']})")
        print(f"Conflict-free merge batch: {q['conflict_free_merge_batch']}\n")
        for item in q["prs"]:
            flag = "AUTO-CONFIRM-OK" if item["weak_model_can_approve_and_merge"] else "HOLD/REVIEW"
            print(
                f"  #{item['number']:<4d} [{item['bucket']:<26s}] [{flag:<15s}] "
                f"lane={str(item['lane']):<16s} @{item['author']}: {item['title']}"
            )
        return 0

    return 2


if __name__ == "__main__":
    raise SystemExit(main())
