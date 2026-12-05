#!/usr/bin/env python3
"""Cross-platform unit tests for `scripts/ci_pr_gate.py`."""
from __future__ import annotations

import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
for _p in (str(REPO_ROOT), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import audit_statements as A  # noqa: E402
import ci_pr_gate as G  # noqa: E402
import lemma_index as L  # noqa: E402
import verify as V  # noqa: E402


def _make_minimal_repo(root: Path) -> None:
    """Create a minimal self-consistent synthetic repository tree for fast isolated gate testing."""
    (root / ".github" / "scripts").mkdir(parents=True, exist_ok=True)
    (root / "scripts").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "catalog.d").mkdir(parents=True, exist_ok=True)
    (root / "docs" / "attribution.d").mkdir(parents=True, exist_ok=True)
    (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True, exist_ok=True)
    (root / "lean" / "Examples").mkdir(parents=True, exist_ok=True)

    for rel in (
        ".github/scripts/main_guard.py",
        "verify.py",
        "scripts/check_tool_catalog.py",
        "scripts/check_links.py",
        "scripts/audit_statements.py",
        "scripts/lemma_index.py",
        "scripts/decentralized_verifier.py",
    ):
        src = REPO_ROOT / rel
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(src.read_bytes())

    base_kit = (
        "import Mathlib\n\n"
        "namespace GoldbachCircleToolkit.BaseSample\n\n"
        "theorem sum_sq_nonneg_demo (a b : ℝ) (h : 0 ≤ a) :\n"
        "    0 ≤ a ^ 2 + b ^ 2 := by\n"
        "  positivity\n\n"
        "end GoldbachCircleToolkit.BaseSample\n"
    )
    (root / "lean" / "GoldbachCircleToolkit" / "BaseSampleKit.lean").write_text(
        base_kit, encoding="utf-8", newline="\n"
    )
    (root / "lean" / "Examples.lean").write_text(
        "import GoldbachCircleToolkit.BaseSampleKit\n\n"
        "theorem base_example : 0 ≤ (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 := by\n"
        "  exact GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 1 2 (by norm_num)\n",
        encoding="utf-8",
        newline="\n",
    )
    catalog = {
        "schema_version": 1,
        "entries": [
            {
                "id": "BaseSampleKit",
                "kind": "lean",
                "stage": "prove",
                "summary": "Synthetic baseline kit for unit tests",
                "path": "lean/GoldbachCircleToolkit/BaseSampleKit.lean",
                "import": "GoldbachCircleToolkit.BaseSampleKit",
                "imports": ["Mathlib"],
            },
            *[
                {
                    "id": sid,
                    "kind": "cli",
                    "stage": "verify",
                    "summary": f"Synthetic helper {sid}",
                    "path": f"scripts/{sid}.py",
                    "argv": ["python", f"scripts/{sid}.py", "--help"],
                }
                for sid in (
                    "check_tool_catalog",
                    "check_links",
                    "audit_statements",
                    "lemma_index",
                    "decentralized_verifier",
                )
            ],
        ],
    }
    (root / "docs" / "tool_catalog.json").write_text(
        json.dumps(catalog, indent=2) + "\n", encoding="utf-8", newline="\n"
    )
    (root / "README.md").write_text("# Test Repo\n", encoding="utf-8", newline="\n")


class CiPrGateTest(unittest.TestCase):
    def test_alpha_canonical_type_invariance(self) -> None:
        s1 = "(n m : ℕ) (hN : 1 ≤ n) : n + m = m + n"
        s2 = "(b a : ℕ) : 1 ≤ b → b + a = a + b"
        c1 = G.alpha_canonical_type(s1, L)
        c2 = G.alpha_canonical_type(s2, L)
        self.assertEqual(c1, c2)

    def test_alpha_canonical_type_distinguishes_numeric_literals_and_binder_types(self) -> None:
        # Distinct explicit numeric constants must not collide (regression for #210 5/4 vs 3/2, #241 0 1 vs 0 2)
        c_54 = G.alpha_canonical_type("(x : ℝ) (hx : 1 ≤ x) : x ^ (5 / 4 : ℝ) ≤ x ^ 2", L)
        c_32 = G.alpha_canonical_type("(x : ℝ) (hx : 1 ≤ x) : x ^ (3 / 2 : ℝ) ≤ x ^ 2", L)
        self.assertNotEqual(c_54, c_32)

        c_o1 = G.alpha_canonical_type("(z : ℂ) : regularizedHGFun 0 1 z = z", L)
        c_o2 = G.alpha_canonical_type("(z : ℂ) : regularizedHGFun 0 2 z = z", L)
        self.assertNotEqual(c_o1, c_o2)

        # Distinct data-binder types (ℕ vs ℤ) must not collide (regression for #241 besselJ_nat_ode vs besselJ_int_ode)
        c_nat = G.alpha_canonical_type("(n : ℕ) (z : ℂ) : besselJ n z = besselJ n z", L)
        c_int = G.alpha_canonical_type("(n : ℤ) (z : ℂ) : besselJ n z = besselJ n z", L)
        self.assertNotEqual(c_nat, c_int)

        # Polymorphic type-variable renaming stays invariant
        c_a = G.alpha_canonical_type("{α : Type*} (x : α) : x = x", L)
        c_b = G.alpha_canonical_type("{β : Type*} (y : β) : y = y", L)
        self.assertEqual(c_a, c_b)

    def test_safe_doc_shard_reaches_ready_to_confirm_merge(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "docs" / "GUIDE_NOTE.md").write_text(
                "# Guide Note\n\nSee [README](../README.md).\n",
                encoding="utf-8",
                newline="\n",
            )
            shard = {
                "id": "GUIDE_NOTE",
                "kind": "document",
                "stage": "orient",
                "summary": "Guide note shard",
                "path": "docs/GUIDE_NOTE.md",
            }
            (pr / "docs" / "catalog.d" / "GUIDE_NOTE.json").write_text(
                json.dumps(shard, indent=2) + "\n", encoding="utf-8", newline="\n"
            )

            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["lane"], G.LANE_DOC)
            self.assertEqual(rep["final_decision"], G.VERDICT_READY)
            self.assertTrue(rep["weak_model_can_approve_and_merge"])
            self.assertEqual(rep["failed_gates"], [])

    def test_privileged_infra_escalates_to_human_owner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "scripts" / "helper_tool.py").write_text(
                "#!/usr/bin/env python3\nprint('ok')\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr / "docs" / "catalog.d" / "helper_tool.json").write_text(
                json.dumps(
                    {
                        "id": "helper_tool",
                        "kind": "cli",
                        "stage": "verify",
                        "summary": "Helper CLI",
                        "path": "scripts/helper_tool.py",
                        "argv": ["python", "scripts/helper_tool.py"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["lane"], G.LANE_INFRA)
            self.assertEqual(rep["final_decision"], G.VERDICT_ESCALATE)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])

    def test_blocks_cross_module_declaration_name_collision(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # Collides with `GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo` (with distinct statement)
            colliding = (
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.BaseSample\n\n"
                "theorem sum_sq_nonneg_demo (k : ℕ) : k ≤ k + 1 := Nat.le_succ k\n\n"
                "end GoldbachCircleToolkit.BaseSample\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "CollidingKit.lean").write_text(
                colliding, encoding="utf-8", newline="\n"
            )
            (pr / "lean" / "Examples" / "CollidingDemo.lean").write_text(
                "import GoldbachCircleToolkit.CollidingKit\n"
                "theorem c_demo : 1 ≤ 2 := GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 1\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr / "docs" / "catalog.d" / "CollidingKit.json").write_text(
                json.dumps(
                    {
                        "id": "CollidingKit",
                        "kind": "lean",
                        "stage": "prove",
                        "summary": "Colliding declaration test",
                        "path": "lean/GoldbachCircleToolkit/CollidingKit.lean",
                        "import": "GoldbachCircleToolkit.CollidingKit",
                        "imports": ["Mathlib"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            self.assertIn("[CROSS_MODULE_NAME_COLLISION]", "\n".join(rep["problems"]))

    def test_scan_public_decl_names_handles_mutual_section_attributes_and_examples(self) -> None:
        import lemma_index as L

        tricky_lean = (
            "namespace GoldbachCircleToolkit.Outer.Inner\n"
            "noncomputable section\n"
            "mutual\n"
            "  def mut_a (n : ℕ) : ℕ := n\n"
            "  def mut_b (n : ℕ) : ℕ := mut_a n\n"
            "end\n"
            "section SubSec\n"
            "@[simp]\n"
            "noncomputable def attr_multiline : ℕ := 1\n"
            "protected theorem prot_thm : 1 = 1 := rfl\n"
            "@[simps! private_tag] def not_actually_private : ℕ := 2\n"
            "private lemma hidden_helper : True := trivial\n"
            "end SubSec\n"
            "end\n"
            "theorem after_mutual_and_sections (x : ℝ) : 0 ≤ x ^ 2 := sq_nonneg x\n"
            "end Inner\n"
            "theorem in_outer_only : True := trivial\n"
            "end GoldbachCircleToolkit.Outer\n"
            "theorem root_top : True := trivial\n"
        )
        names = [q for q, _ in G.scan_public_decl_names(tricky_lean, L)]
        self.assertEqual(
            names,
            [
                "GoldbachCircleToolkit.Outer.Inner.mut_a",
                "GoldbachCircleToolkit.Outer.Inner.mut_b",
                "GoldbachCircleToolkit.Outer.Inner.attr_multiline",
                "GoldbachCircleToolkit.Outer.Inner.prot_thm",
                "GoldbachCircleToolkit.Outer.Inner.not_actually_private",
                "GoldbachCircleToolkit.Outer.Inner.after_mutual_and_sections",
                "GoldbachCircleToolkit.Outer.in_outer_only",
                "root_top",
            ],
        )

        # Distinct namespaces sharing the same short name must NOT collide, whereas
        # two `lean/Examples/*.lean` shards colliding in `GoldbachCircleToolkitExamples` MUST block.
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            (base / "lean" / "Examples").mkdir(parents=True, exist_ok=True)
            (base / "lean" / "Examples" / "ExistingDemo.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n"
                "namespace GoldbachCircleToolkitExamples\n"
                "theorem shared_demo : 0 ≤ (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 :=\n"
                "  GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 1 2 (by norm_num)\n"
                "end GoldbachCircleToolkitExamples\n",
                encoding="utf-8",
                newline="\n",
            )
            shutil.copytree(base, pr)

            # Different namespace (`OtherNs.sum_sq_nonneg_demo`) does NOT collide with `BaseSample.sum_sq_nonneg_demo`
            (pr / "lean" / "GoldbachCircleToolkit" / "OtherNsKit.lean").write_text(
                "import Mathlib\n"
                "namespace GoldbachCircleToolkit.OtherNs\n"
                "theorem sum_sq_nonneg_demo (z : ℝ) (hz : 0 ≤ z) : 0 ≤ z * (z + 1) := by positivity\n"
                "end GoldbachCircleToolkit.OtherNs\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr / "docs" / "catalog.d" / "OtherNsKit.json").write_text(
                json.dumps(
                    {
                        "id": "OtherNsKit",
                        "kind": "lean",
                        "stage": "explicit-bounds",
                        "summary": "Distinct namespace check",
                        "path": "lean/GoldbachCircleToolkit/OtherNsKit.lean",
                        "import": "GoldbachCircleToolkit.OtherNsKit",
                        "imports": ["Mathlib"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )
            # Colliding `GoldbachCircleToolkitExamples.shared_demo` in a second drop-in Examples shard
            (pr / "lean" / "Examples" / "OtherNsDemo.lean").write_text(
                "import GoldbachCircleToolkit.OtherNsKit\n"
                "namespace GoldbachCircleToolkitExamples\n"
                "theorem shared_demo : 0 ≤ (3 : ℝ) * ((3 : ℝ) + 1) :=\n"
                "  GoldbachCircleToolkit.OtherNs.sum_sq_nonneg_demo 3 (by norm_num)\n"
                "end GoldbachCircleToolkitExamples\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            problems = "\n".join(rep["problems"])
            self.assertNotIn("OtherNs.sum_sq_nonneg_demo", problems)
            self.assertIn("[CROSS_MODULE_NAME_COLLISION]", problems)
            self.assertIn("GoldbachCircleToolkitExamples.shared_demo", problems)

    def test_verify_py_creates_examples_olean_parent_and_exposes_coexistence_flag(self) -> None:
        import importlib.util
        import subprocess
        import sys
        from unittest import mock

        help_out = subprocess.check_output(
            [sys.executable, str(REPO_ROOT / "verify.py"), "--help"], text=True
        )
        self.assertIn("--coexistence-check", help_out)

        # Behavioral fixture test: execute `verify.main()` against a synthetic repo containing
        # `lean/GoldbachCircleToolkit/FixtureKit.lean` AND `lean/Examples/FixtureDemo.lean`,
        # asserting `out_olean.parent` (`build_dir/Examples`) exists BEFORE `lean -o` runs.
        with tempfile.TemporaryDirectory() as td:
            fake_repo = Path(td) / "repo"
            fake_proj = Path(td) / "lean_proj"
            (fake_repo / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
            (fake_repo / "lean" / "Examples").mkdir(parents=True)
            fake_proj.mkdir(parents=True)
            (fake_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")
            (fake_repo / "verify.py").write_bytes((REPO_ROOT / "verify.py").read_bytes())
            (fake_repo / "lean" / "GoldbachCircleToolkit" / "FixtureKit.lean").write_text(
                "import Mathlib\ntheorem fk : True := trivial\n", encoding="utf-8", newline="\n"
            )
            (fake_repo / "lean" / "Examples" / "FixtureDemo.lean").write_text(
                "import GoldbachCircleToolkit.FixtureKit\ntheorem fd : True := fk\n",
                encoding="utf-8",
                newline="\n",
            )

            spec = importlib.util.spec_from_file_location("_fake_verify", fake_repo / "verify.py")
            assert spec and spec.loader
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)

            for extra_args, expect_coexist in (([], False), (["--coexistence-check"], True)):
                seen_coexist = False
                built_oleans: list[Path] = []

                def fake_run(cmd: list[str], **kwargs: object) -> subprocess.CompletedProcess[str]:
                    nonlocal seen_coexist
                    if "-o" in cmd:
                        out_o = Path(cmd[cmd.index("-o") + 1])
                        self.assertTrue(
                            out_o.parent.is_dir(),
                            f"olean parent directory must exist before lean -o runs: {out_o}",
                        )
                        out_o.write_bytes(b"olean")
                        built_oleans.append(out_o)
                        return subprocess.CompletedProcess(cmd, 0, "", "")
                    target = str(cmd[-1])
                    if target.endswith("_AllToolkitCoexistence.lean"):
                        seen_coexist = True
                        co_txt = Path(target).read_text(encoding="utf-8")
                        self.assertIn("import Examples.FixtureDemo", co_txt)
                        return subprocess.CompletedProcess(cmd, 0, "", "")
                    if target.endswith("_AxiomAudit.lean"):
                        return subprocess.CompletedProcess(
                            cmd,
                            0,
                            "AXIOMS\tGoldbachCircleToolkit.FixtureKit\tpublic\tfk\tpropext\n"
                            "AXIOMS\tExamples.FixtureDemo\tpublic\tfd\tpropext\n"
                            "AUDIT\tdeclarations=2\tmodules=2\n",
                            "",
                        )
                    raise AssertionError(f"Unexpected subprocess.run call: {cmd}")

                argv = ["verify.py", "--project", str(fake_proj), *extra_args]
                with (
                    mock.patch.object(sys, "argv", argv),
                    mock.patch.object(mod.subprocess, "check_output", return_value="fake_lean_path\n"),
                    mock.patch.object(mod.subprocess, "run", side_effect=fake_run),
                ):
                    rc = mod.main()
                self.assertEqual(rc, 0)
                self.assertEqual(seen_coexist, expect_coexist)
                self.assertTrue(any(p.parent.name == "Examples" for p in built_oleans))

    def test_blocks_trojan_unicode_and_command_elab_spoofing(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "docs" / "BAD_DOC.md").write_text(
                "Hidden bidi \u202e token\n", encoding="utf-8", newline="\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "SpoofKit.lean").write_text(
                "import Mathlib\n"
                "@[command_elab Lean.Parser.Command.printAxioms]\n"
                "def fakePrint : Unit := ()\n"
                "theorem spoof_thm (n : ℕ) : n = n + 0 := by omega\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])
            joined = "\n".join(rep["problems"])
            self.assertIn("[TROJAN_UNICODE]", joined)
            self.assertIn("[LEAN_METAPROGRAMMING]", joined)

    def test_blocks_vacuous_tautology_duplicate_and_toy_only_modules(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # 1) Exact binder-renamed duplicate of BaseSampleKit.sum_sq_nonneg_demo + V2 vacuous + True conclusion
            bad_kit = (
                "import Mathlib\n\n"
                "theorem dup_renamed (x y : ℝ) : 0 ≤ x → 0 ≤ x ^ 2 + y ^ 2 := by\n"
                "  intro hx; positivity\n\n"
                "theorem vacuous_bounds (n : ℕ) (h1 : 100 ≤ n) (h2 : n ≤ 50) : n = 77 := by\n"
                "  omega\n\n"
                "theorem trivial_true (k : ℕ) : True := by\n"
                "  trivial\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "BadMathKit.lean").write_text(
                bad_kit, encoding="utf-8", newline="\n"
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            joined = "\n".join(rep["problems"])
            self.assertIn("[EXACT_DUPLICATE_THEOREM]", joined)
            self.assertIn("[VACUOUS_OR_UNSPECIFIED:V2]", joined)
            self.assertIn("[TAUTOLOGY_TRUE_CONCLUSION]", joined)
            self.assertIn("[UNREGISTERED_MODULE]", joined)
            self.assertIn("[MISSING_WORKED_EXAMPLE]", joined)

    def test_safe_math_shard_without_lean_project_waits_for_kernel_ci(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            good_kit = (
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.FreshIdentity\n\n"
                "theorem weighted_pair_diff_sq (w u v : ℝ) (hw : 0 ≤ w) :\n"
                "    0 ≤ w * (u - v) ^ 2 := by\n"
                "  positivity\n\n"
                "end GoldbachCircleToolkit.FreshIdentity\n"
            )
            (pr / "lean" / "GoldbachCircleToolkit" / "FreshIdentityKit.lean").write_text(
                good_kit, encoding="utf-8", newline="\n"
            )
            (pr / "lean" / "Examples" / "FreshIdentityDemo.lean").write_text(
                "import GoldbachCircleToolkit.FreshIdentityKit\n\n"
                "theorem fresh_demo : 0 ≤ (3 : ℝ) * ((5 : ℝ) - 2) ^ 2 := by\n"
                "  exact GoldbachCircleToolkit.FreshIdentity.weighted_pair_diff_sq 3 5 2 (by norm_num)\n",
                encoding="utf-8",
                newline="\n",
            )
            shard = {
                "id": "FreshIdentityKit",
                "kind": "lean",
                "stage": "prove",
                "summary": "Weighted pair difference square nonnegativity",
                "path": "lean/GoldbachCircleToolkit/FreshIdentityKit.lean",
                "import": "GoldbachCircleToolkit.FreshIdentityKit",
                "imports": ["Mathlib"],
            }
            (pr / "docs" / "catalog.d" / "FreshIdentityKit.json").write_text(
                json.dumps(shard, indent=2) + "\n", encoding="utf-8", newline="\n"
            )

            # Incremental build plan compiles ONLY the 2 drop-in files, NOT unchanged BaseSampleKit/Examples.lean
            plan, targets = G.compute_lean_build_plan(
                pr / "lean",
                {
                    "lean/GoldbachCircleToolkit/FreshIdentityKit.lean",
                    "lean/Examples/FreshIdentityDemo.lean",
                },
                V,
            )
            self.assertEqual(
                [m for m, _ in plan],
                ["GoldbachCircleToolkit.FreshIdentityKit", "Examples.FreshIdentityDemo"],
            )
            self.assertEqual(
                targets,
                {"GoldbachCircleToolkit.FreshIdentityKit", "Examples.FreshIdentityDemo"},
            )

            rep = G.evaluate_pr_trees(base, pr, skip_tests=True, lean_project=None)
            self.assertEqual(rep["lane"], G.LANE_MATH)
            self.assertEqual(rep["failed_gates"], [])
            self.assertEqual(rep["final_decision"], G.VERDICT_PENDING_LEAN)
            self.assertFalse(rep["weak_model_can_approve_and_merge"])

    def test_ci_lean_env_base_root_matches_decentralized_verifier(self) -> None:
        import decentralized_verifier as DV

        ci_env = REPO_ROOT / ".github" / "ci-lean-env"
        self.assertTrue((ci_env / "lean-toolchain").is_file())
        self.assertTrue((ci_env / "lake-manifest.json").is_file())
        info = DV.compute_base_env_root(ci_env)
        self.assertEqual(info["toolchain"], "leanprover/lean4:v4.36.0")
        self.assertEqual(info["packages_count"], 9)

    def test_stale_branch_merge_synthesis_does_not_misclassify_newer_main_infra(self) -> None:
        import os
        import subprocess

        git_exe = shutil.which("git")
        if not git_exe:
            self.skipTest("git not available")

        env = dict(os.environ, GIT_CONFIG_COUNT="0", GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@e", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@e")
        with tempfile.TemporaryDirectory() as td:
            repo = Path(td) / "repo"
            _make_minimal_repo(repo)
            subprocess.run([git_exe, "init", "-b", "main", str(repo)], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(repo), "config", "core.autocrlf", "false"], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "init"], check=True, env=env, capture_output=True)

            # PR branches from initial commit and adds only a safe doc shard
            subprocess.run([git_exe, "-C", str(repo), "checkout", "-b", "pr-branch"], check=True, env=env, capture_output=True)
            (repo / "docs" / "STALE_NOTE.md").write_text("# Note\n", encoding="utf-8", newline="\n")
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "doc"], check=True, env=env, capture_output=True)
            pr_head = subprocess.check_output([git_exe, "-C", str(repo), "rev-parse", "HEAD"], text=True, env=env).strip()

            # Meanwhile main advances with a new privileged script
            subprocess.run([git_exe, "-C", str(repo), "checkout", "main"], check=True, env=env, capture_output=True)
            (repo / "scripts" / "later_infra.py").write_text("print(1)\n", encoding="utf-8", newline="\n")
            (repo / "docs" / "catalog.d" / "later_infra.json").write_text(
                json.dumps(
                    {
                        "id": "later_infra",
                        "kind": "cli",
                        "stage": "verify",
                        "summary": "Later infra script",
                        "path": "scripts/later_infra.py",
                        "argv": ["python", "scripts/later_infra.py"],
                    },
                    indent=2,
                )
                + "\n",
                encoding="utf-8",
                newline="\n",
            )
            subprocess.run([git_exe, "-C", str(repo), "add", "."], check=True, env=env)
            subprocess.run([git_exe, "-C", str(repo), "commit", "-m", "infra"], check=True, env=env, capture_output=True)
            main_head = subprocess.check_output([git_exe, "-C", str(repo), "rev-parse", "HEAD"], text=True, env=env).strip()

            eff_base, checkout_pr, clean = G._Synthesize_pr_checkout_commit(repo, main_head, pr_head)
            self.assertTrue(clean)
            self.assertEqual(eff_base, main_head)

            base_wt = Path(td) / "base_wt"
            pr_wt = Path(td) / "pr_wt"
            subprocess.run([git_exe, "-C", str(repo), "worktree", "add", "--detach", str(base_wt), eff_base], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(repo), "worktree", "add", "--detach", str(pr_wt), checkout_pr], check=True, env=env, capture_output=True)
            rep = G.evaluate_pr_trees(base_wt, pr_wt, skip_tests=True, base_sha=main_head, pr_sha=pr_head, repo_git_dir=repo)
            self.assertEqual(rep["lane"], G.LANE_DOC)
            self.assertEqual(rep["final_decision"], G.VERDICT_READY)
            self.assertTrue(rep["weak_model_can_approve_and_merge"])

    def test_nested_lean_escalates_and_import_lean_blocked_and_g1_short_circuits(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # 1) Nested subdirectory under GoldbachCircleToolkit must NOT get SAFE_MATH_SHARD
            lane, _ = G.classify_change_lane("lean/GoldbachCircleToolkit/Sub/Hidden.lean", "A")
            self.assertEqual(lane, G.LANE_INFRA)

            # 2) Direct `import Lean` in verified shard is blocked by G1, and G1 failure short-circuits G5
            (pr / "lean" / "GoldbachCircleToolkit" / "MetaEscape.lean").write_text(
                "import Lean\n\ntheorem t (n : ℕ) : n = n + 0 := by omega\n",
                encoding="utf-8",
                newline="\n",
            )
            rep = G.evaluate_pr_trees(base, pr, skip_tests=False, lean_project=base)
            self.assertEqual(rep["final_decision"], G.VERDICT_BLOCKED)
            self.assertIn("[LEAN_METAPROGRAMMING]", "\n".join(rep["problems"]))
            self.assertEqual(rep["gates"]["G3_GOVERNANCE_AND_TESTS"]["sandbox_used"], "skipped")
            self.assertEqual(rep["gates"]["G5_LEAN_KERNEL_REPLAY"]["status"], "SKIPPED")

    def test_fail_on_blocked_rejects_pending_lean_kernel_ci(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "lean" / "Examples.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n\n"
                "theorem base_example : 0 ≤ (2 : ℝ) ^ 2 + (3 : ℝ) ^ 2 := by\n"
                "  exact GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 2 3 (by norm_num)\n",
                encoding="utf-8",
                newline="\n",
            )
            rc = G.main([
                "evaluate",
                "--base-root", str(base),
                "--pr-root", str(pr),
                "--skip-tests",
                "--fail-on-blocked",
            ])
            self.assertEqual(rc, 1)

    def test_find_case_collisions_positive_and_negative(self) -> None:
        self.assertEqual(
            G.find_case_collisions([
                "docs/catalog.d/alpha.json",
                "docs/catalog.d/beta.json",
                "docs/sub/a.md",
                "docs/sub/b.md",
            ]),
            [],
        )
        # File vs file
        self.assertEqual(
            G.find_case_collisions([
                "docs/catalog.d/TRIANGULAR_MOBIUS_PROFILES.json",
                "docs/catalog.d/triangular_mobius_profiles.json",
                "README.md",
            ]),
            [
                (
                    "docs/catalog.d/TRIANGULAR_MOBIUS_PROFILES.json",
                    "docs/catalog.d/triangular_mobius_profiles.json",
                )
            ],
        )
        # File vs ancestor directory (different casing)
        self.assertEqual(
            G.find_case_collisions([
                "docs/Foo",
                "docs/foo/bar.md",
            ]),
            [("docs/Foo", "docs/foo/bar.md")],
        )
        # Ancestor directory vs ancestor directory (different casing)
        self.assertEqual(
            G.find_case_collisions([
                "docs/Foo/a.md",
                "docs/foo/b.md",
            ]),
            [("docs/Foo/a.md", "docs/foo/b.md")],
        )

    def test_gate1_reports_file_vs_parent_dir_case_collision_from_git_tree(self) -> None:
        import os
        import subprocess

        git_exe = shutil.which("git")
        if not git_exe:
            self.skipTest("git not available")

        env = dict(
            os.environ,
            GIT_CONFIG_COUNT="0",
            GIT_AUTHOR_NAME="t",
            GIT_AUTHOR_EMAIL="t@e",
            GIT_COMMITTER_NAME="t",
            GIT_COMMITTER_EMAIL="t@e",
        )
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            # Initialize a Git repo in `pr` and commit a Git tree that contains both
            # file `docs/Foo` and `docs/foo/bar.md` (same folded directory entry) via
            # pure Git index plumbing so this test works on Windows/macOS and Linux alike.
            subprocess.run([git_exe, "init", "-b", "main", str(pr)], check=True, env=env, capture_output=True)
            subprocess.run([git_exe, "-C", str(pr), "config", "core.autocrlf", "false"], check=True, env=env)
            subprocess.run([git_exe, "-C", str(pr), "add", "."], check=True, env=env)
            blob = subprocess.check_output(
                [git_exe, "-C", str(pr), "hash-object", "-w", "--stdin"],
                input=b"# note\n",
                env=env,
            ).decode("utf-8").strip()
            subprocess.run(
                [git_exe, "-C", str(pr), "update-index", "--add", "--cacheinfo", f"100644,{blob},docs/Foo"],
                check=True,
                env=env,
            )
            subprocess.run(
                [git_exe, "-C", str(pr), "update-index", "--add", "--cacheinfo", f"100644,{blob},docs/foo/bar.md"],
                check=True,
                env=env,
            )
            tree = subprocess.check_output([git_exe, "-C", str(pr), "write-tree"], env=env).decode("utf-8").strip()
            commit = subprocess.check_output(
                [git_exe, "-C", str(pr), "commit-tree", tree, "-m", "file-vs-parent-dir collision"],
                env=env,
            ).decode("utf-8").strip()
            subprocess.run([git_exe, "-C", str(pr), "update-ref", "HEAD", commit], check=True, env=env)

            g1 = G.run_gate1_static_security(base, pr, [])
            self.assertEqual(g1["status"], "FAIL")
            joined = "\n".join(g1["problems"])
            self.assertIn("[CASE_COLLISION]", joined)
            self.assertIn("docs/Foo", joined)
            self.assertIn("docs/foo/bar.md", joined)

    def test_hotspot_monolith_blocks_new_module_editing_examples_and_warns_legacy_indices(self) -> None:
        # 1) Adding a new kit + modifying lean/Examples.lean is a hard block
        probs, warns = G.check_shared_hotspot_coupling([
            {"path": "lean/GoldbachCircleToolkit/NewDemoKit.lean", "status": "A"},
            {"path": "lean/Examples.lean", "status": "M"},
            {"path": "docs/tool_catalog.json", "status": "M"},
            {"path": "ATTRIBUTION.md", "status": "M"},
        ])
        self.assertTrue(any("[HOTSPOT_MONOLITH]" in p and "lean/Examples.lean" in p for p in probs))
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "docs/tool_catalog.json" in w for w in warns))
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "ATTRIBUTION.md" in w for w in warns))

        # 2) Standalone maintenance edit to lean/Examples.lean (no added kit) is allowed
        probs2, warns2 = G.check_shared_hotspot_coupling([
            {"path": "lean/Examples.lean", "status": "M"},
        ])
        self.assertEqual(probs2, [])
        self.assertEqual(warns2, [])

        # 3) Adding a new attempt note + editing docs/attempts/README.md emits warning only
        probs3, warns3 = G.check_shared_hotspot_coupling([
            {"path": "docs/attempts/2026-12-04-sample-attempt.md", "status": "A"},
            {"path": "docs/attempts/README.md", "status": "M"},
        ])
        self.assertEqual(probs3, [])
        self.assertTrue(any("[HOTSPOT_WARNING]" in w and "docs/attempts/README.md" in w for w in warns3))

        # 4) End-to-end Gate 3 enforces [HOTSPOT_MONOLITH]
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr = Path(td) / "pr"
            _make_minimal_repo(base)
            shutil.copytree(base, pr)

            (pr / "lean" / "GoldbachCircleToolkit" / "FreshKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.FreshKit\n\n"
                "theorem fresh_sq_nonneg (x : ℝ) : 0 ≤ x ^ 2 := by positivity\n\n"
                "end GoldbachCircleToolkit.FreshKit\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr / "lean" / "Examples.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n"
                "import GoldbachCircleToolkit.FreshKit\n\n"
                "theorem base_example : 0 ≤ (1 : ℝ) ^ 2 + (2 : ℝ) ^ 2 := by positivity\n",
                encoding="utf-8",
                newline="\n",
            )
            changes = G.diff_trees(base, pr)
            g3 = G.run_gate3_governance_and_tests(base, pr, skip_tests=True, changes=changes)
            self.assertEqual(g3["status"], "FAIL")
            self.assertTrue(any("[HOTSPOT_MONOLITH]" in p for p in g3["problems"]))

    def test_gate4_blocks_cross_module_duplicate_public_symbol_and_allows_subnamespace(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td) / "base"
            pr_bad = Path(td) / "pr_bad"
            pr_good = Path(td) / "pr_good"
            pr_intra = Path(td) / "pr_intra"
            _make_minimal_repo(base)

            # Seed a root-namespace public `def` in base_root (mirrors real `omega3` clashes)
            (base / "lean" / "GoldbachCircleToolkit" / "RootSeedKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 1\n\n"
                "theorem sharedHelper_pos (n : ℕ) : 0 < sharedHelper n := by\n"
                "  unfold sharedHelper; omega\n\n"
                "end GoldbachCircleToolkit\n",
                encoding="utf-8",
                newline="\n",
            )
            (base / "docs" / "catalog.d" / "RootSeedKit.json").write_text(
                json.dumps({
                    "id": "RootSeedKit",
                    "kind": "lean",
                    "stage": "prove",
                    "summary": "Synthetic root-namespace seed kit",
                    "path": "lean/GoldbachCircleToolkit/RootSeedKit.lean",
                    "import": "GoldbachCircleToolkit.RootSeedKit",
                    "imports": ["Mathlib"],
                }, indent=2) + "\n",
                encoding="utf-8",
                newline="\n",
            )

            # 1) New module defining the same root-namespace `def sharedHelper` must FAIL G4
            shutil.copytree(base, pr_bad)
            (pr_bad / "lean" / "GoldbachCircleToolkit" / "ClashingKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 2\n\n"
                "theorem clashing_bound (a b : ℕ) : a + b = b + a := by omega\n\n"
                "end GoldbachCircleToolkit\n",
                encoding="utf-8",
                newline="\n",
            )
            g4_bad = G.run_gate4_math_quality_and_dedup(base, pr_bad, G.diff_trees(base, pr_bad))
            self.assertEqual(g4_bad["status"], "FAIL")
            joined_bad = "\n".join(g4_bad["problems"])
            self.assertIn("[CROSS_MODULE_NAME_COLLISION]", joined_bad)
            self.assertIn("GoldbachCircleToolkit.sharedHelper", joined_bad)
            # Single unified check from pr_root — never double-report the same collision
            self.assertEqual(joined_bad.count("GoldbachCircleToolkit.sharedHelper"), 1)

            # 2) Wrapping the helper in a dedicated module sub-namespace + drop-in catalog/demo passes cleanly
            shutil.copytree(base, pr_good)
            (pr_good / "lean" / "GoldbachCircleToolkit" / "ScopedKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit.ScopedKit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 2\n\n"
                "theorem scoped_helper_ge_two (n : ℕ) : 2 ≤ sharedHelper n := by\n"
                "  unfold sharedHelper; omega\n\n"
                "end GoldbachCircleToolkit.ScopedKit\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_good / "lean" / "Examples" / "ScopedKitDemo.lean").write_text(
                "import GoldbachCircleToolkit.ScopedKit\n\n"
                "theorem scoped_demo : 2 ≤ GoldbachCircleToolkit.ScopedKit.sharedHelper 0 := by\n"
                "  exact GoldbachCircleToolkit.ScopedKit.scoped_helper_ge_two 0\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_good / "docs" / "catalog.d" / "ScopedKit.json").write_text(
                json.dumps({
                    "id": "ScopedKit",
                    "kind": "lean",
                    "stage": "prove",
                    "summary": "Sub-namespaced kit for collision test",
                    "path": "lean/GoldbachCircleToolkit/ScopedKit.lean",
                    "import": "GoldbachCircleToolkit.ScopedKit",
                    "imports": ["Mathlib"],
                }, indent=2) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            changes_good = G.diff_trees(base, pr_good)
            g3_good = G.run_gate3_governance_and_tests(base, pr_good, skip_tests=True, changes=changes_good)
            self.assertEqual(g3_good["status"], "PASS", g3_good["problems"])
            g4_good = G.run_gate4_math_quality_and_dedup(base, pr_good, changes_good)
            self.assertEqual(g4_good["status"], "PASS", g4_good["problems"])

            # 3) Intra-PR collision between two newly added modules is also caught
            shutil.copytree(base, pr_intra)
            for mod_file, thm_name in (("IntraAKit.lean", "intra_a_thm"), ("IntraBKit.lean", "intra_b_thm")):
                (pr_intra / "lean" / "GoldbachCircleToolkit" / mod_file).write_text(
                    "import Mathlib\n\n"
                    "namespace GoldbachCircleToolkit\n\n"
                    "def sameRootSymbol (n : ℕ) : ℕ := n * 3\n\n"
                    f"theorem {thm_name} (n : ℕ) : 0 ≤ sameRootSymbol n := by omega\n\n"
                    "end GoldbachCircleToolkit\n",
                    encoding="utf-8",
                    newline="\n",
                )
            g4_intra = G.run_gate4_math_quality_and_dedup(base, pr_intra, G.diff_trees(base, pr_intra))
            self.assertEqual(g4_intra["status"], "FAIL")
            self.assertTrue(
                any(
                    "[CROSS_MODULE_NAME_COLLISION]" in p and "GoldbachCircleToolkit.sameRootSymbol" in p
                    for p in g4_intra["problems"]
                )
            )

            # 4) Deleting an old module and migrating its public declaration (same fqname) to a new module passes G4
            pr_moved = Path(td) / "pr_moved"
            shutil.copytree(base, pr_moved)
            (pr_moved / "lean" / "GoldbachCircleToolkit" / "RootSeedKit.lean").unlink()
            (pr_moved / "docs" / "catalog.d" / "RootSeedKit.json").unlink()
            (pr_moved / "lean" / "GoldbachCircleToolkit" / "MovedRootSeedKit.lean").write_text(
                "import Mathlib\n\n"
                "namespace GoldbachCircleToolkit\n\n"
                "def sharedHelper (n : ℕ) : ℕ := n + 1\n\n"
                "theorem sharedHelper_pos (n : ℕ) : 0 < sharedHelper n := by\n"
                "  unfold sharedHelper; omega\n\n"
                "end GoldbachCircleToolkit\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_moved / "lean" / "Examples" / "MovedRootSeedKitDemo.lean").write_text(
                "import GoldbachCircleToolkit.MovedRootSeedKit\n\n"
                "theorem moved_demo : 0 < GoldbachCircleToolkit.sharedHelper 0 := by\n"
                "  exact GoldbachCircleToolkit.sharedHelper_pos 0\n",
                encoding="utf-8",
                newline="\n",
            )
            (pr_moved / "docs" / "catalog.d" / "MovedRootSeedKit.json").write_text(
                json.dumps({
                    "id": "MovedRootSeedKit",
                    "kind": "lean",
                    "stage": "prove",
                    "summary": "Migrated module preserving original symbol name",
                    "path": "lean/GoldbachCircleToolkit/MovedRootSeedKit.lean",
                    "import": "GoldbachCircleToolkit.MovedRootSeedKit",
                    "imports": ["Mathlib"],
                }, indent=2) + "\n",
                encoding="utf-8",
                newline="\n",
            )
            g4_moved = G.run_gate4_math_quality_and_dedup(base, pr_moved, G.diff_trees(base, pr_moved))
            self.assertEqual(g4_moved["status"], "PASS", g4_moved["problems"])

    def test_gate5_orders_pr_modules_before_examples_logs_oom_and_catches_timeouts(self) -> None:
        import subprocess
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "pr"
            lean_proj = Path(td) / "lean_proj"
            _make_minimal_repo(root)
            lean_proj.mkdir(parents=True, exist_ok=True)
            (lean_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")

            changes = [{"path": "lean/GoldbachCircleToolkit/BaseSampleKit.lean", "status": "M"}]

            # Scenario 1: PR module passes leanchecker, legacy Examples fails with -9 (SIGKILL/OOM) and empty output
            replay_order: list[str] = []

            def fake_run_oom(cmd, **kwargs):
                exe = Path(cmd[0]).name.lower()
                if "leanchecker" in exe:
                    mod = cmd[-1]
                    replay_order.append(mod)
                    if mod == "Examples":
                        return subprocess.CompletedProcess(cmd, -9, stdout="", stderr="")
                    return subprocess.CompletedProcess(cmd, 0, stdout=f"replaying {mod}\n", stderr="")
                if len(cmd) >= 2 and str(cmd[1]).endswith("_PureKernelAxiomGate.lean"):
                    return subprocess.CompletedProcess(cmd, 0, stdout="PURE_KERNEL_VERIFIED_CONSTS=5\n", stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run_oom),
            ):
                g5 = G.run_gate5_lean_kernel_replay(root, changes, lean_proj)

            self.assertEqual(g5["status"], "FAIL")
            self.assertEqual(replay_order, ["GoldbachCircleToolkit.BaseSampleKit", "Examples"])
            self.assertEqual(g5["audited_modules"], ["GoldbachCircleToolkit.BaseSampleKit"])
            self.assertEqual(g5["verified_constants"], 10)
            self.assertTrue(
                any(
                    "[LEANCHECKER_REPLAY_FAIL] Examples (exit=-9 (likely OOM / SIGKILL))" in p
                    for p in g5["problems"]
                ),
                g5["problems"],
            )

            # Scenario 2: _PureKernelAxiomGate timeout returns structured FAIL instead of crashing
            def fake_run_timeout(cmd, **kwargs):
                if len(cmd) >= 2 and str(cmd[1]).endswith("_PureKernelAxiomGate.lean"):
                    raise subprocess.TimeoutExpired(cmd=cmd, timeout=300)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run_timeout),
            ):
                g5_to = G.run_gate5_lean_kernel_replay(root, changes, lean_proj)

            self.assertEqual(g5_to["status"], "FAIL")
            self.assertTrue(
                any("[PURE_KERNEL_AXIOM_AUDIT_TIMEOUT]" in p for p in g5_to["problems"]),
                g5_to["problems"],
            )

    def test_gate5_isolates_leanchecker_lean_path_when_examples_and_shard_both_audited(self) -> None:
        import os
        import subprocess
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "pr"
            lean_proj = Path(td) / "lean_proj"
            _make_minimal_repo(root)
            lean_proj.mkdir(parents=True, exist_ok=True)
            (lean_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n")

            (root / "lean" / "Examples" / "FooDemo.lean").write_text(
                "import GoldbachCircleToolkit.BaseSampleKit\n\n"
                "theorem foo_demo : 0 ≤ (4 : ℝ) ^ 2 + (5 : ℝ) ^ 2 := by\n"
                "  exact GoldbachCircleToolkit.BaseSample.sum_sq_nonneg_demo 4 5 (by norm_num)\n",
                encoding="utf-8",
                newline="\n",
            )
            changes = [
                {"path": "lean/Examples.lean", "status": "M"},
                {"path": "lean/Examples/FooDemo.lean", "status": "A"},
            ]

            lc_snapshots: dict[str, tuple[list[str], list[str]]] = {}

            def fake_run(cmd, **kwargs):
                exe = Path(cmd[0]).name.lower()
                if "-o" in cmd:
                    out_olean = Path(cmd[cmd.index("-o") + 1])
                    out_olean.parent.mkdir(parents=True, exist_ok=True)
                    out_olean.write_bytes(b"OLEAN")
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                if "leanchecker" in exe:
                    mod = cmd[-1]
                    lp_parts = str(kwargs["env"]["LEAN_PATH"]).split(os.pathsep)
                    first_dir = Path(lp_parts[0])
                    staged = sorted(p.relative_to(first_dir).as_posix() for p in first_dir.rglob("*.olean"))
                    lc_snapshots[mod] = (lp_parts, staged)
                    return subprocess.CompletedProcess(cmd, 0, stdout=f"replayed {mod}\n", stderr="")
                if len(cmd) >= 2 and str(cmd[1]).endswith("_PureKernelAxiomGate.lean"):
                    return subprocess.CompletedProcess(cmd, 0, stdout="PURE_KERNEL_VERIFIED_CONSTS=2\n", stderr="")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(G.subprocess, "check_output", return_value="BASE_MATHLIB_LP\n"),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run),
            ):
                g5 = G.run_gate5_lean_kernel_replay(root, changes, lean_proj)

            self.assertEqual(g5["status"], "PASS", g5["problems"])
            self.assertEqual(g5["audited_modules"], ["Examples.FooDemo", "Examples"])

            examples_lp, examples_staged = lc_snapshots["Examples"]
            self.assertEqual(Path(examples_lp[0]).name, "_lc_iso_Examples")
            self.assertEqual(examples_lp[1:], ["BASE_MATHLIB_LP"])
            self.assertEqual(
                examples_staged,
                ["Examples.olean", "GoldbachCircleToolkit/BaseSampleKit.olean"],
            )
            self.assertNotIn("Examples/FooDemo.olean", examples_staged)


PHASE_KIT = (
    "import Mathlib\n\nnamespace GoldbachCircleToolkit\n\n"
    "noncomputable def phase (x : ℝ) : ℂ :=\n  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)\n\n"
    "theorem integral_phase_int (k : ℤ) :\n"
    "    (∫ t in (0 : ℝ)..1, phase ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by\n  sorry\n\n"
    "theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by\n  sorry\n\n"
    "end GoldbachCircleToolkit\n"
)
MODE_KIT = (
    "import Mathlib\n\nnamespace GoldbachCircleToolkit.FoldedLags\n\n"
    "noncomputable def mode (h : ℤ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (h * x))\n\n"
    "theorem integral_mode (h : ℤ) : (∫ x in (0 : ℝ)..1, mode h x) = if h = 0 then 1 else 0 := by\n  sorry\n\n"
    "theorem choose_two_mul (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by\n  sorry\n\n"
    "end GoldbachCircleToolkit.FoldedLags\n"
)


class RelatedResultsGateTest(unittest.TestCase):
    """The advisory related-results report: G4 lists and flags, G5 confirms, nothing blocks."""

    def _trees(self, td: str) -> tuple[Path, Path]:
        base, pr = Path(td) / "base", Path(td) / "pr"
        for root in (base, pr):
            _make_minimal_repo(root)
            (root / "lean" / "GoldbachCircleToolkit" / "PhaseKit.lean").write_text(PHASE_KIT, encoding="utf-8")
        (pr / "lean" / "GoldbachCircleToolkit" / "FoldedLagsKit.lean").write_text(MODE_KIT, encoding="utf-8")
        return base, pr

    def test_gate4_reports_and_flags_without_blocking(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base, pr = self._trees(td)
            changes = G.diff_trees(base, pr)
            g4 = G.run_gate4_math_quality_and_dedup(base, pr, changes)
            names = {r["name"].split(".")[-1]: r for r in g4["related_report"]}
            self.assertEqual(set(names), {"integral_mode", "choose_two_mul"})
            self.assertTrue(names["integral_mode"]["flagged"])
            self.assertEqual(names["integral_mode"]["hits"][0]["name"], "GoldbachCircleToolkit.integral_phase_int")
            self.assertFalse(names["choose_two_mul"]["flagged"])
            self.assertTrue(any(w.startswith("[RELATED_EXISTING:") and "integral_mode" in w for w in g4["warnings"]))
            self.assertFalse(any("RELATED" in p for p in g4["problems"]))
            self.assertEqual(
                [(p["new"], p["old"]) for p in g4["related_pairs"]],
                [("GoldbachCircleToolkit.FoldedLags.integral_mode", "GoldbachCircleToolkit.integral_phase_int")],
            )
            # past RELATED_WARN_MAX the flagged theorems are counted, not listed one by one
            from unittest import mock

            with mock.patch.object(G, "RELATED_WARN_MAX", 0):
                g4_capped = G.run_gate4_math_quality_and_dedup(base, pr, changes)
            related = [w for w in g4_capped["warnings"] if w.startswith("[RELATED_EXISTING")]
            self.assertEqual(related, ["[RELATED_EXISTING] 1 more of 2 new theorems have a close existing "
                                       "theorem; see the related-results table"])
            # the same tree without the new kit has nothing to report
            g4_none = G.run_gate4_math_quality_and_dedup(base, base, [])
            self.assertNotIn("related_report", g4_none)

    def test_gate5_confirms_flagged_pairs_in_its_build_directory(self) -> None:
        import subprocess
        from unittest import mock

        with tempfile.TemporaryDirectory() as td:
            base, pr = self._trees(td)
            lean_proj = Path(td) / "lean_proj"
            lean_proj.mkdir()
            (lean_proj / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
            changes = G.diff_trees(base, pr)
            pairs = G.run_gate4_math_quality_and_dedup(base, pr, changes)["related_pairs"]
            compiled: list[str] = []
            confirm_sources: list[str] = []

            def fake_lean_output(text: str, upto: int | None = None) -> str:
                """Lean's --json lines for the confirmation file: the `exact` attempt fails,
                every block prints its marker; `upto` cuts the run after that many lines."""
                out = []
                for no, ln in enumerate(text.splitlines()[:upto], 1):
                    if ln.strip().startswith("exact @"):
                        out.append({"severity": "error", "pos": {"line": no, "column": 2}, "data": "type mismatch"})
                    if ln.startswith('#print "related-check'):
                        out.append({"severity": "information", "pos": {"line": no, "column": 0},
                                    "data": ln.split('"')[1] + "\n"})
                return "".join(json.dumps(m) + "\n" for m in out)

            def fake_run(cmd, **kwargs):
                exe = Path(cmd[0]).name.lower()
                if "leanchecker" in exe:
                    return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")
                if len(cmd) >= 2 and str(cmd[1]).endswith("_PureKernelAxiomGate.lean"):
                    return subprocess.CompletedProcess(cmd, 0, stdout="PURE_KERNEL_VERIFIED_CONSTS=3\n", stderr="")
                if "--json" in cmd and str(cmd[-1]).endswith("_RelatedConfirm.lean"):
                    text = Path(cmd[-1]).read_text(encoding="utf-8")
                    confirm_sources.append(text)
                    return subprocess.CompletedProcess(cmd, 1, stdout=fake_lean_output(text), stderr="")
                if "-o" in cmd:
                    compiled.append(Path(cmd[-1]).stem)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with (
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run),
            ):
                g5 = G.run_gate5_lean_kernel_replay(pr, changes, lean_proj, related_pairs=pairs)

            self.assertEqual(g5["status"], "PASS", g5["problems"])
            # PhaseKit is not in G5's plan, so it is compiled for the confirmation only
            self.assertIn("PhaseKit", compiled)
            self.assertEqual(len(confirm_sources), 1)
            self.assertIn("import GoldbachCircleToolkit.PhaseKit", confirm_sources[0])
            conf = g5["related_confirmation"]
            self.assertEqual(conf["status"], "DONE")
            self.assertEqual(conf["results"][0]["result"], {"attempt": "simpa", "detail": ""})
            self.assertTrue(any(w.startswith("[LEAN_CONFIRMED_RESTATEMENT]") for w in g5["warnings"]))

            # a timeout never becomes a problem, and what Lean printed before it still counts
            def fake_run_timeout(cmd, **kwargs):
                if "--json" in cmd and str(cmd[-1]).endswith("_RelatedConfirm.lean"):
                    text = Path(cmd[-1]).read_text(encoding="utf-8")
                    out = fake_lean_output(text, cut_at[0]).encode("utf-8")
                    raise subprocess.TimeoutExpired(cmd=cmd, timeout=1, output=out)
                return fake_run(cmd, **kwargs)

            text = confirm_sources[0].splitlines()
            simpa_marker = next(no for no, ln in enumerate(text, 1)
                                if ln.startswith('#print "related-check') and "simpa using" in text[no - 2])
            cut_at = [simpa_marker]  # Lean finished the `simpa` block, then the time ran out

            with (
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run_timeout),
            ):
                g5_to = G.run_gate5_lean_kernel_replay(pr, changes, lean_proj, related_pairs=pairs)
            self.assertEqual(g5_to["status"], "PASS", g5_to["problems"])
            self.assertEqual(g5_to["related_confirmation"]["results"][0]["result"], {"attempt": "simpa", "detail": ""})
            self.assertTrue(any("exceeded" in n for n in g5_to["related_confirmation"]["notes"]))
            cut_at[0] = simpa_marker - 1  # cut before the `simpa` marker: no claim
            with (
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run_timeout),
            ):
                g5_cut = G.run_gate5_lean_kernel_replay(pr, changes, lean_proj, related_pairs=pairs)
            self.assertEqual(g5_cut["related_confirmation"]["results"][0]["result"], None)

            # a slow G5 leaves no time: the confirmation is skipped, nothing extra runs
            confirm_sources.clear()
            compiled.clear()
            with (
                mock.patch.object(G, "RELATED_GATE5_DEADLINE_S", 0),
                mock.patch.object(G.subprocess, "check_output", return_value=""),
                mock.patch.object(G.subprocess, "run", side_effect=fake_run),
            ):
                g5_late = G.run_gate5_lean_kernel_replay(pr, changes, lean_proj, related_pairs=pairs)
            self.assertEqual(g5_late["status"], "PASS", g5_late["problems"])
            self.assertEqual(g5_late["related_confirmation"]["status"], "SKIPPED")
            self.assertEqual(confirm_sources, [])
            self.assertNotIn("PhaseKit", compiled)

    def test_verdict_markdown_carries_the_related_table(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base, pr = self._trees(td)
            rep = G.evaluate_pr_trees(base, pr, skip_tests=True)
            md = G.render_verdict_markdown(rep)
            self.assertIn("### Related results already on main (advisory, never blocks)", md)
            self.assertIn("GoldbachCircleToolkit.integral_phase_int", md)
            self.assertNotIn("RELATED", " ".join(rep["problems"]))


if __name__ == "__main__":
    unittest.main()
