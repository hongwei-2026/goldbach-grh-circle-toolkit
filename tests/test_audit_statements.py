"""Tests for audit_statements.py (standard library only)."""
import contextlib
import io
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import audit_statements as A  # noqa: E402

LI_LIU_SHAPE = """(∃ h : ℕ → ℝ, ∀ N : ℕ,
  let Sser : ℂ → ℂ := fun w =>
    ∑' k : ℕ, if 0 < k then ((S (k * N) : ℝ) : ℂ) / ((k : ℂ) ^ w) else 0
  ∀ g : Fin 2 × ℝ → ℂ,
    (∑ i : Fin 2, ∫ t : ℝ, ‖g (i, t)‖ ^ 2) ≤ 1 →
    (∑ i : Fin 2, ∫ t : ℝ, ‖∑ j : Fin 2, ∫ t' : ℝ, K t t' * g (j, t')‖ ^ 2) ≤ (Sser 1).re)"""

HOLDER_GUARDED = """∀ (x1 : Set ℝ) (x2 x3 x4 : ℝ → ℂ), x1 ⊆ Set.Icc (0 : ℝ) (1 : ℝ) →
  Continuous x2 → Continuous x3 → Continuous x4 →
  ‖∫ (x9 : ℝ) in x1, x2 x9 * x3 x9 * x4 x9‖ ^ (8 : ℕ) ≤ (∫ (x9 : ℝ) in x1, ‖x2 x9‖ ^ (4 : ℕ))"""

NAT_SUB = """∀ (x5 x6 : ℕ), x6 ≤ x5 + 3 → (↑(x5 - x6) : ℝ) ≤ (↑x5 : ℝ)"""

TSUM_GUARDED = """∀ (f : ℕ → ℝ), Summable f → 0 ≤ ∑' n, f n ^ 2"""

CLEAN = """∀ (n : ℕ), 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n"""


def rules(stmt, sev=None):
    return {f["rule"] for f in A.scan_statement(stmt) if sev is None or f["severity"] == sev}


class TestStatements(unittest.TestCase):
    def test_li_liu_shape_is_high(self):
        high = rules(LI_LIU_SHAPE, A.HIGH)
        self.assertIn("J1D", high)
        self.assertIn("J3", high)

    def test_guarded_holder_has_no_integral_finding(self):
        r = rules(HOLDER_GUARDED)
        self.assertNotIn("J3", r)
        self.assertNotIn("J3B", r)

    def test_unguarded_holder_is_flagged(self):
        s = HOLDER_GUARDED.replace("Continuous x2 → ", "")
        self.assertTrue({"J3", "J3B"} & rules(s))

    def test_nat_subtraction_cast(self):
        self.assertIn("J6", rules(NAT_SUB))

    def test_guarded_tsum_is_low(self):
        fs = [f for f in A.scan_statement(TSUM_GUARDED) if f["rule"] == "J1"]
        self.assertTrue(fs)
        self.assertTrue(all(f["severity"] == A.LOW for f in fs))

    def test_unguarded_tsum_is_medium(self):
        fs = [f for f in A.scan_statement("0 ≤ ∑' n : ℕ, (1 : ℝ) / n") if f["rule"] == "J1"]
        self.assertTrue(fs and fs[0]["severity"] == A.MEDIUM)

    def test_clean_statement(self):
        self.assertEqual(A.scan_statement(CLEAN), [])

    def test_comments_are_ignored(self):
        self.assertEqual(A.scan_statement(CLEAN + " -- ∑' and ∫ in a comment"), [])

    def test_let_does_not_truncate_statement(self):
        src = "theorem T : (∀ N : ℕ, let f : ℕ → ℝ := fun n => n; ∑' n, f n ≤ N) := by\n  sorry\n"
        (name, stmt), = A.statements_in_file(src)
        self.assertIn("∑'", stmt)

    def test_term_mode_proof_does_not_swallow_next_declaration(self):
        src = ("theorem ok_one : (1 : ℕ) = 1 := rfl\n\n"
               "theorem vac : ∀ n : ℕ, 10 ≤ n → n ≤ 5 → n = 7 := by omega\n")
        stmts = dict(A.statements_in_file(src))
        self.assertEqual(stmts["ok_one"].strip(), ": (1 : ℕ) = 1")
        self.assertNotIn("vac", stmts["ok_one"])

    def test_attributes_and_modifiers_on_the_declaration_line(self):
        src = ("@[simp] theorem v1 : ∀ n : ℕ, 10 ≤ n → n ≤ 5 → n = 7 := by omega\n\n"
               "@[simp, norm_cast] protected lemma v2 : (1 : ℕ) = 1 := rfl\n\n"
               "private nonrec theorem v3 : (2 : ℕ) = 2 := rfl\n")
        self.assertEqual([n for n, _ in A.statements_in_file(src)], ["v1", "v2", "v3"])

    def test_fun_binders_are_not_quantified(self):
        s = ("have x3 : ℕ → (ℕ → ℝ) → ℝ → ℂ := fun (x3 : ℕ) (x4 : ℕ → ℝ) (x5 : ℝ) => (x4 x3 : ℂ); "
             "(∫ (t : ℝ) in (0 : ℝ)..(1 : ℝ), ‖x3 1 (fun n => n) t‖ ^ 2) ≤ 1 → True")
        self.assertEqual(A.function_variables(" ".join(s.split())), set())
        self.assertNotIn("J3", rules(s))

    def test_pole_and_sup(self):
        r = rules("∀ s : ℂ, ‖riemannZeta s‖ ≤ sSup (Set.range fun n : ℕ => (n : ℝ))")
        self.assertIn("J5", r)
        self.assertIn("J10", r)


class TestProofs(unittest.TestCase):
    def test_benign_integrability_by_contradiction(self):
        src = ("theorem t : Integrable f := by\n  by_contra hn\n"
               "  rw [integral_undef hn] at h\n  exact h0.ne' h\n")
        (hit,) = A.scan_proof(src)
        self.assertEqual(hit["kind"], "benign")

    def test_refutation_use_needs_review(self):
        src = "theorem t : x = 0 :=\n  integral_undef (h_not_integrable hδ)\n"
        (hit,) = A.scan_proof(src, refutation=True)
        self.assertEqual(hit["kind"], "review")

    def test_zeta_at_parameter_sum(self):
        fs = [f for f in A.scan_statement("∀ a b : ℂ, a.re = 1 / 2 → ‖riemannZeta (a + b)‖ ≤ 1")
              if f["rule"] == "J5"]
        self.assertEqual(fs[0]["severity"], A.MEDIUM)
        fs = [f for f in A.scan_statement("∀ a b : ℂ, a + b ≠ 1 → ‖riemannZeta (a + b)‖ ≤ 1")
              if f["rule"] == "J5"]
        self.assertEqual(fs[0]["severity"], A.LOW)

    def test_vacuous_closure_hint(self):
        src = "theorem frozenPrimeRatiosPremise_false (w : ℝ) : ¬ P w := by\n  sorry\n"
        self.assertEqual([h["rule"] for h in A.scan_proof(src)], ["P1"])

    def test_cut_children(self):
        src = ("-- child 1 en: First child.\n-- child 2 en: Second child.\n"
               "theorem Conjectures.Cuts.Cut0 (h₁ : ∀ n : ℕ, ∑' k, f k ≤ n) (h₂ : True) : True := by\n"
               "  trivial\n")
        ch = A.cut_children(src)
        self.assertEqual([(k, p) for k, p, _ in ch], [(1, "First child."), (2, "Second child.")])
        self.assertIn("∑'", ch[0][2])


class CutPremiseTests(unittest.TestCase):
    CHILDREN = "-- child 1 en: Small range.\n-- child 2 en: Large range.\n"

    def premises(self, src):
        return [(k, name, plain, stmt) for k, name, plain, stmt in A.cut_premises(src)]

    def test_every_binder_name_is_read(self):
        for h1, h2 in (("h₁", "h₂"), ("h1", "h2"), ("hLower", "hUpper"), ("hsmooth", "hsharp")):
            with self.subTest(names=(h1, h2)):
                src = (self.CHILDREN + f"theorem Conjectures.Cuts.CutA\n    ({h1} : ∀ x : ℝ, x ≤ 5 → P x)\n"
                       f"    ({h2} : ∀ x : ℝ, 5 ≤ x → P x) :\n    ∀ x : ℝ, P x := by\n"
                       f"  intro x\n  rcases le_total x 5 with h | h\n  · exact {h1} x h\n  · exact {h2} x h\n")
                self.assertEqual(self.premises(src), [
                    (1, h1, "Small range.", "∀ x : ℝ, x ≤ 5 → P x"),
                    (2, h2, "Large range.", "∀ x : ℝ, 5 ≤ x → P x")])
                self.assertEqual(A.cut_children(src), [
                    (1, "Small range.", "∀ x : ℝ, x ≤ 5 → P x"),
                    (2, "Large range.", "∀ x : ℝ, 5 ≤ x → P x")])

    def pairing(self, binders, children=None):
        src = ((self.CHILDREN if children is None else children) +
               f"theorem Conjectures.Cuts.CutB {binders} : D := by\n  sorry\n")
        return [(n, p) for _, n, p, _ in self.premises(src)]

    def test_data_binders_are_not_premises(self):
        # Review of #236: `(n : ℕ)` used to take child 1's wording, and `h₂` got none.
        self.assertEqual(self.pairing("(n : ℕ) (h₁ : 0 < n) (h₂ : n < 10)"),
                         [("h₁", "Small range."), ("h₂", "Large range.")])
        self.assertEqual(self.pairing("(N : ℕ) (x : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) (P : Prop) "
                                      "(hLow : 0 < N) (hHigh : N < 10)"),
                         [("hLow", "Small range."), ("hHigh", "Large range.")])

    def test_unreliable_pairing_leaves_the_wording_empty(self):
        # An unrecognized data binder: three premises for two child comments.
        self.assertEqual(self.pairing("(x : EuclideanSpace ℝ (Fin 2)) (hA : P x) (hB : Q x)"),
                         [("x", None), ("hA", None), ("hB", None)])
        self.assertEqual(self.pairing("(hNonPrin : A) (hPrin : B) (hLoss : C)"),
                         [("hNonPrin", None), ("hPrin", None), ("hLoss", None)])
        self.assertEqual(self.pairing("(h₀ : A) (h₂ : B) (h₄ : C)"), [("h₀", None), ("h₂", None), ("h₄", None)])
        # `h₁` at position 2 next to another name: an extra binder shifted the list.
        self.assertEqual(self.pairing("(x : E) (h₁ : A)"), [("x", None), ("h₁", None)])
        # Child 2 is described but there is only one premise.
        self.assertEqual(self.pairing("(hA : A)"), [("hA", None)])

    def test_pairing_follows_the_desk_position(self):
        # The desk's verifier gives `-- child k en:` to the k-th premise, whatever its name.
        three = self.CHILDREN + "-- child 3 en: Top range.\n"
        self.assertEqual(self.pairing("(h₂ : B) (h₁ : A)"), [("h₂", "Small range."), ("h₁", "Large range.")])
        self.assertEqual(self.pairing("(h₀ : A) (h₂ : B) (h₄ : C)", three),
                         [("h₀", "Small range."), ("h₂", "Large range."), ("h₄", "Top range.")])
        self.assertEqual(self.pairing("(hLower : A) (hUpper : B)"),
                         [("hLower", "Small range."), ("hUpper", "Large range.")])
        # More premises than comments: only when every premise is named `h{k}` at position k.
        self.assertEqual(self.pairing("(h₁ : A) (h₂ : B) (h₃ : C) (h₄ : D)"),
                         [("h₁", "Small range."), ("h₂", "Large range."), ("h₃", None), ("h₄", None)])

    def test_mixed_signature_and_named_premises_after_the_colon(self):
        # Second review of #236: `(x : E)` used to fill a slot and stop the arrow scan before `h₂`.
        src = ("-- child 1 en: n is positive.\n-- child 2 en: n is less than ten.\n"
               "theorem Conjectures.Cuts.CutA {E : Type} (x : E) (n : ℕ) :\n"
               "    (h₁ : 0 < n) → (h₂ : n < 10) → n ≤ 10 :=\n  fun _ h₂ => Nat.le_of_lt h₂\n")
        self.assertEqual([(n, p, st) for _, n, p, st in self.premises(src)],
                         [("x", None, "E"), ("h₁", None, "0 < n"), ("h₂", None, "n < 10")])
        self.assertEqual([(n, p) for _, n, p, _ in self.premises(src.replace(" (x : E)", ""))],
                         [("h₁", "n is positive."), ("h₂", "n is less than ten.")])
        multi = self.CHILDREN + "theorem Conjectures.Cuts.CutA : (h₁ h₂ : P) → Q := by\n  sorry\n"
        self.assertEqual([(n, p) for _, n, p, _ in self.premises(multi)],
                         [("h₁", "Small range."), ("h₂", "Large range.")])

    def test_default_values_are_not_part_of_the_premise(self):
        self.assertEqual([(n, st) for _, n, _, st in self.premises(
            self.CHILDREN + "theorem Conjectures.Cuts.CutA (n : ℕ := 5) (h₁ : 0 < n := by omega)\n"
            "    (h₂ : have x : ℕ := 3; x = 3) : C := by\n  sorry\n")],
            [("h₁", "0 < n"), ("h₂", "have x : ℕ := 3; x = 3")])

    def test_binders_in_the_proof_are_not_premises(self):
        src = (self.CHILDREN + "theorem Conjectures.Cuts.CutC (hLeft : A) (hRight : B) : C := by\n"
               "  have key := fun (h₁ : 0 ≤ D₁) (h₂ : 0 ≤ D₂) => h₁\n  exact foo (fun (h₃ : E) => h₃)\n")
        self.assertEqual([(n, st) for _, n, _, st in self.premises(src)], [("hLeft", "A"), ("hRight", "B")])

    def test_implicit_and_instance_binders_are_skipped(self):
        src = (self.CHILDREN + "theorem Conjectures.Cuts.CutD {N : ℕ} [NeZero N] (hFirst : 1 ≤ N)\n"
               "    (hSecond : N ≤ 9) : P N := by\n  sorry\n")
        self.assertEqual([(k, n) for k, n, _, _ in self.premises(src)], [(1, "hFirst"), (2, "hSecond")])

    def test_premises_after_the_colon(self):
        named = (self.CHILDREN + "theorem Conjectures.Cuts.CutE : (h₁ : ∀ n : ℕ, n ≤ 9 → P n) →\n"
                 "    (h₂ : ∀ n : ℕ, 9 ≤ n → P n) → ∀ n : ℕ, P n := by\n  intro h1 h2 n\n  sorry\n")
        self.assertEqual([(k, n, st) for k, n, _, st in self.premises(named)],
                         [(1, "h₁", "∀ n : ℕ, n ≤ 9 → P n"), (2, "h₂", "∀ n : ℕ, 9 ≤ n → P n")])
        unnamed = (self.CHILDREN + "theorem Conjectures.Cuts.CutF :\n    ((∀ x : ℝ, x ≤ 5 → P x)) →\n"
                   "    (let c := 5; ∀ x : ℝ, c ≤ x → P x) →\n    (∀ x : ℝ, P x) → Q := by\n  sorry\n")
        got, notes = A.read_cut(unnamed)
        # The goal `Q` is not in brackets, so only as many as there are child comments are read
        # and `(∀ x, P x) → Q` is the goal; the note says so.
        self.assertEqual([(k, n, p) for k, n, p, _ in got], [(1, None, "Small range."), (2, None, "Large range.")])
        self.assertEqual(got[1][3], "let c := 5; ∀ x : ℝ, c ≤ x → P x")
        self.assertEqual(notes, ["1 bracketed hypothesis(es) after the colon taken as part of the goal"])
        # Review of #236: with no child comments they used to be skipped. Now all are read, and
        # a note says the last may belong to the goal (the desk allows 2 to 4 premises).
        got, notes = A.read_cut(unnamed.replace(self.CHILDREN, ""))
        self.assertEqual([st for _, _, _, st in got],
                         ["(∀ x : ℝ, x ≤ 5 → P x)", "let c := 5; ∀ x : ℝ, c ≤ x → P x", "∀ x : ℝ, P x"])
        self.assertEqual(len(notes), 1)
        self.assertIn("the last may be a hypothesis of the goal", notes[0])
        two = "theorem Conjectures.Cuts.CutF : (A) → (B) → ∀ x : ℝ, P x := by\n  sorry\n"
        self.assertEqual(A.read_cut(two), ([(1, None, None, "A"), (2, None, None, "B")], []))
        # The desk template keeps the goal in brackets: every `( … ) →` before it is a premise.
        bracketed = self.CHILDREN + "theorem Conjectures.Cuts.CutG : (A) → (B) → (C) → (∀ x : ℝ, P x) := by\n  sorry\n"
        self.assertEqual(A.read_cut(bracketed), ([(1, None, None, "A"), (2, None, None, "B"), (3, None, None, "C")], []))
        # Premises in the signature: a bracketed hypothesis of an unbracketed goal stays in the goal.
        sig = "theorem Conjectures.Cuts.CutH (hA : A) (hB : B) : (X) → ∀ x : ℝ, P x := by\n  sorry\n"
        got, notes = A.read_cut(sig)
        self.assertEqual([n for _, n, _, _ in got], ["hA", "hB"])
        self.assertEqual(notes, ["1 bracketed hypothesis(es) after the colon taken as part of the goal"])

    def test_cut_theorem_forms(self):
        body = " (hA : A) (hB : B) : C := by\n  sorry\n"
        for decl in ("private theorem Conjectures.Cuts.CutQ", "  theorem Conjectures.Cuts.CutQ",
                     "@[simp] theorem Conjectures.Cuts.CutQ", "/-- Doc. -/ theorem Conjectures.Cuts.CutQ",
                     "protected lemma Conjectures.Cuts.CutQ"):
            with self.subTest(decl=decl):
                self.assertEqual([n for _, n, _, _ in self.premises(self.CHILDREN + decl + body)], ["hA", "hB"])
        # A cut name that is not hexadecimal, inside the namespace.
        src = "namespace Conjectures.Cuts\n" + self.CHILDREN + "theorem CutFoo" + body + "end Conjectures.Cuts\n"
        self.assertEqual([n for _, n, _, _ in self.premises(src)], ["hA", "hB"])
        # `repo` passes the file name, so a helper theorem before the cut is not taken for it.
        src = ("theorem Conjectures.Cuts.helper (hX : X) : Y := by\n  sorry\n\n" + self.CHILDREN +
               "theorem Conjectures.Cuts.Cut0abc" + body)
        self.assertEqual([n for _, n, _, _ in A.cut_premises(src, "Cut0abc")], ["hA", "hB"])
        self.assertEqual(A.read_cut("theorem foo : True := trivial\n", "Cut0abc"),
                         ([], ["no cut theorem found (looked for `Cut0abc`)"]))
        self.assertEqual(A.read_cut("theorem Conjectures.Cuts.Cut0abc : A → B → C := by\n  sorry\n", "Cut0abc"),
                         ([], ["no premise found"]))

    def test_theorem_inside_the_namespace(self):
        src = ("namespace Conjectures.Cuts\n\n" + self.CHILDREN +
               "theorem Cut0123abcd (hA : A) (hB : B) : C := by\n  sorry\n\nend Conjectures.Cuts\n")
        self.assertEqual([n for _, n, _, _ in self.premises(src)], ["hA", "hB"])

    def test_premise_tag_keeps_the_old_source_names(self):
        self.assertEqual([A.premise_tag(k, n) for k, n in ((1, "h₁"), (2, "h2"), (1, None), (2, "hsharp"),
                                                            (1, "h₀"))],
                         ["h1", "h2", "h1", "hsharp", "h₀"])

    def test_repo_mode_scans_every_named_premise(self):
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as tmp:
            cuts = Path(tmp) / "lean" / "Conjectures" / "Cuts"
            cuts.mkdir(parents=True)
            (cuts / "CutB.lean").write_text(
                "theorem Conjectures.Cuts.CutB : A → B → C := by\n  sorry\n", encoding="utf-8")
            (cuts / "CutA.lean").write_text(
                self.CHILDREN + "theorem Conjectures.Cuts.CutA (n : ℕ)\n"
                "    (hsmall : ∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ (1000 : ℕ) → P x2)\n"
                "    (hlarge : ∀ (x : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) → P x) :\n"
                "    Q := by\n  sorry\n", encoding="utf-8")
            out = Path(tmp) / "audit.json"
            with contextlib.redirect_stdout(io.StringIO()):
                A.main(["repo", tmp, "--json", str(out)])
            import json
            report = json.loads(out.read_text(encoding="utf-8"))
            self.assertEqual(report["statements_by_kind"].get("child"), 2)
            sources = {f["source"]: {x["rule"] for x in f["findings"]} for f in report["high"]}
            self.assertIn("V1", sources["lean/Conjectures/Cuts/CutA.lean#hsmall"])
            self.assertIn("V2", sources["lean/Conjectures/Cuts/CutA.lean#hlarge"])
            # A cut whose premises cannot be read is listed, not dropped silently.
            self.assertEqual(report["cuts_not_fully_read"],
                             [{"source": "lean/Conjectures/Cuts/CutB.lean", "note": "no premise found"}])


DESK_THRESHOLD = ("∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ (1000 : ℕ) → Even x2 → "
                  "(∃ (x6 : ℕ), Nat.Prime x6 ∧ x6 ≤ x2) → ∃ (x7 : ℕ), Nat.Prime x7 ∧ x7 ≤ x2 ∧ x1 ≤ x2")


class TaskInputTests(unittest.TestCase):
    def test_task_list_accepts_object_or_bare_list(self):
        self.assertEqual(A.task_list([]), [])
        self.assertEqual(A.task_list({"tasks": [{"id": "T"}]}), [{"id": "T"}])
        self.assertEqual(A.task_list([{"id": "T"}, {"x": 1}, "junk", {"id": 3}]), [{"id": "T"}])
        self.assertEqual(A.task_list({"other": 1}), [])

    def test_repo_accepts_a_bare_task_list(self):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lean" / "Conjectures" / "Cuts").mkdir(parents=True)
            tasks = root / "tasks.json"
            tasks.write_text(json.dumps([]), encoding="utf-8")
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(A.main(["repo", str(root), "--tasks", str(tasks)]), 0)

    def test_fetch_rejects_unsafe_ids_and_sites(self):
        import json
        import tempfile
        self.assertTrue(A.safe_task_id("L-goldbach-cut-0123abcd"))
        for bad in ("../../escaped", "..", ".", "a/b", "a\\b", ""):
            self.assertFalse(A.safe_task_id(bad), bad)
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            tasks = root / "tasks.json"
            tasks.write_text(json.dumps([{"id": "../../escaped"}, {"id": ".."}]), encoding="utf-8")
            out = root / "records"
            err = io.StringIO()
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
                A.main(["fetch", "--tasks", str(tasks), "--out", str(out)])
            self.assertEqual(err.getvalue().count("skipping task id"), 2)
            self.assertEqual(sorted(p.name for p in root.rglob("*")), ["records", "tasks.json"])
            with self.assertRaises(SystemExit):
                A.main(["fetch", "--tasks", str(tasks), "--out", str(out), "--site", "file:///etc"])


class CommandLineTests(unittest.TestCase):
    def test_fail_on_before_or_after_the_subcommand(self):
        vacuous = "∀ (n : ℕ), 5 < n → n < 6 → P n"
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(A.main(["--fail-on", "high", "text", vacuous]), 1)
            self.assertEqual(A.main(["text", vacuous, "--fail-on", "high"]), 1)
            self.assertEqual(A.main(["text", vacuous]), 0)
            self.assertEqual(A.main(["text", "∀ (n : ℕ), 5 < n → n < 9 → P n", "--fail-on", "high"]), 0)


class ToolkitCommandTests(unittest.TestCase):
    def test_toolkit_scope_and_severity_gate(self):
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            names = {
                "lean/GoldbachCircleToolkit/Kit.lean": "core",
                "lean/TwistedPrimeSumGRH/Conditional.lean": "conditional",
                "lean/Examples.lean": "demo",
                "lean/Examples/DropInDemo.lean": "dropInDemo",
                "lean/Examples/Sub/Nested.lean": "nestedOutOfScope",
                "research_handoff/Scratch.lean": "scratch",
            }
            for path, name in names.items():
                path = root / path
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(f"theorem {name} (a b : ℕ) : (↑(a - b) : ℝ) ≥ 0 := by positivity\n",
                                encoding="utf-8")
            stdout = io.StringIO()
            with contextlib.redirect_stdout(stdout):
                self.assertEqual(A.main(["toolkit", str(root), "--fail-on", "high"]), 0)
            self.assertEqual(stdout.getvalue().count("[MEDIUM] J6"), 4)
            self.assertIn("Statements scanned: 4 (4 files).", stdout.getvalue())
            for name in ("core", "conditional", "demo", "dropInDemo"):
                self.assertIn(f":{name}: [MEDIUM] J6", stdout.getvalue())
            self.assertNotIn(":nestedOutOfScope:", stdout.getvalue())
            self.assertNotIn(":scratch:", stdout.getvalue())
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(A.main(["--fail-on", "medium", "toolkit", str(root)]), 1)
            with self.assertRaisesRegex(SystemExit, "repo mode expects an upstream.*") as error:
                A.main(["repo", str(root)])
            self.assertIn("audit_statements.py toolkit", str(error.exception))

    def test_toolkit_rejects_an_unrecognized_checkout(self):
        from tempfile import TemporaryDirectory

        with TemporaryDirectory() as tmp:
            with self.assertRaisesRegex(SystemExit, "toolkit mode needs Lean modules"):
                A.main(["toolkit", tmp])


class NatSubtractionTests(unittest.TestCase):
    def test_direct_guard_in_the_declaration_signature(self):
        for cast in ("((b - a : ℕ) : ℝ)", "(((b - a) : ℕ) : ℝ)", "(↑(b - a) : ℝ)"):
            for guard in ("a ≤ b", "b ≥ a"):
                with self.subTest(cast=cast, guard=guard):
                    self.assertNotIn("J6", rules(f"(a b : ℕ) (hab : {guard}) : {cast} ≤ 1"))
        self.assertNotIn("J6", rules(
            "theorem log_ge_secant (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : "
            "Real.log a + ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ Real.log b"))

    def test_other_comparisons_do_not_guard_the_cast(self):
        for stmt in (
            "(a b : ℕ) (hab : b ≤ a) : (↑(b - a) : ℝ) ≤ 1",
            "(a b : ℕ) (hab : a ≤ b + 1) : (↑(b - a) : ℝ) ≤ 1",
            "(a b c : ℕ) (h₁ : a ≤ c) (h₂ : c ≤ b) : (↑(b - a) : ℝ) ≤ 1",
            "(a b : ℕ) (h : a ≤ b ∨ True) : (↑(b - a) : ℝ) ≤ 1",
            "(a b : ℕ) : a ≤ b ∧ (↑(b - a) : ℝ) ≤ 1",
            "(a b : ℕ) (hab : a ≤ b) : ∀ (b : ℕ), (↑(b - a) : ℝ) ≤ 1",
            "(a b : ℕ) (h : (↑(b - a) : ℝ) ≤ 1) (hab : a ≤ b) : True",
        ):
            with self.subTest(stmt=stmt):
                self.assertIn("J6", rules(stmt))
    def test_real_subtraction_under_a_cast_is_not_flagged(self):
        self.assertIn("J6", rules("∀ (x5 x6 : ℕ), (↑(x5 - x6) : ℝ) ≤ 1"))
        self.assertNotIn("J6", rules("∀ (f : ℕ → ℝ) (n : ℕ), ↑((1 : ℝ) - f n) ≤ (2 : ℂ)"))
        self.assertNotIn("J6", rules("∀ (f : ℕ → ℝ) (n : ℕ), ↑(f n - if n ≤ 3 then f n else (0 : ℝ)) = (0 : ℂ)"))


class VacuousRangeTests(unittest.TestCase):
    def test_const_value_folds_casts_and_powers(self):
        self.assertEqual(A.const_value("(10 : ℝ) ^ (15 : ℕ)"), 10 ** 15)
        self.assertEqual(A.const_value("(75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)"), 75 * 10 ** 9)
        self.assertEqual(A.const_value("((10 : ℝ) ^ (17 : ℕ) + (10 : ℝ) ^ (19 : ℕ)) / 2"),
                         (10 ** 17 + 10 ** 19) // 2)
        self.assertEqual(A.const_value("(3 - 5 : ℕ)", nat=True), 0)
        self.assertIsNone(A.const_value("Real.exp 30"))
        self.assertIsNone(A.const_value("(10 : ℝ) ^ (10 : ℕ) ^ (10 : ℕ)"))

    def test_existential_threshold_under_cap(self):
        self.assertIn("V1", rules(DESK_THRESHOLD, A.HIGH))
        self.assertIn("V1", rules("∃ x1, ∀ x2 ≥ x1, x2 ≤ (10 : ℝ) ^ (12 : ℕ) → P x2"))
        self.assertIn("V1", rules("∃ (x1 : ℕ), ∀ x2 ∈ Set.Icc x1 1000, P x2"))
        self.assertIn("V1", rules("∀ (N : ℕ), ∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ N → P x2"))

    def test_threshold_without_fixed_cap_is_not_flagged(self):
        self.assertNotIn("V1", rules("∃ (x1 : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → P x2"))
        self.assertNotIn("V1", rules("∃ (x1 : ℕ), ∀ (y : ℕ), ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ y → P x2"))
        self.assertNotIn("V1", rules("∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ y : ℕ, X ≤ y → y ≤ 2*X → P X y"))
        self.assertNotIn("V1", rules("∃ N₀ : ℕ, ∀ N p : ℕ, N₀ ≤ N → let q := p^2; N ≤ 4*q^2 → P N"))
        self.assertNotIn("V1", rules("∃ (x1 : ℕ), x1 ≤ 5 ∧ ∀ (x2 : ℕ), x1 ≤ x2 → x2 ≤ 100 → P x2"))

    def test_contradictory_bounds(self):
        self.assertIn("V2", rules("∀ (x : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) → P x"))
        self.assertIn("V2", rules("∀ (x : ℝ), (75 : ℝ) * (10 : ℝ) ^ (9 : ℕ) ≤ x → x ≤ (100 : ℝ) → P x"))
        self.assertIn("V2", rules("(∀ x1 ≤ (99999999999999 : ℝ), (10 : ℝ) ^ (14 : ℕ) ≤ x1 → P x1)"))
        self.assertIn("V2", rules("∀ (n : ℕ), 5 < n → n < 6 → P n"))
        self.assertIn("V2", rules("(x : ℝ) (h1 : 10 ≤ x) (h2 : x ≤ 5) : P x"))

    def test_exponent_is_not_read_as_a_bound(self):
        # 10^10 ≤ x ≤ 10^15 is a wide range, not the interval [10, 15].
        self.assertFalse(rules("∀ (x : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (15 : ℕ) → P x") & {"V1", "V2"})
        self.assertFalse(rules("∀ (x : ℝ), (75 : ℝ) ≤ x → x ≤ (100 : ℝ) * (10 : ℝ) ^ (9 : ℕ) → P x") & {"V2"})
        self.assertFalse(rules("∀ (x : ℝ), 5 < x → x < 6 → P x") & {"V2"})
        self.assertFalse(rules("∀ (x : ℝ), 2 ≤ x → |f x - x| ≤ 0.5 * x") & {"V2"})

    def test_strip_comments_handles_nesting_and_dashes(self):
        self.assertEqual(A.strip_comments("a /- b -- c -/ d"), "a  d")
        self.assertEqual(A.strip_comments("x --/ y\nz"), "x \nz")
        self.assertEqual(A.strip_comments("/- /- -/ x -/ y"), " y")
        self.assertEqual(A.strip_comments("p -/- q"), "p -")

    def test_strip_comments_keeps_string_literals(self):
        self.assertEqual(A.strip_comments('s := "a -- b /- c" -- d'), 's := "a -- b /- c" ')
        self.assertEqual(A.strip_comments('t := "x \\" -- y" -- z'), 't := "x \\" -- y" ')
        self.assertEqual(A.strip_comments("c := '\"' -- q\nr"), "c := '\"' \nr")


class AnalyticCompactSupportTests(unittest.TestCase):
    """V3: `ContDiff ℝ ⊤ w` means analytic in current Mathlib (`n : WithTop ℕ∞`), and an
    analytic weight with compact support is 0 (goldbach-frontier ledger, F-LEAN-001)."""

    WEIGHT = "∀ (w : ℝ → ℝ), ContDiff ℝ {order} w → {support} → 0 ≤ ∑ n ∈ Finset.range N, w (n / N)"

    def weight(self, order="⊤", support="HasCompactSupport w"):
        return self.WEIGHT.format(order=order, support=support)

    def test_analytic_weight_with_compact_support_is_high(self):
        for order in ("⊤", "ω", "(⊤ : WithTop ℕ∞)", "(⊤ : ℕ∞ω)"):
            with self.subTest(order=order):
                fs = [f for f in A.scan_statement(self.weight(order)) if f["rule"] == "V3"]
                self.assertEqual(len(fs), 1)
                self.assertEqual(fs[0]["severity"], A.HIGH)
                self.assertIn("ContDiff ℝ", fs[0]["excerpt"])

    def test_smooth_weight_is_not_flagged(self):
        for order in ("∞", "(⊤ : ℕ∞)", "↑(⊤ : ℕ∞)", "((⊤ : ℕ∞) : WithTop ℕ∞)", "3", "n"):
            with self.subTest(order=order):
                self.assertNotIn("V3", rules(self.weight(order)))

    def test_support_forms(self):
        for support in ("tsupport w ⊆ Set.Icc 0 1", "Function.support w ⊆ Set.Ioo (0 : ℝ) 1",
                        "Function.support w ⊆ Metric.closedBall 0 R", "IsCompact (tsupport w)",
                        "(∀ x ∉ Set.Icc (-1 : ℝ) 1, w x = 0)",
                        "(∀ x : ℝ, x ∉ Set.Icc (-1 : ℝ) 1 → w x = 0)"):
            with self.subTest(support=support):
                self.assertIn("V3", rules(self.weight(support=support)))
        for support in ("Function.support w ⊆ Set.Ici 0", "(∀ x < 0, w x = 0)", "Continuous w"):
            with self.subTest(support=support):
                self.assertNotIn("V3", rules(self.weight(support=support)))

    def test_analytic_and_supported_must_be_the_same_function(self):
        self.assertNotIn("V3", rules("∀ (v w : ℝ → ℝ), ContDiff ℝ ⊤ v → HasCompactSupport w → P v w"))
        self.assertNotIn("V3", rules("∀ (w w' : ℝ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w' → P w w'"))
        self.assertNotIn("V3", rules("∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → 0 ≤ ∫ x in (0 : ℝ)..1, w x ^ 2"))

    def test_existential_form_and_theorem_binders(self):
        # A false existence claim: the only analytic compactly supported weight is 0.
        self.assertIn("V3", rules("∃ w : ℝ → ℝ, ContDiff ℝ ⊤ w ∧ Function.support w ⊆ Set.Ioo 0 1 ∧ "
                                  "∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), w t = 1"))
        self.assertIn("V3", rules("(φ : ℝ → ℂ) (hφ : ContDiff ℝ ω φ) (hs : HasCompactSupport φ) : P φ"))

    def test_conditions_must_hold_together(self):
        # Review of #235: under `¬` or in a disjunct, the support condition is not assumed.
        self.assertNotIn("V3", rules("∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ ¬ HasCompactSupport f"))
        self.assertNotIn("V3", rules("∃ f : ℝ → ℝ, (ContDiff ℝ ⊤ f ∨ HasCompactSupport f) ∧ f 0 = 1"))
        for stmt in (
                "∃ w : ℝ → ℝ, ¬ ContDiff ℝ ⊤ w ∧ HasCompactSupport w",
                "∀ (w : ℝ → ℝ), ¬ (ContDiff ℝ ⊤ w ∧ HasCompactSupport w)",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w ↔ HasCompactSupport w",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → (HasCompactSupport w ∨ w 0 = 0) → P w",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w → False",
                # one condition is the conclusion drawn from the other
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w",
                "∀ (w : ℝ → ℝ), HasCompactSupport w → ContDiff ℝ ⊤ w",
                ": (∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w)",
                "∀ (w : ℝ → ℝ), (ContDiff ℝ ⊤ w ∧ HasCompactSupport w) → False",
                "∀ (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w), HasCompactSupport w",
                "(w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w) : HasCompactSupport w",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → (P w → HasCompactSupport w) → Q w"):
            with self.subTest(stmt=stmt):
                self.assertNotIn("V3", rules(stmt))
        for stmt in (
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w ∧ HasCompactSupport w → P w",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → ∀ x : ℝ, HasCompactSupport w → P w x",
                "∀ (w : ℝ → ℝ), ContDiff ℝ ⊤ w → (HasCompactSupport w ∧ 0 ≤ w 0) → P w",
                "∃ (w : ℝ → ℝ) (hw : ContDiff ℝ ⊤ w), HasCompactSupport w",
                "let S := fun (w : ℝ → ℝ) (X : ℝ) => w X; ∀ w : ℝ → ℝ, ContDiff ℝ ⊤ w → "
                "Function.support w ⊆ Set.Icc 0 1 → ∀ ε : ℝ, 0 < ε → S w ε = 0",
                # the whole statement in brackets after the colon, as frozen Task statements are
                ": (have S : (ℝ → ℝ) → ℝ → ℝ := fun (w : ℝ → ℝ) (X : ℝ) => w X; ∀ (w : ℝ → ℝ), "
                "ContDiff ℝ ⊤ w → Function.support w ⊆ Set.Icc 0 1 → ∀ ε : ℝ, 0 < ε → S w ε = 0)",
                "∀ (w : ℝ → ℝ), P w → (ContDiff ℝ ⊤ w ∧ HasCompactSupport w)"):
            with self.subTest(stmt=stmt):
                self.assertIn("V3", rules(stmt, A.HIGH))

    def test_high_only_on_real_or_complex_domains(self):
        # Review of #235: on the one-point type `Fin 0 → ℝ` the constant 1 is analytic and
        # compactly supported, so the finding is only a prompt to check.
        fin0 = "∃ f : (Fin 0 → ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ HasCompactSupport f ∧ f 0 = 1"
        self.assertEqual([(f["rule"], f["severity"]) for f in A.scan_statement(fin0) if f["rule"] == "V3"],
                         [("V3", A.MEDIUM)])
        for stmt, sev in (("∀ (w : E → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w → P w", A.MEDIUM),
                          ("ContDiff ℝ ⊤ w → HasCompactSupport w → P w", A.MEDIUM),
                          ("∀ (w : ℂ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w → P w", A.HIGH),
                          ("∀ (v w : ℝ → ℝ), ContDiff ℝ ⊤ w → HasCompactSupport w → P v", A.HIGH)):
            with self.subTest(stmt=stmt):
                self.assertEqual([f["severity"] for f in A.scan_statement(stmt) if f["rule"] == "V3"], [sev])

    def test_entire_functions(self):
        self.assertIn("V3", rules("∀ (f : ℂ → ℂ), Differentiable ℂ f → HasCompactSupport f → P f"))
        self.assertIn("V3", rules("∀ (f : ℂ → ℂ), ContDiff ℂ ∞ f → HasCompactSupport f → P f"))
        self.assertIn("V3", rules("∀ (f : ℝ → ℝ), AnalyticOnNhd ℝ f Set.univ → HasCompactSupport f → P f"))
        self.assertNotIn("V3", rules("∀ (f : ℂ → ℂ), Differentiable ℝ f → HasCompactSupport f → P f"))
        self.assertNotIn("V3", rules("∀ (f : ℂ → ℂ), ContDiff ℂ 0 f → HasCompactSupport f → P f"))
        self.assertNotIn("V3", rules("∀ (f : ℂ → ℂ) (U : Set ℂ), DifferentiableOn ℂ f U → "
                                     "HasCompactSupport f → P f"))

    def test_comment_is_ignored(self):
        self.assertNotIn("V3", rules(self.weight("∞") + " -- not ContDiff ℝ ⊤ w"))

    def test_toolkit_smooth_bump_statements_stay_clean(self):
        # HyperbolicLaplacianKit pairs `ContDiff ℝ ∞ f` with `HasCompactSupport f`, the correct form.
        for rel in ("lean/GoldbachCircleToolkit/HyperbolicLaplacianKit.lean",
                    "lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean"):
            src = (ROOT / rel).read_text(encoding="utf-8")
            stmts = A.statements_in_file(src)
            self.assertTrue(stmts, rel)
            flagged = [name for name, stmt in stmts if "V3" in rules(stmt)]
            self.assertEqual(flagged, [], rel)
        green = ("{f g : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) "
                 "(hc : HasCompactSupport f) (v : ℂ) : P f g v")
        self.assertNotIn("V3", rules(green))
        self.assertIn("V3", rules(green.replace("ContDiff ℝ ∞ f", "ContDiff ℝ ⊤ f")))

    def test_support_scan_is_linear_on_long_input(self):
        import time
        stmt = "ContDiff ℝ ⊤ w → " + "∀ x ∉ Set.Icc " * 20000 + "a b, w x = 1"
        t0 = time.perf_counter()
        self.assertEqual(A.scan_analytic_support(stmt), [])
        self.assertLess(time.perf_counter() - t0, 1.0)

    def test_pair_check_is_bounded_on_many_occurrences(self):
        # 3000 × 3000 pairs, none of them joint: the check stops after 16 of each.
        import time
        stmt = ("∀ (w : ℝ → ℝ), " + "ContDiff ℝ ⊤ w → " * 3000 +
                "¬ HasCompactSupport w ∧ " * 3000 + "True")
        t0 = time.perf_counter()
        self.assertEqual(A.scan_analytic_support(stmt), [])
        self.assertLess(time.perf_counter() - t0, 1.0)


class RepoMappingTests(unittest.TestCase):
    def test_details_only_audit_requires_a_saved_record(self):
        import json
        import tempfile

        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            det = root / "details"
            det.mkdir()
            args = ["repo", str(root), "--details", str(det)]
            with self.assertRaisesRegex(SystemExit, "repo mode expects an upstream.*"):
                A.main(args)
            (det / "T1.json").write_text(json.dumps({"id": "T1", "statement": "True"}), encoding="utf-8")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                self.assertEqual(A.main(args), 0)
            self.assertIn("Statements scanned: 1", output.getvalue())

    def test_shared_wording_is_not_matched_to_a_task(self):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            cuts = root / "lean" / "Conjectures" / "Cuts"
            cuts.mkdir(parents=True)
            for name, lo in (("CutA", "1 < x1"), ("CutB", "2 < x1")):
                (cuts / f"{name}.lean").write_text(
                    "-- child 1 en: Large range.\n-- child 2 en: Unique wording.\n"
                    f"theorem Conjectures.Cuts.{name}\n"
                    f"    (h₁ : ∀ (x1 : ℝ), {lo} → x1 ≤ (1 : ℝ) → P x1)\n"
                    "    (h₂ : ∀ (x1 : ℝ), 0 < x1 → P x1) :\n    True := by trivial\n",
                    encoding="utf-8")
            (cuts / "CutB.lean").write_text((cuts / "CutB.lean").read_text(encoding="utf-8").replace(
                "Unique wording", "Other wording"), encoding="utf-8")
            tasks = root / "tasks.json"
            tasks.write_text(json.dumps({"tasks": [
                {"id": "T1", "plain_statement": {"en": "Large range."}},
                {"id": "T2", "plain_statement": {"en": "Unique wording."}}]}), encoding="utf-8")
            out = root / "audit.json"
            with contextlib.redirect_stdout(io.StringIO()):
                A.main(["repo", str(root), "--tasks", str(tasks), "--json", str(out)])
            rep = json.loads(out.read_text(encoding="utf-8"))
        # Both "Large range." premises are vacuous, but two cuts share that wording,
        # so neither is attributed to T1; the unique wording is matched to T2.
        self.assertEqual(rep["open_flagged"], [])
        self.assertEqual([r["candidates"] for r in rep["ambiguous_flagged"]], [["T1"], ["T1"]])
        self.assertEqual(rep["statements_by_kind"], {"child": 4})

    def test_details_give_exact_open_statements(self):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lean" / "Conjectures" / "Cuts").mkdir(parents=True)
            tasks = root / "tasks.json"
            tasks.write_text(json.dumps({"tasks": [{"id": "T1", "plain_statement": {"en": "x"}},
                                                   {"id": "T2", "plain_statement": {"en": "y"}}]}),
                             encoding="utf-8")
            det = root / "details"
            det.mkdir()
            (det / "T1.json").write_text(json.dumps({"id": "T1", "statement":
                "∀ (x : ℝ), (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) → P x"}),
                encoding="utf-8")
            (det / "T2.json").write_text(json.dumps({"id": "T2", "statement":
                "∀ (x : ℝ), (10 : ℝ) ^ (10 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (15 : ℕ) → P x"}),
                encoding="utf-8")
            out = root / "audit.json"
            with contextlib.redirect_stdout(io.StringIO()):
                A.main(["repo", str(root), "--tasks", str(tasks), "--details", str(det), "--json", str(out)])
            rep = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual([r["id"] for r in rep["open_flagged"]], ["T1"])
        self.assertEqual(rep["statements_by_kind"], {"open-task": 2})


class SafetyRegressionTests(unittest.TestCase):
    def test_huge_constant_bound_formats_safely(self):
        stmt = "∀ (x : ℝ), (2 ^ 4096) ^ 4 ≤ x → x ≤ 1 → P x"
        fs = A.scan_statement(stmt)
        v2 = [f for f in fs if f["rule"] == "V2"]
        self.assertEqual(len(v2), 1)
        self.assertIn("~2^", v2[0]["detail"])

    def test_j6_nat_sub_cast_is_linear_on_long_input(self):
        import time
        for stmt in ("((a - b) : ℕ) : ℝ", "(a - b : ℕ) : ℝ"):
            self.assertIn("J6", [f["rule"] for f in A.scan_statement(stmt)])
        t0 = time.perf_counter()
        self.assertEqual(A.scan_statement("(" + "a - " * 5000), [])
        self.assertLess(time.perf_counter() - t0, 1.0)


class CutTreePreflightTests(unittest.TestCase):
    SCRIPT = ROOT / "scripts" / "audit_statements.py"

    def run_cut_tree_json(self, payload, extra_args=()):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            manifest = Path(tmp) / "plan.json"
            manifest.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8", newline="\n")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = A.main(["cut-tree", str(manifest), "--json", *extra_args])
            return rc, json.loads(buf.getvalue())

    def test_clean_dag_passes_with_expected_json_schema(self):
        plan = {
            "nodes": [
                {
                    "id": "cut_minor",
                    "statement": "theorem cut_minor (N : ℕ) (hN : 4 ≤ N) : 0 ≤ (N : ℝ) := by positivity",
                    "depends_on": [],
                },
                {
                    "id": "cut_major",
                    "statement": "∀ (n : ℕ), 2 ≤ n → (1 : ℝ) ≤ (n : ℝ)",
                    "depends_on": [],
                },
                {
                    "id": "cut_combine",
                    "statement": CLEAN,
                    "depends_on": ["cut_minor", "cut_major"],
                },
            ]
        }
        rc, rep = self.run_cut_tree_json(plan)
        self.assertEqual(rc, 0)
        self.assertTrue(rep["ok"])
        self.assertEqual(rep["node_count"], 3)
        self.assertEqual(rep["blocking_nodes"], [])
        self.assertEqual(rep["cycle_errors"], [])
        self.assertEqual([n["id"] for n in rep["nodes"]], ["cut_minor", "cut_major", "cut_combine"])
        for node in rep["nodes"]:
            self.assertEqual(node["verdict"], "PASS")
            self.assertEqual(node["high_count"], 0)
            self.assertEqual(node["medium_count"], 0)
            self.assertEqual(node["findings"], [])

    def test_cyclic_self_loop_and_missing_dependency_rejection(self):
        cyclic = {
            "nodes": [
                {"id": "c1", "statement": CLEAN, "depends_on": ["c3"]},
                {"id": "c2", "statement": CLEAN, "depends_on": ["c1"]},
                {"id": "c3", "statement": CLEAN, "depends_on": ["c2"]},
                {"id": "c_tail", "statement": CLEAN, "depends_on": ["c1", "c_missing", "c_tail"]},
            ]
        }
        rc, rep = self.run_cut_tree_json(cyclic)
        self.assertEqual(rc, 1)
        self.assertFalse(rep["ok"])
        self.assertTrue(any("dependency cycle detected: c1 -> c3 -> c2 -> c1" in e or "dependency cycle detected:" in e
                            for e in rep["cycle_errors"]))
        self.assertIn("node 'c_tail' depends on unknown node 'c_missing'", rep["cycle_errors"])
        self.assertIn("self-loop on node 'c_tail'", rep["cycle_errors"])

    def test_vacuous_v1_v2_v3_and_tautology_subgoals_are_rejected(self):
        plan = {
            "shared_prelude": "import Mathlib\nvariable (w : ℝ → ℝ)",
            "cuts": [
                {
                    "id": "v1_cap",
                    "lean_statement": DESK_THRESHOLD,
                },
                {
                    "id": "v2_bounds",
                    "signature": "theorem sub_v2 (x : ℝ) (h1 : (10 : ℝ) ^ (15 : ℕ) ≤ x) (h2 : x ≤ (10 : ℝ) ^ (10 : ℕ)) : P x",
                    "depends_on": ["v1_cap"],
                },
                {
                    "id": "v3_analytic_bump",
                    "code": "ContDiff ℝ ⊤ w → HasCompactSupport w → P w",
                },
                {
                    "id": "t1_true",
                    "statement": "theorem sub_true (n : ℕ) : 4 ≤ n → True := by intros; trivial",
                },
                {
                    "id": "t1_refl",
                    "statement": "∀ (x : ℝ), x + 1 = x + 1",
                },
                {
                    "id": "ok_node",
                    "statement": CLEAN,
                },
            ],
        }
        rc, rep = self.run_cut_tree_json(plan)
        self.assertEqual(rc, 1)
        self.assertFalse(rep["ok"])
        self.assertEqual(
            rep["blocking_nodes"],
            ["v1_cap", "v2_bounds", "v3_analytic_bump", "t1_true", "t1_refl"],
        )
        by_id = {n["id"]: n for n in rep["nodes"]}
        self.assertIn("V1", {f["rule"] for f in by_id["v1_cap"]["findings"]})
        self.assertIn("V2", {f["rule"] for f in by_id["v2_bounds"]["findings"]})
        self.assertIn("V3", {f["rule"] for f in by_id["v3_analytic_bump"]["findings"]})
        self.assertIn("T1", {f["rule"] for f in by_id["t1_true"]["findings"]})
        self.assertIn("T1", {f["rule"] for f in by_id["t1_refl"]["findings"]})
        self.assertEqual(by_id["ok_node"]["verdict"], "PASS")

    def test_j1_warning_vs_fail_on_medium_and_j3_high_rejection(self):
        warn_only = [
            {"id": "j1_warn", "statement": "∀ (f : ℕ → ℝ), 0 ≤ ∑' n : ℕ, (f n) ^ 2"},
            {"id": "clean_leaf", "statement": CLEAN, "depends_on": ["j1_warn"]},
        ]
        rc_high, rep_high = self.run_cut_tree_json(warn_only, extra_args=("--fail-on", "high"))
        self.assertEqual(rc_high, 0)
        self.assertTrue(rep_high["ok"])
        self.assertEqual(rep_high["blocking_nodes"], [])
        self.assertEqual(rep_high["nodes"][0]["verdict"], "WARN")
        self.assertEqual(rep_high["nodes"][0]["medium_count"], 1)

        rc_med, rep_med = self.run_cut_tree_json(warn_only, extra_args=("--fail-on", "medium"))
        self.assertEqual(rc_med, 1)
        self.assertFalse(rep_med["ok"])
        self.assertEqual(rep_med["blocking_nodes"], ["j1_warn"])
        self.assertEqual(rep_med["nodes"][0]["verdict"], "FAIL")

        j3_high = [{"id": "j3_norm", "statement": "∀ g : ℝ → ℂ, (∫ t : ℝ, ‖g t‖ ^ 2) ≤ 1 → P g"}]
        rc_j3, rep_j3 = self.run_cut_tree_json(j3_high)
        self.assertEqual(rc_j3, 1)
        self.assertFalse(rep_j3["ok"])
        self.assertEqual(rep_j3["blocking_nodes"], ["j3_norm"])
        self.assertIn("J3", {f["rule"] for f in rep_j3["nodes"][0]["findings"]})

    def test_stdin_cli_subprocess_and_human_table(self):
        import json
        import subprocess
        payload = {
            "nodes": [
                {"id": "step_ok", "statement": CLEAN, "depends_on": []},
                {"id": "step_warn", "statement": "∀ (f : ℕ → ℝ), 0 ≤ ∑' n : ℕ, f n", "depends_on": ["step_ok"]},
            ]
        }
        proc = subprocess.run(
            [sys.executable, str(self.SCRIPT), "cut-tree", "-", "--json"],
            input=json.dumps(payload, ensure_ascii=False),
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        rep = json.loads(proc.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(rep["node_count"], 2)
        self.assertEqual(rep["nodes"][1]["verdict"], "WARN")

        # Human summary table mode
        proc_human = subprocess.run(
            [sys.executable, str(self.SCRIPT), "cut-tree", "-"],
            input=json.dumps(payload, ensure_ascii=False),
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(proc_human.returncode, 0, proc_human.stderr)
        self.assertIn("Cut-tree preflight: PASS", proc_human.stdout)
        self.assertIn("step_warn | WARN", proc_human.stdout)

    def test_directory_of_lean_files_mode(self):
        import json
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "StepA.lean").write_text(
                "import StepB\ntheorem step_a (n : ℕ) : 4 ≤ n → (0 : ℝ) ≤ (n : ℝ) := by sorry\n",
                encoding="utf-8",
                newline="\n",
            )
            (root / "StepB.lean").write_text(
                "import StepA\ntheorem step_b (x : ℝ) : (10 : ℝ) ^ (15 : ℕ) ≤ x → x ≤ (10 : ℝ) ^ (10 : ℕ) → P x := by sorry\n",
                encoding="utf-8",
                newline="\n",
            )
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = A.main(["cut-tree", str(root), "--json"])
            rep = json.loads(buf.getvalue())
            self.assertEqual(rc, 1)
            self.assertFalse(rep["ok"])
            self.assertEqual(rep["node_count"], 2)
            self.assertEqual(rep["blocking_nodes"], ["StepB"])
            self.assertTrue(any("dependency cycle detected" in e for e in rep["cycle_errors"]))


if __name__ == "__main__":
    unittest.main()
