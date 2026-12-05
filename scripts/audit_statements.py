#!/usr/bin/env python3
"""Junk-value audit for Lean statements and proofs (Python standard library only).

Lean and Mathlib give total functions a value where the mathematics leaves them
undefined: a divergent `∑'` is 0, a non-multipliable `∏'` is 1, the integral of a
non-integrable function is 0, `deriv` of a non-differentiable function is 0,
`x / 0 = 0`, `Real.log 0 = 0`, `Real.sqrt (-1) = 0`, `(3 - 5 : ℕ) = 0`, the
`sSup` of an unbounded set of reals is 0, `(⊤ : ℝ≥0∞).toReal = 0`, and
`riemannZeta 1` is a finite constant. A frozen statement that leans on one of
these can be proved or refuted for reasons unrelated to the mathematics it was
meant to encode.

Example: the accepted refutation `Conjectures.Cuts.Refute3b538edaab3251e40f95b467`
of `L-goldbach-li-liu-spectral-norm-region` uses a divergent `∑'` (value 0) and an
L² bound over all `g` with no square-integrability hypothesis (`∫ ‖g‖² = 0` for
g(t) = t^(-1/2) on (0, δ), at every scale).

Rules V1 and V2 catch a related failure: a quantified variable with no admissible
value, e.g. `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ 1000 → …` (take x1 = 1001) or
`10^15 ≤ x → x ≤ 10^10 → …`. Such a statement holds vacuously.
Rule V3 catches a function class with one member: `ContDiff ℝ ⊤ f` means analytic
in current Mathlib (smooth is `ContDiff ℝ ∞ f`), and an analytic function with
compact support on ℝ is 0, so `∀ f : ℝ → ℝ, ContDiff ℝ ⊤ f → HasCompactSupport f → …`
is a statement about f = 0 only.

Usage:
  audit_statements.py text 'STATEMENT'          scan one statement
  audit_statements.py file PATH.lean [...]      scan theorem statements in files
  audit_statements.py toolkit [ROOT]           scan the toolkit's Lean modules and examples
  audit_statements.py proofs PATH.lean [...]    find junk-value lemmas in proofs
  audit_statements.py cut-tree INPUT [--json] [--fail-on {high,medium}]
      preflight a multi-agent Planner cut/subgoal DAG (JSON manifest, '-' for stdin, or .lean dir)
  audit_statements.py repo ROOT [--tasks T.json] [--catalogue C.json] [--details DIR] [--json OUT] [--md OUT]
      audit research/gaps.json and every Cut/Task/Refute file of a goldbach-proofs checkout
  audit_statements.py fetch --tasks T.json --out DIR
      save the public task record (with the frozen statement) of every listed task;
      the only command that uses the network

Exit status: 0, or 1 when `--fail-on high` is given and a HIGH finding exists.
The rules are heuristics: a finding means "check this by hand", not "this is wrong".
"""

import argparse
import ast
import io
import json
import math
import re
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

HIGH, MEDIUM, LOW = "HIGH", "MEDIUM", "LOW"
SEVERITY_RANK = {HIGH: 0, MEDIUM: 1, LOW: 2}

RULES = {
    "J1": "Unguarded `∑'` (tsum): a divergent series has value 0.",
    "J1D": "`∑'` of a Dirichlet-type series in a free exponent: value 0 wherever it diverges.",
    "J2": "Unguarded `∏'` (tprod): a non-multipliable product has value 1.",
    "J2D": "`∏'` of an Euler-type product in a free complex exponent: value 1 wherever it fails to converge.",
    "J3": "Integral norm hypothesis on a quantified function with no integrability guard: "
          "for a non-integrable g the integral is 0, so the hypothesis holds at every scale.",
    "J3B": "Integral of a quantified function with no integrability guard: value 0 if not integrable.",
    "J4": "`deriv`/`fderiv`/`iteratedDeriv`: value 0 where the function is not differentiable.",
    "J4L": "`logDeriv` = f'/f: value 0 at zeros of f and where f is not differentiable.",
    "J5": "Value at a pole: `riemannZeta 1`, `LFunction` at s = 1 and `Gamma` at 0, -1, -2, ... are finite junk constants.",
    "J6": "Cast of a natural-number subtraction: `↑(a - b) = 0` when b > a.",
    "J7": "Cast of a natural-number division: `↑(a / b)` rounds down, and `a / 0 = 0`.",
    "J8": "Division or inverse by a term that can vanish (`x / 0 = 0`, `0⁻¹ = 0`).",
    "J9": "`Real.log`/`Real.sqrt`/real power of an argument that may be nonpositive "
          "(`log 0 = 0`, `log (-x) = log x`, `sqrt (-1) = 0`, negative bases use a cosine factor).",
    "J10": "`sSup`/`sInf`/`⨆`/`⨅`: value 0 on unbounded or empty sets of reals.",
    "J11": "`limUnder`/`lim`/`limsup`/`liminf`: junk value when the limit does not exist.",
    "J12": "`toReal`/`toNNReal`/`toNat`: `(⊤ : ℝ≥0∞).toReal = 0`, `(-3 : ℤ).toNat = 0`.",
    "J13": "`Classical.choose`/`Classical.epsilon` in a statement: the chosen value is unspecified.",
    "V1": "Existential threshold under a fixed cap: in `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ C → …` "
          "the witness x1 = C + 1 empties the range, so the statement holds vacuously.",
    "V2": "Contradictory constant bounds on a quantified variable (`10^15 ≤ x → x ≤ 10^10 → …`): "
          "the range is empty, so the statement holds vacuously.",
    "V3": "Analytic function with compact support: in current Mathlib `ContDiff 𝕜 ⊤ f` (or `ω`) means "
          "analytic, and on ℝ or ℂ no nonzero analytic or entire function has compact support. A statement "
          "that assumes both is only about f = 0; one that asserts both of a nonzero f is false. HIGH when f "
          "is declared on ℝ or ℂ, MEDIUM for another domain (on a one-point type both can hold). "
          "Smooth is `ContDiff 𝕜 ∞ f`.",
    "P1": "A proof closes its statement by refuting one of the statement's own premises "
          "(vacuous closure): check whether the contradiction is mathematical or a junk value.",
    "T1": "Trivial or tautological subgoal (`True` conclusion, `False` premise, premise-restated "
          "conclusion, or reflexive `x = x`).",
}

PROOF_LEMMAS = {
    "tsum_eq_zero_of_not_summable": "J1", "tprod_eq_one_of_not_multipliable": "J2",
    "integral_undef": "J3", "intervalIntegral.integral_undef": "J3",
    "integral_non_aestronglyMeasurable": "J3", "setIntegral_undef": "J3",
    "deriv_zero_of_not_differentiableAt": "J4", "fderiv_zero_of_not_differentiableAt": "J4",
    "Real.sSup_of_not_bddAbove": "J10", "Real.iSup_of_not_bddAbove": "J10",
    "Real.sInf_of_not_bddBelow": "J10", "csSup_of_not_bddAbove": "J10",
    "Real.sSup_empty": "J10", "ENNReal.toReal_top": "J12", "riemannZeta_one": "J5",
    "Complex.Gamma_neg_nat_eq_zero": "J5", "Complex.Gamma_zero": "J5",
}

_LEMMA_RE = re.compile(r"(?<![\w.])(%s)(?![\w'])" % "|".join(
    re.escape(k) for k in sorted(PROOF_LEMMAS, key=len, reverse=True)))

GUARD_WORDS = ("Continuous", "Integrable", "IntegrableOn", "MemLp", "Memℒp",
               "IntervalIntegrable", "ContinuousOn", "Differentiable", "ContDiff",
               "ContDiffOn", "HasCompactSupport", "LocallyIntegrable")


_TOK_OUTSIDE = re.compile(r'/-|--|"')
_TOK_INSIDE = re.compile(r"/-|-/")


def strip_comments(src):
    """Remove `--` line comments and nested `/- -/` block comments. String literals
    are kept verbatim, so a `--` inside `"..."` is not a comment; the character
    literal `'"'` does not open a string."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        m = (_TOK_INSIDE if depth else _TOK_OUTSIDE).search(src, i)
        if m is None:
            if not depth:
                out.append(src[i:])
            break
        if depth:
            depth += 1 if m.group(0) == "/-" else -1
            i = m.end()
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
            depth, i = 1, m.end()
        else:
            k = src.find("\n", j)
            i = n if k < 0 else k
    return "".join(out)


def balanced_from(text, start, open_ch="(", close_ch=")"):
    depth = 0
    for j in range(start, len(text)):
        c = text[j]
        if c == open_ch:
            depth += 1
        elif c == close_ch:
            depth -= 1
            if depth == 0:
                return j
    return len(text) - 1


FUNC_BINDER = re.compile(
    r"(?:∀|(?<!fun )(?<!fun)\()\s*\(?\s*((?:[A-Za-z_][\w'₀-₉]*\s+)*[A-Za-z_][\w'₀-₉]*)\s*:\s*([^,()]*?→\s*[ℂℝ])\s*\)?")


def _in_fun_binders(text, i):
    """True if the binder group starting at `i` belongs to a `fun`/`λ` binder list."""
    k = i - 1
    while k >= 0:
        while k >= 0 and text[k] == " ":
            k -= 1
        if k >= 0 and text[k] == ")":
            depth = 0
            while k >= 0:
                if text[k] == ")":
                    depth += 1
                elif text[k] == "(":
                    depth -= 1
                    if depth == 0:
                        break
                k -= 1
            k -= 1
            continue
        return text[max(0, k - 2):k + 1] in ("fun",) or (k >= 0 and text[k] == "λ")
    return False


def function_variables(stmt):
    """Names bound by `∀` or by theorem binders to a type ending in `→ ℂ` or `→ ℝ`
    (binders of `fun` are local definitions and are skipped)."""
    names = set()
    for m in FUNC_BINDER.finditer(stmt):
        if stmt[m.start()] == "(" and _in_fun_binders(stmt, m.start()):
            continue
        if m.group(1).split()[0] in ("have", "let", "show", "fun"):
            continue
        for name in m.group(1).split():
            names.add(name)
    return names


def guarded(stmt, name):
    pat = re.compile(r"\b(?:%s)\b[^,→]{0,40}\b%s\b" % ("|".join(GUARD_WORDS), re.escape(name)))
    return bool(pat.search(stmt))


def integral_spans(stmt):
    """(start, end, body) for each `∫ ...` up to the closing bracket of its group."""
    spans = []
    for m in re.finditer(r"∫", stmt):
        depth, j = 0, m.start()
        while j < len(stmt):
            c = stmt[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and c in "≤<=→∧∨" and j > m.start() + 2:
                break
            j += 1
        spans.append((m.start(), j, stmt[m.start():j]))
    return spans


def in_hypothesis(stmt, start, end):
    """Heuristic: the comparison containing this integral is followed by `→`."""
    tail = stmt[end:end + 120]
    m = re.match(r"\s*\)*\s*(≤|<|=)\s*", tail)
    if m:
        k = end + m.end()
        depth = 0
        while k < len(stmt):
            c = stmt[k]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                if depth == 0:
                    break
                depth -= 1
            elif depth == 0 and c in "→,":
                return c == "→"
            k += 1
        return False
    m2 = re.match(r"\s*\)*\s*→", tail)
    return bool(m2)


# Recognize only simple, top-level declaration hypotheses. Quantified premises
# and comparisons in the conclusion are deliberately outside this heuristic.
_SIMPLE_NAME = r"[A-Za-z_][\w']*"
_DECL_PREFIX = re.compile(r"(?:(?:private\s+)?(?:theorem|lemma)\s+[^\s:(\[{]+\s*)?")
_NAMED_BINDER = re.compile(rf"({_SIMPLE_NAME}(?:\s+{_SIMPLE_NAME})*)\s*:\s*(.+)")
_DIRECT_ORDER = re.compile(rf"({_SIMPLE_NAME})\s*(≤|≥)\s*({_SIMPLE_NAME})")
_NAT_DIFFERENCE = re.compile(rf"({_SIMPLE_NAME})\s+-\s+({_SIMPLE_NAME})(?:\s*:\s*ℕ)?")
_LOCAL_BINDING = re.compile(r'\b(?:fun|let|have|match|by|if|do)\b|->|[∀∃λ∑∏∫⨆⨅→|"«]')


def _nat_sub_guards(stmt):
    """Return the conclusion offset and directly guarded (minuend, subtrahend) pairs."""
    start = _DECL_PREFIX.match(stmt).end()
    guards = set()
    naturals = set()
    bound_names = set()
    while start < len(stmt) and stmt[start] in "({[⦃":
        end = _close_of(stmt, start)
        binder = _NAMED_BINDER.fullmatch(stmt[start + 1:end].strip())
        if binder is None:
            return len(stmt), set()
        names, typ = binder.groups()
        names = set(names.split())
        if names & bound_names:
            return len(stmt), set()  # binder shadowing is outside this heuristic
        bound_names.update(names)
        if m := _DIRECT_ORDER.fullmatch(typ):
            left, op, right = m.groups()
            if {left, right} <= naturals:
                guards.add((right, left) if op == "≤" else (left, right))
        if typ in ("ℕ", "Nat"):
            naturals.update(names)
        start = end + 1
        while start < len(stmt) and stmt[start].isspace():
            start += 1
    if guards and stmt[start:start + 1] == ":" and not _LOCAL_BINDING.search(stmt, start + 1):
        return start, guards
    return len(stmt), set()


def scan_statement(stmt):
    """Return a list of findings (rule, severity, excerpt) for one statement."""
    s = strip_comments(stmt)
    flat = " ".join(s.split())
    findings = []

    def add(rule, sev, pos, width=90):
        a = max(0, pos - 20)
        findings.append({"rule": rule, "severity": sev, "excerpt": flat[a:a + width]})

    has_summable = "Summable" in flat or "HasSum" in flat
    for m in re.finditer(r"∑'|\btsum\b", flat):
        window = flat[m.start():m.start() + 160]
        dirichlet = re.search(r"\(\s*[\w↑]+\s*:\s*ℂ\s*\)\s*\^\s*\(?\s*[A-Za-z_]", window) or \
            re.search(r"\^\s*\(?-?\s*\(?[A-Za-z_][\w']*\s*[+\-]?", window) and "ℂ" in window
        if dirichlet and not has_summable:
            add("J1D", HIGH, m.start())
        else:
            add("J1", LOW if has_summable else MEDIUM, m.start())
    has_mult = "Multipliable" in flat or "HasProd" in flat
    for m in re.finditer(r"∏'|\btprod\b", flat):
        window = flat[m.start():m.start() + 200]
        euler = "ℂ" in window and re.search(r"\^\s*\(?\s*-?\s*\(?[A-Za-z_][\w']*", window)
        if euler and not has_mult:
            add("J2D", HIGH, m.start())
        else:
            add("J2", LOW if has_mult else MEDIUM, m.start())

    fvars = function_variables(flat)
    unguarded = {v for v in fvars if not guarded(flat, v)}
    for start, end, body in integral_spans(flat):
        used = {v for v in unguarded if re.search(r"(?<![\w'])%s(?![\w'])" % re.escape(v), body)}
        if not used:
            continue
        normish = "‖" in body or "^ 2" in body or "^ (2" in body or "abs" in body
        if normish and in_hypothesis(flat, start, end):
            add("J3", HIGH, start, 120)
        else:
            add("J3B", MEDIUM, start, 120)

    for m in re.finditer(r"\b(?:deriv|fderiv|iteratedDeriv|derivWithin)\b", flat):
        add("J4", MEDIUM, m.start())
    for m in re.finditer(r"\blogDeriv\b", flat):
        add("J4L", MEDIUM, m.start())
    guard_one = "≠ 1" in flat
    for m in re.finditer(r"\b(riemannZeta|LFunction|Gamma)\b\s*", flat):
        k = m.end()
        if m.group(1) == "LFunction":
            add("J5", LOW, m.start())
            continue
        if k < len(flat) and flat[k] == "(":
            arg = flat[k + 1:balanced_from(flat, k)]
        else:
            arg = re.match(r"[^\s()]*", flat[k:]).group(0)
        if re.fullmatch(r"[0-9./\s:ℂℝ()]*", arg) and arg.strip("() ") not in ("1", "0", "1 : ℂ"):
            continue
        variable = re.search(r"[A-Za-z_]", re.sub(r"Complex\.I|Real\.pi|ℂ|ℝ", "", arg))
        sev = MEDIUM if (m.group(1) == "riemannZeta" and variable and "+" in arg and not guard_one) else LOW
        add("J5", sev, m.start())

    conclusion_start, nat_guards = _nat_sub_guards(flat)

    def guarded_difference(operand, pos):
        return (pos > conclusion_start and
                (difference := _NAT_DIFFERENCE.fullmatch(_unwrap(operand))) is not None and
                difference.groups() in nat_guards)

    for m in re.finditer(r"↑\s*\(", flat):
        j = balanced_from(flat, m.end() - 1)
        inner = flat[m.end():j]
        if re.search(r":\s*[ℝℂℤℚ]", inner):
            continue  # an explicit ℝ/ℂ/ℤ/ℚ term inside: the subtraction is not in ℕ
        if re.search(r"\s-\s", "".join(c if d == 0 else " " for d, c in _depth_map(inner))):
            if not guarded_difference(inner, m.start()):
                add("J6", MEDIUM, m.start())
        elif re.search(r"\s/\s", "".join(c if d == 0 else " " for d, c in _depth_map(inner))):
            add("J7", LOW, m.start())
    for m in re.finditer(r":\s*ℕ\s*\)\s*:\s*[ℝℂℤ]", flat):
        k = m.start() - 1
        while k >= 0 and flat[k].isspace():
            k -= 1
        wrapped = k >= 0 and flat[k] == ")"
        if wrapped:
            k -= 1
        end = k + 1
        while k >= 0 and flat[k] not in "():":
            k -= 1
        if k < 0 or flat[k] != "(" or " - " not in flat[k + 1:end]:
            continue
        operand = flat[k + 1:end]
        if wrapped:
            j = k - 1
            while j >= 0 and flat[j].isspace():
                j -= 1
            if j < 0 or flat[j] != "(":
                continue
            k = j
        if not guarded_difference(operand, k):
            add("J6", MEDIUM, k)

    for m in re.finditer(r"(?:/|⁻¹)", flat):
        if m.group(0) == "/":
            after = flat[m.end():m.end() + 60]
            if re.match(r"\s*\(?\s*(?:Real\.log|\(?[\w↑.]+\s*-\s)", after) or \
                    re.match(r"\s*\(?\s*(?:DirichletCharacter\.)?LFunction", after) or \
                    re.match(r"\s*\(?\s*riemannZeta", after):
                add("J8", LOW, m.start())

    for m in re.finditer(r"\b(?:Real\.log|Real\.sqrt|Real\.logb)\s*\(", flat):
        j = balanced_from(flat, m.end() - 1)
        inner = flat[m.end():j]
        top = "".join(c if d == 0 else " " for d, c in _depth_map(inner))
        if re.search(r"\s-\s", top):
            add("J9", LOW, m.start())
    for m in re.finditer(r"\b(?:sSup|sInf|iSup|iInf)\b|⨆|⨅", flat):
        add("J10", MEDIUM, m.start())
    for m in re.finditer(r"\b(?:limUnder|Filter\.limsup|Filter\.liminf|limsup|liminf)\b|\blim\b", flat):
        add("J11", MEDIUM, m.start())
    for m in re.finditer(r"\.(?:toReal|toNNReal|toNat)\b|\b(?:ENNReal\.toReal|Int\.toNat)\b", flat):
        add("J12", LOW, m.start())
    for m in re.finditer(r"\bClassical\.(?:choose|epsilon)\b", flat):
        add("J13", LOW, m.start())
    for pos, _name, sev in scan_analytic_support(flat):
        add("V3", sev, pos, 120)
    findings += scan_ranges(flat)
    return findings


def _depth_map(text):
    depth = 0
    for c in text:
        if c in ")]}":
            depth -= 1
        yield depth, c
        if c in "([{":
            depth += 1


# ---------------------------------------------------------------------------
# Vacuous ranges (V1, V2) and one-member function classes (V3). These are not
# junk values, but they do the same harm: a quantified variable has no admissible
# value (or only a trivial one), so the statement holds (or a premise is met) for
# no mathematical reason.

OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
_IDENT = re.compile(r"(?<![\w'.₀-₉])([A-Za-z_][\w'₀-₉]*)(?![\w'₀-₉.])")
_LET = re.compile(r"\blet\s+([A-Za-z_][\w'₀-₉]*)")
_INTERVAL = {"Icc": ("≤", "≤"), "Ico": ("≤", "<"), "Ioc": ("<", "≤"), "Ioo": ("<", "<"),
             "Ici": ("≤", None), "Ioi": ("<", None), "Iic": (None, "≤"), "Iio": (None, "<")}


def _close_of(s, i):
    depth = 0
    for j in range(i, len(s)):
        if s[j] in OPEN:
            depth += 1
        elif s[j] in CLOSE:
            depth -= 1
            if depth == 0:
                return j
    return len(s) - 1


def _unwrap(t):
    t = t.strip()
    while t[:1] in ("(", "⟨") and _close_of(t, 0) == len(t) - 1:
        t = t[1:-1].strip()
    return t


def _top_split(text, sep):
    """Split at depth-0 occurrences of the one-character separator `sep`."""
    parts, depth, cur = [], 0, 0
    for k, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif c == sep and depth == 0:
            parts.append(text[cur:k])
            cur = k + 1
    parts.append(text[cur:])
    return [p.strip() for p in parts]


def _has_cmp(t):
    return any(c in "≤<≥>∈" and d == 0 for d, c in _depth_map(t))


def const_value(expr, nat=False):
    """Exact value (a Fraction) of a closed numeral expression, or None.

    Casts such as `(10 : ℝ)` and `(15 : ℕ)` are folded first and the whole
    expression is then evaluated, so `(10 : ℝ) ^ (15 : ℕ)` is 10^15 (the `15` is an
    exponent, not a bound) and `(75 : ℝ) * (10 : ℝ) ^ (9 : ℕ)` is 75·10^9. With
    `nat=True`, subtraction truncates and division floors, as in ℕ; `x / 0 = 0`."""
    e = expr.replace("↑", "")
    e = re.sub(r":\s*[ℕℤℚℝ]\s*\)", ")", e)
    e = re.sub(r"(?<=\d)_(?=\d)", "", e)
    e = re.sub(r"(\d+(?:\.\d+)?)e(\d+)", r"(\1*10^\2)", e)
    if not re.fullmatch(r"[\d\s+\-*/().^]+", e) or not re.search(r"\d", e):
        return None
    try:
        return _eval_node(ast.parse(e.replace("^", "**").strip(), mode="eval").body, nat)
    except (SyntaxError, ValueError, OverflowError, ZeroDivisionError, RecursionError):
        return None


def _eval_node(n, nat):
    if isinstance(n, ast.Constant) and type(n.value) in (int, float):
        return Fraction(str(n.value)) if isinstance(n.value, float) else Fraction(n.value)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)):
        v = _eval_node(n.operand, nat)
        return None if v is None else (-v if isinstance(n.op, ast.USub) else v)
    if not isinstance(n, ast.BinOp):
        return None
    a, b = _eval_node(n.left, nat), _eval_node(n.right, nat)
    if a is None or b is None:
        return None
    if isinstance(n.op, ast.Add):
        return a + b
    if isinstance(n.op, ast.Sub):
        return max(a - b, Fraction(0)) if nat else a - b
    if isinstance(n.op, ast.Mult):
        return a * b
    if isinstance(n.op, ast.Div):
        if b == 0:
            return Fraction(0)
        return Fraction(a // b) if nat else a / b
    if isinstance(n.op, ast.Pow):
        size = max(abs(a.numerator), a.denominator).bit_length()
        if b.denominator != 1 or abs(b) > 4096 or size * abs(b) > 200000 or (a == 0 and b < 0):
            return None
        return a ** int(b)
    return None


def _binder_at(s, i):
    """The `∀`/`∃` binder whose symbol is at s[i]: its kind, bound variables with
    types, hypothesis atoms carried by the binder itself (`∀ x ≥ a,`,
    `∀ x ∈ Set.Icc a b,`, `(_ : a ≤ x)`), and the span of its body."""
    j = i + 1 + (s[i + 1:i + 2] == "!")
    depth, k = 0, j
    while k < len(s):
        c = s[k]
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
            if depth < 0:
                return None
        elif c == "," and depth == 0:
            break
        k += 1
    if k >= len(s):
        return None
    head, vars_, atoms = s[j:k].strip(), {}, []
    if head[:1] in "({⦃[":
        g = 0
        while g < len(head):
            if head[g] in "({⦃[":
                e = _close_of(head, g)
                names, sep, typ = head[g + 1:e].partition(":")
                if sep and _has_cmp(typ):
                    atoms.append(_unwrap(typ))
                elif sep:
                    for nm in names.split():
                        vars_[nm] = typ.strip()
                g = e
            g += 1
    else:
        m = re.match(r"^([\w'₀-₉]+(?:\s+[\w'₀-₉]+)*)\s*(≥|>|≤|<|∈)\s*(.+)$", head)
        if m:
            for nm in m.group(1).split():
                vars_[nm] = ""
                atoms.append(f"{nm} {m.group(2)} {m.group(3)}")
        else:
            names, _, typ = head.partition(":")
            for nm in names.split():
                vars_[nm] = typ.strip()
    depth, e = 0, k + 1
    while e < len(s):
        if s[e] in OPEN:
            depth += 1
        elif s[e] in CLOSE:
            depth -= 1
            if depth < 0:
                break
        e += 1
    return {"kind": s[i], "vars": vars_, "atoms": atoms, "start": i, "body": (k + 1, e)}


def _chain_atoms(s, B):
    """Hypotheses that constrain B's variables: the binder's own atoms, then the
    depth-0 `→` premises of its body (descending through directly nested `∀`)."""
    atoms = list(B["atoms"])
    b0, b1 = B["body"]
    body = s[b0:b1].lstrip()
    if body.startswith("∀"):
        inner = _binder_at(s, b0 + (len(s[b0:b1]) - len(body)))
        return atoms + (_chain_atoms(s, inner) if inner else [])
    parts = _top_split(s[b0:b1], "→")
    for p in parts[:-1]:
        if p.startswith(("∀", "∃", "fun ", "λ")):
            break
        atoms += [_unwrap(a) for a in _top_split(_unwrap(p), "∧")]
    return atoms


def _comparisons(atom):
    """Normalized `(lhs, op, rhs)` triples with op in {≤, <} for one atom."""
    m = re.match(r"^(.+?)\s*∈\s*(?:Set|Finset)\.(I[co][co]|I[co]i|Ii[co])\s+(.+)$", atom)
    if m and m.group(2) in _INTERVAL:
        lo_op, hi_op = _INTERVAL[m.group(2)]
        args = [a for a in _top_split(m.group(3).replace(" ", "\x00"), "\x00") if a]
        args = [a.replace("\x00", " ") for a in args]
        out, x = [], m.group(1)
        if lo_op and args:
            out.append((args[0], lo_op, x))
        if hi_op and args:
            out.append((x, hi_op, args[-1]))
        return out
    ops = [(k, c) for k, (d, c) in enumerate(_depth_map(atom)) if d == 0 and c in "≤<≥>"]
    if len(ops) != 1:
        return []
    k, c = ops[0]
    lhs, rhs = atom[:k].strip(), atom[k + 1:].strip()
    if c in "≥>":
        lhs, rhs, c = rhs, lhs, ("≤" if c == "≥" else "<")
    return [(lhs, c, rhs)]


def _var_name(side):
    t = _unwrap(side.replace("↑", ""))
    t = _unwrap(re.sub(r"\s*:\s*[^():]+$", "", t))
    return t if re.fullmatch(r"[A-Za-z_][\w'₀-₉]*", t) else None


def _bounds(atoms, v):
    lo, hi = [], []
    for a in atoms:
        for lhs, op, rhs in _comparisons(a):
            if _var_name(rhs) == v and _var_name(lhs) != v:
                lo.append((lhs, op == "<"))
            elif _var_name(lhs) == v and _var_name(rhs) != v:
                hi.append((rhs, op == "<"))
    return lo, hi


def _fmt_bound(v):
    """Format a Fraction without hitting Python's int_max_str_digits limit."""
    if max(v.numerator.bit_length(), v.denominator.bit_length()) <= 12000:
        return str(v)
    sign = "-" if v < 0 else ""
    return f"{sign}~2^{v.numerator.bit_length() - v.denominator.bit_length()}"


def _empty_range(lo, hi, typ):
    """True if constant lower and upper bounds leave no value of type `typ`."""
    integer, nat = typ in ("ℕ", "ℤ"), typ == "ℕ"
    L = H = None
    for e, strict in lo:
        v = const_value(e, nat)
        if v is None:
            continue
        key = (Fraction(math.floor(v) + 1 if strict else math.ceil(v)), False) if integer else (v, strict)
        if L is None or key[0] > L[0] or (key[0] == L[0] and key[1]):
            L = key
    for e, strict in hi:
        v = const_value(e, nat)
        if v is None:
            continue
        key = (Fraction(math.ceil(v) - 1 if strict else math.floor(v)), False) if integer else (v, strict)
        if H is None or key[0] < H[0] or (key[0] == H[0] and key[1]):
            H = key
    if L is None or H is None:
        return None
    if L[0] > H[0] or (L[0] == H[0] and (L[1] or H[1])):
        return L[0], H[0]
    return None


def _leading_binders_as_forall(flat):
    """`(x : ℝ) (h : 10 ≤ x) : P x` → `∀ (x : ℝ), 10 ≤ x → P x`, so theorem-level
    hypotheses are read like quantified ones."""
    t, groups, i = flat.strip(), [], 0
    while i < len(t) and t[i] in "({[⦃":
        j = _close_of(t, i)
        groups.append(t[i + 1:j])
        i = j + 1
        while i < len(t) and t[i] == " ":
            i += 1
    if not groups or not t.startswith(":", i) or t.startswith(":=", i):
        return flat
    vars_, hyps = [], []
    for g in groups:
        names, sep, typ = g.partition(":")
        if sep and _has_cmp(typ):
            hyps.append(f"({typ.strip()})")
        elif sep:
            vars_.append(f"({names.strip()} : {typ.strip()})")
    body = " → ".join(hyps + [t[i + 1:].strip()])
    return f"∀ {' '.join(vars_)}, {body}" if vars_ else body


def scan_ranges(flat):
    """V2: a quantified variable whose constant bounds contradict each other.
    V1: `∃ x1, ∀ x2, x1 ≤ x2 → x2 ≤ C → …` with C fixed before x1 is chosen:
    taking x1 > C empties the range."""
    s = _leading_binders_as_forall(flat)
    binders = [b for b in (_binder_at(s, i) for i, c in enumerate(s) if c in "∀∃") if b]
    findings = []

    def add(rule, pos, detail):
        a = max(0, pos - 10)
        findings.append({"rule": rule, "severity": HIGH, "excerpt": s[a:a + 110], "detail": detail})

    def in_scope(X, B):
        return X["body"][0] <= B["start"] < X["body"][1]

    def pure_chain(W, B):
        pos = W["body"][0]
        while pos < B["start"]:
            while pos < len(s) and s[pos] in " (":
                pos += 1
            if pos == B["start"]:
                return True
            if s[pos] not in "∀∃":
                return False
            X = _binder_at(s, pos)
            if X is None:
                return False
            pos = X["body"][0]
        return pos == B["start"]

    for B in binders:
        if B["kind"] != "∀":
            continue
        atoms = _chain_atoms(s, B)
        for v, typ in B["vars"].items():
            lo, hi = _bounds(atoms, v)
            if not lo or not hi:
                continue
            empty = _empty_range(lo, hi, typ.strip())
            if empty:
                add("V2", B["start"],
                    f"{v}: lower bound {_fmt_bound(empty[0])} > upper bound {_fmt_bound(empty[1])}")
                continue
            for e_lo, _ in lo:
                w = _var_name(e_lo)
                Ws = [W for W in binders if W["kind"] == "∃" and w in W["vars"] and in_scope(W, B)]
                if not w or not Ws:
                    continue
                W = max(Ws, key=lambda X: X["start"])
                if not pure_chain(W, B):
                    continue
                # The cap may use only names fixed before x1 is chosen: globals, or
                # variables of binders enclosing x1's binder (or x1's own binder).
                # Names bound later (a nested `∀ y`, a `let`) make the cap move.
                bound_at = {}
                for X in binders:
                    if in_scope(X, B) or X is B:
                        for nm in X["vars"]:
                            bound_at[nm] = max(bound_at.get(nm, -1), X["start"])
                local = {nm for X in binders for nm in X["vars"]} | set(_LET.findall(s))
                for e_hi, _ in hi:
                    ids = set(_IDENT.findall(e_hi))
                    if v in ids or w in ids:
                        continue
                    if const_value(e_hi) is not None or all(
                            x not in local or bound_at.get(x, len(s)) <= W["start"] for x in ids):
                        add("V1", W["start"],
                            f"∃ {w}, ∀ {v}, {w} ≤ {v} → {v} ≤ {' '.join(e_hi.split())[:40]}: "
                            f"taking {w} above the cap empties the range")
                        break
                else:
                    continue
                break
    return findings


# V3. In current Mathlib `ContDiff 𝕜 n f` takes `n : WithTop ℕ∞`. Its top element
# (`⊤`, scoped notation `ω`) means analytic; smooth is `∞`, i.e. `((⊤ : ℕ∞) : WithTop ℕ∞)`.
# An analytic function on a connected space that vanishes outside a compact set
# vanishes everywhere (identity theorem), and so does a complex-differentiable
# function on a complex space (Liouville). Over ℂ every order from 1 up gives
# complex differentiability, so `ContDiff ℂ ∞ f` counts as well.
_V3_NAME = r"(?P<name>[^\W\d][\w'₀-₉]*)(?![\w'₀-₉.])"
_V3_ARG = r"(?:\([^()]*(?:\([^()]*\)[^()]*)*\)|[^\s()]+)"
_V3_ANALYTIC_ORDER = re.compile(r"⊤|ω|\(\s*⊤\s*:\s*(?:WithTop\s+ℕ∞|ℕ∞ω)\s*\)")
_V3_COMPLEX_ORDER = re.compile(
    r"∞|[1-9]\d*|\(\s*(?:⊤|[1-9]\d*)\s*:\s*(?:ℕ∞|ℕ)\s*\)|↑\s*\(\s*⊤\s*:\s*ℕ∞\s*\)"
    r"|\(\s*\(\s*⊤\s*:\s*ℕ∞\s*\)\s*:\s*(?:WithTop\s+ℕ∞|ℕ∞ω)\s*\)")
_V3_CONTDIFF = re.compile(rf"\bContDiff\s+(?P<field>{_V3_ARG})\s+(?P<order>↑?\s*{_V3_ARG})\s+{_V3_NAME}")
_V3_ANALYTIC = (
    re.compile(rf"\bDifferentiable\s+ℂ\s+{_V3_NAME}"),
    re.compile(rf"\bAnalyticOn(?:Nhd)?\s+{_V3_ARG}\s+{_V3_NAME}\s+(?:Set\.)?univ\b"),
)
_V3_BOUNDED = r"\(?\s*(?:(?:Set\.)?(?:Icc|Ioo|Ico|Ioc|uIcc|uIoc)|(?:Metric\.)?(?:closedBall|ball))\b"
_V3_POINT = r"(?P<x>[^\W\d][\w'₀-₉]*)"
_V3_SUPPORT = (
    re.compile(rf"\bHasCompactSupport\s+{_V3_NAME}"),
    re.compile(rf"\bIsCompact\s*\(\s*(?:Function\.)?t?support\s+{_V3_NAME}\s*\)"),
    re.compile(rf"(?<![\w.])(?:Function\.)?t?support\s+{_V3_NAME}\s*⊆\s*{_V3_BOUNDED}"),
    # ∀ x ∉ Set.Icc a b, f x = 0
    re.compile(rf"∀\s*{_V3_POINT}\s*∉\s*{_V3_BOUNDED}[^,]{{0,200}},\s*{_V3_NAME}\s+(?P=x)\s*=\s*0(?![\d.])"),
    # ∀ x, x ∉ Set.Icc a b → f x = 0  (also with `(x : ℝ)`)
    re.compile(rf"∀\s*\(?\s*{_V3_POINT}\s*(?::[^,()]*)?\)?\s*,\s*(?P=x)\s*∉\s*{_V3_BOUNDED}[^→,]{{0,200}}→"
               rf"\s*{_V3_NAME}\s+(?P=x)\s*=\s*0(?![\d.])"),
)


# V3 counts a pair only when both conditions hold together. Each bracket group is
# split at its top-level separators: `→`, `↔`, `,`, `;`, `:` and `=>`/`↦`. A quantifier's
# binder list (`∀ f : ℝ → ℝ,`) and a `let … ;` prefix are one piece each. A comma that
# closes a `∀` list acts like `→`, one that closes an `∃` list like `∧`.
_V3_QUANT = re.compile(r"(?:∀|∃!?|∑|∏|⋃|⋂|⨆|⨅|λ|fun\b)")
_V3_LET = re.compile(r"(?:letI?|haveI?)\b")
_V3_DOMAINS = ("ℝ", "ℂ")
_V3_MAX_SITES = 16


def _v3_brackets(flat):
    """owner[i]: index of the innermost open bracket around i (-1 at top level); close: open -> close."""
    owner, close, stack = [-1] * len(flat), {}, []
    for i, c in enumerate(flat):
        owner[i] = stack[-1] if stack else -1
        if c in OPEN:
            stack.append(i)
        elif c in CLOSE and stack:
            close[stack.pop()] = i
    return owner, close


def _v3_segments(flat, lo, hi, close):
    """Top-level pieces of flat[lo:hi] as (start, end, separator before it, top-level text)."""
    def mode_at(k):
        while k < hi and flat[k].isspace():
            k += 1
        q = _V3_QUANT.match(flat, k)
        if q:
            return "binder", "∀" if q.group(0) == "∀" else "∃" if q.group(0).startswith("∃") else "q"
        return ("let", None) if _V3_LET.match(flat, k) else (None, None)

    segs, top, start, before = [], [], lo, None
    mode, quant = mode_at(lo)
    i = lo
    while i < hi:
        c = flat[i]
        if c in OPEN and i in close:
            top.append(" " * (min(close[i], hi - 1) + 1 - i))
            i = close[i] + 1
            continue
        arrow = flat.startswith("=>", i) or c == "↦"
        sep = None
        if mode == "binder":
            sep = quant + "," if c == "," else "fun" if arrow else None
        elif mode == "let":
            sep = ";" if c == ";" else None
        elif c in "→↔;,":
            sep = c
        elif arrow:
            sep = "fun"
        elif c == ":" and flat[i + 1:i + 2] not in ("=", ":") and flat[i - 1:i] != ":":
            sep = ":"
        if sep is None:
            top.append(c)
            i += 1
            continue
        segs.append((start, i, before, "".join(top)))
        width = 2 if flat.startswith("=>", i) else 1
        top, start, before = [], i + width, sep
        i += width
        mode, quant = mode_at(start)
    segs.append((start, hi, before, "".join(top)))
    return segs


def _v3_jointly(flat, a, b, owner, close, cache):
    """True if the conditions at positions a < b are assumed (or asserted) together: neither
    is negated or in a disjunct, and the later one is not the conclusion of an implication
    whose premise holds the earlier one."""
    def chain(p):
        out, g = [], owner[p]
        while g != -1:
            out.append(g)
            g = owner[g]
        return out + [-1]

    def segments(g):
        if g not in cache:
            lo, hi = (0, len(flat)) if g == -1 else (g + 1, close.get(g, len(flat)))
            cache[g] = _v3_segments(flat, lo, hi, close)
        return cache[g]

    def locate(g, q):
        segs = segments(g)
        k = next((k for k, seg in enumerate(segs) if seg[0] <= q <= seg[1]), len(segs) - 1)
        return segs, k

    def blocked(g, q, claim_ok):
        segs, k = locate(g, q)
        lo, _, before, top = segs[k]
        nxt = segs[k + 1] if k + 1 < len(segs) else None
        pre = top[:q - lo]
        neg = pre.rfind("¬")
        if "∨" in top or before == "↔" or (nxt and nxt[2] == "↔"):
            return True
        if neg >= 0 and "∧" not in pre[neg:]:
            return True
        if nxt and nxt[2] == "→" and flat[nxt[0]:nxt[1]].strip() == "False":
            return True
        # the conclusion of an implication inside this group
        last = k == len(segs) - 1 and k > 0
        return not claim_ok and last and (before == "→" or (g == -1 and before == ":"))

    ca, cb = chain(a), chain(b)
    common = next(g for g in ca if g in cb)
    for path, p in ((ca, a), (cb, b)):
        q = p
        for g in path[:path.index(common)]:
            if blocked(g, q, False):
                return False
            q = g
    qa = a if ca[0] == common else ca[ca.index(common) - 1]
    qb = b if cb[0] == common else cb[cb.index(common) - 1]
    if blocked(common, qa, True) or blocked(common, qb, True):
        return False
    segs, ka = locate(common, qa)
    _, kb = locate(common, qb)
    if ka != kb and max(ka, kb) == len(segs) - 1:
        impl = {"→", "∀,"} | ({":"} if common == -1 else set())
        if any(segs[k][2] in impl for k in range(min(ka, kb) + 1, max(ka, kb) + 1)):
            return False
    # Groups around the common one: both conditions sit in the same piece there, so a
    # conclusion (`P → (A ∧ B)`, `: (∀ w, A → B → …)`) still holds them together.
    q = common
    for g in chain(common) if common != -1 else []:
        if blocked(g, q, True):
            return False
        q = g
    return True


def _v3_domain(flat, name, pos):
    """The domain in the nearest binder `name : D → …` before pos, or None."""
    pat = re.compile(r"(?:[∀∃({⦃]|\bfun\b|λ)\s*\(?\s*(?:[^\s:(),]+\s+)*%s(?:\s+[^\s:(),]+)*\s*:"
                     r"\s*(?P<dom>[^,()→:]+?)\s*→" % re.escape(name))
    found = None
    for m in pat.finditer(flat, 0, pos):
        found = m
    return found.group("dom").strip() if found else None


def scan_analytic_support(flat):
    """V3: the same function is analytic (or complex differentiable on the whole space) and
    compactly supported, with both conditions holding together. Returns (position, name,
    severity): HIGH when the function is declared on ℝ or ℂ, where only 0 qualifies, and
    MEDIUM when its domain is not recognized (on a one-point type both can hold)."""
    analytic = defaultdict(list)
    for m in _V3_CONTDIFF.finditer(flat):
        order = m.group("order").strip()
        if _V3_ANALYTIC_ORDER.fullmatch(order) or (
                m.group("field") == "ℂ" and _V3_COMPLEX_ORDER.fullmatch(order)):
            analytic[m.group("name")].append(m.start())
    for pat in _V3_ANALYTIC:
        for m in pat.finditer(flat):
            analytic[m.group("name")].append(m.start())
    if not analytic:
        return []
    supported = defaultdict(list)
    for pat in _V3_SUPPORT:
        for m in pat.finditer(flat):
            if m.group("name") in analytic:
                supported[m.group("name")].append(m.start())
    if not supported:
        return []
    owner, close = _v3_brackets(flat)
    cache, out = {}, []
    for name in sorted(supported):
        # A real statement names a function a few times; the cap keeps the pair check bounded.
        hits = [a for a in sorted(analytic[name])[:_V3_MAX_SITES]
                if any(_v3_jointly(flat, min(a, b), max(a, b), owner, close, cache)
                       for b in sorted(supported[name])[:_V3_MAX_SITES])]
        if hits:
            sev = HIGH if _v3_domain(flat, name, hits[0]) in _V3_DOMAINS else MEDIUM
            out.append((hits[0], name, sev))
    return sorted(out)


# column 0 only (statement_end stops at the next column-0 line); attributes and
# modifiers may share the line: `@[simp] protected theorem foo`
THEOREM_RE = re.compile(r"(?m)^(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|nonrec|noncomputable)[ \t]+)*"
                        r"(?:theorem|lemma)[ \t]+([^\s:(]+)")


def statements_in_file(src):
    """(name, statement text) for each theorem/lemma (text up to `:=`)."""
    s = strip_comments(src)
    out = []
    for m in THEOREM_RE.finditer(s):
        j = statement_end(s, m.end())
        if j < 0:
            continue
        out.append((m.group(1), s[m.end():j]))
    return out


def statement_end(s, start):
    """Index of the `:=` that ends a declaration header: the first one at bracket
    depth 0 that is followed by `by` or a line break (a `let ... :=` inside the
    statement is skipped); falls back to the first depth-0 `:=`, and that fallback ends
    the search at the next line starting in column 0 (a term-mode proof such as
    `theorem a : P := rfl` must not run into the next declaration)."""
    depth, first = 0, -1
    k, n = start, len(s)
    while k < n - 1:
        c = s[k]
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif c == "\n" and first >= 0 and not s[k + 1].isspace():
            return first
        elif depth == 0 and s.startswith(":=", k):
            rest = s[k + 2:k + 40].lstrip(" \t")
            if rest.startswith("by") or rest.startswith("\n") or rest == "":
                return k
            if first < 0:
                first = k
        k += 1
    return first


# The cut theorem: `theorem Conjectures.Cuts.CutX`, or `theorem CutX` inside `namespace
# Conjectures.Cuts`, possibly indented or after attributes and modifiers. `repo` mode looks
# for the theorem named after its file first.
_CUT_DECL = (r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
             r"(?:(?:private|protected|nonrec|noncomputable)[ \t]+)*(?:theorem|lemma)[ \t]+")
_CUT_NAME_END = r"(?![^\s:(\[{⦃])"
_CUT_THEOREM = re.compile(_CUT_DECL + r"(?:Conjectures\.Cuts\.[^\s:(\[{⦃]+|Cut[^\s:(\[{⦃]+)")
# A binder name is an identifier, so `(∀ x : ℝ, P x)` or `(fun x : ℝ => …)` is not a binder.
_BINDER_NAME = r"(?!(?:fun|let|have|show|if|match|at|λ|Σ|Π)(?![\w'!?.]))[^\W\d][\w'!?.]*"
_CUT_BINDER = re.compile(rf"\s*((?:{_BINDER_NAME}\s+)*{_BINDER_NAME})\s*:(?!=)")
_SUBSCRIPT = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")
_LOCAL_DEF = re.compile(r"(?:have|let|haveI|letI)\b")


# Binder types that are data, not premises: `(n : ℕ)`, `(x : ℝ)`, `(S : Finset ℕ)`, `(f : ℕ → ℝ)`.
_DATA_ATOM = (r"(?:ℕ|ℤ|ℚ|ℝ|ℂ|ℝ≥0∞?|NNReal|ENNReal|EReal|Prop|Type\*?|(?:Fin|ZMod)\s+[^\s()]+"
              r"|(?:Set|Finset|Multiset|List|Polynomial)\s+[^\s()]+)")
_DATA_TYPE = re.compile(rf"\(?\s*{_DATA_ATOM}\s*\)?(?:\s*[→×]\s*\(?\s*{_DATA_ATOM}\s*\)?)*")
_DIGIT_NAME = re.compile(r"h([0-9₀-₉]+)")
_FROM_SUBSCRIPT = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")


def _binder_type(t):
    """The type in a binder body `T` or `T := default` (an optional or auto-bound parameter).
    A `:=` that belongs to a `have`/`let` inside the statement is kept."""
    depth = 0
    for i, c in enumerate(t):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0:
            if _LOCAL_DEF.match(t, i) and not (i and (t[i - 1].isalnum() or t[i - 1] in "_.'")):
                break
            if t.startswith(":=", i):
                return t[:i].strip()
    return t.strip()


def _binder(s, i, j):
    """Names and type of the explicit binder s[i:j+1] = `( … )`: (names, type), or (None, body)."""
    b = _CUT_BINDER.match(s, i + 1)
    if b is None or b.end() > j:
        return None, s[i + 1:j].strip()
    return [None if n == "_" else n for n in b.group(1).split()], _binder_type(s[b.end():j])


def _child_numbers(names, children):
    """Child number of each premise, or None where it is not reliable.

    The desk's verifier numbers the premises of a cut by position: `-- child k en:` describes
    the k-th premise (upstream `deploy/jenkins/verdict_manifest.py`). The auditor uses the
    position only when its premise list is likely the verifier's: every described child has a
    premise, and either there are exactly as many premises as child comments or every premise
    is named `h{k}` at position k. A premise named `h{j}` at another position, next to premises
    with other names, means an extra binder shifted the list, so nothing is paired."""
    positions = list(range(1, len(names) + 1))
    if not children or max(children) > len(names):
        return [None] * len(names)
    digits = [_DIGIT_NAME.fullmatch(nm or "") for nm in names]
    digits = [int(d.group(1).translate(_FROM_SUBSCRIPT)) if d else None for d in digits]
    shifted = any(d is not None and d != k for d, k in zip(digits, positions))
    if shifted and None in digits:
        return [None] * len(names)
    if len(names) == len(children) or digits == positions:
        return positions
    return [None] * len(names)


def _after_colon(s, i):
    """The leading `( … ) →` groups of the type that starts at s[i], as [(names, type)], and
    whether what follows the last arrow is a single bracket group (the goal in brackets)."""
    pieces = []
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s) or s[i] != "(":
            return pieces, False
        j = _close_of(s, i)
        k = j + 1
        while k < len(s) and s[k].isspace():
            k += 1
        if s[k:k + 1] != "→":
            return pieces, k >= len(s) or s.startswith(":=", k) or re.match(r"where\b|\|", s[k:]) is not None
        pieces.append(_binder(s, i, j))
        i = k + 1


def read_cut(src, stem=None):
    """Premises of a Cut file and notes on anything that was not read.

    Returns ([(k, binder name, English plain statement or None, binder statement)], notes).
    The premises are the explicit binders of the cut theorem's signature, whatever their name
    (`h₁`, `h1`, `hUpper`, `hsmooth`, ...), in order (k = 1, 2, ...). Implicit and instance
    binders, explicit binders of a data type (`(n : ℕ)`, `(x : ℝ)`, `(S : Finset ℕ)`), and a
    binder's default value (`(n : ℕ := 5)`) are not premises. The proof is never read. An
    unnamed premise has name None.

    Premises can also follow the colon: `theorem X : (h₁ : P₁) → (P₂) → goal`.
    - A named `(h : P) →` is always a premise.
    - An unnamed `(P) →` is a premise when the goal after the last arrow is one bracket group
      (the desk template writes `: (frozen statement)`), or when the cut has no premise in its
      signature and no `-- child k en:` comments. Otherwise it is read only up to the number
      of child comments, and the rest is taken as hypotheses of the goal, with a note.

    The plain statement comes from the `-- child k en:` comment paired with the premise (see
    `_child_numbers`). Where the pairing is not reliable it is None, so the premise is still
    scanned but never attributed to a task.

    Notes: no cut theorem; no premise; bracketed hypotheses after the colon taken as part of
    the goal; more than two such premises read with no child comments and a goal that is not
    in brackets (the desk requires 2 to 4 premises, so the last may belong to the goal)."""
    children = {}
    for m in re.finditer(r"(?m)^--\s*child\s+(\d+)\s+en:\s*(.*)$", src):
        children[int(m.group(1))] = m.group(2).strip()
    s = strip_comments(src)
    m = None
    if stem:
        m = re.compile(_CUT_DECL + r"(?:Conjectures\.Cuts\.)?" + re.escape(stem) + _CUT_NAME_END).search(s)
    m = m or _CUT_THEOREM.search(s)
    if m is None:
        return [], ["no cut theorem found" + (f" (looked for `{stem}`)" if stem else "")]
    found, notes, i = [], [], m.end()
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i >= len(s) or s[i] not in "([{⦃":
            break
        j = _close_of(s, i)
        if s[i] == "(":
            names, stmt = _binder(s, i, j)
            if names and not _DATA_TYPE.fullmatch(stmt):
                found.extend((name, stmt) for name in names)
        i = j + 1
    in_signature = len(found)
    if i < len(s) and s[i] == ":":
        pieces, goal_in_brackets = _after_colon(s, i + 1)
        if goal_in_brackets or not (in_signature or children):
            room = len(pieces)
        else:
            room = max(0, len(children) - in_signature)
        skipped = after = 0
        for names, stmt in pieces:
            if _DATA_TYPE.fullmatch(stmt):
                continue
            if names and any(names):
                found.extend((name, stmt) for name in names)
            elif after < room:
                found.append((None, stmt))
                after += 1
            else:
                skipped += 1
        if skipped:
            notes.append(f"{skipped} bracketed hypothesis(es) after the colon taken as part of the goal")
        if after > 2 and not (children or goal_in_brackets or in_signature):
            notes.append(f"{after} unnamed premises after the colon, no child comments and the goal "
                         "is not in brackets: the last may be a hypothesis of the goal")
    if not found:
        notes.append("no premise found")
    nums = _child_numbers([name for name, _ in found], children)
    return [(k, name, children.get(num) if num is not None else None, stmt)
            for k, ((name, stmt), num) in enumerate(zip(found, nums), 1)], notes


def cut_premises(src, stem=None):
    """For a Cut file: [(k, binder name, English plain statement or None, binder statement)];
    see `read_cut`."""
    return read_cut(src, stem)[0]


def cut_children(src):
    """For a Cut file: [(k, English plain statement or None, binder statement)]; see `read_cut`."""
    return [(k, plain, stmt) for k, _name, plain, stmt in cut_premises(src)]


def premise_tag(k, name):
    """`h{k}` for an unnamed premise or a binder named `h{k}` (ASCII or subscript digits, the
    form used before other names were read), otherwise the binder's own name."""
    return f"h{k}" if name in (None, f"h{k}", f"h{k}".translate(_SUBSCRIPT)) else name


VACUOUS_NAME = re.compile(r"(premise|frozen|hypothes|assumption)\w*_(false|absurd|contra)|"
                          r"not_?(frozen|premise)|(premise|frozen)\w*_inconsistent", re.I)


def scan_proof(src, refutation=False):
    """Junk-value lemmas used in proofs, with a benign/review classification, plus
    lemmas that close a statement by refuting one of its own premises."""
    lines = strip_comments(src).split("\n")
    hits = []
    if not refutation:
        for i, line in enumerate(lines):
            m = re.match(r"\s*(?:private\s+)?(?:theorem|lemma)\s+([^\s:(]+)", line)
            if m and VACUOUS_NAME.search(m.group(1).split(".")[-1]):
                hits.append({"rule": "P1", "lemma": m.group(1), "line": i + 1, "kind": "review",
                             "excerpt": " ".join(line.split())[:140]})
    for i, line in enumerate(lines):
        for lemma in dict.fromkeys(m.group(1) for m in _LEMMA_RE.finditer(line)):
            ctx = "\n".join(lines[max(0, i - 4):i + 1])
            benign = bool(re.search(r"\bby_contra\b|\bby_cases\b|absurd|\.ne'|ne_of_gt|≠ 0", ctx))
            kind = "review" if refutation or not benign else "benign"
            hits.append({"rule": PROOF_LEMMAS[lemma], "lemma": lemma, "line": i + 1, "kind": kind,
                         "excerpt": " ".join(line.split())[:140]})
    return hits


def summarize(findings):
    c = Counter((f["rule"], f["severity"]) for f in findings)
    return {f"{r}/{s}": n for (r, s), n in sorted(c.items())}


def worst(findings):
    if not findings:
        return None
    return min(findings, key=lambda f: SEVERITY_RANK[f["severity"]])["severity"]


def _configure_utf8_stdio():
    for stream in (sys.stdout, sys.stderr):
        if isinstance(stream, io.TextIOWrapper):
            try:
                stream.reconfigure(encoding="utf-8", errors="replace")
            except (OSError, ValueError):
                pass


def _read_stdin_utf8():
    if isinstance(sys.stdin, io.TextIOWrapper):
        try:
            sys.stdin.reconfigure(encoding="utf-8", errors="replace")
        except (OSError, ValueError):
            pass
    return sys.stdin.read()


def cmd_text(args):
    stmt = args.statement if args.statement != "-" else _read_stdin_utf8()
    fs = scan_statement(stmt)
    for f in fs:
        detail = f"\n    {f['detail']}" if f.get("detail") else ""
        print(f"[{f['severity']}] {f['rule']}: {RULES[f['rule']]}\n    … {f['excerpt']}{detail}")
    return fs


def scan_files(paths):
    findings = []
    scanned = 0
    for p in paths:
        src = Path(p).read_text(encoding="utf-8", errors="replace")
        for name, stmt in statements_in_file(src):
            scanned += 1
            for finding in scan_statement(stmt):
                print(f"{p}:{name}: [{finding['severity']}] {finding['rule']} … {finding['excerpt']}")
                findings.append(finding)
    return findings, scanned


def cmd_file(args):
    findings, _ = scan_files(args.paths)
    return findings


def cmd_toolkit(args):
    root = Path(args.root)
    lean = root / "lean"
    examples = lean / "Examples.lean"
    paths = []
    for name in ("GoldbachCircleToolkit", "TwistedPrimeSumGRH"):
        modules = sorted(p for p in (lean / name).glob("*.lean") if p.is_file())
        if not modules:
            raise SystemExit(f"ERROR: toolkit mode needs Lean modules in {lean / name}")
        paths.extend(modules)
    if not examples.is_file():
        raise SystemExit(f"ERROR: toolkit mode needs {examples}")
    paths.append(examples)
    examples_dir = lean / "Examples"
    if examples_dir.is_dir():
        paths.extend(sorted(p for p in examples_dir.glob("*.lean") if p.is_file()))
    findings, scanned = scan_files(paths)
    if not scanned:
        raise SystemExit(f"ERROR: toolkit mode found no theorem or lemma statements under {lean}")
    print(f"Statements scanned: {scanned} ({len(paths)} files).")
    return findings


def cmd_proofs(args):
    allh = []
    for p in args.paths:
        src = Path(p).read_text(encoding="utf-8", errors="replace")
        for h in scan_proof(src, refutation="Refute" in Path(p).name):
            print(f"{p}:{h['line']}: [{h['kind']}] {h['lemma']} ({h['rule']}) … {h['excerpt']}")
            allh.append(h)
    return allh


DEFAULT_SITE = "https://www.movan.tech/goldbach"
_SAFE_ID = re.compile(r"[A-Za-z0-9._-]+")


def task_list(data):
    """Task entries of a `goldbach.py tasks` listing, given as `{"tasks": [...]}` or
    as a bare list. Entries without a string `id` are dropped."""
    tasks = data.get("tasks", []) if isinstance(data, dict) else data
    if not isinstance(tasks, list):
        return []
    return [t for t in tasks if isinstance(t, dict) and isinstance(t.get("id"), str)]


def safe_task_id(tid):
    """A task id usable as one file name: no path separators, not `.` or `..`."""
    return bool(_SAFE_ID.fullmatch(tid)) and tid not in (".", "..")


def cmd_fetch(args):
    """Save the public `/api/task?lemma=ID` record (frozen statement included) of
    every task in a `goldbach.py tasks` listing. This is the only command that uses
    the network. Files that already exist are kept, so a rerun resumes. Run one
    fetch at a time: it stops at the first HTTP 429 (rate limit)."""
    import time
    import urllib.error
    import urllib.parse
    import urllib.request
    site = args.site.rstrip("/")
    if urllib.parse.urlsplit(site).scheme not in ("http", "https"):
        raise SystemExit(f"--site must be an http(s) URL, got {args.site!r}")
    data = json.loads(Path(args.tasks).read_text(encoding="utf-8"))
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    root = out.resolve()
    ids = []
    for t in task_list(data):
        tid = t["id"]
        if not safe_task_id(tid) or not (out / f"{tid}.json").resolve().is_relative_to(root):
            print(f"skipping task id {tid!r}: not a plain file name", file=sys.stderr)
            continue
        ids.append(tid)
    done = 0
    for tid in ids:
        dest = out / f"{tid}.json"
        if dest.exists():
            continue
        url = f"{site}/api/task?lemma={urllib.parse.quote(tid, safe='')}"
        req = urllib.request.Request(url, headers={"User-Agent": "audit_statements"})
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                body = r.read()
            json.loads(body)
            dest.write_bytes(body)
            done += 1
        except urllib.error.HTTPError as e:
            if e.code == 429:
                wait = e.headers.get("Retry-After") or "unknown"
                print(f"rate limited at {tid} (Retry-After: {wait}); stopping. "
                      f"Rerun later to resume.", file=sys.stderr)
                break
            print(f"{tid}: {e}", file=sys.stderr)
        except (OSError, ValueError) as e:
            print(f"{tid}: {e}", file=sys.stderr)
        time.sleep(args.delay)
    missing = sum(not (out / f"{t}.json").exists() for t in ids)
    print(f"fetched {done}; {len(ids) - missing} of {len(ids)} task records are in {out}")
    return []


def cmd_repo(args):
    root = Path(args.root)
    gaps_path = root / "research" / "gaps.json"
    conjectures = root / "lean" / "Conjectures"
    open_ids, plain_to_ids, plain_of = None, defaultdict(list), {}
    if args.tasks:
        data = json.loads(Path(args.tasks).read_text(encoding="utf-8"))
        tasks = task_list(data)
        open_ids = {t["id"] for t in tasks}
        for t in tasks:
            en = (t.get("plain_statement") or {}).get("en")
            if en:
                plain_to_ids[" ".join(en.split())].append(t["id"])
                plain_of[t["id"]] = " ".join(en.split())
    proved = {}
    if args.catalogue:
        cat = json.loads(Path(args.catalogue).read_text(encoding="utf-8"))
        proved = {g["id"]: g.get("proved") for g in cat.get("gaps", [])}
    details = {}
    if args.details:
        for p in sorted(Path(args.details).glob("*.json")):
            try:
                d = json.loads(p.read_text(encoding="utf-8"))
            except ValueError:
                continue
            if isinstance(d, dict) and d.get("id") and isinstance(d.get("statement"), str):
                details[d["id"]] = d["statement"]

    if not (gaps_path.is_file() or conjectures.is_dir() or details):
        raise SystemExit(
            "ERROR: repo mode expects an upstream goldbach-proofs checkout or saved --details records "
            f"(found neither research/gaps.json nor lean/Conjectures/ under {root}).\n"
            f"For goldbach-grh-circle-toolkit, run: python scripts/audit_statements.py toolkit {str(root)!r}"
        )

    records = []
    for tid, stmt in sorted(details.items()):
        records.append({"kind": "open-task", "id": tid, "source": "api/task", "plain": plain_of.get(tid),
                        "open": True, "proved": proved.get(tid), "findings": scan_statement(stmt)})
    if gaps_path.is_file():
        for g in json.loads(gaps_path.read_text(encoding="utf-8")).get("gaps", []):
            fs = scan_statement(g.get("statement", ""))
            # With --details, an open named task is reported once, from its exact record.
            is_open = (g["id"] in open_ids) if open_ids is not None else None
            if g["id"] in details:
                is_open = None
            records.append({"kind": "named", "id": g["id"], "source": "research/gaps.json",
                            "open": is_open,
                            "proved": proved.get(g["id"]), "findings": fs})
    cuts_dir = conjectures / "Cuts"
    proof_hits = []
    children = []
    cuts_unread = []
    for p in sorted(cuts_dir.glob("*.lean")):
        if p.name.startswith("Cut"):
            src = p.read_text(encoding="utf-8", errors="replace")
            rel = p.relative_to(root).as_posix()
            premises, notes = read_cut(src, p.stem)
            for k, name, plain, stmt in premises:
                children.append((rel, premise_tag(k, name), plain, stmt))
            cuts_unread.extend({"source": rel, "note": note} for note in notes)
    # A cut premise is matched to an open task through its English wording only when
    # that wording is unique among premises and among open tasks: generic wordings
    # ("Large range: for every x1 above 1, ...") are reused by many cuts.
    premise_text = Counter(" ".join(pl.split()) for _, _, pl, _ in children if pl)
    for rel, tag, plain, stmt in children:
        key = " ".join(plain.split()) if plain else None
        cands = plain_to_ids.get(key, []) if key else []
        tid = cands[0] if len(cands) == 1 and premise_text[key] == 1 else None
        if details:
            is_open = None
        elif open_ids is None:
            is_open = None
        else:
            is_open = True if tid else (None if cands else False)
        records.append({"kind": "child", "id": tid, "source": f"{rel}#{tag}", "plain": plain,
                        "candidates": cands if not tid else [], "open": is_open,
                        "proved": proved.get(tid) if tid else None, "findings": scan_statement(stmt)})
    for p in sorted(cuts_dir.glob("*.lean")):
        if p.name.startswith(("Task", "Refute")):
            src = p.read_text(encoding="utf-8", errors="replace")
            rel = p.relative_to(root).as_posix()
            for name, stmt in statements_in_file(src):
                if name.startswith("Conjectures.Cuts."):
                    records.append({"kind": "refute" if p.name.startswith("Refute") else "task",
                                    "id": name, "source": rel, "open": False,
                                    "proved": True, "findings": scan_statement(stmt)})
            for h in scan_proof(src, refutation=p.name.startswith("Refute")):
                h["source"] = rel
                proof_hits.append(h)
    for p in sorted(conjectures.rglob("*.lean")):
        if p.parent == cuts_dir:
            continue
        src = p.read_text(encoding="utf-8", errors="replace")
        for h in scan_proof(src, refutation="Refute" in p.name):
            h["source"] = p.relative_to(root).as_posix()
            proof_hits.append(h)
    report = build_report(records, proof_hits, cuts_unread)
    if args.json:
        Path(args.json).write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8", newline="\n")
    if args.md:
        Path(args.md).write_text(render_md(report), encoding="utf-8", newline="\n")
    print(render_md(report)[:4000])
    return [f for r in records for f in r["findings"]]


def build_report(records, proof_hits, cuts_unread=None):
    by_rule = Counter()
    statements_with = Counter()
    for r in records:
        for f in r["findings"]:
            by_rule[(f["rule"], f["severity"])] += 1
        for rule in {f["rule"] for f in r["findings"]}:
            statements_with[rule] += 1
    flagged_open = [r for r in records if r.get("open") and r["findings"]
                    and worst(r["findings"]) in (HIGH, MEDIUM)]
    ambiguous = [r for r in records if r.get("candidates") and r["findings"]
                 and worst(r["findings"]) in (HIGH, MEDIUM)]
    high = [r for r in records if worst(r["findings"]) == HIGH]
    review = [h for h in proof_hits if h["kind"] == "review"]
    report = {
        "statements_scanned": len(records),
        "statements_by_kind": dict(Counter(r["kind"] for r in records)),
        "findings_by_rule": {f"{a}/{b}": n for (a, b), n in sorted(by_rule.items())},
        "statements_with_rule": dict(sorted(statements_with.items())),
        "high": high,
        "open_flagged": flagged_open,
        "ambiguous_flagged": ambiguous,
        "proof_hits": proof_hits,
        "proof_review": review,
        "rules": RULES,
    }
    if cuts_unread is not None:
        # Cut files whose premises were not all read: no premise of theirs is missing silently.
        report["cuts_not_fully_read"] = cuts_unread
    return report


def render_md(rep):
    L = ["# Junk-value audit", "",
         f"Statements scanned: {rep['statements_scanned']} ({rep['statements_by_kind']}).", "",
         "| Rule | Meaning | Statements |", "|---|---|---|"]
    for rule, text in RULES.items():
        L.append(f"| {rule} | {text} | {rep['statements_with_rule'].get(rule, 0)} |")
    unread = rep.get("cuts_not_fully_read")
    if unread is not None:
        L += ["", f"## Cut files not fully read ({len(unread)})", "",
              "Premises of these cuts may be missing from the scan. Read them by hand.", ""]
        L += [f"- `{u['source']}`: {u['note']}" for u in unread]
    L += ["", f"## HIGH findings ({len(rep['high'])})", ""]
    for r in rep["high"]:
        hs = [f for f in r["findings"] if f["severity"] == HIGH]
        L.append(f"- `{r['id'] or r['source']}` ({r['kind']}, open={r.get('open')}, "
                 f"proved={r.get('proved')}): " + "; ".join(f"{f['rule']} … `{f['excerpt']}`" for f in hs))
    L += ["", f"## Open tasks with MEDIUM or HIGH findings ({len(rep['open_flagged'])})", ""]
    for r in rep["open_flagged"][:200]:
        rules = sorted({f["rule"] for f in r["findings"] if f["severity"] in (HIGH, MEDIUM)})
        plain = (r.get("plain") or "")[:100].rstrip()
        L.append(f"- `{r['id']}` — {', '.join(rules)}" + (f" — {plain}" if plain else ""))
    amb = rep.get("ambiguous_flagged", [])
    if amb:
        L += ["", f"## Flagged cut premises with shared wording ({len(amb)})", "",
              "Other cut premises or other open tasks use the same English wording, so the "
              "task cannot be identified from it. Run `fetch` and pass `--details` to scan "
              "the exact frozen statements.", ""]
        for r in amb[:200]:
            rules = sorted({f["rule"] for f in r["findings"] if f["severity"] in (HIGH, MEDIUM)})
            L.append(f"- `{r['source']}` — {', '.join(rules)} — wording of {len(r['candidates'])} "
                     f"open task(s): {(r.get('plain') or '')[:80].rstrip()}")
    L += ["", f"## Proofs using junk-value lemmas ({len(rep['proof_hits'])}; "
          f"{len(rep['proof_review'])} need review)", ""]
    for h in rep["proof_review"]:
        L.append(f"- `{h['source']}:{h['line']}` {h['lemma']} ({h['rule']}) … `{h['excerpt']}`")
    return "\n".join(L) + "\n"


# ---------------------------------------------------------------------------
# Planner cut-tree preflight (`cut-tree` mode for ProofMesh / multi-agent DAGs)

_CUT_HEADER_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|nonrec|noncomputable)\s+)*"
    r"(?:theorem|lemma|example)\s+([^\s:(\[{⦃]+)?\s*"
)
_PRELUDE_VAR_RE = re.compile(r"(?m)^\s*variables?\b(.*)$")
_LOCAL_IMPORT_RE = re.compile(r"(?m)^\s*import\s+([A-Za-z0-9_'.]+)")
_REFL_OP_RE = re.compile(r"(?<![:<>=!])=(?![>=])|↔|≤|≥")
_CUT_STMT_FIELDS = ("statement", "lean_statement", "signature", "code", "goal", "proposition")
_CUT_DEP_FIELDS = ("depends_on", "deps", "dependencies", "premises")


def _extract_prelude_binders(prelude):
    """Explicit `(x : T)` binder groups extracted from `variable ...` lines in `shared_prelude`."""
    if not prelude:
        return []
    clean = strip_comments(prelude)
    binders = []
    for m in _PRELUDE_VAR_RE.finditer(clean):
        line = m.group(1)
        i = 0
        while i < len(line):
            if line[i] in "({⦃":
                j = _close_of(line, i)
                inner = line[i + 1:j].strip()
                names, sep, typ = inner.partition(":")
                if sep and not typ.lstrip().startswith("="):
                    var_names = [nm for nm in names.split() if re.fullmatch(r"[A-Za-z_][\w'₀-₉]*", nm)]
                    if var_names:
                        binders.append((var_names, f"({' '.join(var_names)} : {typ.strip()})"))
                i = j + 1
            else:
                i += 1
    return binders


def _normalize_cut_statement(raw_stmt, prelude_binders=()):
    """Normalize a single theorem signature, declaration, or bare proposition for scanning."""
    s = strip_comments(raw_stmt).strip()
    if not s:
        return ""
    m = _CUT_HEADER_RE.match(s)
    if m:
        s = s[m.end():].strip()
    end_idx = statement_end(s, 0)
    if end_idx >= 0:
        s = s[:end_idx].strip()
    if not prelude_binders:
        return s

    # Prepend prelude `variable` binders referenced in `s` that are not already bound at top level.
    existing_leading = set()
    i = 0
    while i < len(s) and s[i] in "({[⦃":
        j = _close_of(s, i)
        names, sep, _ = s[i + 1:j].partition(":")
        if sep:
            existing_leading.update(names.split())
        i = j + 1
        while i < len(s) and s[i].isspace():
            i += 1
    used_ids = set(_IDENT.findall(s))
    extra = [
        grp for var_names, grp in prelude_binders
        if any(v in used_ids and v not in existing_leading for v in var_names)
    ]
    if not extra:
        return s
    prefix = " ".join(extra)
    if s.startswith(":"):
        return f"{prefix} {s}"
    if i > 0 and s.startswith(":", i) and not s.startswith(":=", i):
        return f"{prefix} {s}"
    return f"{prefix} : {s}"


def _extract_cut_node_statements(raw_text, prelude_binders=()):
    """Return `[(label_or_None, normalized_statement)]` for one cut-tree node."""
    clean = strip_comments(raw_text)
    decls = statements_in_file(clean)
    if decls:
        return [(name, _normalize_cut_statement(stmt, prelude_binders)) for name, stmt in decls]
    return [(None, _normalize_cut_statement(clean, prelude_binders))]


def _split_premises_and_conclusion(stmt):
    """Extract `(premises_set, normalized_conclusion)` from a normalized Lean statement."""
    s = " ".join(strip_comments(stmt).split()).strip()
    if not s:
        return set(), ""
    premises = set()
    i = 0
    groups = []
    while i < len(s) and s[i] in "({[⦃":
        j = _close_of(s, i)
        groups.append((s[i], s[i + 1:j]))
        i = j + 1
        while i < len(s) and s[i] == " ":
            i += 1
    if groups and s.startswith(":", i) and not s.startswith(":=", i):
        for opener, g in groups:
            if opener != "(":
                continue
            _names, sep, typ = g.partition(":")
            if sep and not typ.lstrip().startswith("="):
                t_clean = _binder_type(typ)
                if not _DATA_TYPE.fullmatch(t_clean):
                    for atom in _top_split(_unwrap(t_clean), "∧"):
                        premises.add(" ".join(_unwrap(atom).split()))
        cur = s[i + 1:].strip()
    elif s.startswith(":") and not s.startswith(":="):
        cur = s[1:].strip()
    else:
        cur = s

    while cur:
        cur = _unwrap(cur)
        if cur.startswith("∀"):
            b = _binder_at(cur, 0)
            if b is None:
                break
            for atom in b["atoms"]:
                for sub_a in _top_split(_unwrap(atom), "∧"):
                    premises.add(" ".join(_unwrap(sub_a).split()))
            b0, b1 = b["body"]
            cur = cur[b0:b1].strip()
            continue
        parts = _top_split(cur, "→")
        if len(parts) > 1:
            for p in parts[:-1]:
                u = _unwrap(p)
                m_named = _CUT_BINDER.match(u)
                if m_named and p.strip().startswith("("):
                    u = _binder_type(u[m_named.end():])
                if not _DATA_TYPE.fullmatch(u):
                    for atom in _top_split(_unwrap(u), "∧"):
                        premises.add(" ".join(_unwrap(atom).split()))
            cur = parts[-1].strip()
            continue
        break
    concl = " ".join(_unwrap(cur).split())
    premises.discard("")
    return premises, concl


def scan_tautology(stmt):
    """Detect degenerate / tautological subgoal statements (`T1`, severity HIGH)."""
    flat = " ".join(strip_comments(stmt).split()).strip()
    if not flat:
        return [{"rule": "T1", "severity": HIGH, "excerpt": "", "detail": "empty subgoal statement"}]
    premises, concl = _split_premises_and_conclusion(flat)
    if not concl:
        return [{"rule": "T1", "severity": HIGH, "excerpt": flat[:90], "detail": "missing conclusion"}]
    if concl == "True":
        return [{"rule": "T1", "severity": HIGH, "excerpt": flat[:90], "detail": "trivial conclusion `True`"}]
    if "False" in premises:
        return [{"rule": "T1", "severity": HIGH, "excerpt": flat[:90], "detail": "contradictory premise `False`"}]
    if concl in premises:
        return [{"rule": "T1", "severity": HIGH, "excerpt": flat[:90],
                 "detail": f"conclusion `{concl[:60]}` repeats a premise verbatim"}]
    if not concl.startswith(("∃", "let ", "have ", "if ", "match ", "¬")):
        top_chars = "".join(c if d == 0 else " " for d, c in _depth_map(concl))
        if not any(sym in top_chars for sym in ("∧", "∨", "→")):
            matches = list(_REFL_OP_RE.finditer(top_chars))
            if len(matches) == 1:
                m = matches[0]
                lhs = " ".join(_unwrap(concl[:m.start()]).split())
                rhs = " ".join(_unwrap(concl[m.end():]).split())
                if lhs and lhs == rhs:
                    return [{"rule": "T1", "severity": HIGH, "excerpt": flat[:90],
                             "detail": f"trivial reflexive conclusion `{concl[:60]}`"}]
    return []


def check_cut_dag(nodes):
    """Validate structural DAG integrity on `[{'id': str, 'depends_on': list[str]}, ...]`.

    Checks duplicate IDs, missing node references, self-loops, and dependency cycles
    using Kahn's topological sort + deterministic 3-color DFS cycle reconstruction.
    """
    errors = []
    seen_ids = set()
    ordered_ids = []
    deps_by_id = {}

    for idx, node in enumerate(nodes):
        nid = node["id"]
        if nid in seen_ids:
            errors.append(f"duplicate node id '{nid}'")
            continue
        seen_ids.add(nid)
        ordered_ids.append(nid)
        deps_by_id[nid] = list(node.get("depends_on", []))

    valid_edges = defaultdict(list)  # dep -> [dependent, ...]
    in_degree = {nid: 0 for nid in ordered_ids}
    valid_deps_of = defaultdict(list)

    for nid in ordered_ids:
        seen_dep = set()
        for dep in deps_by_id[nid]:
            if dep == nid:
                errors.append(f"self-loop on node '{nid}'")
                continue
            if dep not in seen_ids:
                errors.append(f"node '{nid}' depends on unknown node '{dep}'")
                continue
            if dep not in seen_dep:
                seen_dep.add(dep)
                valid_edges[dep].append(nid)
                valid_deps_of[nid].append(dep)
                in_degree[nid] += 1

    # Kahn topological pass
    ready = sorted(nid for nid, deg in in_degree.items() if deg == 0)
    visited = []
    while ready:
        cur = ready.pop(0)
        visited.append(cur)
        for nxt in sorted(valid_edges[cur]):
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                ready.append(nxt)
        ready.sort()

    if len(visited) < len(ordered_ids):
        remaining = set(ordered_ids) - set(visited)
        color = {nid: 0 for nid in remaining}  # 0=unvisited, 1=active, 2=done
        stack = []
        pos_in_stack = {}
        reported_cycles = set()

        def dfs(u):
            color[u] = 1
            pos_in_stack[u] = len(stack)
            stack.append(u)
            for v in valid_deps_of[u]:
                if v not in remaining:
                    continue
                if color[v] == 1:
                    cyc = stack[pos_in_stack[v]:]
                    # Canonicalize rotation so cycle reporting is deterministic
                    min_i = min(range(len(cyc)), key=lambda k: cyc[k])
                    rot = cyc[min_i:] + cyc[:min_i]
                    key = tuple(rot)
                    if key not in reported_cycles:
                        reported_cycles.add(key)
                        errors.append("dependency cycle detected: " + " -> ".join([*rot, rot[0]]))
                elif color[v] == 0:
                    dfs(v)
            stack.pop()
            del pos_in_stack[u]
            color[u] = 2

        for nid in ordered_ids:
            if nid in remaining and color[nid] == 0:
                dfs(nid)

    return errors


def _load_cut_tree_input(input_spec):
    """Parse `input_spec` ('-' stdin, JSON file path, or directory of .lean files)
    into `(normalized_nodes, shared_prelude, structural_parse_errors)`."""
    parse_errors = []
    if input_spec == "-":
        raw_json = _read_stdin_utf8()
        try:
            data = json.loads(raw_json)
        except json.JSONDecodeError as exc:
            raise SystemExit(f"ERROR: invalid cut-tree JSON on stdin: {exc}")
    else:
        path = Path(input_spec)
        if not path.exists():
            raise SystemExit(f"ERROR: cut-tree input does not exist: {input_spec}")
        if path.is_dir():
            lean_files = sorted(
                p for p in path.rglob("*.lean")
                if p.is_file() and ".lake" not in p.parts and ".git" not in p.parts
            )
            if not lean_files:
                raise SystemExit(f"ERROR: cut-tree found no .lean files under {path}")
            mod_by_rel = {}
            stem_counts = Counter(p.stem for p in lean_files)
            stem_to_id = {}
            file_srcs = {}
            for p in lean_files:
                mod_id = ".".join(p.relative_to(path).with_suffix("").parts)
                mod_by_rel[mod_id] = p
                file_srcs[mod_id] = p.read_text(encoding="utf-8", errors="replace")
                if stem_counts[p.stem] == 1:
                    stem_to_id[p.stem] = mod_id
            nodes = []
            for mod_id in sorted(mod_by_rel):
                src = file_srcs[mod_id]
                clean = strip_comments(src)
                deps = []
                for imp in _LOCAL_IMPORT_RE.findall(clean):
                    if imp in mod_by_rel and imp != mod_id:
                        deps.append(imp)
                    else:
                        tail = imp.split(".")[-1]
                        if tail in stem_to_id and stem_to_id[tail] != mod_id:
                            deps.append(stem_to_id[tail])
                nodes.append({"id": mod_id, "statement": src, "depends_on": list(dict.fromkeys(deps))})
            return nodes, "", []
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except json.JSONDecodeError as exc:
            raise SystemExit(f"ERROR: invalid cut-tree JSON in {path}: {exc}")

    shared_prelude = ""
    if isinstance(data, list):
        raw_nodes = data
    elif isinstance(data, dict):
        pre = data.get("shared_prelude", data.get("prelude", ""))
        if isinstance(pre, list):
            shared_prelude = "\n".join(str(x) for x in pre)
        elif isinstance(pre, str):
            shared_prelude = pre
        raw_nodes = None
        for key in ("nodes", "cuts", "subgoals", "tasks"):
            if isinstance(data.get(key), list):
                raw_nodes = data[key]
                break
        if raw_nodes is None:
            raise SystemExit("ERROR: cut-tree JSON object must contain a 'nodes' or 'cuts' list")
    else:
        raise SystemExit("ERROR: cut-tree JSON must be an object or a list of node objects")

    nodes = []
    for idx, item in enumerate(raw_nodes):
        if not isinstance(item, dict):
            parse_errors.append(f"node at index {idx} is not a JSON object")
            continue
        raw_id = item.get("id") or item.get("name") or item.get("node_id")
        nid = str(raw_id).strip() if raw_id is not None and str(raw_id).strip() else f"node_{idx}"
        stmt_val = None
        for skey in _CUT_STMT_FIELDS:
            if isinstance(item.get(skey), str):
                stmt_val = item[skey]
                break
        if stmt_val is None:
            stmt_val = ""
        deps_val = []
        for dkey in _CUT_DEP_FIELDS:
            if dkey in item and item[dkey] is not None:
                raw_deps = item[dkey]
                if isinstance(raw_deps, list) and all(isinstance(d, str) for d in raw_deps):
                    deps_val = list(raw_deps)
                else:
                    parse_errors.append(f"node '{nid}' field '{dkey}' must be a list of node id strings")
                break
        nodes.append({"id": nid, "statement": stmt_val, "depends_on": deps_val})
    return nodes, shared_prelude, parse_errors


def audit_cut_tree(input_spec, fail_on="high"):
    """Run structural DAG sanity + statement vacuity/junk/tautology audit on `input_spec`."""
    nodes, shared_prelude, parse_errors = _load_cut_tree_input(input_spec)
    prelude_binders = _extract_prelude_binders(shared_prelude)
    cycle_errors = parse_errors + check_cut_dag(nodes)

    node_reports = []
    blocking_nodes = []
    for node in nodes:
        nid = node["id"]
        sub_stmts = _extract_cut_node_statements(node["statement"], prelude_binders)
        findings = []
        for decl_name, norm_stmt in sub_stmts:
            sub_findings = scan_statement(norm_stmt)
            # Avoid duplicate HIGH noise if V1/V2/V3 already flagged the statement; still run tautology check
            taut_findings = scan_tautology(norm_stmt)
            for f in sub_findings + taut_findings:
                entry = dict(f)
                if decl_name:
                    entry["declaration"] = decl_name
                findings.append(entry)

        high_count = sum(1 for f in findings if f["severity"] == HIGH)
        medium_count = sum(1 for f in findings if f["severity"] == MEDIUM)
        low_count = sum(1 for f in findings if f["severity"] == LOW)

        if high_count > 0 or (fail_on == "medium" and medium_count > 0):
            verdict = "FAIL"
            blocking_nodes.append(nid)
        elif medium_count > 0:
            verdict = "WARN"
        else:
            verdict = "PASS"

        node_reports.append({
            "id": nid,
            "depends_on": node["depends_on"],
            "verdict": verdict,
            "high_count": high_count,
            "medium_count": medium_count,
            "low_count": low_count,
            "findings": findings,
        })

    ok = (len(cycle_errors) == 0) and (len(blocking_nodes) == 0)
    return {
        "ok": ok,
        "fail_on": fail_on,
        "node_count": len(node_reports),
        "blocking_nodes": blocking_nodes,
        "cycle_errors": cycle_errors,
        "nodes": node_reports,
    }


def render_cut_tree_table(report):
    status = "PASS" if report["ok"] else "FAIL"
    lines = [
        f"Cut-tree preflight: {status} "
        f"(nodes={report['node_count']}, blocking={len(report['blocking_nodes'])}, "
        f"dag_errors={len(report['cycle_errors'])}, fail_on={report['fail_on']})",
    ]
    if report["cycle_errors"]:
        lines.append("DAG errors:")
        for err in report["cycle_errors"]:
            lines.append(f"  - {err}")
    if report["nodes"]:
        lines.append("ID | Verdict | HIGH | MEDIUM | Rules")
        lines.append("---|---------|------|--------|------")
        for n in report["nodes"]:
            rule_tags = sorted({f"{f['rule']}({f['severity']})" for f in n["findings"]})
            lines.append(
                f"{n['id']} | {n['verdict']} | {n['high_count']} | {n['medium_count']} | "
                f"{', '.join(rule_tags) if rule_tags else '-'}"
            )
            for f in n["findings"]:
                if f["severity"] in (HIGH, MEDIUM):
                    det = f" ({f['detail']})" if f.get("detail") else ""
                    lines.append(f"  [{f['severity']}] {f['rule']}: {f['excerpt']}{det}")
    return "\n".join(lines)


def cmd_cut_tree(args):
    threshold = getattr(args, "fail_on", None) or "high"
    report = audit_cut_tree(args.input, fail_on=threshold)
    if args.json_out:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(render_cut_tree_table(report))
    return report


def main(argv=None):
    _configure_utf8_stdio()
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--fail-on", choices=["high", "medium"], default=None)
    # Also accept `--fail-on` after the subcommand; SUPPRESS keeps an absent
    # subcommand option from overwriting the top-level value.
    gate = argparse.ArgumentParser(add_help=False)
    gate.add_argument("--fail-on", choices=["high", "medium"], default=argparse.SUPPRESS)
    sub = ap.add_subparsers(dest="cmd", required=True)
    t = sub.add_parser("text", parents=[gate]); t.add_argument("statement")
    f = sub.add_parser("file", parents=[gate]); f.add_argument("paths", nargs="+")
    k = sub.add_parser("toolkit", parents=[gate]); k.add_argument("root", nargs="?", default=".")
    p = sub.add_parser("proofs"); p.add_argument("paths", nargs="+")
    c = sub.add_parser("cut-tree", parents=[gate])
    c.add_argument("input", help="Planner DAG JSON file ('-' for stdin) or directory of .lean files")
    c.add_argument("--json", action="store_true", dest="json_out", help="emit machine-readable JSON verdict")
    r = sub.add_parser("repo", parents=[gate]); r.add_argument("root")
    r.add_argument("--tasks"); r.add_argument("--catalogue"); r.add_argument("--json"); r.add_argument("--md")
    r.add_argument("--details", help="directory of task records saved by `fetch`")
    g = sub.add_parser("fetch"); g.add_argument("--tasks", required=True); g.add_argument("--out", required=True)
    g.add_argument("--site", default=DEFAULT_SITE); g.add_argument("--delay", type=float, default=1.0)
    args = ap.parse_args(argv)
    if args.cmd == "cut-tree":
        rep = cmd_cut_tree(args)
        return 0 if rep["ok"] else 1
    res = {"text": cmd_text, "file": cmd_file, "toolkit": cmd_toolkit,
           "proofs": cmd_proofs, "repo": cmd_repo,
           "fetch": cmd_fetch}[args.cmd](args)
    if args.fail_on and args.cmd != "proofs":
        bad = {HIGH} if args.fail_on == "high" else {HIGH, MEDIUM}
        if any(x.get("severity") in bad for x in res):
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
