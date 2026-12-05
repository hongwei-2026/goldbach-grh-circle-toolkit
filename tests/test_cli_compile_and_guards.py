"""Offline black-box and unit tests for ``build_grh_stub.py``, ``compile_fast.py``, and ``check_guards.py``."""
from __future__ import annotations

import importlib.util
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPTS_DIR = REPO_ROOT / "scripts"
BUILD_STUB = SCRIPTS_DIR / "build_grh_stub.py"
COMPILE_FAST = SCRIPTS_DIR / "compile_fast.py"
CHECK_GUARDS = SCRIPTS_DIR / "check_guards.py"


def _load_script_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    sys.path.insert(0, str(SCRIPTS_DIR))
    try:
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        return mod
    finally:
        sys.path.pop(0)


class CompileAndStubCliTest(unittest.TestCase):
    """Exercises ``build_grh_stub.py``, ``compile_fast.py``, and ``check_guards.py`` offline."""

    def _make_fake_repo(self, root: Path) -> Path:
        repo = root / "upstream"
        (repo / "lean").mkdir(parents=True, exist_ok=True)
        (repo / "lean" / "lean-toolchain").write_bytes(b"leanprover/lean4:v4.36.0\n")
        return repo

    def test_build_grh_stub_emits_new_main_and_onesided_bound(self) -> None:
        """build_grh_stub.py builds Statements, New/Reduction/OneSidedBound, New/Main, and Main."""
        mod = _load_script_module("build_grh_stub_mod", BUILD_STUB)
        names = [m for m, _ in mod.STUB_MODULES]
        self.assertEqual(
            names,
            ["Statements", "New/Reduction/OneSidedBound", "New/Main", "Main"],
        )
        self.assertIn("axiom grh : DirichletLNonvanishingRightOfHalf", mod.NEW_ONESIDED_SRC)
        self.assertIn(
            "axiom New.zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine",
            mod.NEW_MAIN_SRC,
        )
        self.assertIn(
            "axiom New.zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine",
            mod.NEW_MAIN_SRC,
        )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._make_fake_repo(root)
            stub_dir = root / "work" / "stub"
            cache_file = root / "work" / "lean_path.txt"
            compiled: list[tuple[list[str], str]] = []

            def fake_run(cmd, cwd=None, env=None, check=False):
                compiled.append((list(cmd), str(env.get("LEAN_PATH", ""))))
                out_olean = Path(cmd[cmd.index("-o") + 1])
                out_olean.parent.mkdir(parents=True, exist_ok=True)
                out_olean.write_bytes(b"OLEAN")
                return subprocess.CompletedProcess(cmd, 0)

            argv = [
                str(BUILD_STUB),
                "--repo",
                str(repo),
                "--out",
                str(stub_dir),
                "--cache-lean-path",
                str(cache_file),
            ]
            with mock.patch.object(mod, "lake_lean_path", return_value="BASE_LP"):
                with mock.patch.object(mod.subprocess, "run", side_effect=fake_run):
                    with mock.patch.object(sys, "argv", argv):
                        rc = mod.main()

            self.assertEqual(rc, 0)
            self.assertEqual(len(compiled), 4)
            for rel in names:
                self.assertTrue((stub_dir / f"{rel}.lean").is_file(), rel)
                self.assertTrue((stub_dir / f"{rel}.olean").is_file(), rel)
                raw = (stub_dir / f"{rel}.lean").read_bytes()
                self.assertNotIn(b"\r", raw)
            for cmd, lp in compiled:
                self.assertEqual(cmd[1:3], ["-R", str(stub_dir.resolve())])
                self.assertEqual(lp, str(stub_dir.resolve()) + os.pathsep + "BASE_LP")

    def test_compile_fast_supports_lib_dir_root_and_caller_lean_path(self) -> None:
        """compile_fast.py prepends -L/--lib-dir, honors --root, creates olean parent dirs, and keeps LEAN_PATH."""
        mod = _load_script_module("compile_fast_mod", COMPILE_FAST)

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = self._make_fake_repo(root)
            pkg_root = root / "src"
            src = pkg_root / "MyPkg" / "Layer.lean"
            src.parent.mkdir(parents=True)
            src.write_bytes(b"def x : Nat := 1\n")
            lib_dir = root / "work" / "layers"
            lib_dir.mkdir(parents=True)
            stub_dir = root / "work" / "stub"
            stub_dir.mkdir(parents=True)
            olean_out = root / "work" / "out" / "MyPkg" / "Layer.olean"
            cache_file = root / "work" / "lean_path.txt"
            cache_file.write_text("CACHED_BASE_PATH", encoding="utf-8")

            captured: dict[str, object] = {}

            def fake_run(cmd, cwd=None, env=None, capture_output=True, text=True, encoding=None, errors=None):
                self.assertEqual(encoding, "utf-8")
                self.assertEqual(errors, "replace")
                captured["cmd"] = cmd
                captured["env"] = env
                return subprocess.CompletedProcess(cmd, 0, stdout="ok\n", stderr="")

            argv = [
                str(COMPILE_FAST),
                str(src),
                "--repo",
                str(repo),
                "--stub-dir",
                str(stub_dir),
                "-L",
                str(lib_dir),
                "--root",
                str(pkg_root),
                "--cache-lean-path",
                str(cache_file),
                "--olean-out",
                str(olean_out),
                "--",
                "-DwarningAsError=true",
            ]
            with mock.patch.dict(os.environ, {"LEAN_PATH": "CALLER_EXTRA_PATH"}, clear=False):
                with mock.patch.object(sys, "argv", argv):
                    with mock.patch.object(mod.subprocess, "run", side_effect=fake_run):
                        rc = mod.main()

            self.assertEqual(rc, 0)
            self.assertTrue(olean_out.parent.is_dir())
            cmd = captured["cmd"]
            assert isinstance(cmd, list)
            self.assertEqual(cmd[1:3], ["-R", str(pkg_root.resolve())])
            self.assertIn("-o", cmd)
            self.assertEqual(cmd[cmd.index("-o") + 1], str(olean_out.resolve()))
            self.assertIn("-DwarningAsError=true", cmd)

            lean_path_parts = str(captured["env"]["LEAN_PATH"]).split(os.pathsep)  # type: ignore[index]
            self.assertEqual(
                lean_path_parts,
                [
                    str(stub_dir.resolve()),
                    str(lib_dir.resolve()),
                    str(pkg_root.resolve()),
                    str(src.parent.resolve()),
                    "CALLER_EXTRA_PATH",
                    "CACHED_BASE_PATH",
                ],
            )

    def test_check_guards_reports_missing_node_cleanly(self) -> None:
        """check_guards.py exits 127 with a clear diagnostic when node is unavailable."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "upstream"
            (repo / "tools").mkdir(parents=True)
            (repo / ".github" / "scripts").mkdir(parents=True)
            (repo / "tools" / "goldbach.py").write_bytes(
                b"def local_check_proof(raw, meta, repo):\n    return None\n"
            )
            (repo / ".github" / "scripts" / "outside-guard.mjs").write_bytes(b"// stub\n")
            proof = root / "Proof.lean"
            proof.write_bytes(b"import Mathlib\ntheorem t : True := trivial\n")

            res = subprocess.run(
                [
                    sys.executable,
                    str(CHECK_GUARDS),
                    str(proof),
                    "--repo",
                    str(repo),
                    "--module",
                    "Conjectures.Goldbach.Proof",
                    "--rel-path",
                    "lean/Conjectures/Goldbach/Proof.lean",
                    "--node",
                    str(root / "nonexistent-node-binary"),
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 127)
            self.assertIn("[1/3] goldbach.local_check_proof PASS", res.stdout)
            self.assertIn("Node.js executable", res.stderr)

    def test_check_guards_surfaces_outside_guard_stderr_on_violation(self) -> None:
        """check_guards.py prints outside-guard.mjs stderr instead of swallowing it in CalledProcessError."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "upstream"
            (repo / "tools").mkdir(parents=True)
            (repo / ".github" / "scripts").mkdir(parents=True)
            (repo / "tools" / "goldbach.py").write_bytes(
                b"def local_check_proof(raw, meta, repo):\n    return None\n"
            )
            (repo / ".github" / "scripts" / "outside-guard.mjs").write_bytes(
                b"import sys\nsys.stderr.write('FORBIDDEN_IMPORT: Conjectures.Secret\\n')\nraise SystemExit(3)\n"
            )
            proof = root / "Proof.lean"
            proof.write_bytes(b"import Mathlib\ntheorem t : True := trivial\n")

            res = subprocess.run(
                [
                    sys.executable,
                    str(CHECK_GUARDS),
                    str(proof),
                    "--repo",
                    str(repo),
                    "--module",
                    "Conjectures.Goldbach.Proof",
                    "--rel-path",
                    "lean/Conjectures/Goldbach/Proof.lean",
                    "--node",
                    sys.executable,
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(res.returncode, 3)
            self.assertIn("[2/3] outside-guard.mjs imports FAILED (exit code 3):", res.stderr)
            self.assertIn("FORBIDDEN_IMPORT: Conjectures.Secret", res.stderr)
            self.assertNotIn("Traceback", res.stderr)


if __name__ == "__main__":
    unittest.main()
