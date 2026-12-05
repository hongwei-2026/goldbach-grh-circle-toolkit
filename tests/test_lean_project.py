"""Tests for scripts/lean_project.py (stdlib unittest, offline).

``scripts/lean_project.py`` is the environment layer every upstream project CLI
shares: locate the elan-managed ``lake`` / ``lean`` binary, build a child
process environment from ``lean-toolchain``, and resolve ``LEAN_PATH`` either
from a cache file or from a single ``lake env`` query.

Every test runs against a temporary directory with ``subprocess.check_output``
patched out, so the suite needs no Lean toolchain, no network and no lake.
Run from the repository root:

  python -m unittest discover -s tests -p "test_lean_project.py" -v
"""
from __future__ import annotations

import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from scripts import lean_project  # noqa: E402

CHECK_OUTPUT = "scripts.lean_project.subprocess.check_output"
LEAN_PATH_QUERY = "import os; print(os.environ.get('LEAN_PATH', ''))"
TOOLCHAIN = "leanprover/lean4:v4.19.0"


def binary_name(name: str) -> str:
    """Mirror the platform-specific executable suffix ``find_exe`` expects."""
    return name + (".exe" if os.name == "nt" else "")


class LeanProjectTestCase(unittest.TestCase):
    """A disposable directory tree shared by the cases below."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.base = Path(self._tmp.name)

    def make_lean_dir(self, toolchain: str | None) -> Path:
        """Create a Lean project directory, optionally with a ``lean-toolchain`` file."""
        lean_dir = self.base / "lean-project"
        lean_dir.mkdir()
        if toolchain is not None:
            (lean_dir / "lean-toolchain").write_bytes(toolchain.encode("utf-8"))
        return lean_dir

    def fake_path(self) -> str:
        """A PATH value unrelated to the real one, so prepending is measurable."""
        return os.pathsep.join([str(self.base / "usr-bin"), str(self.base / "opt-bin")])


class FindExeTest(LeanProjectTestCase):
    def test_returns_resolved_path_from_elan_bin(self):
        home = self.base / "elan"
        (home / "bin").mkdir(parents=True)
        exe = home / "bin" / binary_name("lake")
        exe.write_bytes(b"")

        result = lean_project.find_exe("lake", home)

        self.assertEqual(result, str(exe.resolve()))
        self.assertTrue(os.path.isabs(result))
        self.assertNotEqual(result, "lake")

    def test_resolves_dotdot_before_returning(self):
        home = self.base / "elan"
        (home / "bin").mkdir(parents=True)
        (home / "marker").mkdir()
        exe = home / "bin" / binary_name("lean")
        exe.write_bytes(b"")

        result = lean_project.find_exe("lean", home / "marker" / "..")

        self.assertEqual(result, str(exe.resolve()))
        self.assertNotIn("..", result)

    def test_missing_binary_falls_back_to_bare_name(self):
        home = self.base / "elan"
        (home / "bin").mkdir(parents=True)

        self.assertEqual(lean_project.find_exe("lake", home), "lake")
        self.assertEqual(lean_project.find_exe("lake", self.base / "no-such-home"), "lake")

    def test_none_elan_home_falls_back_to_bare_name(self):
        self.assertEqual(lean_project.find_exe("lake", None), "lake")
        self.assertEqual(lean_project.find_exe("lean", None), "lean")


class ProjectEnvTest(LeanProjectTestCase):
    def test_sets_stripped_toolchain_and_elan_home(self):
        home = self.base / "elan"
        home.mkdir()
        lean_dir = self.make_lean_dir(f"  {TOOLCHAIN}  \r\n")

        env = lean_project.project_env(lean_dir, home)

        self.assertEqual(env["ELAN_TOOLCHAIN"], TOOLCHAIN)
        self.assertEqual(env["ELAN_HOME"], str(home.resolve()))
        self.assertTrue(os.path.isabs(env["ELAN_HOME"]))

    def test_prepends_elan_bin_to_path_and_keeps_environment(self):
        home = self.base / "elan"
        home.mkdir()
        lean_dir = self.make_lean_dir(TOOLCHAIN + "\n")
        original_path = self.fake_path()
        elan_bin = str(home.resolve() / "bin")

        with mock.patch.dict(os.environ, {"PATH": original_path, "LEANPROJ_MARKER": "kept"}, clear=False):
            env = lean_project.project_env(lean_dir, home)
            self.assertEqual(env["PATH"], elan_bin + os.pathsep + original_path)
            self.assertEqual(env["LEANPROJ_MARKER"], "kept")
            self.assertIsNot(env, os.environ)
            # The mapping is a copy: editing it must not rewrite the caller's environ.
            env["PATH"] = "mutated"
            self.assertEqual(os.environ["PATH"], original_path)

    def test_resolves_elan_home(self):
        home = self.base / "elan"
        (home / "inner").mkdir(parents=True)
        lean_dir = self.make_lean_dir(TOOLCHAIN + "\n")

        env = lean_project.project_env(lean_dir, home / "inner" / "..")

        self.assertEqual(env["ELAN_HOME"], str(home.resolve()))
        self.assertNotIn("..", env["ELAN_HOME"])
        self.assertTrue(env["PATH"].startswith(str(home.resolve() / "bin") + os.pathsep))

    def test_without_elan_home_keeps_path_and_omits_elan_home(self):
        lean_dir = self.make_lean_dir(TOOLCHAIN + "\n")
        original_path = self.fake_path()

        with mock.patch.dict(os.environ, {"PATH": original_path}, clear=False):
            # The host may export ELAN_HOME; drop it here, patch.dict restores it.
            os.environ.pop("ELAN_HOME", None)
            env = lean_project.project_env(lean_dir, None)
            self.assertEqual(env["PATH"], original_path)
            self.assertNotIn("ELAN_HOME", env)
            self.assertEqual(env["ELAN_TOOLCHAIN"], TOOLCHAIN)

    def test_missing_toolchain_raises_file_not_found(self):
        lean_dir = self.make_lean_dir(None)

        with self.assertRaisesRegex(FileNotFoundError, "lean-toolchain"):
            lean_project.project_env(lean_dir, self.base / "elan")


class LakeLeanPathTest(LeanProjectTestCase):
    def setUp(self) -> None:
        super().setUp()
        self.lean_dir = self.make_lean_dir(TOOLCHAIN + "\n")
        self.env = {"ELAN_TOOLCHAIN": TOOLCHAIN, "PATH": str(self.base / "elan-bin")}
        self.lake = "lake"

    def expected_command(self) -> list[str]:
        return [self.lake, "env", sys.executable, "-c", LEAN_PATH_QUERY]

    def test_returns_cached_path_without_invoking_lake(self):
        cache = self.base / "cache" / "lean_path.txt"
        cache.parent.mkdir(parents=True)
        cache.write_bytes(b"  /cached/one:/cached/two  \n")

        with mock.patch(CHECK_OUTPUT) as check_output:
            result = lean_project.lake_lean_path(self.lean_dir, self.env, self.lake, cache)

        self.assertEqual(result, "/cached/one:/cached/two")
        check_output.assert_not_called()
        self.assertEqual(cache.read_text(encoding="utf-8"), "  /cached/one:/cached/two  \n")

    def test_queries_lake_env_when_cache_is_missing(self):
        cache = self.base / "cache" / "lean_path.txt"

        with mock.patch(CHECK_OUTPUT, return_value=" /from/lake \n") as check_output:
            result = lean_project.lake_lean_path(self.lean_dir, self.env, self.lake, cache)

        self.assertEqual(result, "/from/lake")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        self.assertFalse(cache.exists())

    def test_writes_cache_creating_parent_directories(self):
        cache = self.base / "nested" / "deeper" / "lean_path.txt"
        self.assertFalse(cache.parent.exists())

        with mock.patch(CHECK_OUTPUT, return_value="  /written/cache  ") as check_output:
            result = lean_project.lake_lean_path(
                self.lean_dir, self.env, self.lake, cache, write_cache=True
            )

        self.assertEqual(result, "/written/cache")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        self.assertTrue(cache.parent.is_dir())
        self.assertEqual(cache.read_text(encoding="utf-8"), "/written/cache")

    def test_read_cache_false_queries_lake_again_and_leaves_cache(self):
        cache = self.base / "lean_path.txt"
        cache.write_bytes(b"/stale/value\n")

        with mock.patch(CHECK_OUTPUT, return_value="/fresh/value") as check_output:
            result = lean_project.lake_lean_path(
                self.lean_dir, self.env, self.lake, cache, read_cache=False
            )

        self.assertEqual(result, "/fresh/value")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        self.assertEqual(cache.read_text(encoding="utf-8"), "/stale/value\n")

    def test_read_cache_false_with_write_cache_refreshes_file(self):
        cache = self.base / "lean_path.txt"
        cache.write_bytes(b"/stale/value\n")

        with mock.patch(CHECK_OUTPUT, return_value=" /fresh/value \n") as check_output:
            result = lean_project.lake_lean_path(
                self.lean_dir, self.env, self.lake, cache, read_cache=False, write_cache=True
            )

        self.assertEqual(result, "/fresh/value")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
        self.assertEqual(cache.read_text(encoding="utf-8"), "/fresh/value")

    def test_none_cache_queries_lake(self):
        with mock.patch(CHECK_OUTPUT, return_value="/live/value") as check_output:
            result = lean_project.lake_lean_path(self.lean_dir, self.env, self.lake, None)

        self.assertEqual(result, "/live/value")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )

    def test_none_cache_with_write_cache_still_queries_lake(self):
        with mock.patch(CHECK_OUTPUT, return_value="/live/value") as check_output:
            result = lean_project.lake_lean_path(
                self.lean_dir, self.env, self.lake, None, write_cache=True
            )

        self.assertEqual(result, "/live/value")
        check_output.assert_called_once_with(
            self.expected_command(),
            cwd=self.lean_dir,
            env=self.env,
            text=True,
            encoding="utf-8",
            errors="replace",
        )


if __name__ == "__main__":
    unittest.main()
