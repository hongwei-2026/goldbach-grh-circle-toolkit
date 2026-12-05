"""Black-box tests for scripts/windows_env_probe.py (offline, stdlib only)."""
import ast
import importlib.util
import json
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest
from unittest import mock
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "windows_env_probe.py"


def load_module():
    spec = importlib.util.spec_from_file_location("windows_env_probe", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class ProbeTests(unittest.TestCase):
    def setUp(self):
        self.module = load_module()
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def make_dirs(self):
        dirs = {}
        for name in (".elan", ".cache", ".state", ".ghconfig", ".tmp"):
            path = self.root / name
            path.mkdir()
            dirs[name] = path
        return dirs

    def env_for(self, dirs):
        return {
            "USERPROFILE": str(self.root),
            "ELAN_HOME": str(dirs[".elan"]),
            "XDG_CACHE_HOME": str(dirs[".cache"]),
            "XDG_STATE_HOME": str(dirs[".state"]),
            "GH_CONFIG_DIR": str(dirs[".ghconfig"]),
            "TEMP": str(dirs[".tmp"]),
            "TMP": str(dirs[".tmp"]),
        }

    def test_all_good(self):
        dirs = self.make_dirs()
        report = self.module.probe(env=self.env_for(dirs),
                                   which=lambda name: "C:/tools/" + name,
                                   home=self.root, encoding="UTF-8")
        self.assertTrue(report["ok"])
        self.assertEqual(report["suggested_exports"], [])
        self.assertEqual({c["id"] for c in report["checks"]},
                         {"lake", "git", "elan_home", "cache_home", "state_home",
                          "gh_config", "temp", "encoding"})

    def test_missing_lake_is_reported(self):
        dirs = self.make_dirs()
        report = self.module.probe(env=self.env_for(dirs),
                                   which=lambda name: None if name == "lake" else "C:/tools/" + name,
                                   home=self.root, encoding="UTF-8")
        self.assertFalse(report["ok"])
        lake = [c for c in report["checks"] if c["id"] == "lake"][0]
        self.assertFalse(lake["ok"])
        self.assertIn("PATH", lake["fix"])
        self.assertTrue(any("ELAN_HOME" in fix for fix in report["suggested_exports"]))

    def test_missing_temp_directory_is_reported(self):
        dirs = self.make_dirs()
        env = self.env_for(dirs)
        env["TEMP"] = str(self.root / "does-not-exist")
        env["TMP"] = env["TEMP"]
        report = self.module.probe(env=env, which=lambda name: "C:/tools/" + name,
                                   home=self.root, encoding="UTF-8")
        temp = [c for c in report["checks"] if c["id"] == "temp"][0]
        self.assertFalse(temp["ok"])
        self.assertIn("does not exist", temp["detail"])

    def test_non_utf8_encoding_is_reported(self):
        dirs = self.make_dirs()
        report = self.module.probe(env=self.env_for(dirs),
                                   which=lambda name: "C:/tools/" + name,
                                   home=self.root, encoding="cp936")
        enc = [c for c in report["checks"] if c["id"] == "encoding"][0]
        self.assertFalse(enc["ok"])
        self.assertIn("encoding", enc["fix"])

    def test_explicit_encoding_override_and_ambient_utf8_mode(self):
        dirs = self.make_dirs()
        # Explicit encoding="cp936" with utf8_mode=None must report utf8_ok=False
        # even when ambient sys.flags.utf8_mode == 1 (e.g. PYTHONUTF8=1).
        with mock.patch.object(self.module.sys, "flags", SimpleNamespace(utf8_mode=1)):
            explicit_cp936 = self.module.probe(
                env=self.env_for(dirs),
                which=lambda name: "C:/tools/" + name,
                home=self.root,
                encoding="cp936",
                utf8_mode=None,
            )
            enc_check = [c for c in explicit_cp936["checks"] if c["id"] == "encoding"][0]
            self.assertFalse(enc_check["ok"])

            # Explicit utf8_mode=1 alongside encoding="cp936" reports utf8_ok=True.
            explicit_utf8_mode = self.module.probe(
                env=self.env_for(dirs),
                which=lambda name: "C:/tools/" + name,
                home=self.root,
                encoding="cp936",
                utf8_mode=1,
            )
            enc_ok_check = [c for c in explicit_utf8_mode["checks"] if c["id"] == "encoding"][0]
            self.assertTrue(enc_ok_check["ok"])

            # Default ambient probing (encoding=None, utf8_mode=None) honors sys.flags.utf8_mode=1.
            with mock.patch.object(self.module.locale, "getencoding", return_value="cp936"):
                ambient_utf8 = self.module.probe(
                    env=self.env_for(dirs),
                    which=lambda name: "C:/tools/" + name,
                    home=self.root,
                )
                ambient_check = [c for c in ambient_utf8["checks"] if c["id"] == "encoding"][0]
                self.assertTrue(ambient_check["ok"])

        # Default ambient probing with utf8_mode=0 and cp936 locale reports utf8_ok=False.
        with mock.patch.object(self.module.sys, "flags", SimpleNamespace(utf8_mode=0)), \
                mock.patch.object(self.module.locale, "getencoding", return_value="cp936"):
            ambient_cp936 = self.module.probe(
                env=self.env_for(dirs),
                which=lambda name: "C:/tools/" + name,
                home=self.root,
            )
            ambient_bad = [c for c in ambient_cp936["checks"] if c["id"] == "encoding"][0]
            self.assertFalse(ambient_bad["ok"])

    def test_cli_emits_json_and_exit_code(self):
        result = subprocess.run([sys.executable, str(SCRIPT), "--quiet"],
                                capture_output=True, text=True, encoding="utf-8")
        self.assertIn(result.returncode, (0, 1))
        self.assertIn("windows_env_probe:", result.stdout)

    def test_cli_json_mode(self):
        result = subprocess.run([sys.executable, str(SCRIPT)],
                                capture_output=True, text=True, encoding="utf-8")
        report = json.loads(result.stdout)
        self.assertIn("checks", report)
        self.assertIn("suggested_exports", report)
        self.assertEqual(result.returncode, 0 if report["ok"] else 1)

    def test_core_scripts_explicit_utf8_encoding_discipline(self):
        guarded = (
            "verify.py",
            "scripts/windows_env_probe.py",
            "scripts/ci_pr_gate.py",
            "scripts/check_guards.py",
            "scripts/decentralized_verifier.py",
            "scripts/compile_fast.py",
            "scripts/lean_project.py",
            "scripts/audit_statements.py",
            "scripts/route_barriers.py",
            "scripts/prune_decls.py",
            "scripts/snapshot_rankings.py",
            "scripts/verify_full_mathlib.py",
            "scripts/import_route_ledger.py",
            "scripts/premise_probe.py",
        )
        violations = []
        for rel in guarded:
            path = ROOT / rel
            src = path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=rel)
            for node in ast.walk(tree):
                if not isinstance(node, ast.Call):
                    continue
                kw = {k.arg: k.value for k in node.keywords if k.arg}
                is_attr = isinstance(node.func, ast.Attribute)
                fn = node.func.attr if is_attr else (node.func.id if isinstance(node.func, ast.Name) else None)
                if fn in ("read_text", "write_text") and "encoding" not in kw:
                    violations.append(f"{rel}:{node.lineno} {fn} missing encoding")
                elif fn == "write_text" and "newline" not in kw:
                    violations.append(f"{rel}:{node.lineno} write_text missing newline")
                elif fn in ("run", "Popen", "check_output", "check_call", "call"):
                    owner = ast.unparse(node.func.value) if is_attr else ""
                    if owner in ("", "subprocess") and any(
                        k in kw and not (isinstance(kw[k], ast.Constant) and kw[k].value is False)
                        for k in ("text", "universal_newlines", "encoding")
                    ):
                        if "encoding" not in kw or "errors" not in kw:
                            violations.append(f"{rel}:{node.lineno} subprocess.{fn} missing encoding/errors")
        self.assertEqual(violations, [])


if __name__ == "__main__":
    unittest.main()
