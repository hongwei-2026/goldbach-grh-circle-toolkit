#!/usr/bin/env python3
"""Offline regression tests for Phase-1 zero-conflict drop-in sharding:
`docs/catalog.d/*.json`, `lean/Examples/*.lean`, and `docs/attribution.d/*.md`.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parents[1]
for p in (str(REPO_ROOT), str(REPO_ROOT / "scripts")):
    if p not in sys.path:
        sys.path.insert(0, p)

import check_tool_catalog as ctc  # noqa: E402
import plan_fragments as pf  # noqa: E402
import to_delivery_fragment as tdf  # noqa: E402
import tool_catalog as tc  # noqa: E402
import verify as verify_mod  # noqa: E402


class DropinShardingTest(unittest.TestCase):
    def _make_repo(self) -> Path:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / ".github" / "scripts").mkdir(parents=True)
        shutil.copy2(REPO_ROOT / ".github" / "scripts" / "main_guard.py", root / ".github" / "scripts" / "main_guard.py")
        (root / "lean" / "GoldbachCircleToolkit").mkdir(parents=True)
        (root / "lean" / "Examples").mkdir(parents=True)
        (root / "docs" / "catalog.d").mkdir(parents=True)
        (root / "docs" / "attribution.d").mkdir(parents=True)

        (root / "lean" / "GoldbachCircleToolkit" / "BaseKit.lean").write_text(
            "import Mathlib\ntheorem base_ok : True := trivial\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "tool_catalog.json").write_text(
            json.dumps(
                {
                    "schema_version": 1,
                    "entries": [
                        {
                            "id": "BaseKit",
                            "kind": "lean",
                            "stage": "verify",
                            "summary": "Base kit in monolith",
                            "path": "lean/GoldbachCircleToolkit/BaseKit.lean",
                            "import": "GoldbachCircleToolkit.BaseKit",
                            "imports": ["Mathlib"],
                        }
                    ],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        return root

    def test_valid_dropin_lean_shard_and_example_shard_pass_all_tools(self) -> None:
        root = self._make_repo()
        (root / "lean" / "GoldbachCircleToolkit" / "ShardedKit.lean").write_text(
            "import Mathlib\nimport GoldbachCircleToolkit.BaseKit\ntheorem sharded_ok : True := base_ok\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "lean" / "Examples" / "ShardedKitDemo.lean").write_text(
            "import GoldbachCircleToolkit.ShardedKit\ntheorem demo_ok : True := sharded_ok\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "lean" / "Examples.lean").write_text(
            "import GoldbachCircleToolkit.BaseKit\ntheorem main_demo : True := base_ok\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "attribution.d" / "ShardedKit.md").write_text(
            "# Attribution\nOriginal pure-Mathlib module.\n",
            encoding="utf-8",
            newline="\n",
        )
        (root / "docs" / "catalog.d" / "ShardedKit.json").write_text(
            json.dumps(
                {
                    "id": "ShardedKit",
                    "kind": "lean",
                    "stage": "verify",
                    "summary": "Drop-in sharded kit",
                    "path": "lean/GoldbachCircleToolkit/ShardedKit.lean",
                    "references": ["docs/attribution.d/ShardedKit.md"],
                    "import": "GoldbachCircleToolkit.ShardedKit",
                    "imports": ["Mathlib", "GoldbachCircleToolkit.BaseKit"],
                },
                indent=2,
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )

        # 1. check_catalog validates monolith + catalog.d shard
        self.assertEqual(ctc.check_catalog(root), [])

        # 2. plan_fragments resolves dependency from drop-in shard -> monolith
        merged_cat = pf.load_catalog(root / "docs" / "tool_catalog.json")
        self.assertEqual(pf.plan_fragments(merged_cat, "ShardedKit"), ["BaseKit", "ShardedKit"])

        # 3. to_delivery_fragment discovers ShardedKit in catalog order
        self.assertEqual(tdf.discover_toolkit_modules(root), ["BaseKit", "ShardedKit"])

        # 4. verify.discover_ordered_modules places Examples.ShardedKitDemo after kits and before Examples
        ordered = [name for name, _ in verify_mod.discover_ordered_modules(root / "lean")]
        self.assertEqual(
            ordered,
            [
                "GoldbachCircleToolkit.BaseKit",
                "GoldbachCircleToolkit.ShardedKit",
                "Examples.ShardedKitDemo",
                "Examples",
            ],
        )

        # 5. main_guard passes on clean lean/Examples/*.lean
        mg = subprocess.run(
            [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(mg.returncode, 0, mg.stdout + mg.stderr)

    def test_verify_builds_and_audits_example_shard(self) -> None:
        self._check_verify_builds_and_audits_example_shard(coexistence=False)

    def test_verify_builds_and_audits_example_shard_with_coexistence(self) -> None:
        self._check_verify_builds_and_audits_example_shard(coexistence=True)

    def _check_verify_builds_and_audits_example_shard(self, *, coexistence: bool) -> None:
        root = self._make_repo()
        (root / "lean" / "Examples" / "ShardedKitDemo.lean").write_text(
            "import GoldbachCircleToolkit.BaseKit\ntheorem demo_ok : True := base_ok\n",
            encoding="utf-8",
            newline="\n",
        )
        project = root / "project"
        project.mkdir()
        (project / "lean-toolchain").write_text(
            "leanprover/lean4:v4.36.0\n", encoding="utf-8", newline="\n"
        )
        expected_modules = ["GoldbachCircleToolkit.BaseKit", "Examples.ShardedKitDemo"]
        outputs: list[Path] = []
        audited: list[str] = []
        probes: list[str] = []

        def fake_run(cmd, *, cwd, env, capture_output, text, encoding=None, errors=None):
            self.assertEqual(encoding, "utf-8")
            self.assertEqual(errors, "replace")
            self.assertEqual(cwd, project)
            if "-o" in cmd:
                out_olean = Path(cmd[cmd.index("-o") + 1])
                # Like Lean, the mock writes the output without creating its parent.
                out_olean.write_bytes(b"OLEAN")
                outputs.append(out_olean)
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            build_dir = Path(env["LEAN_PATH"].split(os.pathsep)[0])
            self.assertEqual(
                [p.relative_to(build_dir).as_posix() for p in outputs],
                ["GoldbachCircleToolkit/BaseKit.olean", "Examples/ShardedKitDemo.olean"],
            )
            for output in outputs:
                self.assertEqual(output.read_bytes(), b"OLEAN")
            probe = Path(cmd[-1])
            probes.append(probe.name)
            audit_source = probe.read_text(encoding="utf-8")
            for module in expected_modules:
                self.assertIn(f"import {module}\n", audit_source)
            if probe.name == "_AllToolkitCoexistence.lean":
                self.assertNotIn("AUDIT_MODULES", env)
                self.assertEqual(
                    audit_source.splitlines(),
                    [f"import {module}" for module in expected_modules],
                )
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            self.assertEqual(probe.name, "_AxiomAudit.lean")
            audited.extend(env["AUDIT_MODULES"].split(","))
            self.assertEqual(audited, expected_modules)
            report = "".join(
                f"AXIOMS\t{module}\tpublic\t{module}.mock_decl\tpropext\n"
                for module in expected_modules
            ) + "AUDIT\tdeclarations=2\tmodules=2\n"
            return subprocess.CompletedProcess(cmd, 0, stdout=report, stderr="")

        argv = ["verify.py", "--project", str(project)]
        if coexistence:
            argv.append("--coexistence-check")
        with (
            mock.patch.object(verify_mod, "__file__", str(root / "verify.py")),
            mock.patch.object(sys, "argv", argv),
            mock.patch.object(verify_mod.subprocess, "check_output", return_value="BASE_PATH\n"),
            mock.patch.object(verify_mod.subprocess, "run", side_effect=fake_run),
        ):
            self.assertEqual(verify_mod.main(), 0)
        self.assertEqual(audited, expected_modules)
        self.assertEqual(
            probes,
            (["_AllToolkitCoexistence.lean"] if coexistence else []) + ["_AxiomAudit.lean"],
        )

    def test_shard_filename_mismatch_and_duplicate_id_are_rejected(self) -> None:
        root = self._make_repo()
        (root / "docs" / "catalog.d" / "WrongFilename.json").write_text(
            json.dumps(
                {
                    "id": "BaseKit",
                    "kind": "lean",
                    "stage": "verify",
                    "summary": "Colliding id and wrong filename",
                    "path": "lean/GoldbachCircleToolkit/BaseKit.lean",
                    "import": "GoldbachCircleToolkit.BaseKit",
                    "imports": ["Mathlib"],
                }
            )
            + "\n",
            encoding="utf-8",
            newline="\n",
        )
        problems = ctc.check_catalog(root)
        joined = "\n".join(problems)
        self.assertIn("[shard-filename-mismatch]", joined)
        self.assertIn("[duplicate-id]", joined)

    def test_main_guard_rejects_sorry_inside_sharded_example(self) -> None:
        root = self._make_repo()
        (root / "lean" / "Examples" / "BadDemo.lean").write_text(
            "import Mathlib\ntheorem bad_demo : False := by " + "sorry\n",
            encoding="utf-8",
            newline="\n",
        )
        mg = subprocess.run(
            [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
            cwd=root,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        self.assertEqual(mg.returncode, 1)
        self.assertIn("[LEAN SOUNDNESS]", mg.stderr)
        self.assertIn("lean/Examples/BadDemo.lean", mg.stderr)

    def test_malformed_shard_warns_without_crashing_consumers_while_gate_fails(self) -> None:
        root = self._make_repo()
        (root / "docs" / "catalog.d" / "BrokenJson.json").write_text("{not valid json\n", encoding="utf-8", newline="\n")
        (root / "docs" / "catalog.d" / "MissingFields.json").write_text(
            json.dumps({"id": "MissingFields"}) + "\n", encoding="utf-8", newline="\n"
        )
        (root / "docs" / "catalog.d" / "HasEntriesList.json").write_text(
            json.dumps({"entries": []}) + "\n", encoding="utf-8", newline="\n"
        )

        # Consumers skip malformed shards with stderr warnings while preserving valid entries
        merged = tc.load_merged_entries(root)
        self.assertEqual([e["id"] for e in merged], ["BaseKit"])

        cat = pf.load_catalog(root / "docs" / "tool_catalog.json")
        self.assertEqual(pf.plan_fragments(cat, "BaseKit"), ["BaseKit"])

        self.assertEqual(tdf.discover_toolkit_modules(root), ["BaseKit"])

        # Strict CI gate still catches and rejects every malformed shard
        problems = ctc.check_catalog(root)
        self.assertTrue(len(problems) >= 3, problems)


if __name__ == "__main__":
    unittest.main()
