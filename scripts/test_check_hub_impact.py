"""Unit tests for the advisory high-fan-in module impact checker.

Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
"""

from contextlib import redirect_stdout
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_hub_impact as hub  # noqa: E402


class HubImpactTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="hub-impact-test-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        # Detached Git maintenance can still write inside .git during teardown (#15740).
        self.git("config", "maintenance.auto", "false")
        self.git("config", "gc.auto", "0")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.invalid")

    def git(self, *args: str) -> str:
        res = subprocess.run(
            ["git", "-C", str(self.root), *args],
            text=True, capture_output=True, check=True,
        )
        return res.stdout

    def write(self, rel: str, text: str) -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def seed_graph(self) -> str:
        self.write("CslibFrontier/Hub.lean", "module\ndef h := 1\n")
        self.write("CslibFrontier/Mid.lean",
                   "module -- shake: keep-all\npublic import\n  CslibFrontier.Hub\ndef m := h\n")
        self.write("CslibFrontier/LeafA.lean", "module\nimport CslibFrontier.Mid\n")
        self.write("CslibFrontier/LeafB.lean", "module\npublic import CslibFrontier.Mid\n")
        self.write("CslibFrontierTests/Check.lean", "module\nimport CslibFrontier.LeafA\n")
        self.git("add", ".")
        self.git("commit", "-qm", "base")
        return self.git("rev-parse", "HEAD").strip()

    def test_build_reverse_graph_and_private_import_cutoff(self):
        base = self.seed_graph()
        graph, total = hub.build_reverse_graph(self.root)
        self.assertEqual(total, 5)
        self.assertEqual(len(graph.any_importers["CslibFrontier.Hub"]), 1)
        # `LeafA` privately imports `Mid`, so `Check` (2 hops past private `import`) is cut off.
        self.assertEqual(
            hub.rebuilt_importers(graph, "CslibFrontier.Hub"),
            {"CslibFrontier.Mid", "CslibFrontier.LeafA", "CslibFrontier.LeafB"},
        )
        self.assertEqual(hub.transitive_importers(graph, "CslibFrontier.Hub"), 3)
        self.assertEqual(
            hub.rebuilt_importers(graph, "CslibFrontier.Mid"),
            {"CslibFrontier.LeafA", "CslibFrontier.LeafB"},
        )
        self.assertEqual(hub.transitive_importers(graph, "CslibFrontier.Mid"), 2)
        self.assertEqual(
            hub.rebuilt_importers(graph, "CslibFrontier.LeafA"),
            {"CslibFrontierTests.Check"},
        )
        self.assertEqual(hub.transitive_importers(graph, "CslibFrontier.LeafA"), 1)
        self.assertEqual(hub.transitive_importers(graph, "CslibFrontier.LeafB"), 0)

        # Adding a brand-new module or editing a low-fan-in leaf stays silent.
        self.write("CslibFrontier/BrandNew.lean", "module\ndef x := 1\n")
        self.write("CslibFrontier/LeafB.lean", "module\npublic import CslibFrontier.Mid\ndef y := 2\n")
        hits, _ = hub.analyze(self.root, base, threshold=2)
        self.assertEqual(hits, [])

        # Modifying both Mid (2 trans) and Hub (3 trans) ranks Hub first.
        self.write("CslibFrontier/Hub.lean", "module\ndef h := 2\n")
        self.write("CslibFrontier/Mid.lean",
                   "module -- shake: keep-all\npublic import\n  CslibFrontier.Hub\ndef m := h + 1\n")
        hits, counted = hub.analyze(self.root, base, threshold=2)
        self.assertEqual(counted, 6)
        self.assertEqual(hits, [
            ("CslibFrontier/Hub.lean", 1, 3),
            ("CslibFrontier/Mid.lean", 2, 2),
        ])

    def test_public_non_module_and_import_all_propagate_past_leaf(self):
        self.seed_graph()

        # 1. `LeafA` uses `public import`: `Check` now rebuilds.
        self.write("CslibFrontier/LeafA.lean", "module\npublic import CslibFrontier.Mid\n")
        graph_pub, _ = hub.build_reverse_graph(self.root)
        self.assertIn("CslibFrontierTests.Check", hub.rebuilt_importers(graph_pub, "CslibFrontier.Hub"))
        self.assertEqual(hub.transitive_importers(graph_pub, "CslibFrontier.Hub"), 4)

        # 2. `LeafA` omits `module`: classic files re-export their imports, so `Check` rebuilds.
        self.write("CslibFrontier/LeafA.lean", "import CslibFrontier.Mid\n")
        graph_legacy, _ = hub.build_reverse_graph(self.root)
        self.assertIn("CslibFrontier.LeafA", graph_legacy.non_module_files)
        self.assertIn("CslibFrontierTests.Check", hub.rebuilt_importers(graph_legacy, "CslibFrontier.Hub"))
        self.assertEqual(hub.transitive_importers(graph_legacy, "CslibFrontier.Hub"), 4)

        # 3. `LeafA` stays private (`module\nimport ...`), but `Check` uses `import all`:
        #    `Check` and `CheckAll2` (`import all Check`) rebuild, while `CheckPlain2` (`import Check`)
        #    stops because `Check` is a `module` file whose exported `.olean` stays unchanged.
        self.write("CslibFrontier/LeafA.lean", "module\nimport CslibFrontier.Mid\n")
        self.write("CslibFrontierTests/Check.lean", "module\nimport all CslibFrontier.LeafA\n")
        self.write("CslibFrontierTests/CheckAll2.lean", "module\nmeta import all CslibFrontierTests.Check\n")
        self.write("CslibFrontierTests/CheckPlain2.lean", "module\nimport CslibFrontierTests.Check\n")
        graph_all, _ = hub.build_reverse_graph(self.root)
        self.assertEqual(
            hub.rebuilt_importers(graph_all, "CslibFrontier.Hub"),
            {
                "CslibFrontier.Mid",
                "CslibFrontier.LeafA",
                "CslibFrontier.LeafB",
                "CslibFrontierTests.Check",
                "CslibFrontierTests.CheckAll2",
            },
        )

    def test_meta_imports_diamond_and_root_aggregator_exclusion(self):
        self.write("CslibFrontier/Hub.lean", "module\n")
        self.write("CslibFrontier/MetaPriv.lean", "module\nmeta import CslibFrontier.Hub\n")
        self.write("CslibFrontier/AfterMetaPriv.lean", "module\npublic import CslibFrontier.MetaPriv\n")
        self.write("CslibFrontier/MetaPub.lean", "module\npublic meta import CslibFrontier.Hub\n")
        self.write("CslibFrontier/AfterMetaPub.lean", "module\nimport CslibFrontier.MetaPub\n")
        # Diamond: `Diamond` has both a direct private import of `Hub` and a public import of `MetaPub`.
        self.write(
            "CslibFrontier/Diamond.lean",
            "module\nimport CslibFrontier.Hub\npublic import CslibFrontier.MetaPub\n",
        )
        self.write("CslibFrontier/AfterDiamond.lean", "module\nimport CslibFrontier.Diamond\n")
        # Root aggregator `CslibFrontier.lean` sits outside `CslibFrontier/` and does not link leaves.
        self.write(
            "CslibFrontier.lean",
            "public import CslibFrontier.Hub\npublic import CslibFrontier.Unrelated\n",
        )
        self.write("CslibFrontier/Unrelated.lean", "module\n")
        self.write("CslibFrontierTests/Smoke.lean", "module\nimport CslibFrontier\n")

        graph, total = hub.build_reverse_graph(self.root)
        self.assertEqual(total, 9)
        self.assertEqual(
            hub.rebuilt_importers(graph, "CslibFrontier.Hub"),
            {
                "CslibFrontier.MetaPriv",
                "CslibFrontier.MetaPub",
                "CslibFrontier.AfterMetaPub",
                "CslibFrontier.Diamond",
                "CslibFrontier.AfterDiamond",
            },
        )
        self.assertEqual(hub.rebuilt_importers(graph, "CslibFrontier.Unrelated"), set())

    def test_transitive_meta_and_legacy_non_module_traces_past_private_cutoff(self):
        # `PrivMid` privately imports `Hub`, so `UnrebuiltMid` (`public import PrivMid`) does NOT
        # rebuild; however, `metaTransTrace` and `legacyTransTrace` still change across `Reach_any+`.
        self.write("CslibFrontier/Hub.lean", "module\n")
        self.write("CslibFrontier/PrivMid.lean", "module\nimport CslibFrontier.Hub\n")
        self.write("CslibFrontier/UnrebuiltMid.lean", "module\npublic import CslibFrontier.PrivMid\n")

        # 1. Non-public `meta import` of `UnrebuiltMid` rebuilds `TacPriv`, but NOT its client.
        self.write("CslibFrontier/TacPriv.lean", "module\nmeta import CslibFrontier.UnrebuiltMid\n")
        self.write(
            "CslibFrontier/TacPrivClient.lean", "module\npublic import CslibFrontier.TacPriv\n"
        )

        # 2. `public meta import` mixes `metaTransTrace` into `TacPub.transTrace`, rebuilding
        #    `TacPub`, `Mid2`, and `TacPubClient`.
        self.write(
            "CslibFrontier/TacPub.lean", "module\npublic meta import CslibFrontier.UnrebuiltMid\n"
        )
        self.write("CslibFrontier/Mid2.lean", "module\npublic import CslibFrontier.TacPub\n")
        self.write("CslibFrontier/TacPubClient.lean", "module\nimport CslibFrontier.Mid2\n")

        # 3. `meta import all` checks `allTransTrace` (`Lake/Build/Module.lean:391-407`,
        #    `else if imp.importAll` precedes `if imp.isMeta`), so on unrebuilt `UnrebuiltMid`
        #    it does NOT rebuild.
        self.write(
            "CslibFrontier/MetaAllUnrebuilt.lean",
            "module\nmeta import all CslibFrontier.UnrebuiltMid\n",
        )

        # 4. Classic test without `module` mixes `legacyTransTrace` across `Reach_any+` and
        #    rebuilds (along with downstream legacy importers), whereas `ModTest` (`module`) stops.
        self.write("CslibFrontierTests/ModTest.lean", "module\nimport CslibFrontier.UnrebuiltMid\n")
        self.write("CslibFrontierTests/LegacyTest.lean", "import CslibFrontier.UnrebuiltMid\n")
        self.write("CslibFrontierTests/LegacyTest2.lean", "import CslibFrontierTests.LegacyTest\n")

        graph, total = hub.build_reverse_graph(self.root)
        self.assertEqual(total, 12)
        self.assertEqual(
            hub.rebuilt_importers(graph, "CslibFrontier.Hub"),
            {
                "CslibFrontier.PrivMid",
                "CslibFrontier.TacPriv",
                "CslibFrontier.TacPub",
                "CslibFrontier.Mid2",
                "CslibFrontier.TacPubClient",
                "CslibFrontierTests.LegacyTest",
                "CslibFrontierTests.LegacyTest2",
            },
        )

    def test_github_output_writes_annotations_and_summary_and_never_fails(self):
        base = self.seed_graph()
        self.write("CslibFrontier/Hub.lean", "module\ndef h := 9\n")
        summary = self.root / "summary.md"
        with patch.object(hub, "HIGH_THRESHOLD", 3), \
             patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
             redirect_stdout(io.StringIO()) as buf:
            rc = hub.main(["--root", str(self.root), "--base", base, "--threshold", "2", "--github"])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("::warning file=CslibFrontier/Hub.lean", out)
        self.assertIn("3 transitive importers", out)
        self.assertIn("| `CslibFrontier/Hub.lean` | 1 | 3 |", summary.read_text(encoding="utf-8"))

        # Below HIGH_THRESHOLD emits ::notice.
        with patch.object(hub, "HIGH_THRESHOLD", 10), \
             redirect_stdout(io.StringIO()) as buf:
            rc = hub.main(["--root", str(self.root), "--base", base, "--threshold", "2", "--github"])
        self.assertEqual(rc, 0)
        self.assertIn("::notice file=CslibFrontier/Hub.lean", buf.getvalue())

    def test_bad_base_ref_never_fails_advisory_job(self):
        with redirect_stdout(io.StringIO()) as buf:
            rc = hub.main(["--root", str(self.root), "--base", "does-not-exist"])
        self.assertEqual(rc, 0)
        self.assertIn("skipped", buf.getvalue())

    def seed_heavy_leaf_graph(self) -> str:
        # Build a 4-node public import chain under Crypto.Lattice:
        #   HeavyLeaf -> Dep1 -> Dep2 -> Dep3 (closure size = 4).
        self.write("CslibFrontier/Crypto/Lattice/Dep3.lean", "module\ndef d3 := 3\n")
        self.write(
            "CslibFrontier/Crypto/Lattice/Dep2.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep3\ndef d2 := d3\n",
        )
        self.write(
            "CslibFrontier/Crypto/Lattice/Dep1.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep2\ndef d1 := d2\n",
        )
        self.write(
            "CslibFrontier/Crypto/Lattice/HeavyLeaf.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\ndef leaf := d1\n",
        )
        # Pre-existing module in Logic.Modal already publicly importing HeavyLeaf.
        self.write(
            "CslibFrontier/Logic/Modal/Existing.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef ex := leaf\n",
        )
        # Test file importing HeavyLeaf must NOT inflate library importer count (`rev_lib`).
        self.write(
            "CslibFrontierTests/HeavyLeafTest.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "seed heavy leaf")
        return self.git("rev-parse", "HEAD").strip()

    def test_heavy_leaf_cross_topic_public_import_flagged_and_filters_respected(self):
        base = self.seed_heavy_leaf_graph()

        # 1. Pre-existing unchanged `public import` in a modified file is ignored.
        self.write(
            "CslibFrontier/Logic/Modal/Existing.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef ex := leaf + 1\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base, min_deps=4), [])

        # 2. Same-topic `public import` is ignored.
        self.write(
            "CslibFrontier/Crypto/Lattice/Sibling.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef sib := leaf\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base, min_deps=4), [])
        (self.root / "CslibFrontier/Crypto/Lattice/Sibling.lean").unlink()

        # 3. Private `import` of a cross-topic heavy leaf is ignored.
        self.write(
            "CslibFrontier/Algorithms/Graph/Priv.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef p := 1\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base, min_deps=4), [])
        (self.root / "CslibFrontier/Algorithms/Graph/Priv.lean").unlink()

        # 4. 2-component top-level file and import-only hub file are skipped.
        self.write(
            "CslibFrontier/TopAgg.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef t := 1\n",
        )
        self.write(
            "CslibFrontier/Algorithms/Graph/Barrel.lean",
            "module\n/-! # Barrel -/\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4, max_importers=10), []
        )
        (self.root / "CslibFrontier/TopAgg.lean").unlink()
        (self.root / "CslibFrontier/Algorithms/Graph/Barrel.lean").unlink()

        # 5. Added cross-topic `public import` of low-fan-in heavy leaf IS flagged!
        #    Pre-existing library importers of HeavyLeaf: Existing = 1 (<= default max_importers=2;
        #    Client itself and HeavyLeafTest are excluded from rev_lib).
        self.write(
            "CslibFrontier/Algorithms/Graph/Client.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        hits = hub.heavy_leaf_public_imports(self.root, base, min_deps=4)
        self.assertEqual(
            hits,
            [("CslibFrontier/Algorithms/Graph/Client.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 4)],
        )

        # 6. Pre-existing overlapping `public import` reduces incremental `delta`
        #    (when Client already publicly imported Dep1 in base, adding HeavyLeaf adds only +1).
        self.write(
            "CslibFrontier/Algorithms/Graph/Client.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\ndef c := d1\n",
        )
        self.git("add", "CslibFrontier/Algorithms/Graph/Client.lean")
        self.git("commit", "-qm", "client already imports Dep1")
        base_with_dep1 = self.git("rev-parse", "HEAD").strip()
        self.write(
            "CslibFrontier/Algorithms/Graph/Client.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\n"
            "public import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base_with_dep1, min_deps=4), [])
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base_with_dep1, min_deps=1),
            [("CslibFrontier/Algorithms/Graph/Client.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 1)],
        )

        # 7. Genuinely high-fan-in module (3 pre-existing library importers > max_importers=2)
        #    is ignored.
        self.write(
            "CslibFrontier/Algorithms/Graph/PreExisting2.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef t2 := 1\n",
        )
        self.write(
            "CslibFrontier/Algorithms/Graph/PreExisting3.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef t3 := 1\n",
        )
        self.git("add", "CslibFrontier/Algorithms/Graph/PreExisting2.lean",
                 "CslibFrontier/Algorithms/Graph/PreExisting3.lean")
        self.git("commit", "-qm", "make HeavyLeaf high-fan-in")
        base_high_fanin = self.git("rev-parse", "HEAD").strip()
        self.write(
            "CslibFrontier/Algorithms/Graph/NewClient.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef nc := leaf\n",
        )
        # Pre-existing rev_lib = 3 (Existing + PreExisting2 + PreExisting3) > 2.
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base_high_fanin, min_deps=4), [])

    def test_simultaneous_overlapping_heavy_leaf_imports_do_not_cancel(self):
        base = self.seed_heavy_leaf_graph()

        # Adding BOTH Dep1 (3 deps) and HeavyLeaf (4 deps importing Dep1) in one new file must
        # NOT let them mutually cancel each other's incremental delta.
        self.write(
            "CslibFrontier/Algorithms/Graph/DualClient.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\n"
            "public import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4),
            [("CslibFrontier/Algorithms/Graph/DualClient.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 4)],
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=3),
            [
                ("CslibFrontier/Algorithms/Graph/DualClient.lean",
                 "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 4),
                ("CslibFrontier/Algorithms/Graph/DualClient.lean",
                 "CslibFrontier.Crypto.Lattice.Dep1", 1, 3, 3),
            ],
        )

        # A simultaneously added same-topic import or high-fan-in hub STILL credits `other_fwd`,
        # so a new file that already pulls in Dep1 via a same-topic base is not falsely flagged.
        (self.root / "CslibFrontier/Algorithms/Graph/DualClient.lean").unlink()
        self.write(
            "CslibFrontier/Algorithms/Graph/Base.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\ndef b := d1\n",
        )
        self.git("add", "CslibFrontier/Algorithms/Graph/Base.lean")
        self.git("commit", "-qm", "same-topic base")
        base2 = self.git("rev-parse", "HEAD").strip()
        self.write(
            "CslibFrontier/Algorithms/Graph/ClientWithBase.lean",
            "module\npublic import CslibFrontier.Algorithms.Graph.Base\n"
            "public import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base2, min_deps=4), [])
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base2, min_deps=1),
            [("CslibFrontier/Algorithms/Graph/ClientWithBase.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 1)],
        )

        # A simultaneously added cross-topic high-fan-in hub (rev_lib > max_importers) ALSO
        # credits `other_fwd`, so adding both the hub and a leaf above it is not falsely flagged.
        (self.root / "CslibFrontier/Algorithms/Graph/ClientWithBase.lean").unlink()
        self.write(
            "CslibFrontier/Logic/Modal/Dep1User2.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.Dep1\ndef u2 := 1\n",
        )
        self.write(
            "CslibFrontier/Logic/Modal/Dep1User3.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.Dep1\ndef u3 := 1\n",
        )
        self.git("add", "CslibFrontier/Logic/Modal/Dep1User2.lean",
                 "CslibFrontier/Logic/Modal/Dep1User3.lean")
        self.git("commit", "-qm", "Dep1 has 4 pre-existing importers")
        base3 = self.git("rev-parse", "HEAD").strip()
        self.write(
            "CslibFrontier/Algorithms/Graph/ClientWithHub.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.Dep1\n"
            "public import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base3, min_deps=4), [])
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base3, min_deps=1),
            [("CslibFrontier/Algorithms/Graph/ClientWithHub.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 1)],
        )

    def test_preexisting_rev_lib_excludes_self_and_same_pr_siblings(self):
        self.seed_heavy_leaf_graph()
        # Add a second pre-existing importer so HeavyLeaf sits right at HEAVY_LEAF_MAX_IMPORTERS = 2.
        self.write(
            "CslibFrontier/Logic/Modal/Existing2.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef ex2 := 1\n",
        )
        self.git("add", "CslibFrontier/Logic/Modal/Existing2.lean")
        self.git("commit", "-qm", "two pre-existing importers")
        base = self.git("rev-parse", "HEAD").strip()

        # 1. A 3rd file adding `public import HeavyLeaf` must NOT self-count (pre-existing rev_lib = 2).
        self.write(
            "CslibFrontier/Algorithms/Graph/Client1.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c1 := leaf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4),
            [("CslibFrontier/Algorithms/Graph/Client1.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 2, 4, 4)],
        )

        # 2. Adding another private/public sibling importer in the same PR must NOT inflate rev_lib
        #    above max_importers and hide Client1.
        self.write(
            "CslibFrontier/Algorithms/Graph/PrivSibling.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef s := 1\n",
        )
        self.write(
            "CslibFrontier/Algorithms/Graph/Client2.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c2 := leaf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4),
            [
                ("CslibFrontier/Algorithms/Graph/Client1.lean",
                 "CslibFrontier.Crypto.Lattice.HeavyLeaf", 2, 4, 4),
                ("CslibFrontier/Algorithms/Graph/Client2.lean",
                 "CslibFrontier.Crypto.Lattice.HeavyLeaf", 2, 4, 4),
            ],
        )

        # 3. Promoting a pre-existing private import in Existing2 to `public import` excludes
        #    Existing2 itself (so only Existing = 1 other pre-existing importer counts).
        (self.root / "CslibFrontier/Algorithms/Graph/Client1.lean").unlink()
        (self.root / "CslibFrontier/Algorithms/Graph/PrivSibling.lean").unlink()
        (self.root / "CslibFrontier/Algorithms/Graph/Client2.lean").unlink()
        self.write(
            "CslibFrontier/Logic/Modal/Existing2.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef ex2 := leaf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4),
            [("CslibFrontier/Logic/Modal/Existing2.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 4)],
        )

    def test_ref_audits_committed_revision_without_checkout(self):
        # Seed both hub graph and heavy-leaf graph on main.
        self.seed_graph()
        base = self.seed_heavy_leaf_graph()

        # Commit both a high-fan-in edit and a cross-topic heavy-leaf import on a feature branch.
        self.git("checkout", "-qb", "feature")
        self.write("CslibFrontier/Hub.lean", "module\ndef h := 42\n")
        self.write(
            "CslibFrontier/Algorithms/Graph/FeatureClient.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef fc := leaf\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "feature edits")
        feature_sha = self.git("rev-parse", "HEAD").strip()

        # Switch back to main and add unrelated dirty/untracked working-tree edits that `--ref`
        # must ignore.
        self.git("checkout", "-q", "main")
        self.write("CslibFrontier/Mid.lean",
                   "module -- shake: keep-all\npublic import\n  CslibFrontier.Hub\ndef m := h + 9\n")
        self.write(
            "CslibFrontier/Algorithms/Graph/DirtyOnly.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef d := leaf\n",
        )

        hits, total = hub.analyze(self.root, base, threshold=2, ref=feature_sha)
        self.assertEqual(hits, [("CslibFrontier/Hub.lean", 1, 3)])
        self.assertEqual(total, 12)
        heavy_hits = hub.heavy_leaf_public_imports(self.root, base, min_deps=4, ref=feature_sha)
        self.assertEqual(
            heavy_hits,
            [("CslibFrontier/Algorithms/Graph/FeatureClient.lean",
              "CslibFrontier.Crypto.Lattice.HeavyLeaf", 1, 4, 4)],
        )

        with redirect_stdout(io.StringIO()) as buf:
            rc = hub.main([
                "--root", str(self.root),
                "--base", base,
                "--ref", feature_sha,
                "--threshold", "2",
                "--heavy-leaf-deps", "4",
            ])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("CslibFrontier/Hub.lean has 3 transitive importers", out)
        self.assertIn("CslibFrontier/Algorithms/Graph/FeatureClient.lean adds cross-topic", out)
        self.assertNotIn("Mid.lean", out)
        self.assertNotIn("DirtyOnly.lean", out)

        # Invalid `--ref` skips cleanly with exit code 0.
        with redirect_stdout(io.StringIO()) as buf:
            rc = hub.main(["--root", str(self.root), "--base", base, "--ref", "no-such-ref"])
        self.assertEqual(rc, 0)
        self.assertIn("skipped", buf.getvalue())

    def test_heavy_leaf_github_output_and_disable_flag(self):
        base = self.seed_heavy_leaf_graph()
        self.write(
            "CslibFrontier/Algorithms/Graph/Client.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        summary = self.root / "heavy-summary.md"
        with patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
             redirect_stdout(io.StringIO()) as buf:
            rc = hub.main([
                "--root", str(self.root),
                "--base", base,
                "--heavy-leaf-deps", "4",
                "--github",
            ])
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("heavy-leaf-import:", out)
        self.assertIn(
            "::notice file=CslibFrontier/Algorithms/Graph/Client.lean,"
            "title=Cross-topic heavy-leaf public import::",
            out,
        )
        md = summary.read_text(encoding="utf-8")
        self.assertIn("### Cross-topic heavy-leaf public imports (advisory)", md)
        self.assertIn(
            "| `CslibFrontier/Algorithms/Graph/Client.lean` | "
            "`CslibFrontier.Crypto.Lattice.HeavyLeaf` | 1 | 4 | +4 |",
            md,
        )

        # `--heavy-leaf-deps 0` disables the forward check and restores the clean-run message.
        with redirect_stdout(io.StringIO()) as buf:
            rc = hub.main([
                "--root", str(self.root),
                "--base", base,
                "--heavy-leaf-deps", "0",
            ])
        self.assertEqual(rc, 0)
        self.assertIn("No modified library modules exceed", buf.getvalue())

    def test_unterminated_comment_or_string_exits_zero(self):
        base = self.seed_heavy_leaf_graph()
        self.write(
            "CslibFrontier/Algorithms/Graph/Broken.lean",
            "module\n/- unterminated comment\n",
        )
        with redirect_stdout(io.StringIO()) as buf:
            rc = hub.main([
                "--root", str(self.root),
                "--base", base,
                "--heavy-leaf-deps", "4",
            ])
        self.assertEqual(rc, 0)
        self.assertIn("No modified library modules exceed", buf.getvalue())

    def test_same_topic_parent_child_and_depth3_siblings(self):
        # Parent-child relationships share a topic (no parent-child inversion).
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Probability.PMF.Uniform", "CslibFrontier.Probability.PMF"
        ))
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Probability.PMF", "CslibFrontier.Probability.PMF.Uniform"
        ))
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Crypto.Computational.CBCMAC", "CslibFrontier.Crypto.Computational"
        ))
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Probability.PMF.Uniform.Basic", "CslibFrontier.Probability.PMF"
        ))
        # Siblings under the same 3-component topic share a topic.
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Crypto.Lattice.Sibling", "CslibFrontier.Crypto.Lattice.HeavyLeaf"
        ))
        # Distinct depth-3 standalone leaves in the same top-level area are cross-topic.
        self.assertFalse(hub._same_topic(
            "CslibFrontier.Probability.Azuma", "CslibFrontier.Probability.MatrixCalculus"
        ))
        self.assertFalse(hub._same_topic(
            "CslibFrontier.Probability.Azuma", "CslibFrontier.Probability.PMF.Uniform"
        ))
        # 2-component area root is same-topic with its descendants, cross-topic with other areas.
        self.assertTrue(hub._same_topic(
            "CslibFrontier.Probability.PMF", "CslibFrontier.Probability"
        ))
        self.assertFalse(hub._same_topic(
            "CslibFrontier.Probability.PMF", "CslibFrontier.Init"
        ))

        # End-to-end heavy-leaf test: parent-child import is same-topic (ignored), while distinct
        # depth-3 sibling leaf import IS flagged.
        self.write("CslibFrontier/Probability/PMF/Dep3.lean", "module\ndef d3 := 3\n")
        self.write(
            "CslibFrontier/Probability/PMF/Dep2.lean",
            "module\npublic import CslibFrontier.Probability.PMF.Dep3\ndef d2 := d3\n",
        )
        self.write(
            "CslibFrontier/Probability/PMF/Dep1.lean",
            "module\npublic import CslibFrontier.Probability.PMF.Dep2\ndef d1 := d2\n",
        )
        self.write(
            "CslibFrontier/Probability/PMF.lean",
            "module\npublic import CslibFrontier.Probability.PMF.Dep1\ndef pmf := d1\n",
        )
        self.git("add", ".")
        self.git("commit", "-qm", "seed pmf parent")
        base = self.git("rev-parse", "HEAD").strip()

        # Submodule importing its parent `Probability.PMF` is same-topic -> NOT flagged.
        self.write(
            "CslibFrontier/Probability/PMF/Uniform.lean",
            "module\npublic import CslibFrontier.Probability.PMF\ndef u := pmf\n",
        )
        self.assertEqual(hub.heavy_leaf_public_imports(self.root, base, min_deps=4), [])
        (self.root / "CslibFrontier/Probability/PMF/Uniform.lean").unlink()

        # Unrelated depth-3 leaf `Probability.Azuma` importing `Probability.PMF` IS cross-topic!
        self.write(
            "CslibFrontier/Probability/Azuma.lean",
            "module\npublic import CslibFrontier.Probability.PMF\ndef a := pmf\n",
        )
        self.assertEqual(
            hub.heavy_leaf_public_imports(self.root, base, min_deps=4),
            [("CslibFrontier/Probability/Azuma.lean", "CslibFrontier.Probability.PMF", 0, 4, 4)],
        )

    def test_tabbed_headers_are_parsed_not_silently_dropped(self):
        has_mod, imps = hub.scan_local_imports_text(
            "module\n\tpublic import\tCslibFrontier.Hub\n-- comment\twith tab\nimport\tCslibFrontier.Mid\ndef x := 1\n"
        )
        self.assertTrue(has_mod)
        self.assertEqual(
            [(imp.module, imp.is_public) for imp in imps],
            [("CslibFrontier.Hub", True), ("CslibFrontier.Mid", False)],
        )
        # Non-module tabbed file also parses cleanly.
        has_mod_legacy, imps_legacy = hub.scan_local_imports_text("import\tCslibFrontier.Hub\ndef y := 1\n")
        self.assertFalse(has_mod_legacy)
        self.assertEqual([imp.module for imp in imps_legacy], ["CslibFrontier.Hub"])
        # Tabbed file with a genuine unterminated comment still safely returns `(True, [])`.
        self.assertEqual(
            hub.scan_local_imports_text("module\n\t/- unterminated comment\nimport CslibFrontier.Hub\n"),
            (True, []),
        )
        # End-to-end reverse graph includes tabbed importers.
        self.write("CslibFrontier/Hub.lean", "module\ndef h := 1\n")
        self.write("CslibFrontier/TabbedClient.lean", "module\n\tpublic import\tCslibFrontier.Hub\n")
        graph, total = hub.build_reverse_graph(self.root)
        self.assertEqual(total, 2)
        self.assertEqual(hub.rebuilt_importers(graph, "CslibFrontier.Hub"), {"CslibFrontier.TabbedClient"})

    def test_add_only_pr_short_circuits_full_graph_scan(self):
        base = self.seed_heavy_leaf_graph()

        # 1. Add-only PR with only private / same-topic imports must NOT scan the repo graph at all!
        self.write(
            "CslibFrontier/Algorithms/Graph/PrivOnly.lean",
            "module\nimport CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef p := 1\n",
        )
        self.write(
            "CslibFrontier/Crypto/Lattice/SameTopicNew.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef s := leaf\n",
        )
        with patch.object(hub, "_scan_import_graphs", wraps=hub._scan_import_graphs) as spy, \
             redirect_stdout(io.StringIO()):
            rc = hub.main(["--root", str(self.root), "--base", base, "--heavy-leaf-deps", "4"])
        self.assertEqual(rc, 0)
        spy.assert_not_called()

        # 2. Add-only PR WITH a cross-topic `public import` scans ONLY `CslibFrontier/`
        #    (`include_tests=False`), skipping `CslibFrontierTests/`!
        self.write(
            "CslibFrontier/Algorithms/Graph/CrossTopicNew.lean",
            "module\npublic import CslibFrontier.Crypto.Lattice.HeavyLeaf\ndef c := leaf\n",
        )
        with patch.object(hub, "_scan_import_graphs", wraps=hub._scan_import_graphs) as spy, \
             redirect_stdout(io.StringIO()) as buf:
            rc = hub.main(["--root", str(self.root), "--base", base, "--heavy-leaf-deps", "4"])
        self.assertEqual(rc, 0)
        self.assertIn("CrossTopicNew.lean", buf.getvalue())
        self.assertEqual(spy.call_count, 1)
        self.assertIs(spy.call_args.kwargs.get("include_tests"), False)


if __name__ == "__main__":
    unittest.main()
