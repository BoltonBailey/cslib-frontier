#!/usr/bin/env python3
# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Tests for `tools/viz/crypto_graph.py` and `site_shell.py` integration."""

from __future__ import annotations

from collections import defaultdict, deque
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parent.parent
SCRIPTS_DIR = REPO_ROOT / "scripts"

for p in (str(HERE), str(SCRIPTS_DIR)):
    if p not in sys.path:
        sys.path.insert(0, p)

import crypto_graph as cg  # noqa: E402
import history as h  # noqa: E402
import site_shell  # noqa: E402

DATA_SCRIPT_RE = re.compile(
    r'<script\s+id="data"\s+type="application/json">(.*?)</script>',
    re.DOTALL,
)


def _write(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _seed_synthetic_repo(root: Path) -> None:
    """Create a self-contained synthetic crypto repository fixture."""
    _write(
        root / "manual/programs-crypto-and-probability/assumptions.md",
        """# Assumptions inventory

## Group-based assumptions

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `PrimeOrderGroupFamily.DDH` | standard | [BonehShoup2023] Attack Game 10.6, p. 410 | Any setup law; implies `DiscreteLog`. | [AssumptionNonvacuity.lean](../../CslibFrontierTests/Crypto/AssumptionNonvacuity.lean) `not_ddh_const` |
| `ToyScheme.NovelHard` | novel | — | Novel to this library (locator not verified); used for toy OPRF reduction. | [ToyNonvacuity.lean](../../CslibFrontierTests/Crypto/ToyNonvacuity.lean) `not_novel_const` |

## Generic vocabulary

| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |
|---|---|---|---|---|
| `Game.Indistinguishable` | vocabulary | [BonehShoup2023] Definition 2.3 | Generic game indistinguishability predicate. | — |
""",
    )

    _write(
        root / "scripts/reduction_witnesses_baseline.json",
        json.dumps(
            {
                "Cslib.Crypto.ToyOPRF.oprfToDDH": {
                    "module": "CslibFrontier/Crypto/Protocols/OPRF/RFC9497/Spec.lean",
                    "kind": "via_certified_program",
                    "program": "Cslib.Crypto.ToyOPRF.oprfToDDHWord",
                    "certificate": "Cslib.Crypto.ToyOPRF.isOraclePPT_oprfToDDHWord",
                    "equality": "Cslib.Crypto.ToyOPRF.eval_oprfToDDHWord_eq",
                    "headline": "Cslib.Crypto.PrimeOrderGroupFamily.DDH.rfc9497_secure",
                    "why": "Typed RFC 9497 OPRF reduction certified by word program under PrimeOrderGroupFamily.DDH.",
                },
                "Cslib.Crypto.ToyGap.uncertifiedStep": {
                    "module": "CslibFrontier/Crypto/Protocols/ToyProto/Core.lean",
                    "kind": "gap",
                    "why": "Pending runtime certificate for ToyScheme.NovelHard reduction.",
                },
                "Cslib.Crypto.ToyGame.infoTheoretic": {
                    "module": "CslibFrontier/Crypto/Game/Toy.lean",
                    "kind": "exempt",
                    "why": "Information-theoretic helper, not a computational reduction.",
                },
            },
            indent=2,
        ),
    )

    _write(
        root / "CslibFrontier/Crypto/Game/Toy.lean",
        """/-!
# Toy security games
Generic game definitions for synthetic testing.
-/
namespace Cslib.Crypto.Game
def Indistinguishable : Prop := True
end Cslib.Crypto.Game
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Computational/DiffieHellman/Basic.lean",
        """import CslibFrontier.Crypto.Game.Toy
/-!
# Prime-order group Diffie-Hellman assumptions
Defines DDH over prime-order group families.
-/
namespace Cslib.Crypto.PrimeOrderGroupFamily
def DDH : Prop := True
theorem isPPT_dhHelper (hA : IsPPT A) : IsPPT (dhHelper A) := trivial
end Cslib.Crypto.PrimeOrderGroupFamily
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Primitives/Hash/Keccak.lean",
        """/-!
# FIPS 202 Keccak and SHAKE
Executable Keccak sponge and SHAKE128/256 hash functions.
-/
namespace Cslib.Crypto.Keccak
def shake128 (x : Nat) : Nat := x
end Cslib.Crypto.Keccak
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Protocols/ToyProto/Core.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
/-!
# Toy protocol with novel assumption and reduction gap
Contains a closing script tag </script> to verify safe JSON escaping.
-/
namespace Cslib.Crypto.ToyScheme
def NovelHard : Prop := True
theorem toy_secure (h : NovelHard) : True := trivial
end Cslib.Crypto.ToyScheme
""",
    )

    _write(
        root / "CslibFrontier/Crypto/Protocols/OPRF/RFC9497/Spec.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
import CslibFrontier.Crypto.Primitives.Hash.Keccak
/-!
# RFC 9497 OPRF specification and DDH security
Implements RFC 9497 blind evaluation and proves security from DDH.
-/
namespace Cslib.Crypto.ToyOPRF
theorem isOraclePPT_oprfToDDHWord (hA : IsOraclePPT A) :
    IsOraclePPT (oprfToDDHWord A) := trivial
theorem rfc9497_secure (h : Cslib.Crypto.PrimeOrderGroupFamily.DDH)
    (hv : Cslib.Crypto.Game.Indistinguishable) : True := trivial
end Cslib.Crypto.ToyOPRF
""",
    )

    _write(
        root / "CslibFrontierResults/Entries/ToyRFC9497.lean",
        """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec

register_result "toy-rfc9497-oprf" where
  title := "RFC 9497 OPRF security from DDH"
  topic := "cryptography"
  sources := [
    { paper := RFC9497,
      theorem := "Section 3.3",
      locator := "p. 14" }
  ]
  theorems := [
    Cslib.Crypto.ToyOPRF.rfc9497_secure
  ]
  scope := "Synthetic graph fixture."
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/RFC9497.lean",
        """import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
/-!
# RFC 9497 test vector suite
Known-answer checks for RFC 9497 wire framing.
-/
example : 1 + 1 = 2 := by decide
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/AssumptionNonvacuity.lean",
        """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
/-!
# DDH nonvacuity witness
-/
theorem not_ddh_const : True := trivial
""",
    )

    _write(
        root / "CslibFrontierTests/Crypto/ToyNonvacuity.lean",
        """import CslibFrontier.Crypto.Protocols.ToyProto.Core
theorem not_novel_const : True := trivial
""",
    )


class TestCryptoGraphRealRepo(unittest.TestCase):
    """Validate real-repository invariants across the full CslibFrontier/Crypto tree."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.data = cg.build_crypto_graph_data(REPO_ROOT)

    def test_summary_and_tiers_nonempty(self) -> None:
        s = self.data["summary"]
        self.assertGreater(s["totalCryptoModules"], 1000)
        self.assertGreater(s["totalNodes"], 500)
        self.assertGreater(s["totalEdges"], 1000)
        self.assertGreater(s["assumptionCounts"]["standard"], 100)
        self.assertGreater(s["assumptionCounts"]["novel"], 50)
        self.assertGreater(s["assumptionCounts"]["vocabulary"], 20)
        self.assertGreaterEqual(s["assumptionCounts"]["locatorUnverified"], 1)
        self.assertGreater(s["tierCounts"]["primitive"], 100)
        self.assertGreater(s["tierCounts"]["protocol"], 100)
        self.assertGreater(s["standardsCount"], 15)
        self.assertGreater(s["registeredResultsCount"], 100)
        self.assertGreater(s["testCounts"]["vectorTestFiles"], 10)
        self.assertGreater(s["testCounts"]["nodesWithVectors"], 10)
        self.assertGreater(s["testCounts"]["nodesTested"], 100)

    def test_reduction_witnesses_match_baseline_file(self) -> None:
        raw_baseline = json.loads(
            (REPO_ROOT / "scripts/reduction_witnesses_baseline.json").read_text(encoding="utf-8")
        )
        self.assertEqual(len(self.data["reductionWitnesses"]), len(raw_baseline))
        pc = self.data["summary"]["pptCounts"]
        self.assertEqual(pc["baselineTotal"], len(raw_baseline))
        self.assertEqual(
            pc["baselineViaCertified"] + pc["baselineGap"] + pc["baselineExempt"],
            len(raw_baseline),
        )
        expected_baseline_gaps = sum(1 for v in raw_baseline.values() if v.get("kind") == "gap")
        self.assertEqual(pc["baselineGap"], expected_baseline_gaps)
        self.assertGreater(pc["certified"], 100)
        if expected_baseline_gaps == 0:
            self.assertEqual(pc["gap"], 0)
        else:
            self.assertGreater(pc["gap"], 0)

    def test_zero_dangling_edges_and_acyclic_dag(self) -> None:
        node_ids = {n["id"] for n in self.data["nodes"]}
        self.assertEqual(len(node_ids), len(self.data["nodes"]), "Duplicate node IDs found")

        adj: dict[str, list[str]] = defaultdict(list)
        indeg: dict[str, int] = {nid: 0 for nid in node_ids}
        for e in self.data["edges"]:
            self.assertIn(e["source"], node_ids, f"Dangling edge source: {e}")
            self.assertIn(e["target"], node_ids, f"Dangling edge target: {e}")
            self.assertNotEqual(e["source"], e["target"], f"Self-loop edge: {e}")
            if e.get("acyclic", True):
                adj[e["source"]].append(e["target"])
                indeg[e["target"]] += 1

        # Kahn's algorithm confirms acyclic edges form a strict DAG.
        q = deque(nid for nid, d in indeg.items() if d == 0)
        visited = 0
        while q:
            cur = q.popleft()
            visited += 1
            for nxt in adj[cur]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    q.append(nxt)
        self.assertEqual(visited, len(node_ids), "Cycle detected in acyclic edge subset")

    def test_exact_assumption_cones_for_flagship_standards(self) -> None:
        by_id = {n["id"]: n for n in self.data["nodes"]}

        mldsa = by_id["component:Crypto.Computational.MLDSA"]
        self.assertEqual(mldsa["tier"], "standard")
        self.assertIn("FIPS 204", mldsa["standardTags"])
        self.assertEqual(mldsa["pptStatus"], "certified")
        self.assertEqual(mldsa["testCoverage"], "vectors")
        mldsa_exact = set(mldsa.get("exactAssumptions", []))
        self.assertIn("assumption:DecisionModuleLWEWith", mldsa_exact)
        self.assertIn("assumption:HermiteModuleSIS", mldsa_exact)
        self.assertIn("assumption:MLDSA.FixedHashSelfTargetMSIS", mldsa_exact)
        self.assertNotIn("assumption:DecisionLWE", mldsa_exact)
        self.assertNotIn("assumption:DecodablePrimeOrderGroupFamily.GapCDH", mldsa_exact)

        cmac_exact = set(by_id["component:Crypto.Computational.CMAC"]["exactAssumptions"])
        self.assertIn("assumption:PseudorandomFunction", cmac_exact)
        self.assertNotIn("assumption:SignatureScheme.EUFCMA", cmac_exact)
        self.assertNotIn("assumption:NonuniformOneWay", cmac_exact)
        self.assertNotIn("assumption:OneWayPermutation", cmac_exact)

        mlkem_exact = set(by_id["component:Crypto.Protocols.KEM.MLKEM"]["exactAssumptions"])
        self.assertIn("assumption:DecisionModuleLWEWith", mlkem_exact)
        self.assertNotIn("assumption:Encryption.KEMINDCPA", mlkem_exact)
        self.assertNotIn("assumption:Encryption.INDCPA", mlkem_exact)
        self.assertNotIn("assumption:DecisionLWE", mlkem_exact)

        dhkem = by_id["component:Crypto.Computational.DiffieHellman.GapCDH"]
        self.assertEqual(dhkem["tier"], "standard")
        self.assertIn("RFC 9180", dhkem["standardTags"])
        self.assertEqual(dhkem["pptStatus"], "certified")
        dhkem_exact = set(dhkem.get("exactAssumptions", []))
        self.assertIn("assumption:DecodablePrimeOrderGroupFamily.GapCDH", dhkem_exact)
        self.assertNotIn("assumption:PrimeOrderGroupFamily.CDH", dhkem_exact)

        # Every component node emits explicit `exactAssumptions` (including `[]`) so zero-assumption
        # components never leak quotient-graph assumptions.
        for nd in self.data["nodes"]:
            if nd["tier"] != "assumption":
                self.assertIn("exactAssumptions", nd, f"Missing exactAssumptions on {nd['id']}")
                self.assertIsInstance(nd["exactAssumptions"], list)
        for zero_cid in (
            "component:Crypto.Protocols.PAKE.PQPAKE",
            "component:Crypto.Protocols.FROST",
            "component:Crypto.Primitives.HQC",
            "component:Crypto.Protocols.MuSig",
            "component:Crypto.Computational.RLWE.RNSArithmetic",
        ):
            self.assertEqual(by_id[zero_cid]["exactAssumptions"], [], msg=f"Leakage on {zero_cid}")

        # Vocabulary & concrete dependent counts must match component `exactAssumptions` exactly.
        for a in self.data["assumptions"]:
            aid = a["nodeId"]
            ui_count = sum(
                1 for nd in self.data["nodes"]
                if nd["tier"] != "assumption" and aid in nd["exactAssumptions"]
            )
            self.assertEqual(a["transitiveDependentCount"], ui_count, msg=f"Count drift on {aid}")

    def test_standard_only_locator_verification_and_areas_sync(self) -> None:
        self.assertEqual(cg.SITE_AREAS, [*h.AREAS, h.OTHER])
        ac = self.data["summary"]["assumptionCounts"]
        # Locator verification applies strictly to `standard` rows with source definitions.
        self.assertEqual(ac["locatorVerified"], ac["standard"])
        for a in self.data["assumptions"]:
            if a["status"] in ("novel", "vocabulary"):
                self.assertIsNot(a["locatorVerified"], True, msg=f"False verified on {a['name']}")
        # Qualified assumption names must resolve to their own defining module (never an unrelated leaf).
        by_name = {a["name"]: a for a in self.data["assumptions"]}
        self.assertEqual(
            by_name["Protocols.ThresholdDecryption.WordSchemeFamily.Consistent"]["definingModule"],
            "Crypto.Protocols.Threshold.Decryption",
        )

    def test_honest_ppt_certification_and_edge_classification(self) -> None:
        by_id = {n["id"]: n for n in self.data["nodes"]}

        # Modules mentioning `IsPPT` only in comments/docstrings, hypotheses, or `↔` equivalences,
        # or only proving deterministic `ComputableInPolyTime` bounds, must NOT be PPT-certified.
        for non_cert_cid in (
            "component:Crypto.Protocols.MPC.CleveMultiparty",
            "component:Crypto.Computational.Basic",
            "component:Crypto.Primitives.Hash.Keccak",
            "component:Crypto.Primitives.HQC",
            "component:Crypto.Computational.HQC",
        ):
            self.assertNotEqual(by_id[non_cert_cid]["pptStatus"], "certified", msg=non_cert_cid)
            self.assertEqual(by_id[non_cert_cid]["pptStats"]["directModules"], 0, msg=non_cert_cid)

        # Vocabulary assumptions must never be labeled as `reduction` or `reduction-gap`.
        for e in self.data["edges"]:
            if e["kind"] in ("reduction", "reduction-gap"):
                src = by_id[e["source"]]
                self.assertNotEqual(src.get("assumptionStatus"), "vocabulary", msg=f"Bad edge {e}")

        # Mixed-gap components keep green `reduction` edges for their certified reductions.
        edge_kinds = {(e["source"], e["target"]): e["kind"] for e in self.data["edges"]}
        self.assertEqual(
            edge_kinds[("assumption:AnonymousToken.ACTMQ.WordStructuredClawUnforgeable",
                        "component:Crypto.Protocols.AnonymousToken")],
            "reduction",
        )
        self.assertEqual(
            edge_kinds[("assumption:CircularCorrelationRobust", "component:Crypto.Primitives.Garbling")],
            "reduction",
        )
        self.assertEqual(
            edge_kinds[("assumption:PseudorandomFunction", "component:Crypto.Primitives.Garbling")],
            "reduction",
        )
        self.assertEqual(
            edge_kinds[("assumption:PrimeOrderGroupFamily.CoCDH",
                        "component:Crypto.Computational.Pairing.BDN")],
            "reduction",
        )

        # ML-DSA reductions were certified in #18237, so concrete assumptions emit `reduction`
        # (`gap` / `reduction-gap` classification is exercised deterministically on synthetic
        # fixtures in `TestCryptoGraphSyntheticFixtures`).
        self.assertEqual(
            edge_kinds[("assumption:DecisionModuleLWEWith", "component:Crypto.Computational.MLDSA")],
            "reduction",
        )
        self.assertEqual(
            edge_kinds[("assumption:HermiteModuleSIS", "component:Crypto.Computational.MLDSA")],
            "reduction",
        )

    def test_deterministic_json_output(self) -> None:
        again = cg.build_crypto_graph_data(REPO_ROOT)
        self.assertEqual(
            json.dumps(self.data, separators=(",", ":")),
            json.dumps(again, separators=(",", ":")),
        )


class TestCryptoGraphSyntheticFixtures(unittest.TestCase):
    """Verify every parser and end-to-end HTML/site_shell pipeline on synthetic fixtures."""

    def test_synthetic_extraction_html_and_idempotency(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "out"
            _seed_synthetic_repo(root)

            data = cg.build_crypto_graph_data(root)
            s = data["summary"]
            self.assertEqual(s["assumptionCounts"]["total"], 3)
            self.assertEqual(s["assumptionCounts"]["standard"], 1)
            self.assertEqual(s["assumptionCounts"]["novel"], 1)
            self.assertEqual(s["assumptionCounts"]["vocabulary"], 1)
            # Only the 1 `standard` row with a real source definition counts as locatorVerified.
            self.assertEqual(s["assumptionCounts"]["locatorVerified"], 1)
            self.assertEqual(s["assumptionCounts"]["locatorUnverified"], 1)
            self.assertEqual(s["registeredResultsCount"], 1)
            a_by_name = {a["name"]: a for a in data["assumptions"]}
            self.assertIs(a_by_name["PrimeOrderGroupFamily.DDH"]["locatorVerified"], True)
            self.assertIs(a_by_name["ToyScheme.NovelHard"]["locatorVerified"], False)
            self.assertIsNone(a_by_name["Game.Indistinguishable"]["locatorVerified"])

            by_id = {n["id"]: n for n in data["nodes"]}
            oprf = by_id["component:Crypto.Protocols.OPRF.RFC9497"]
            self.assertEqual(oprf["tier"], "standard")
            self.assertIn("RFC 9497", oprf["standardTags"])
            self.assertEqual(oprf["pptStatus"], "certified")
            self.assertEqual(oprf["testCoverage"], "vectors")
            self.assertEqual(len(oprf["results"]), 1)
            self.assertEqual(oprf["results"][0]["id"], "toy-rfc9497-oprf")
            self.assertIn("assumption:PrimeOrderGroupFamily.DDH", oprf["directAssumptions"])

            toy_proto = by_id["component:Crypto.Protocols.ToyProto"]
            self.assertEqual(toy_proto["tier"], "protocol")
            self.assertEqual(toy_proto["pptStatus"], "gap")
            self.assertIn("assumption:ToyScheme.NovelHard", toy_proto["directAssumptions"])
            self.assertEqual(data["summary"]["pptCounts"]["baselineGap"], 1)
            self.assertEqual(data["summary"]["pptCounts"]["gap"], 1)

            toy_game = by_id["component:Crypto.Game"]
            self.assertEqual(toy_game["tier"], "primitive")
            self.assertEqual(toy_game["pptStatus"], "exempt")

            keccak = by_id["component:Crypto.Primitives.Hash.Keccak"]
            self.assertEqual(keccak["tier"], "standard")
            self.assertIn("FIPS 202", keccak["standardTags"])

            # Check edge classification: certified concrete -> reduction, gap concrete -> reduction-gap,
            # vocabulary -> assumes even into a certified component.
            edge_kinds = {(e["source"], e["target"]): e["kind"] for e in data["edges"]}
            self.assertEqual(
                edge_kinds[("assumption:PrimeOrderGroupFamily.DDH", "component:Crypto.Protocols.OPRF.RFC9497")],
                "reduction",
            )
            self.assertEqual(
                edge_kinds[("assumption:Game.Indistinguishable", "component:Crypto.Protocols.OPRF.RFC9497")],
                "assumes",
            )
            self.assertEqual(
                edge_kinds[("assumption:ToyScheme.NovelHard", "component:Crypto.Protocols.ToyProto")],
                "reduction-gap",
            )

            # End-to-end HTML write + XSS breakout escaping + asset refresh + idempotency.
            _write(out / "viz.css", "/* stale */")
            _write(out / "viz.js", "// stale")
            html_path = cg.write_crypto_graph_page(
                out, root, sha="abcdef123456", timestamp=1700000000
            )
            self.assertEqual(html_path, out / "crypto-graph.html")
            self.assertTrue((out / "crypto-graph.js").is_file())
            self.assertTrue((out / "viz.css").is_file())
            self.assertTrue((out / "viz.js").is_file())
            self.assertNotEqual((out / "viz.css").read_text(encoding="utf-8"), "/* stale */")
            self.assertNotEqual((out / "viz.js").read_text(encoding="utf-8"), "// stale")

            first_html = html_path.read_text(encoding="utf-8")
            self.assertIn('<link rel="stylesheet" href="viz.css">', first_html)
            self.assertIn('<script src="viz.js"></script>', first_html)
            self.assertIn('<script src="crypto-graph.js"></script>', first_html)
            self.assertIn("PPT gap reduction", first_html)
            self.assertIn("Transitive (focus)", first_html)
            # Ensure literal `</script>` inside docstring was escaped as `\u003c/script>`.
            m = DATA_SCRIPT_RE.search(first_html)
            self.assertIsNotNone(m)
            self.assertNotIn("</script>", m.group(1))
            parsed = json.loads(m.group(1))
            self.assertEqual(parsed["meta"]["sha"], "abcdef123456")
            self.assertEqual(parsed["graph"]["summary"]["standardsCount"], 2)

            # Second write produces byte-identical HTML.
            cg.write_crypto_graph_page(out, root, sha="abcdef123456", timestamp=1700000000)
            self.assertEqual(first_html, html_path.read_text(encoding="utf-8"))

    def test_zero_assumption_quotient_isolation_and_comment_parsing(self) -> None:
        """Regression tests for:
        1. Component with 0 exact assumptions importing a shared component whose sibling uses DDH.
        2. Hypotheses `(hA : IsPPT A)`, `↔` equivalences, `:= by have : IsPPT`, and docstrings
           saying `without IsPPT certification` must NOT trigger `pptStatus = "certified"`.
        3. Docstring/comment `import CslibFrontier.Crypto.*` must NOT create spurious import edges.
        """
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            _seed_synthetic_repo(root)

            # Shared utility file inside `DiffieHellman` (same component as `Basic.lean`, which
            # defines `DDH` and has an `IsPPT` theorem), plus a sibling that references `DDH`.
            _write(
                root / "CslibFrontier/Crypto/Computational/DiffieHellman/Helper.lean",
                """/-!
# Pure helper without assumptions
-/
namespace Cslib.Crypto.DiffieHellman
def pureConst : Nat := 7
end Cslib.Crypto.DiffieHellman
""",
            )
            _write(
                root / "CslibFrontier/Crypto/Computational/DiffieHellman/UseDDH.lean",
                """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
namespace Cslib.Crypto.PrimeOrderGroupFamily
theorem uses_ddh (h : DDH) : True := trivial
end Cslib.Crypto.PrimeOrderGroupFamily
""",
            )
            # Zero-assumption protocol importing ONLY `Helper.lean`, with false-positive traps:
            # docstring `import`, hypothesis `IsPPT`, `↔`, proof body `have : IsPPT`, deterministic
            # `ComputableInPolyTime`, and an assumption appearing ONLY in a theorem conclusion!
            _write(
                root / "CslibFrontier/Crypto/Protocols/ZeroProto/Spec.lean",
                """import CslibFrontier.Crypto.Computational.DiffieHellman.Helper
/-!
# Unconditional protocol without IsPPT certification

Illustrative example (not a real import):
import CslibFrontier.Crypto.Primitives.Hash.Keccak
-/
-- import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec
namespace Cslib.Crypto.ZeroProto
/-- Unconditional bound without `IsPPT` certification. -/
theorem bound_with_hyp (hA : IsPPT A) : True := by
  have hlocal : IsPPT A := hA
  trivial

theorem isPPTTest_iff : IsPPTTest x ↔ IsPPT y := by
  trivial

theorem arrow_hyp : IsPPT A → True := fun _ => trivial

theorem det_polytime_only : ComputableInPolyTime f encBits encBits := trivial

theorem proves_ddh_conclusion : Cslib.Crypto.PrimeOrderGroupFamily.DDH := trivial
end Cslib.Crypto.ZeroProto
""",
            )

            # Registry entry where the crypto theorem appears beyond index 6 (full-list mapping check).
            _write(
                root / "CslibFrontierResults/Entries/LateTheorem.lean",
                """import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.ZeroProto.Spec

register_result "late-theorem-entry" where
  title := "Late theorem mapping check"
  topic := "cryptography"
  theorems := [
    Unrelated.t1, Unrelated.t2, Unrelated.t3, Unrelated.t4,
    Unrelated.t5, Unrelated.t6, Unrelated.t7,
    Cslib.Crypto.ZeroProto.proves_ddh_conclusion
  ]
  scope := "Synthetic multi-theorem fixture."
""",
            )

            data = cg.build_crypto_graph_data(root)
            by_id = {n["id"]: n for n in data["nodes"]}
            zp = by_id["component:Crypto.Protocols.ZeroProto"]
            # Must explicitly emit empty exactAssumptions (zero quotient leakage & no conclusion attribution).
            self.assertIn("exactAssumptions", zp)
            self.assertEqual(zp["exactAssumptions"], [])
            # Must NOT be marked PPT-certified from hypotheses, iff, proof body, docstring, or deterministic polytime.
            self.assertEqual(zp["pptStatus"], "unmapped")
            self.assertEqual(zp["pptStats"]["directModules"], 0)
            self.assertEqual(zp["pptStats"].get("polyTimeModules"), 1)
            # Must map result even when the crypto theorem is at index 7 (beyond display slice).
            self.assertIn("late-theorem-entry", [r["id"] for r in zp.get("results", [])])
            # Must NOT have spurious import edges from commented/docstring `import` lines.
            zp_in = {e["source"] for e in data["edges"] if e["target"] == zp["id"]}
            self.assertIn("component:Crypto.Computational.DiffieHellman", zp_in)
            self.assertNotIn("component:Crypto.Primitives.Hash.Keccak", zp_in)
            self.assertNotIn("component:Crypto.Protocols.OPRF.RFC9497", zp_in)

    def test_split_reduction_and_privacy_module_emits_reduction_edge(self) -> None:
        """When a headline theorem module directly imports a same-component reduction module
        holding direct `IsPPT`/`IsOraclePPT` certificates (without baseline entries), the
        non-vocabulary assumption edge classifies as `reduction`, while an unrelated module
        not importing the reduction stays `assumes`."""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            _seed_synthetic_repo(root)

            _write(
                root / "CslibFrontier/Crypto/Primitives/SplitScheme/Reduction.lean",
                """namespace Cslib.Crypto.SplitScheme
theorem isOraclePPT_splitReduction : IsOraclePPT splitReduction := trivial
end Cslib.Crypto.SplitScheme
""",
            )
            _write(
                root / "CslibFrontier/Crypto/Primitives/SplitScheme/Privacy.lean",
                """public import CslibFrontier.Crypto.Primitives.SplitScheme.Reduction
import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
import CslibFrontier.Crypto.Game.Toy
namespace Cslib.Crypto.SplitScheme
theorem privacy_of_ddh (h : Cslib.Crypto.PrimeOrderGroupFamily.DDH)
    (hv : Cslib.Crypto.Game.Indistinguishable) : True := trivial
end Cslib.Crypto.SplitScheme
""",
            )
            # Sibling component that references DDH without importing any PPT certificate.
            _write(
                root / "CslibFrontier/Crypto/Primitives/UnreducedScheme/Privacy.lean",
                """import CslibFrontier.Crypto.Computational.DiffieHellman.Basic
namespace Cslib.Crypto.UnreducedScheme
theorem unreduced_of_ddh (h : Cslib.Crypto.PrimeOrderGroupFamily.DDH) : True := trivial
end Cslib.Crypto.UnreducedScheme
""",
            )

            data = cg.build_crypto_graph_data(root)
            edge_kinds = {(e["source"], e["target"]): e["kind"] for e in data["edges"]}
            self.assertEqual(
                edge_kinds[("assumption:PrimeOrderGroupFamily.DDH", "component:Crypto.Primitives.SplitScheme")],
                "reduction",
            )
            self.assertEqual(
                edge_kinds[("assumption:Game.Indistinguishable", "component:Crypto.Primitives.SplitScheme")],
                "assumes",
            )
            self.assertEqual(
                edge_kinds[("assumption:PrimeOrderGroupFamily.DDH", "component:Crypto.Primitives.UnreducedScheme")],
                "assumes",
            )

    def test_frontend_js_invariants(self) -> None:
        js = (HERE / "site/crypto-graph.js").read_text(encoding="utf-8")
        # Never fall back to quotient BFS `up.set` for component exactAssumptions.
        self.assertNotIn('[...up.set].filter((id) => id.startsWith("assumption:"))', js)
        # restoreHash validates enums & resets state; astatus persists in hash; bfsNodes uncapped.
        self.assertIn("VALID_TIERS", js)
        self.assertIn("VALID_PPTS", js)
        self.assertIn("VALID_TESTS", js)
        self.assertIn("VALID_ASTATUS", js)
        self.assertIn("maxNodes = NODES.length + 1", js)
        # Search box must not bypass unchecked `state.astatus` chips.
        self.assertIn("if (state.selected !== n.id && !state.astatus.has(n.assumptionStatus))", js)
        # Standard-only locator badge & dynamic Standards KPI note (no hardcoded FIPS list).
        self.assertIn('n.locatorVerified === true && st === "standard"', js)
        self.assertNotIn("FIPS 202–206, HQC", js)
        # Viewport-centered zoom.
        self.assertIn("function zoomAtCenter(", js)

    def test_crypto_graph_standalone_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "site"
            _seed_synthetic_repo(root)
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HERE / "crypto_graph.py"),
                    "--repo",
                    str(root),
                    "--out",
                    str(out),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertTrue((out / "crypto-graph.html").is_file())
            self.assertTrue((out / "crypto-graph.js").is_file())
            self.assertTrue((out / "viz.css").is_file())
            self.assertTrue((out / "viz.js").is_file())
            self.assertIn("crypto-graph.html", proc.stdout)

    def test_build_py_registers_crypto_graph_hook(self) -> None:
        build_src = (HERE / "build.py").read_text(encoding="utf-8")
        self.assertIn("import crypto_graph", build_src)
        self.assertIn('"crypto_graph"', build_src)
        self.assertIn('if args.only and "crypto_graph" in args.only and args.ref != "HEAD":', build_src)
        self.assertIn('if args.only is None or "crypto_graph" in args.only:', build_src)
        self.assertIn("crypto_graph.write_crypto_graph_page", build_src)

    @unittest.skipUnless(
        importlib.util.find_spec("matplotlib") is not None,
        "tools/viz/build.py requires tools/viz/requirements.txt (matplotlib)",
    )
    def test_build_py_only_crypto_graph_cli(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            out = Path(tmp) / "site"
            _seed_synthetic_repo(root)
            proc = subprocess.run(
                [
                    sys.executable,
                    str(HERE / "build.py"),
                    "--only",
                    "crypto_graph",
                    "--repo",
                    str(root),
                    "--out",
                    str(out),
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(proc.returncode, 0, msg=proc.stderr + proc.stdout)
            self.assertTrue((out / "crypto-graph.html").is_file())
            self.assertTrue((out / "crypto-graph.js").is_file())

    def test_site_shell_integration_and_idempotency(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            docs = Path(tmp) / "docs"
            _seed_synthetic_repo(root)
            _write(root / "references.bib", "@misc{BonehShoup2023, title={GCA}, year={2023}}\n")
            _write(root / "manual/README.md", "# Manual\n")
            _write(root / "manual/COMMANDS.md", "# Commands\n")
            _write(root / "manual/BUILD.md", "# Build\n")
            _write(root / "manual/workflows/index.md", "# Workflows\n")

            # Seed minimal doc-gen4 + viz directory containing crypto-graph.html.
            _write(
                docs / "index.html",
                "<!doctype html><html><head><title>API</title></head><body>"
                '<nav id="nav_toggle"></nav><main>API index</main></body></html>',
            )
            _write(docs / "navbar.html", '<nav><a href="./index.html">Home</a></nav>')
            _write(
                docs / "viz/index.html",
                '<!doctype html><html><head><title>Viz</title><link rel="stylesheet" href="viz.css">'
                "</head><body><main>Briefing</main>"
                '<script id="data" type="application/json">{"meta":{"sha":"1234567890ab","time":1700000000,"repoUrl":"https://github.com/cslib-community/cslib-frontier","apiRoot":"../","libRoot":"CslibFrontier","areas":["Crypto"]}}</script>'
                "</body></html>",
            )
            cg.write_crypto_graph_page(docs / "viz", root, sha="1234567890ab", timestamp=1700000000)

            site_shell.build_site_shell(docs, repo=root, sha="1234567890ab")

            cg_html = (docs / "viz/crypto-graph.html").read_text(encoding="utf-8")
            self.assertIn('data-csf-surface="viz"', cg_html)
            self.assertIn('data-csf-root="../"', cg_html)
            self.assertIn('id="csf-topbar"', cg_html)
            self.assertIn('href="../viz/crypto-graph.html" aria-current="page">Crypto Graph</a>', cg_html)
            # Embedded JSON remains valid after shell injection.
            m = DATA_SCRIPT_RE.search(cg_html)
            self.assertIsNotNone(m)
            self.assertEqual(json.loads(m.group(1))["graph"]["schemaVersion"], 1)

            # Homepage, navbar, and unified search index all link `viz/crypto-graph.html`.
            home_html = (docs / "index.html").read_text(encoding="utf-8")
            self.assertIn('href="viz/crypto-graph.html"', home_html)
            navbar_html = (docs / "navbar.html").read_text(encoding="utf-8")
            self.assertIn('href="./viz/crypto-graph.html"', navbar_html)
            search_items = json.loads((docs / "site-search.json").read_text(encoding="utf-8"))
            self.assertIn("viz/crypto-graph.html", {row["url"] for row in search_items})

            # Second site_shell pass is idempotent on crypto-graph.html.
            site_shell.build_site_shell(docs, repo=root, sha="1234567890ab")
            self.assertEqual(cg_html, (docs / "viz/crypto-graph.html").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
