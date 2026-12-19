"""Run the VeriPBElab and VeriPBClique Lean test examples through their file interfaces."""

from pathlib import Path
import subprocess
import tempfile
import unittest

BIN = Path(__file__).resolve().parents[1] / ".lake/build/bin"


@unittest.skipUnless(all((BIN / exe).is_file() for exe in ("veripb_elab", "pb_graph")),
                     "build veripb_elab and pb_graph to exercise their CLIs")
class ProofTools(unittest.TestCase):
    def check_proof(self, exe, mode, instance, proof, corrupted, expected):
        with tempfile.TemporaryDirectory() as tmp:
            problem, certificate = Path(tmp, "problem"), Path(tmp, "proof.pbp")
            problem.write_text(instance)
            for body, status, verdict in [(proof, 0, f"s VERIFIED {expected}"), (corrupted, 1, "s REJECTED")]:
                with self.subTest(expected=verdict):
                    certificate.write_text(f"pseudo-Boolean proof version 3.0\nf 2;\n{body}\nend pseudo-Boolean proof;\n")
                    run = subprocess.run([BIN / exe, mode, problem, certificate],
                                         capture_output=True, text=True, timeout=30)
                    self.assertEqual(run.returncode, status, run.stdout + run.stderr)
                    self.assertTrue(any(line == verdict or line.startswith(verdict + " ")
                                        for line in run.stdout.splitlines()), run.stdout)

    def test_contradictory_units(self):
        proof = "ea 1 x1 >= 1 : 1;\npol 3 2 +;\noutput NONE;\nconclusion UNSAT : -1;"
        self.check_proof("veripb_elab", "--cnf", "p cnf 1 2\n1 0\n-1 0\n",
                         proof, proof.replace("x1", "~x1"), "UNSAT")

    def test_triangle_with_pendant_vertex(self):
        proof = "soli x1 x2 x3 ~x4;\npol 1 3 +;\noutput NONE;\nconclusion BOUNDS 1 : 4 1;"
        self.check_proof("pb_graph", "clique", "p edge 4 4\ne 1 2\ne 2 3\ne 1 3\ne 3 4\n",
                         proof, proof.replace("~x4", "x4"), "MAX CLIQUE SIZE |CLIQUE| = 3")
