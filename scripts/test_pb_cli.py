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

    def run_veripb_elab(self, *args, cwd=None):
        return subprocess.run(
            [BIN / "veripb_elab", *args],
            capture_output=True,
            text=True,
            cwd=cwd,
            timeout=30,
        )

    def test_kernel_opb_custom_names_sat(self):
        instance = "+1 a1 +1 b_2 +1 x01 >= 2;\n+1 ~a1 +1 ~b_2 >= 1;\n"
        cases = [
            (
                "formula_vars",
                "output NONE;\nconclusion SAT : a1 ~b_2 x01;",
                "s VERIFIED SAT : a1 ~b_2 x01",
            ),
            (
                "proof_only_var",
                "red +1 aux_w >= 1 : aux_w -> 1;\n"
                "output NONE;\nconclusion SAT : a1 ~b_2 x01 aux_w;",
                "s VERIFIED SAT : a1 ~b_2 x01 aux_w",
            ),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            problem, certificate = Path(tmp, "problem.opb"), Path(tmp, "proof.pbp")
            problem.write_text(instance)
            for label, body, expected in cases:
                certificate.write_text(
                    f"pseudo-Boolean proof version 3.0\nf 2;\n{body}\nend pseudo-Boolean proof;\n"
                )
                for flags in (("--kernel",), ()):
                    with self.subTest(case=label, flags=flags):
                        run = self.run_veripb_elab(*flags, problem, certificate)
                        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                        self.assertIn(expected, run.stdout.splitlines())

            cnf_problem = Path(tmp, "problem.cnf")
            cnf_problem.write_text("p cnf 3 1\n1 2 0\n")
            certificate.write_text(
                "pseudo-Boolean proof version 3.0\nf 1;\n"
                "output NONE;\nconclusion SAT : x1 ~x2 ~x3;\n"
                "end pseudo-Boolean proof;\n"
            )
            for flags in (("--cnf", "--kernel"), ("--cnf",)):
                with self.subTest(case="cnf_unconstrained_var", flags=flags):
                    run = self.run_veripb_elab(*flags, cnf_problem, certificate)
                    self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                    self.assertIn("s VERIFIED SAT : x1 ~x2 ~x3", run.stdout.splitlines())

    def test_kernel_opb_custom_names_bounds(self):
        instance = "min: +2 a1 +1 b_2 +3 x01;\n+1 a1 +1 b_2 >= 1;\n+1 x01 >= 1;\n"
        proof = (
            "pseudo-Boolean proof version 3.0\n"
            "f 2;\n"
            "pol 1 a1 + 2 3 * +;\n"
            "output NONE;\n"
            "conclusion BOUNDS 4 : 3 4 : ~a1 b_2 x01;\n"
            "end pseudo-Boolean proof;\n"
        )
        expected = "s VERIFIED BOUNDS 4 : 3 4 : ~a1 b_2 x01"
        with tempfile.TemporaryDirectory() as tmp:
            problem, certificate = Path(tmp, "problem.opb"), Path(tmp, "proof.pbp")
            problem.write_text(instance)
            certificate.write_text(proof)
            for flags in (("--kernel",), ()):
                with self.subTest(flags=flags):
                    run = self.run_veripb_elab(*flags, problem, certificate)
                    self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                    self.assertIn(expected, run.stdout.splitlines())

    def test_unknown_flag_rejected(self):
        expected_usage = (
            "usage: veripb_elab [--cnf] [--emit OUT] [--no-check] [--kernel] FML PBP"
        )
        with tempfile.TemporaryDirectory() as tmp:
            problem, certificate = Path(tmp, "problem.opb"), Path(tmp, "proof.pbp")
            problem.write_text("+1 a1 >= 1;\n")
            certificate.write_text(
                "pseudo-Boolean proof version 3.0\nf 1;\n"
                "output NONE;\nconclusion SAT : a1;\n"
                "end pseudo-Boolean proof;\n"
            )
            for argv in (
                ("--bogus-flag", problem, certificate),
                (problem, certificate, "--bogus-flag"),
            ):
                with self.subTest(argv=argv):
                    run = self.run_veripb_elab(*argv)
                    self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
                    self.assertEqual(run.stdout, "")
                    self.assertIn("--bogus-flag", run.stderr)
                    self.assertIn(expected_usage, run.stderr)

            for argv in ((problem,), (problem, certificate, problem)):
                with self.subTest(arity=len(argv)):
                    run = self.run_veripb_elab(*argv)
                    self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
                    self.assertEqual(run.stdout, "")
                    self.assertIn(expected_usage, run.stderr)

    def test_dangling_and_duplicate_emit_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            problem, certificate = Path(tmp, "problem.opb"), Path(tmp, "proof.pbp")
            out1, out2 = Path(tmp, "out1.pbp"), Path(tmp, "out2.pbp")
            problem.write_text("+1 a1 >= 1;\n")
            certificate.write_text(
                "pseudo-Boolean proof version 3.0\nf 1;\n"
                "output NONE;\nconclusion SAT : a1;\n"
                "end pseudo-Boolean proof;\n"
            )
            for label, argv in (
                ("trailing", (problem, certificate, "--emit")),
                ("flag_after_emit", ("--emit", "--cnf", problem, certificate)),
                ("duplicate", ("--emit", out1, "--emit", out2, problem, certificate)),
            ):
                with self.subTest(case=label):
                    run = self.run_veripb_elab(*argv)
                    self.assertEqual(run.returncode, 2, run.stdout + run.stderr)
                    self.assertEqual(run.stdout, "")
                    self.assertIn("--emit", run.stderr)
                    self.assertIn("usage: veripb_elab", run.stderr)

    def test_emit_preserves_positional_args(self):
        instance = "+1 a1 +1 b_2 +1 x01 >= 2;\n+1 ~a1 +1 ~b_2 >= 1;\n"
        augmented_proof = (
            "pseudo-Boolean proof version 3.0\n"
            "f 2;\n"
            "rup +1 x01 >= 1;\n"
            "output NONE;\n"
            "conclusion SAT : a1 ~b_2 x01;\n"
            "end pseudo-Boolean proof;\n"
        )
        expected = "s VERIFIED SAT : a1 ~b_2 x01"
        with tempfile.TemporaryDirectory() as tmp:
            problem = Path(tmp, "problem.opb")
            certificate = Path(tmp, "proof.pbp")
            emitted = Path(tmp, "emitted.pbp")
            problem.write_text(instance)
            certificate.write_text(augmented_proof)

            run = self.run_veripb_elab("--emit", emitted, problem, certificate)
            self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertIn(expected, run.stdout.splitlines())
            self.assertTrue(emitted.is_file())

            Path(tmp, "--problem.opb").write_text(instance)
            Path(tmp, "--emitted.pbp").write_text(emitted.read_text())
            kernel_run = self.run_veripb_elab(
                "--kernel", "--", "--problem.opb", "--emitted.pbp", cwd=tmp
            )
            self.assertEqual(kernel_run.returncode, 0, kernel_run.stdout + kernel_run.stderr)
            self.assertIn(expected, kernel_run.stdout.splitlines())

            inplace_run = self.run_veripb_elab("--emit", certificate, problem, certificate)
            self.assertEqual(inplace_run.returncode, 0, inplace_run.stdout + inplace_run.stderr)
            self.assertIn(expected, inplace_run.stdout.splitlines())
            self.assertIn("conclusion SAT : a1 ~b_2 x01;", certificate.read_text())


if __name__ == "__main__":
    unittest.main()
