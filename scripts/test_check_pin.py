"""Unit tests for scripts/check_pin.py."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_pin  # noqa: E402

REV = "a" * 40
LAKEFILE = f'name = "x"\n\n[[require]]\nname = "cslib"\ngit = "{check_pin.CSLIB_URL}"\nrev = "{REV}"\n'
TOOLCHAIN = "leanprover/lean4:v4.37.0-rc1\n"


def package(name: str, rev: str, inherited: bool) -> dict:
    return {"url": f"https://github.com/example/{name}", "type": "git", "subDir": None,
            "rev": rev, "name": name, "inputRev": "main", "inherited": inherited}


CSLIB_ENTRY = {"url": check_pin.CSLIB_URL, "type": "git", "subDir": None, "rev": REV,
               "name": "cslib", "inputRev": REV, "inherited": False}
UPSTREAM = {"packages": [package("mathlib", "b" * 40, False), package("aesop", "c" * 40, True)]}
MANIFEST = {"packages": [CSLIB_ENTRY, package("mathlib", "b" * 40, True),
                         package("aesop", "c" * 40, True)]}


def fetch(endpoint: str, *, raw: bool = False) -> str:
    if endpoint.startswith("contents/lake-manifest.json"):
        return json.dumps(UPSTREAM)
    if endpoint.startswith("contents/lean-toolchain"):
        return TOOLCHAIN
    raise AssertionError(endpoint)


def check(lakefile=LAKEFILE, manifest=MANIFEST, toolchain=TOOLCHAIN, on_main=True):
    return check_pin.check_pins(lakefile, manifest, toolchain, on_main=lambda rev: on_main,
                                fetch=fetch)


class CheckPinsTests(unittest.TestCase):
    def test_pins_derived_from_upstream_pass(self) -> None:
        self.assertEqual(check(), [])

    def test_fork_is_refused_before_any_upstream_lookup(self) -> None:
        lakefile = LAKEFILE.replace("leanprover/cslib", "someone/cslib")
        called = []
        problems = check_pin.check_pins(lakefile, MANIFEST, TOOLCHAIN,
                                        on_main=called.append, fetch=fetch)
        self.assertIn("not from a fork", problems[0])
        self.assertEqual(called, [])

    def test_branch_name_is_not_a_pin(self) -> None:
        self.assertIn("full 40-character", check(LAKEFILE.replace(REV, "main"))[0])

    def test_cslib_is_the_only_direct_requirement(self) -> None:
        # A direct Mathlib requirement at the very revision cslib locks leaves the lockfile as
        # expected, so the configuration itself is checked, before any upstream lookup.
        extra = LAKEFILE + ('\n[[require]]\nname = "mathlib"\n'
                            'git = "https://github.com/someone/mathlib4"\nrev = "' + "b" * 40
                            + '"\n')
        called = []
        problems = check_pin.check_pins(extra, MANIFEST, TOOLCHAIN, on_main=called.append,
                                        fetch=fetch)
        self.assertEqual(len(problems), 1)
        self.assertIn("nothing else (it also requires mathlib)", problems[0])
        self.assertEqual(called, [])
        self.assertIn("nothing else", check(LAKEFILE + LAKEFILE.split("\n\n", 1)[1])[0])
        self.assertIn("nothing else", check('name = "x"\n')[0])

    def test_extra_requirement_keys_are_refused(self) -> None:
        self.assertIn("alone", check(LAKEFILE + 'subDir = "x"\n')[0])

    def test_manifest_must_lock_the_required_commit(self) -> None:
        manifest = {"packages": [{**CSLIB_ENTRY, "rev": "d" * 40}, *MANIFEST["packages"][1:]]}
        self.assertIn("has rev", check(manifest=manifest)[0])

    def test_manifest_url_must_be_canonical(self) -> None:
        manifest = {"packages": [{**CSLIB_ENTRY, "url": "https://github.com/someone/cslib"},
                                 *MANIFEST["packages"][1:]]}
        self.assertIn("has url", check(manifest=manifest)[0])

    def test_commit_off_upstream_main_is_refused(self) -> None:
        self.assertIn("not on the `main` branch", check(on_main=False)[0])

    def test_separately_pinned_mathlib_is_refused(self) -> None:
        manifest = {"packages": [CSLIB_ENTRY, package("mathlib", "e" * 40, True),
                                 MANIFEST["packages"][2]]}
        self.assertIn("for mathlib;", check(manifest=manifest)[0])

    def test_extra_package_is_refused(self) -> None:
        manifest = {"packages": [*MANIFEST["packages"], package("extra", "f" * 40, False)]}
        self.assertIn("for extra;", check(manifest=manifest)[0])

    def test_toolchain_must_be_upstreams(self) -> None:
        self.assertIn("lean-toolchain is", check(toolchain="leanprover/lean4:v4.36.0\n")[0])

    def test_on_upstream_main_reads_the_comparison(self) -> None:
        for status, expected in (("ahead", True), ("identical", True), ("behind", False),
                                 ("diverged", False)):
            with mock.patch.object(check_pin, "upstream",
                                   return_value=json.dumps({"status": status})) as call:
                self.assertEqual(check_pin.on_upstream_main(REV), expected)
            call.assert_called_once_with(f"compare/{REV}...main")
        with mock.patch.object(check_pin, "upstream", return_value="{}"):
            with self.assertRaises(check_pin.UpstreamError):
                check_pin.on_upstream_main(REV)

    def test_checked_in_pins_agree_with_each_other(self) -> None:
        # The offline half of the check, on the real files: no upstream lookup is reached only
        # when a local problem is found, so answer the lookups from the files themselves.
        root = check_pin.ROOT
        manifest = json.loads((root / "lake-manifest.json").read_text())
        upstream = {"packages": manifest["packages"][1:]}
        toolchain = (root / "lean-toolchain").read_text()
        problems = check_pin.check_pins(
            (root / "lakefile.toml").read_text(), manifest, toolchain, on_main=lambda rev: True,
            fetch=lambda endpoint, raw=False: (json.dumps(upstream) if "manifest" in endpoint
                                               else toolchain))
        self.assertEqual(problems, [])


class BumpNextPullRequestTests(unittest.TestCase):
    def test_lean_repairs_are_allowed(self) -> None:
        self.assertEqual(check_pin.check_bump_next_pr(
            ["CslibFrontier/A/B.lean", "CslibFrontierTests/A.lean", "CslibFrontier.lean",
             "guide/CslibFrontierGuide/Cryptography.lean"]), [])

    def test_only_lean_files_under_the_repair_roots(self) -> None:
        for path in ("CslibFrontier/notes.txt", "CslibFrontier/A.lean.orig",
                     "CslibFrontierTests/run.sh", "CslibFrontierTests/Data/KiCad/rc2/rc2.cir",
                     "guide/CslibFrontierGuide/figure.svg", "CslibFrontier/lakefile.toml",
                     "CslibFrontier", "CslibFrontier.lean.bak", "guide/Main.lean"):
            with self.subTest(path=path):
                self.assertFalse(check_pin.repair_path(path))
                self.assertIn(path, check_pin.check_bump_next_pr(["CslibFrontier/A.lean", path])[0])
        for path in ("CslibFrontier/A.lean", "CslibFrontierTests/KiCad/Netlist.lean",
                     "CslibFrontierResults/Entries/Example.lean"):
            self.assertTrue(check_pin.repair_path(path), path)

    def test_pins_are_refused(self) -> None:
        problems = check_pin.check_bump_next_pr(["CslibFrontier/A.lean", "guide/lake-manifest.json"])
        self.assertEqual(len(problems), 1)
        self.assertIn("may not change the pins (guide/lake-manifest.json)", problems[0])

    def test_everything_else_is_refused(self) -> None:
        problems = check_pin.check_bump_next_pr(
            [".github/workflows/lean_action_ci.yml", "scripts/MkAll.lean",
             "CslibFrontierX/A.lean"])
        self.assertEqual(len(problems), 1)
        for path in (".github/workflows/lean_action_ci.yml", "scripts/MkAll.lean",
                     "CslibFrontierX/A.lean"):
            self.assertIn(path, problems[0])

    def test_changed_paths_and_main_in_a_repository(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)

            def git(*args: str) -> str:
                return subprocess.run(
                    ["git", "-c", "user.name=t", "-c", "user.email=t@example.com", *args],
                    cwd=root, check=True, capture_output=True, text=True).stdout.strip()

            git("init", "-q")
            (root / "CslibFrontier").mkdir()
            (root / "CslibFrontier/A.lean").write_text("a\n")
            (root / "lean-toolchain").write_text("x\n")
            git("add", "-A")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            (root / "CslibFrontier/A.lean").write_text("b\n")
            git("commit", "-qam", "repair")
            self.assertEqual(check_pin.changed_paths(base, root), ["CslibFrontier/A.lean"])
            with mock.patch.object(check_pin, "ROOT", root), mock.patch("builtins.print"):
                self.assertEqual(check_pin.main(["--bump-next-pr", base]), 0)
                self.assertEqual(check_pin.main(["--if-changed", base]), 0)
            (root / "lean-toolchain").write_text("y\n")
            git("commit", "-qam", "pin")
            with mock.patch.object(check_pin, "ROOT", root), \
                    mock.patch("builtins.print") as printed:
                self.assertEqual(check_pin.main(["--bump-next-pr", base]), 1)
            self.assertIn("may not change the pins", printed.call_args_list[0].args[0])


class MainTests(unittest.TestCase):
    def test_lean_lake_configuration_is_refused_and_triggers_the_check(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = pathlib.Path(directory)
            (root / "lakefile.lean").write_text("-- configuration\n")
            with mock.patch.object(check_pin, "ROOT", root), \
                    mock.patch.object(check_pin, "changed_paths", return_value=["lakefile.lean"]), \
                    mock.patch.object(check_pin, "check_pins", side_effect=AssertionError), \
                    mock.patch("builtins.print") as printed:
                self.assertEqual(check_pin.main(["--if-changed", "base"]), 1)
            self.assertIn("lakefile.lean", printed.call_args.args[0])
        self.assertFalse((check_pin.ROOT / "lakefile.lean").exists())

    def test_unreadable_upstream_is_not_a_verdict(self) -> None:
        with mock.patch.object(check_pin, "check_pins",
                               side_effect=check_pin.UpstreamError("rate limited")), \
                mock.patch("sys.stderr"):
            self.assertEqual(check_pin.main([]), 2)


if __name__ == "__main__":
    unittest.main()
