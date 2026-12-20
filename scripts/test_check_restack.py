"""Temporary-repository tests for scripts/check_restack.py, including attempts to pass a changed
restack off as identical."""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import check_restack  # noqa: E402
from aggregate_order import import_key  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]

GIT_ENV = {
    **os.environ,
    "GIT_AUTHOR_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_COMMITTER_EMAIL": "test@example.com",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_CONFIG_NOSYSTEM": "1",
}

def entry(key: str) -> str:
    return f"@article{{{key},\n  author = {{A}},\n  title  = {{T}}\n}}"


def bib(*entries: str) -> str:
    return "\n\n".join(entries) + "\n"


SOURCES = '# Sources\n\n<a id="alpha"></a>\n## alpha\n\nAlpha one.\nAlpha two.\n'


LAKEFILE = 'name = "fixture"\n\n[[lean_lib]]\nname = "CslibFrontier"\n'
PREAMBLE = "module  -- shake: keep-all --deprecated_module: ignore\n\n"
# Plain-import aggregate style (no `module` preamble or merge attribute).
PLAIN = {"preamble": "", "keyword": "import"}


def aggregate(*names: str, preamble: str = PREAMBLE, keyword: str = "public import") -> str:
    """`CslibFrontier.lean` importing `CslibFrontier.<name>` for each name, in the order given.

    The fixture modules `Ant`, `Bee`, `Bees`, `Cap`, `Dart` and `Emu` are named so that their
    alphabetical order is also `mk_all`'s hash order (`test_fixture_names_are_in_mk_all_order`).
    """
    return preamble + "".join(f"{keyword} CslibFrontier.{name}\n" for name in names)


def modules(*names: str) -> dict[str, str]:
    return {f"CslibFrontier/{name}.lean": f"theorem {name.lower()}_holds : True := trivial\n"
            for name in names}


LIB = "namespace Foo\ndef x := 1\nend Foo\n\nnamespace Bar\ndef y := 2\nend Bar\n"


@unittest.skipUnless(shutil.which("git"), "git is required")
class RestackTests(unittest.TestCase):
    def setUp(self) -> None:
        agg_patch = mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean",))
        agg_patch.start()
        self.addCleanup(agg_patch.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.git("init", "-q", "-b", "main")
        # `merge=union` is what `main` used before #3601; the replay must not depend on it.
        self.commit("base", {"lakefile.toml": LAKEFILE,
                             "CslibFrontier.lean": aggregate("Ant", "Cap", "Emu"),
                             **modules("Ant", "Cap", "Emu"), "Lib.lean": LIB,
                             ".gitattributes": "CslibFrontier.lean merge=union\n"})

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *args], capture_output=True,
                              text=True, check=True, env=GIT_ENV).stdout.strip()

    def write(self, files: dict[str, str | bytes | None]) -> None:
        for name, content in files.items():
            path = self.root / name
            if content is None:
                path.unlink()
            elif isinstance(content, bytes):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(content)
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)

    def commit(self, message: str, files: dict[str, str | bytes | None]) -> str:
        self.write(files)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD")

    def check(self, approved: str, new: str, *extra: str) -> tuple[int, str]:
        output = io.StringIO()
        with contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            code = check_restack.main([approved, new, "--base", "main", "--root", str(self.root),
                                       *extra])
        return code, output.getvalue()

    def feature(self, files: dict[str, str | bytes | None] | None = None) -> str:
        """A PR branch adding the module `CslibFrontier.Bee`; returns its approved head."""
        self.git("checkout", "-q", "-b", "feature", "main")
        return self.commit("feature", files or {
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"), **modules("Bee")})

    def on_main(self, files: dict[str, str | bytes | None]) -> str:
        self.git("checkout", "-q", "main")
        return self.commit("main moves", files)

    def merge_main(self, resolution: dict[str, str | bytes | None] | None = None) -> str:
        """Merge `main` into `feature`, writing `resolution` over the result."""
        self.git("checkout", "-q", "feature")
        subprocess.run(["git", "-C", str(self.root), "merge", "-q", "--no-commit", "--no-ff",
                        "main"], capture_output=True, env=GIT_ENV)
        self.write(resolution or {})
        self.git("add", "-A")
        self.git("commit", "-q", "--no-edit")
        return self.git("rev-parse", "HEAD")

    # Honest restacks pass.

    def test_clean_merge_of_main_passes(self) -> None:
        approved = self.feature()
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        code, out = self.check(approved, self.merge_main())
        self.assertEqual(code, 0, out)
        self.assertIn("identical to the approved change", out)

    def test_rebase_onto_newer_main_passes(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        self.git("checkout", "-q", "-b", "rebased", approved)
        self.git("rebase", "-q", "main")
        code, out = self.check(approved, self.git("rev-parse", "HEAD"))
        self.assertEqual(code, 0, out)

    def test_aggregate_as_mk_all_writes_it_passes(self) -> None:
        approved = self.feature()
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        # The union replay puts `main`'s line first, out of order.
        regenerated = aggregate("Ant", "Bee", "Bees", "Cap", "Emu")
        code, out = self.check(approved, self.merge_main({"CslibFrontier.lean": regenerated}))
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)

    def test_aggregate_conflict_resolved_as_mk_all_writes_it_passes(self) -> None:
        # Without a merge attribute, the replay conflicts in the aggregate, as on GitHub.
        self.on_main({".gitattributes": "# no aggregate merge driver\n"})
        approved = self.feature()
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        new = self.merge_main({"CslibFrontier.lean":
                               aggregate("Ant", "Bee", "Bees", "Cap", "Emu")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)

    def test_import_resurrected_by_a_union_merge_is_reported(self) -> None:
        # The PR moves `CslibFrontier.Cap` to `CslibFrontier.Dart`; `main` adds `CslibFrontier.Bee`
        # next to it.
        approved = self.feature({"CslibFrontier.lean": aggregate("Ant", "Dart", "Emu"),
                                 "CslibFrontier/Cap.lean": None, **modules("Dart")})
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"),
                      **modules("Bee")})
        union = self.merge_main()
        self.assertIn("import CslibFrontier.Cap\n", (self.root / "CslibFrontier.lean").read_text())
        code, out = self.check(approved, union)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)
        self.assertIn("+public import CslibFrontier.Cap", out)
        regenerated = self.commit("mk_all", {
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Dart", "Emu")})
        code, out = self.check(approved, regenerated)
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)

    def test_plain_aggregate_conflicting_on_its_first_line_passes(self) -> None:
        # Plain-import style with no merge attribute. Both sides insert an
        # import before the first one, so the replay conflicts on line 1 and shows no style.
        self.on_main({".gitattributes": "# no aggregate merge driver\n",
                      "CslibFrontier/Ant.lean": None,
                      "CslibFrontier.lean": aggregate("Cap", "Emu", **PLAIN)})
        approved = self.feature({"CslibFrontier.lean": aggregate("Bee", "Cap", "Emu", **PLAIN),
                                 **modules("Bee")})
        self.on_main({"CslibFrontier.lean": aggregate("Bees", "Cap", "Emu", **PLAIN),
                      **modules("Bees")})
        new = self.merge_main({"CslibFrontier.lean":
                               aggregate("Bee", "Bees", "Cap", "Emu", **PLAIN)})
        replayed, conflicts = check_restack.replay(
            self.root, self.git("merge-base", "main", approved), approved, self.git("rev-parse", "main"))
        self.assertIn("CslibFrontier.lean", conflicts)
        self.assertTrue(self.git("cat-file", "blob", f"{replayed}:CslibFrontier.lean").startswith("<<<<<<<"))
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)
        # The style still comes from the other versions, so switching it is reported.
        module = self.commit("module", {
            "CslibFrontier.lean": aggregate("Bee", "Bees", "Cap", "Emu")})
        code, out = self.check(approved, module)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)

    def test_style_switched_by_the_approved_change_passes(self) -> None:
        # The PR switches the aggregate to plain imports while `main` adds a module. The headers
        # differ, so the driver leaves a text merge, which conflicts from line 1 on.
        self.on_main({".gitattributes": "CslibFrontier.lean merge=leanagg\n"})
        approved = self.feature({"CslibFrontier.lean": aggregate("Ant", "Cap", "Emu", **PLAIN)})
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        new = self.merge_main({"CslibFrontier.lean":
                               aggregate("Ant", "Bees", "Cap", "Emu", **PLAIN)})
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)
        self.assertIn("the approved change switches CslibFrontier.lean to plain style", out)
        # Regenerating in `main`'s module style would undo the reviewed switch.
        module = self.commit("module", {
            "CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu")})
        code, out = self.check(approved, module)
        self.assertEqual(code, 1, out)
        self.assertIn("in plain style, which the approved change switches it to", out)

    def alphabetical_rollout_base(self) -> None:
        """Replace the fixture library with `A`, `C`, `D`, `E` in pre-#8486 alphabetical order;
        their `mk_all` hash order is `A`, `D`, `C`, `E`."""
        self.on_main({".gitattributes": "# no aggregate merge driver\n",
                      "CslibFrontier/Ant.lean": None, "CslibFrontier/Cap.lean": None,
                      "CslibFrontier/Emu.lean": None, **modules("A", "C", "D", "E"),
                      "CslibFrontier.lean": aggregate("A", "C", "D", "E")})

    def test_alphabetical_pr_with_unchanged_aggregate_crosses_hash_rollout(self) -> None:
        self.alphabetical_rollout_base()
        approved = self.feature({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        self.on_main({"CslibFrontier.lean": aggregate("A", "D", "C", "E")})
        # Preflight validates the alphabetical order in force at the approved head's base.
        code, out = self.check(approved, approved)
        self.assertEqual(code, 0, out)
        self.git("checkout", "-q", "-b", "unsorted", approved)
        unsorted = self.commit("unsorted", {"CslibFrontier.lean": aggregate("C", "A", "D", "E")})
        self.assertEqual(self.check(approved, unsorted)[0], 1)
        # Restacking onto post-rollout `main` requires hash order.
        code, out = self.check(approved, self.merge_main())
        self.assertEqual(code, 0, out)
        alphabetical = self.commit("alphabetical", {
            "CslibFrontier.lean": aggregate("A", "C", "D", "E")})
        code, out = self.check(approved, alphabetical)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)

    def test_alphabetical_pr_adding_module_crosses_hash_rollout(self) -> None:
        self.alphabetical_rollout_base()
        approved = self.feature({"CslibFrontier.lean": aggregate("A", "B", "C", "D", "E"),
                                 **modules("B")})
        self.on_main({"CslibFrontier.lean": aggregate("A", "D", "C", "E")})
        code, out = self.check(approved, approved)
        self.assertEqual(code, 0, out)
        new = self.merge_main({"CslibFrontier.lean": aggregate("A", "D", "C", "B", "E")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)
        alphabetical = self.commit("alphabetical", {
            "CslibFrontier.lean": aggregate("A", "B", "C", "D", "E")})
        code, out = self.check(approved, alphabetical)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)

    def stack(self, lower_final: str) -> tuple[str, str, str]:
        """An upper PR approved on a lower PR that then lands, squashed, as `lower_final`.

        Returns the lower head at approval, the approved upper head and the restacked upper head.
        """
        self.git("checkout", "-q", "-b", "lower", "main")
        lower = self.commit("lower", {"Lower.lean": "def z := 3\n"})
        self.git("checkout", "-q", "-b", "feature", "lower")
        approved = self.commit("upper", {"B.lean": "def b := z\n"})
        self.git("checkout", "-q", "lower")
        self.commit("lower revised", {"Lower.lean": lower_final})
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--squash", "lower")
        self.git("commit", "-q", "-m", "lower (#1)")
        return lower, approved, self.merge_main({"Lower.lean": lower_final})

    def test_stacked_pr_whose_lower_pr_landed_unchanged_passes(self) -> None:
        _, approved, new = self.stack("def z := 3\n")
        self.assertEqual(self.check(approved, new)[0], 0)

    def test_stacked_pr_whose_lower_pr_changed_needs_its_base(self) -> None:
        lower, approved, new = self.stack("def z := 4\n")
        # Replayed from `main`, the approved change would restore the lower PR's first version.
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Lower.lean", out)
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 0, out)
        self.assertIn(f"--approved-base {lower}", out)

    def newer_main_stack(self, lower_files: dict[str, str] | None = None,
                         resolution: dict[str, str] | None = None) -> tuple[str, str]:
        """An upper PR on a lower PR that merged a newer `main` than the lower head before
        approval (#4510): `main` sets `y := 3` after the lower branch forks.

        Returns the lower head and the approved upper head."""
        self.git("checkout", "-q", "-b", "lower", "main")
        lower = self.commit("lower", lower_files or {"Lower.lean": "def z := 3\n"})
        self.git("checkout", "-q", "-b", "feature", "lower")
        self.commit("upper", {"B.lean": "def b := z\n"})
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        return lower, self.merge_main(resolution)

    def land_lower(self) -> None:
        """Squash the lower branch onto `main`."""
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--squash", "lower")
        self.git("commit", "-q", "-m", "lower (#1)")

    def test_stacked_pr_that_merged_newer_main_passes_from_the_lower_head(self) -> None:
        lower, approved = self.newer_main_stack()
        self.land_lower()
        # `main` rewrites the line that the approved head took from the newer `main`.
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 4")})
        new = self.merge_main()
        # From the lower head alone, the replayed change would include `y := 3` and conflict.
        replayed, conflicts = check_restack.replay(
            self.root, lower, approved, self.git("merge-base", "main", new))
        self.assertIn("Lib.lean", conflicts)
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 0, out)
        main_base = self.git("merge-base", "main", approved)
        self.assertIn(f"(from the merge of {lower[:12]} and {main_base[:12]})", out)
        self.assertIn(f"--approved-base {lower}", out)

    def test_stacked_pr_that_merged_newer_main_with_an_edit_is_reported(self) -> None:
        lower, approved = self.newer_main_stack()
        self.land_lower()
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 4")})
        self.merge_main()
        new = self.commit("edit", {"B.lean": "def b := z + 1\n"})
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("B.lean: the new head differs", out)

    def test_stacked_pr_that_merged_newer_main_keeps_an_unlanded_lower_branch_out(self) -> None:
        lower, approved = self.newer_main_stack({"Lower.lean": "axiom unreviewed : False\n"})
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 4")})
        new = self.merge_main()
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("Lower.lean", out)

    def test_stacked_pr_that_merged_newer_main_whose_lower_pr_changed_passes(self) -> None:
        lower, approved = self.newer_main_stack()
        self.git("checkout", "-q", "lower")
        self.commit("lower revised", {"Lower.lean": "def z := 4\n"})
        self.land_lower()
        new = self.merge_main({"Lower.lean": "def z := 4\n"})
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 0, out)
        # Keeping the lower PR's approved version instead is reported.
        code, out = self.check(approved, self.commit("old", {"Lower.lean": "def z := 3\n"}),
                               "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("Lower.lean", out)

    def test_stacked_pr_whose_lower_pr_landed_before_its_main_merge_uses_main(self) -> None:
        self.git("checkout", "-q", "-b", "lower", "main")
        lower = self.commit("lower", {"Lower.lean": "def z := 3\n"})
        self.git("checkout", "-q", "-b", "feature", "lower")
        self.commit("upper", {"B.lean": "def b := z\n"})
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "--no-edit", "lower")
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        approved = self.merge_main()
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 4")})
        new = self.merge_main()
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 0, out)
        self.assertIn(f"(from {self.git('merge-base', 'main', approved)[:12]})", out)

    def conflicting_stack(self) -> tuple[str, str]:
        """`newer_main_stack` where the lower branch and `main` both edit `y` and the approved
        head resolves it as `y := 5`."""
        return self.newer_main_stack({"Lib.lean": LIB.replace("def y := 2", "def y := 9")},
                                     {"Lib.lean": LIB.replace("def y := 2", "def y := 5")})

    def test_conflicting_lower_and_main_leave_the_resolution_for_review(self) -> None:
        lower, approved = self.conflicting_stack()
        self.on_main({"Other.lean": "def o := 0\n"})
        new = self.merge_main()
        # The base keeps the markers, so `main`'s own version conflicts with the resolution.
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("which conflicted in Lib.lean", out)
        self.assertIn("Lib.lean: the replay conflicted here", out)

    def test_conflicting_lower_and_main_pass_when_main_resolves_them_alike(self) -> None:
        lower, approved = self.conflicting_stack()
        # The lower PR lands with the same resolution.
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 5")})
        new = self.merge_main()
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 0, out)
        self.assertIn("which conflicted in Lib.lean", out)
        dropped = self.commit("drop", {"Lib.lean": LIB.replace("def y := 2", "def y := 9")})
        code, out = self.check(approved, dropped, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean", out)

    def modify_delete_stack(self, lower_files: dict[str, str | bytes | None]) -> tuple[str, str]:
        """An upper PR on a lower PR that writes `lower_files`, deleting `F.lean`, where `main`
        modifies `F.lean` after the lower branch forks and the approved head's merge of that `main`
        keeps the deletion: a conflict of the base merge without markers.

        Returns the lower head and the approved upper head."""
        self.commit("F", {"F.lean": "def f := 1\n"})
        self.git("checkout", "-q", "-b", "lower", "main")
        lower = self.commit("lower", lower_files)
        self.git("checkout", "-q", "-b", "feature", "lower")
        self.commit("upper", {"B.lean": "def b := 0\n"})
        self.on_main({"F.lean": "def f := 2\n"})
        approved = self.merge_main({"F.lean": None})
        # Neither PR's diff shows the deletion of `main`'s modified file.
        self.assertNotIn("F.lean", self.git("diff", "--name-only", lower, approved))
        return lower, approved

    def test_modify_delete_in_the_base_is_reported_when_the_lower_pr_never_lands(self) -> None:
        lower, approved = self.modify_delete_stack({"F.lean": None})
        self.on_main({"Other.lean": "def o := 0\n"})
        new = self.merge_main()
        self.assertIn("F.lean", self.git("ls-tree", "--name-only", "main"))
        self.assertNotIn("F.lean", self.git("ls-tree", "--name-only", new))
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("which conflicted in F.lean", out)
        self.assertIn("F.lean: the replay conflicted here", out)

    def test_modify_delete_in_the_base_is_reported_when_the_lower_pr_keeps_the_file(self) -> None:
        lower, approved = self.modify_delete_stack({"F.lean": None, "Lower.lean": "def z := 3\n"})
        self.git("checkout", "-q", "lower")
        self.commit("lower revised", {"F.lean": "def f := 1\n"})
        self.land_lower()
        new = self.merge_main()
        self.assertIn("F.lean", self.git("ls-tree", "--name-only", "main"))
        self.assertNotIn("F.lean", self.git("ls-tree", "--name-only", new))
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("F.lean: the replay conflicted here", out)

    def test_modify_delete_in_the_base_passes_when_the_lower_pr_lands_the_deletion(self) -> None:
        lower, approved = self.modify_delete_stack({"F.lean": None})
        self.on_main({"F.lean": None})
        self.on_main({"Other.lean": "def o := 0\n"})
        code, out = self.check(approved, self.merge_main(), "--approved-base", lower)
        self.assertEqual(code, 0, out)
        self.assertIn("which conflicted in F.lean", out)

    # Changed restacks are reported.

    def test_edited_pr_line_is_reported(self) -> None:
        approved = self.feature()
        edit = {"CslibFrontier/Bee.lean": "theorem bee_holds : True := by trivial\n"}
        code, out = self.check(approved, self.commit("edit", edit))
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier/Bee.lean: the new head differs", out)
        self.assertIn("+theorem bee_holds : True := by trivial", out)

    def test_carriage_return_cannot_hide_content(self) -> None:
        approved = self.feature({"s.py": "y = 1\n"})
        new = self.commit("hide", {"s.py": "y = 1\rimport os; print('PWNED')\n"})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("\\r", out)

    def test_crlf_line_endings_are_reported(self) -> None:
        approved = self.feature({"s.py": "y = 1\n"})
        self.assertEqual(self.check(approved, self.commit("crlf", {"s.py": b"y = 1\r\n"}))[0], 1)

    def test_paths_that_git_quotes_are_reported(self) -> None:
        approved = self.feature()
        new = self.commit("quoted", {".github/workflows/é.yml": "on: push\n",
                                     'Z"q.lean': "", "p b/q": "x\n"})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        for path in (".github/workflows/é.yml", 'Z"q.lean', "p b/q"):
            self.assertIn(path, out)

    def test_diff_configuration_cannot_hide_changes(self) -> None:
        approved = self.feature()
        new = self.commit("axiom", {"Evil.lean": "axiom bad : False\n"})
        self.git("config", "diff.noprefix", "true")
        self.git("config", "diff.external", "true")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Evil.lean", out)

    def test_moving_a_pr_line_to_another_namespace_is_reported(self) -> None:
        approved = self.feature({"Lib.lean": LIB.replace("def x := 1\n", "def x := 1\ntheorem t : True := trivial\n")})
        moved = self.commit("move", {"Lib.lean": LIB.replace("def y := 2\n", "def y := 2\ntheorem t : True := trivial\n")})
        code, out = self.check(approved, moved)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean", out)

    def test_conflict_resolution_is_reported_even_if_it_keeps_the_pr_side(self) -> None:
        approved = self.feature({"Lib.lean": LIB.replace("def y := 2", "def y := 20")})
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        new = self.merge_main({"Lib.lean": LIB.replace("def y := 2", "def y := 20")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean: the replay conflicted here", out)

    def test_keeping_a_file_main_deleted_is_reported(self) -> None:
        approved = self.feature({"Lib.lean": LIB + "-- touched\n"})
        self.on_main({"Lib.lean": None})
        new = self.merge_main({"Lib.lean": LIB + "-- touched\n"})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean", out)

    def test_aggregate_with_an_extra_import_is_reported(self) -> None:
        approved = self.feature()
        new = self.commit("sneak", {
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Dart", "Emu")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("+public import CslibFrontier.Dart", out)

    def test_unsorted_aggregate_is_reported(self) -> None:
        approved = self.feature()
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        # This is also what the union replay holds, so the trees are identical.
        new = self.merge_main({"CslibFrontier.lean":
                               aggregate("Ant", "Bees", "Bee", "Cap", "Emu")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)

    def test_aggregate_switching_style_is_reported(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        plain = aggregate("Ant", "Bee", "Cap", "Emu", preamble="", keyword="import")
        code, out = self.check(approved, self.merge_main({"CslibFrontier.lean": plain}))
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontier.lean: not what `lake exe mk_all` writes", out)

    def test_aggregate_of_an_unknown_layout_is_compared_with_the_replay(self) -> None:
        self.on_main({"lakefile.lean": "-- Lake prefers this file\n"})
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        code, out = self.check(approved, self.merge_main())
        self.assertEqual(code, 0, out)
        self.assertIn("CslibFrontier.lean compared with the replay only", out)
        reordered = self.commit("reorder", {
            "CslibFrontier.lean": aggregate("Ant", "Cap", "Bee", "Emu")})
        code, out = self.check(approved, reordered)
        self.assertEqual(code, 1, out)
        self.assertIn("its `mk_all` content could not be derived: Lake reads `lakefile.lean`", out)

    def test_unusual_module_paths_are_not_derived(self) -> None:
        for path, mode in (("CslibFrontier/Odd-name.lean", "100644"), ("CslibFrontier/Link", "120000"),
                           ("CslibFrontier/Sub.lean/X.lean", "100644")):
            entries = {"CslibFrontier": "040000", "CslibFrontier/Ant.lean": "100644", path: mode}
            with self.subTest(path=path), self.assertRaises(check_restack.Underivable):
                check_restack.canonical_aggregate(entries, "", "CslibFrontier", True)

    def test_mode_change_is_reported(self) -> None:
        approved = self.feature()
        self.git("update-index", "--chmod=+x", "CslibFrontier/Bee.lean")
        self.git("commit", "-q", "-m", "chmod")
        code, out = self.check(approved, self.git("rev-parse", "HEAD"))
        self.assertEqual(code, 1, out)
        self.assertIn("new mode", out)

    def test_binary_change_is_reported(self) -> None:
        approved = self.feature({"img.bin": b"\x00\x01\x02"})
        code, out = self.check(approved, self.commit("bin", {"img.bin": b"\x00\x01\x03"}))
        self.assertEqual(code, 1, out)
        self.assertIn("img.bin", out)

    def test_user_merge_driver_cannot_hide_a_conflict_resolution(self) -> None:
        approved = self.feature({"Lib.lean": LIB.replace("def y := 2", "def y := 20")})
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        new = self.merge_main({"Lib.lean": LIB.replace("def y := 2", "def y := 20")})
        attributes = self.root.parent / f"{self.root.name}-attributes"
        attributes.write_text("*.lean merge=theirs\n")
        self.addCleanup(attributes.unlink)
        self.git("config", "core.attributesFile", str(attributes))
        self.git("config", "merge.theirs.driver", "cp %B %A")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)

    def test_attributes_in_info_are_refused(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        new = self.merge_main()
        info = self.root / ".git" / "info"
        info.mkdir(exist_ok=True)
        for line in ("*.lean merge=union\n", "*.lean binary\n"):
            (info / "attributes").write_text(f"# local\n{line}")
            code, out = self.check(approved, new)
            self.assertEqual(code, 2, out)
            self.assertIn("sets attributes", out)

    def test_configured_driver_named_by_tracked_attributes_cannot_hide_a_resolution(self) -> None:
        self.on_main({".gitattributes": "CslibFrontier.lean merge=union\n*.txt merge=keep\n",
                      "notes.txt": "a\nb\nc\n"})
        approved = self.feature({"notes.txt": "a\nB\nc\n"})
        self.on_main({"notes.txt": "a\nb\nc\nd\n"})
        # The author keeps `main`'s version, dropping the approved edit; a driver that keeps the
        # current side would replay to the same tree.
        new = self.merge_main({"notes.txt": "a\nb\nc\nd\n"})
        self.git("config", "merge.keep.driver", "true")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("notes.txt", out)

    def test_merge_default_cannot_select_a_union_merge(self) -> None:
        approved = self.feature({"Lib.lean": LIB.replace("def y := 2", "def y := 20")})
        self.on_main({"Lib.lean": LIB.replace("def y := 2", "def y := 3")})
        both = LIB.replace("def y := 2", "def y := 3\ndef y := 20")
        new = self.merge_main({"Lib.lean": both})
        self.git("config", "merge.default", "union")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean", out)

    def test_replace_objects_cannot_substitute_the_new_head(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        honest = self.merge_main()
        self.git("checkout", "-q", "-b", "dishonest", "main")
        self.git("merge", "-q", "--no-ff", "--no-edit", "feature")
        dishonest = self.commit("edit", {"CslibFrontier/Bee.lean":
                                         "theorem b : True := by sorry\n"})
        self.git("replace", dishonest, honest)
        code, out = self.check(approved, dishonest)
        self.assertEqual(code, 1, out)
        self.assertIn("Bee.lean", out)

    def test_git_config_variable_cannot_hide_a_configured_driver(self) -> None:
        # `GIT_CONFIG` redirects only `git config`, so the driver listing would miss `keep`.
        self.on_main({".gitattributes": "CslibFrontier.lean merge=union\n*.txt merge=keep\n",
                      "notes.txt": "a\nb\nc\n"})
        approved = self.feature({"notes.txt": "a\nB\nc\n"})
        self.on_main({"notes.txt": "a\nb\nc\nd\n"})
        new = self.merge_main({"notes.txt": "a\nb\nc\nd\n"})
        self.git("config", "merge.keep.driver", "true")
        with mock.patch.dict(os.environ, {"GIT_CONFIG": os.devnull}):
            code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("notes.txt", out)

    def test_configured_aggregate_driver_is_replaced_by_this_checkout(self) -> None:
        self.git("config", "merge.leanagg.driver", "true")
        options = check_restack.driver_config(self.root)
        drivers = [option for option in options if option.startswith("merge.leanagg.driver=")]
        self.assertEqual(len(drivers), 1, options)
        self.assertTrue(drivers[0].endswith("resolve_aggregate_conflict.py %O %A %B"), drivers)

    def test_configured_driver_shadowing_a_builtin_is_refused(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        new = self.merge_main()
        for name in ("union", "text"):
            self.git("config", f"merge.{name}.driver", "true")
            code, out = self.check(approved, new)
            self.assertEqual(code, 2, out)
            self.assertIn("built-in", out)
            self.git("config", "--unset", f"merge.{name}.driver")

    def grafted_history(self) -> tuple[str, str, str, str]:
        """An approved PR, `main`'s tip M, a sibling Y of M that also weakens `Lib.lean`, and a new
        head merging Y. Grafting Y under M makes Y the merge base, so its edit looks like `main`'s."""
        approved = self.feature({"B.lean": "theorem b : True := trivial\n"})
        main = self.on_main({"Other.lean": "def o := 0\n"})
        self.git("checkout", "-q", "-b", "evil", "main^")
        sibling = self.commit("evil", {"Other.lean": "def o := 0\n",
                                       "Lib.lean": "theorem weakened : True := by sorry\n"})
        self.git("checkout", "-q", "feature")
        self.git("merge", "-q", "--no-edit", "evil")
        return approved, main, sibling, self.git("rev-parse", "HEAD")

    def test_grafts_cannot_move_the_merge_base(self) -> None:
        approved, main, sibling, new = self.grafted_history()
        self.assertEqual(self.check(approved, new)[0], 1)
        grafts = self.root / ".git" / "info" / "grafts"
        grafts.parent.mkdir(exist_ok=True)
        grafts.write_text(f"{main} {sibling}\n")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Lib.lean", out)
        grafts.rename(self.root / ".git" / "grafts-elsewhere")
        with mock.patch.dict(os.environ, {"GIT_GRAFT_FILE": str(self.root / ".git" / "grafts-elsewhere")}):
            code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)

    def test_shallow_repository_is_refused(self) -> None:
        approved = self.feature()
        self.on_main({"Other.lean": "def o := 0\n"})
        self.git("checkout", "-q", "-b", "evil", "main")
        sibling = self.commit("revert main", {"Other.lean": None})
        self.git("checkout", "-q", "feature")
        self.git("merge", "-q", "--no-edit", "evil")
        new = self.git("rev-parse", "HEAD")
        self.assertEqual(self.check(approved, new)[0], 1)
        shallow = self.root / ".git" / "elsewhere-shallow"
        shallow.write_text(f"{sibling}\n")
        # A `GIT_SHALLOW_FILE` is ignored, so the true history decides.
        with mock.patch.dict(os.environ, {"GIT_SHALLOW_FILE": str(shallow)}):
            code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        shallow.rename(self.root / ".git" / "shallow")
        code, out = self.check(approved, new)
        self.assertEqual(code, 2, out)
        self.assertIn("shallow", out)

    def test_rename_limit_cannot_hide_a_rename_delete_conflict(self) -> None:
        axiom = "".join(f"theorem t{i} : {i} = {i} := rfl\n" for i in range(40))
        self.on_main({"Axiom.lean": axiom})
        approved = self.feature({"Axiom.lean": None})
        self.on_main({"Axiom.lean": None, "Core/Kept.lean": axiom + "theorem extra : True := trivial\n",
                      "Unrelated.lean": "def u := 0\n"})
        # The restack keeps the renamed file, dropping the PR's deletion.
        new = self.merge_main({"Core/Kept.lean": axiom + "theorem extra : True := trivial\n"})
        self.git("config", "merge.renameLimit", "1")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("Core/Kept.lean", out)

    # The bibliography merges entry by entry, as `scripts/resolve_bib_conflict.py` does.

    def bib_conflict(self) -> str:
        """A PR adding `Kappa2001` approved, and `main` adding `Beta2001` in the same gap."""
        self.on_main({".gitattributes": "CslibFrontier.lean merge=union\nreferences.bib merge=bibkeys\n",
                      "references.bib": bib(entry("Alpha2000"), entry("Zeta2000"))})
        approved = self.feature({"references.bib": bib(entry("Alpha2000"), entry("Kappa2001"),
                                                       entry("Zeta2000"))})
        self.on_main({"references.bib": bib(entry("Alpha2000"), entry("Beta2001"),
                                            entry("Zeta2000"))})
        return approved

    def test_bib_merge_written_by_the_resolver_passes(self) -> None:
        approved = self.bib_conflict()
        resolver = subprocess.run([sys.executable, str(ROOT / "scripts" / "resolve_bib_conflict.py"),
                                   "feature", "main"], cwd=self.root, capture_output=True,
                                  text=True, env=GIT_ENV)
        self.assertEqual(resolver.returncode, 0, resolver.stderr)
        code, out = self.check(approved, resolver.stdout.strip())
        self.assertEqual(code, 0, out)

    def test_bib_merge_dropping_a_pr_entry_is_reported(self) -> None:
        approved = self.bib_conflict()
        new = self.merge_main({"references.bib": bib(entry("Alpha2000"), entry("Beta2001"),
                                                     entry("Zeta2000"))})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("references.bib", out)

    def test_configured_bib_driver_cannot_change_the_replay(self) -> None:
        approved = self.bib_conflict()
        new = self.merge_main({"references.bib": bib(entry("Alpha2000"), entry("Beta2001"),
                                                     entry("Zeta2000"))})
        self.git("config", "merge.bibkeys.driver", "true")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("references.bib", out)

    # `manual/sources.md` merges by entry and line, as `scripts/resolve_sources_conflict.py` does.

    def sources_conflict(self, pr: tuple[str, str], main: tuple[str, str]) -> str:
        """A PR replacing `pr[0]` by `pr[1]` in `manual/sources.md` approved, and `main` then
        replacing `main[0]` by `main[1]`."""
        self.on_main({".gitattributes": "CslibFrontier.lean merge=union\n"
                                        "manual/sources.md merge=sourcesmd\n",
                      "manual/sources.md": SOURCES})
        approved = self.feature({"manual/sources.md": SOURCES.replace(*pr)})
        self.on_main({"manual/sources.md": SOURCES.replace(*main)})
        return approved

    def test_sources_merge_written_by_the_driver_passes(self) -> None:
        approved = self.sources_conflict(("Alpha one.", "Alpha one.\nAdded by the PR."),
                                         ("Alpha two.", "Alpha two, revised on main."))
        self.git("config", "merge.sourcesmd.driver",
                 f"{sys.executable} {ROOT / 'scripts' / 'resolve_sources_conflict.py'} "
                 "--driver %O %A %B")
        new = self.merge_main()
        self.assertEqual(self.git("show", f"{new}:manual/sources.md") + "\n", SOURCES.replace(
            "Alpha one.\nAlpha two.", "Alpha one.\nAdded by the PR.\nAlpha two, revised on main."))
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)

    def test_sources_merge_dropping_a_pr_sentence_is_reported(self) -> None:
        approved = self.sources_conflict(("Alpha one.", "Alpha one.\nAdded by the PR."),
                                         ("Alpha two.", "Alpha two, revised on main."))
        new = self.merge_main({"manual/sources.md": SOURCES.replace(
            "Alpha two.", "Alpha two, revised on main.")})
        self.git("config", "merge.sourcesmd.driver", "true")
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("manual/sources.md", out)

    def test_both_sides_editing_one_sentence_is_reported(self) -> None:
        approved = self.sources_conflict(("Alpha two.", "Alpha two, revised by the PR."),
                                         ("Alpha two.", "Alpha two, revised on main."))
        new = self.merge_main({"manual/sources.md": SOURCES.replace(
            "Alpha two.", "Alpha two, revised by the PR.")})
        code, out = self.check(approved, new)
        self.assertEqual(code, 1, out)
        self.assertIn("manual/sources.md", out)

    def test_partially_overlapping_provenance_insertion_is_reported(self) -> None:
        approved = self.sources_conflict(
            ("Alpha two.", "Alpha two.\n\nRead in the same edition.\nTheorem 1.1 is proved."),
            ("Alpha two.", "Alpha two.\n\nRead in the same edition.\nTheorem 2.2 is proved."))
        for candidate in (
            # Keeping both paragraphs duplicates the shared lead-in.
            "Alpha two.\n\nRead in the same edition.\nTheorem 1.1 is proved.\n\n"
            "Read in the same edition.\nTheorem 2.2 is proved.",
            # Combining them by hand needs delta review rather than carrying approval mechanically.
            "Alpha two.\n\nRead in the same edition.\nTheorem 1.1 is proved.\n"
            "Theorem 2.2 is proved.",
        ):
            with self.subTest(candidate=candidate):
                self.git("checkout", "-q", "feature")
                self.git("reset", "--hard", approved)
                new = self.merge_main({"manual/sources.md": SOURCES.replace("Alpha two.",
                                                                            candidate)})
                code, out = self.check(approved, new)
                self.assertEqual(code, 1, out)
                self.assertIn("manual/sources.md", out)

    # `manual/programs-crypto-and-probability/assumptions.md` and
    # `scripts/reduction_witnesses_baseline.json` merge via their dedicated drivers.

    ASSUMPTIONS_PATH = "manual/programs-crypto-and-probability/assumptions.md"
    WITNESSES_PATH = "scripts/reduction_witnesses_baseline.json"
    ASSUMPTIONS_BASE = (
        "# Assumptions inventory\n\n"
        "Intro line one.\n\n"
        "Intro line two.\n\n"
        "Intro line three.\n\n"
        "## Group\n\n"
        "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
        "|---|---|---|---|---|\n"
        "| `Alpha` | standard | [K1] Def 1 (locator not verified) | — | — |\n"
        "| `Beta` | novel | — | Relates to Alpha. | — |\n"
        "| `Gamma` | standard | [K1] Def 3 | — | — |\n\n"
        "## Other\n\n"
        "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
        "|---|---|---|---|---|\n"
        "| `Omega` | standard | [K1] Def 9 | — | — |\n"
    )

    def test_assumptions_merge_written_by_the_driver_passes(self) -> None:
        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.ASSUMPTIONS_PATH} merge=assumptionsmd\n",
            self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE,
        })
        pr_row = "| `Psi` | standard | [K1] Def 10 | — | — |\n"
        main_row = "| `Zeta` | standard | [K1] Def 11 | — | — |\n"
        approved = self.feature({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE + pr_row})
        self.on_main({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE + main_row})
        self.git("config", "merge.assumptionsmd.driver",
                 f"{sys.executable} {ROOT / 'scripts' / 'resolve_assumptions_conflict.py'} "
                 "--driver %O %A %B")
        new = self.merge_main()
        self.assertEqual(self.git("show", f"{new}:{self.ASSUMPTIONS_PATH}") + "\n",
                         self.ASSUMPTIONS_BASE + pr_row + main_row)
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)

    def test_assumptions_clean_plain_merges_pass_check_restack(self) -> None:
        # Without any local driver configured, plain `git merge` succeeds on disjoint row
        # deletions, new sections/tables, disjoint prose edits, and separator reformatting;
        # `check_restack.py` must accept all of them.
        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.ASSUMPTIONS_PATH} merge=assumptionsmd\n",
            self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE,
        })
        pr_doc = (
            self.ASSUMPTIONS_BASE
            .replace("Intro line one.", "Intro line one revised.")
            .replace("| `Beta` | novel | — | Relates to Alpha. | — |\n", "")
            .replace(
                "## Other\n",
                "## NewSection\n\n"
                "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
                "|---|---|---|---|---|\n"
                "| `Delta` | standard | [K1] Def 4 | — | — |\n\n"
                "## Other\n",
            )
        )
        approved = self.feature({self.ASSUMPTIONS_PATH: pr_doc})
        main_doc = (
            self.ASSUMPTIONS_BASE
            .replace("Intro line three.", "Intro line three revised.")
            .replace("|---|---|---|---|---|\n| `Omega`", "| --- | --- | --- | --- | --- |\n| `Omega`")
            + "| `Zeta` | standard | [K1] Def 11 | — | — |\n"
        )
        self.on_main({self.ASSUMPTIONS_PATH: main_doc})
        # Plain git merge (no local `merge.assumptionsmd.driver` configured).
        new = self.merge_main()
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)

    def test_assumptions_adversarial_restacks_are_rejected(self) -> None:
        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.ASSUMPTIONS_PATH} merge=assumptionsmd\n",
            self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE,
        })
        pr_row = "| `Psi` | standard | [K1] Def 10 | — | — |\n"
        main_row = "| `Zeta` | standard | [K1] Def 11 | — | — |\n"
        approved = self.feature({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE + pr_row})
        self.on_main({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE + main_row})
        honest = self.ASSUMPTIONS_BASE + pr_row + main_row
        self.git("config", "merge.assumptionsmd.driver", "true")
        for label, tampered in (
            ("drop_pr_row", self.ASSUMPTIONS_BASE + main_row),
            ("drop_locator_not_verified", honest.replace(" (locator not verified)", "")),
            ("novel_to_standard", honest.replace("| `Beta` | novel |", "| `Beta` | standard |")),
        ):
            with self.subTest(label=label):
                self.git("checkout", "-q", "feature")
                self.git("reset", "-q", "--hard", approved)
                new = self.merge_main({self.ASSUMPTIONS_PATH: tampered})
                code, out = self.check(approved, new)
                self.assertEqual(code, 1, out)
                self.assertIn(self.ASSUMPTIONS_PATH, out)

        # Duplicate assumption inserted in different tables is rejected even though plain
        # `git merge` merges disjoint tables cleanly.
        self.git("checkout", "-q", "main")
        self.on_main({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE})
        self.git("checkout", "-q", "-b", "feature-dup", "main")
        dup_row = "| `Dup` | standard | [K1] Def 5 | — | — |\n"
        approved_dup = self.commit("add Dup in Group", {
            self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE.replace(
                "| `Gamma` | standard | [K1] Def 3 | — | — |\n",
                "| `Gamma` | standard | [K1] Def 3 | — | — |\n" + dup_row,
            ),
        })
        self.on_main({self.ASSUMPTIONS_PATH: self.ASSUMPTIONS_BASE + dup_row})
        self.git("checkout", "-q", "feature-dup")
        self.git("config", "--unset", "merge.assumptionsmd.driver")
        subprocess.run(["git", "-C", str(self.root), "merge", "-q", "--no-edit", "main"],
                       check=True, capture_output=True, env=GIT_ENV)
        merged_dup = self.git("rev-parse", "HEAD")
        code, out = self.check(approved_dup, merged_dup)
        self.assertEqual(code, 1, out)
        self.assertIn(f"{self.ASSUMPTIONS_PATH}: the replay conflicted here", out)

    def test_witnesses_merge_written_by_the_driver_passes(self) -> None:
        base_json = '{\n "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"}\n}\n'
        pr_json = (
            '{\n'
            ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"},\n'
            ' "Cslib.Crypto.B": {"module": "B.lean", "kind": "gap", "why": "pr"}\n'
            '}\n'
        )
        main_json = (
            '{\n'
            ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"},\n'
            ' "Cslib.Crypto.C": {"module": "C.lean", "kind": "gap", "why": "main"}\n'
            '}\n'
        )
        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.WITNESSES_PATH} merge=witnessesjson\n",
            self.WITNESSES_PATH: base_json,
        })
        approved = self.feature({self.WITNESSES_PATH: pr_json})
        self.on_main({self.WITNESSES_PATH: main_json})
        self.git("config", "merge.witnessesjson.driver",
                 f"{sys.executable} {ROOT / 'scripts' / 'resolve_witnesses_conflict.py'} "
                 "--driver %O %A %B")
        new = self.merge_main()
        merged_data = json.loads(self.git("show", f"{new}:{self.WITNESSES_PATH}"))
        self.assertEqual(set(merged_data), {"Cslib.Crypto.A", "Cslib.Crypto.B", "Cslib.Crypto.C"})
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)

    def test_witnesses_disjoint_deletion_plain_merge_passes_check_restack(self) -> None:
        # Reproduce pruning a stale entry at top while main adds an unrelated entry far below:
        # plain `git merge` exits 0, and `check_restack.py` must accept it.
        entries = {f"Cslib.Crypto.R{i:02d}": {"module": f"M{i:02d}.lean", "kind": "gap", "why": "b"}
                   for i in range(1, 21)}
        def dump(d: dict[str, dict]) -> str:
            lines = [f" {json.dumps(k)}: {json.dumps(d[k])}"
                     for k in sorted(d, key=lambda n: (d[n]["module"], n))]
            return "{\n" + ",\n".join(lines) + "\n}\n"

        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.WITNESSES_PATH} merge=witnessesjson\n",
            self.WITNESSES_PATH: dump(entries),
        })
        pr_entries = {k: v for k, v in entries.items() if k != "Cslib.Crypto.R01"}
        approved = self.feature({self.WITNESSES_PATH: dump(pr_entries)})
        main_entries = {**entries, "Cslib.Crypto.R21": {"module": "M21.lean", "kind": "gap", "why": "m"}}
        self.on_main({self.WITNESSES_PATH: dump(main_entries)})
        new = self.merge_main()
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)

    def test_witnesses_adversarial_restacks_are_rejected(self) -> None:
        base_json = '{\n "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"}\n}\n'
        pr_json = (
            '{\n'
            ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"},\n'
            ' "Cslib.Crypto.B": {"module": "B.lean", "kind": "gap", "why": "pr"}\n'
            '}\n'
        )
        main_json = (
            '{\n'
            ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"},\n'
            ' "Cslib.Crypto.C": {"module": "C.lean", "kind": "gap", "why": "main"}\n'
            '}\n'
        )
        honest_json = (
            '{\n'
            ' "Cslib.Crypto.A": {"module": "A.lean", "kind": "gap", "why": "b"},\n'
            ' "Cslib.Crypto.B": {"module": "B.lean", "kind": "gap", "why": "pr"},\n'
            ' "Cslib.Crypto.C": {"module": "C.lean", "kind": "gap", "why": "main"}\n'
            '}\n'
        )
        self.on_main({
            ".gitattributes": f"CslibFrontier.lean merge=union\n{self.WITNESSES_PATH} merge=witnessesjson\n",
            self.WITNESSES_PATH: base_json,
        })
        approved = self.feature({self.WITNESSES_PATH: pr_json})
        self.on_main({self.WITNESSES_PATH: main_json})
        self.git("config", "merge.witnessesjson.driver", "true")
        for label, tampered in (
            ("drop_pr_entry", main_json),
            ("gap_to_exempt", honest_json.replace('"kind": "gap", "why": "pr"', '"kind": "exempt", "why": "pr"')),
            ("weaken_why", honest_json.replace('"why": "pr"', '"why": ""')),
            ("smuggle_extra_entry", honest_json.replace(
                '"why": "main"}\n',
                '"why": "main"},\n "Cslib.Crypto.Evil": {"module": "E.lean", "kind": "exempt", "why": "sneak"}\n',
            )),
        ):
            with self.subTest(label=label):
                self.git("checkout", "-q", "feature")
                self.git("reset", "-q", "--hard", approved)
                new = self.merge_main({self.WITNESSES_PATH: tampered})
                code, out = self.check(approved, new)
                self.assertEqual(code, 1, out)
                self.assertIn(self.WITNESSES_PATH, out)

    def test_hidden_submodule_pointer_change_is_reported(self) -> None:
        self.git("checkout", "-q", "-b", "feature", "main")
        self.git("update-index", "--add", "--cacheinfo", f"160000,{'1' * 40},sub")
        self.git("commit", "-q", "-m", "add submodule")
        approved = self.git("rev-parse", "HEAD")
        self.git("update-index", "--cacheinfo", f"160000,{'2' * 40},sub")
        self.git("commit", "-q", "-m", "move submodule")
        self.git("config", "diff.ignoreSubmodules", "all")
        code, out = self.check(approved, self.git("rev-parse", "HEAD"))
        self.assertEqual(code, 1, out)
        self.assertIn("sub", out)

    def test_unlanded_lower_branch_needs_approved_base(self) -> None:
        self.git("checkout", "-q", "-b", "lower", "main")
        lower = self.commit("lower", {"Lower.lean": "axiom unreviewed : False\n"})
        self.git("checkout", "-q", "-b", "feature", "lower")
        approved = self.commit("upper", {"B.lean": "def b := 0\n"})
        self.on_main({"Other.lean": "def o := 0\n"})
        new = self.merge_main()
        # Replayed from `main`, the lower branch's unreviewed lines look approved; the base given
        # by the approval exposes them.
        self.assertEqual(self.check(approved, new)[0], 0)
        code, out = self.check(approved, new, "--approved-base", lower)
        self.assertEqual(code, 1, out)
        self.assertIn("Lower.lean", out)

    @mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean", "CslibFrontierResults.lean"))
    def test_resurrecting_an_aggregate_deleted_by_approved_is_reported(self) -> None:
        results_lake = LAKEFILE + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n'
        self.on_main({
            "lakefile.toml": results_lake,
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        approved = self.feature({
            "CslibFrontierResults.lean": None,
            "CslibFrontierResults/R1.lean": None,
        })
        self.on_main({
            "CslibFrontierResults/R2.lean": "def r2 := 2\n",
            "CslibFrontierResults.lean":
                "import CslibFrontierResults.R1\nimport CslibFrontierResults.R2\n",
        })
        # Botched restack resurrects the deleted aggregate and regenerates it via `mk_all`.
        resurrected = self.merge_main({
            "CslibFrontierResults.lean": "import CslibFrontierResults.R2\n",
        })
        code, out = self.check(approved, resurrected)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontierResults.lean", out)
        self.assertIn("the approved change deletes this aggregate", out)
        # Keeping the deletion still reports the modify/delete conflict for review.
        self.git("reset", "-q", "--hard", approved)
        deleted = self.merge_main({"CslibFrontierResults.lean": None})
        code, out = self.check(approved, deleted)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontierResults.lean: the replay conflicted here", out)

    @mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean", "CslibFrontierResults.lean"))
    def test_deleting_an_aggregate_without_main_conflict_passes_unless_resurrected(self) -> None:
        results_lake = LAKEFILE + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n'
        self.on_main({
            "lakefile.toml": results_lake,
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        approved = self.feature({
            "CslibFrontierResults.lean": None,
            "CslibFrontierResults/R1.lean": None,
        })
        self.on_main({"Other.lean": "def o := 0\n"})
        code, out = self.check(approved, self.merge_main())
        self.assertEqual(code, 0, out)
        resurrected = self.commit("resurrect", {
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        code, out = self.check(approved, resurrected)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontierResults.lean", out)

    @mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean", "CslibFrontierResults.lean"))
    def test_keeping_an_aggregate_deleted_by_main_is_reported(self) -> None:
        results_lake = LAKEFILE + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n'
        self.on_main({
            "lakefile.toml": results_lake,
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        approved = self.feature({
            "CslibFrontierResults/R2.lean": "def r2 := 2\n",
            "CslibFrontierResults.lean":
                "import CslibFrontierResults.R1\nimport CslibFrontierResults.R2\n",
        })
        self.on_main({
            "CslibFrontierResults.lean": None,
            "CslibFrontierResults/R1.lean": None,
        })
        kept = self.merge_main({
            "CslibFrontierResults.lean": "import CslibFrontierResults.R2\n",
        })
        code, out = self.check(approved, kept)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontierResults.lean", out)
        self.assertIn("the new base deletes this aggregate", out)

    @mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean", "CslibFrontierResults.lean"))
    def test_dropping_an_approved_new_aggregate_is_reported_while_main_new_aggregate_passes(self) -> None:
        results_lake = LAKEFILE + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n'
        self.on_main({"lakefile.toml": results_lake})
        approved = self.feature({
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        self.on_main({"Other.lean": "def o := 0\n"})
        dropped = self.merge_main({"CslibFrontierResults.lean": None})
        code, out = self.check(approved, dropped)
        self.assertEqual(code, 1, out)
        self.assertIn("CslibFrontierResults.lean", out)
        # Conversely, an aggregate newly created on `main` (absent in base and approved) still
        # accepts canonical `mk_all` regeneration during restack.
        self.git("checkout", "-q", "-b", "feature2", "main^")
        approved2 = self.commit("add R2 before main creates aggregate", {
            "CslibFrontierResults/R2.lean": "def r2 := 2\n",
        })
        self.on_main({
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        self.git("checkout", "-q", "feature2")
        subprocess.run(["git", "-C", str(self.root), "merge", "-q", "--no-commit", "--no-ff",
                        "main"], capture_output=True, env=GIT_ENV)
        ordered = sorted(["CslibFrontierResults.R1", "CslibFrontierResults.R2"], key=import_key)
        self.write({"CslibFrontierResults.lean": "".join(f"import {m}\n" for m in ordered)})
        self.git("add", "-A")
        self.git("commit", "-q", "--no-edit")
        code, out = self.check(approved2, self.git("rev-parse", "HEAD"))
        self.assertEqual(code, 0, out)

    def test_single_file_lean_lib_does_not_make_other_aggregates_underivable(self) -> None:
        single_lake = LAKEFILE + '\n[[lean_lib]]\nname = "SingleHelper"\n'
        self.on_main({
            ".gitattributes": "# no aggregate merge driver\n",
            "lakefile.toml": single_lake,
            "SingleHelper.lean": "def single := 1\n",
        })
        approved = self.feature()
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        new = self.merge_main({"CslibFrontier.lean":
                               aggregate("Ant", "Bee", "Bees", "Cap", "Emu")})
        canonical, wrong, underivable, _ = check_restack.check_aggregates(
            self.root, (self.git("merge-base", "main", approved), self.git("rev-parse", "main"),
                        approved), new, new)
        self.assertEqual(canonical, ["CslibFrontier.lean"])
        self.assertEqual((wrong, underivable), ({}, {}))
        code, out = self.check(approved, new)
        self.assertEqual(code, 0, out)
        self.assertIn("unlike the replay: CslibFrontier.lean", out)
        self.assertNotIn("could not be derived", out)

    @mock.patch.object(check_restack, "AGGREGATES", ("CslibFrontier.lean", "CslibFrontierResults.lean"))
    def test_per_aggregate_root_errors_stay_isolated_while_symlink_ancestors_fail_closed(self) -> None:
        both_lake = LAKEFILE + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n'
        # Missing directory for `CslibFrontierResults` only marks `CslibFrontierResults.lean`.
        head = self.on_main({
            "lakefile.toml": both_lake,
            "CslibFrontierResults.lean": "import CslibFrontierResults.R1\n",
        })
        canonical, wrong, underivable, _ = check_restack.check_aggregates(
            self.root, (head, head, head), head, head)
        self.assertEqual(canonical, ["CslibFrontier.lean"])
        self.assertEqual(wrong, {})
        self.assertIn("CslibFrontierResults.lean", underivable)
        self.assertIn("library root directory `CslibFrontierResults` is missing",
                      underivable["CslibFrontierResults.lean"])
        # Duplicate root for `CslibFrontierResults` also leaves `CslibFrontier.lean` derivable.
        dup_head = self.on_main({
            "lakefile.toml": both_lake + '\n[[lean_lib]]\nname = "CslibFrontierResults"\n',
            "CslibFrontierResults/R1.lean": "def r1 := 1\n",
        })
        canonical, _, underivable, _ = check_restack.check_aggregates(
            self.root, (dup_head, dup_head, dup_head), dup_head, dup_head)
        self.assertEqual(canonical, ["CslibFrontier.lean"])
        self.assertIn("two library roots write `CslibFrontierResults.lean`",
                      underivable["CslibFrontierResults.lean"])
        # A symlinked `srcDir` ancestor could alias another root, so it stays globally underivable.
        link_lake = LAKEFILE + '\n[[lean_lib]]\nname = "Other"\nsrcDir = "alias"\n'
        self.write({"lakefile.toml": link_lake})
        (self.root / "alias").symlink_to(".")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "symlink srcDir")
        sym_head = self.git("rev-parse", "HEAD")
        canonical, _, underivable, _ = check_restack.check_aggregates(
            self.root, (sym_head, sym_head, sym_head), sym_head, sym_head)
        self.assertEqual(canonical, [])
        self.assertIn("`alias` is not a directory", underivable["CslibFrontier.lean"])

    # Errors.

    def test_empty_approved_change_is_an_error(self) -> None:
        self.feature()
        main = self.git("rev-parse", "main")
        code, out = self.check(main, "feature")
        self.assertEqual(code, 2, out)
        self.assertIn("makes no change", out)

    def test_unknown_revision_is_an_error(self) -> None:
        code, out = self.check("0" * 40, "HEAD")
        self.assertEqual(code, 2, out)
        self.assertIn("could not be fetched", out)


class EnvironmentTests(unittest.TestCase):
    def test_history_and_config_redirections_are_removed(self) -> None:
        hostile = {"GIT_TEST_COMMIT_GRAPH": "1", "GIT_TEST_ANYTHING": "x", "GIT_CONFIG": "f",
                   "GIT_SHALLOW_FILE": "s", "GIT_ATTR_SOURCE": "t", "GIT_GRAFT_FILE": "g",
                   "GIT_TERMINAL_PROMPT": "1"}
        with mock.patch.dict(os.environ, hostile):
            env = check_restack.environment()
        self.assertFalse(any(key.startswith("GIT_TEST_") for key in env))
        for key in ("GIT_CONFIG", "GIT_SHALLOW_FILE", "GIT_ATTR_SOURCE"):
            self.assertNotIn(key, env)
        self.assertEqual(env["GIT_GRAFT_FILE"], os.devnull)
        self.assertEqual(env["GIT_NO_REPLACE_OBJECTS"], "1")
        self.assertEqual(env["GIT_TERMINAL_PROMPT"], "0")


class AggregateStyleTests(unittest.TestCase):
    MODULE = (PREAMBLE + "public import X\n").encode()
    PLAIN = b"import X\n"
    CONFLICT = b"<<<<<<< ours\nimport A\n=======\nimport B\n>>>>>>> theirs\n"

    def style(self, base: bytes | None, onto: bytes | None, approved: bytes | None,
              replayed: bytes) -> tuple[bool, bool]:
        return check_restack.aggregate_style((base, onto, approved), replayed)

    def test_agreeing_versions_settle_the_style(self) -> None:
        self.assertEqual(self.style(self.PLAIN, self.PLAIN, self.PLAIN, self.CONFLICT), (False, False))
        self.assertEqual(self.style(None, None, self.MODULE, self.CONFLICT), (True, False))
        self.assertEqual(self.style(None, self.PLAIN, None, self.CONFLICT), (False, False))

    def test_deleted_or_absent_aggregates_are_underivable(self) -> None:
        for versions, fragment in (
                ((self.PLAIN, self.PLAIN, None), "approved change deletes"),
                ((self.PLAIN, None, self.PLAIN), "new base deletes"),
                ((self.PLAIN, None, None), "approved change deletes"),
                ((None, None, None), "none of base, new base and approved head")):
            with self.subTest(versions=versions), \
                 self.assertRaisesRegex(check_restack.Underivable, fragment):
                self.style(*versions, self.PLAIN)

    def test_the_approved_change_switching_the_style_wins(self) -> None:
        self.assertEqual(self.style(self.MODULE, self.MODULE, self.PLAIN, self.MODULE), (False, True))
        self.assertEqual(self.style(self.PLAIN, self.MODULE, self.MODULE, self.CONFLICT), (True, True))

    def test_otherwise_the_replay_decides(self) -> None:
        # Only `main` switches the style, the base is missing, or a version itself has markers.
        for versions in ((self.MODULE, self.PLAIN, self.MODULE), (None, self.PLAIN, self.MODULE),
                         (self.CONFLICT, self.PLAIN, self.PLAIN)):
            with self.subTest(versions=versions):
                self.assertEqual(self.style(*versions, self.PLAIN), (False, False))
                with self.assertRaises(check_restack.Underivable):
                    self.style(*versions, self.CONFLICT)


class AggregateOrderTests(unittest.TestCase):
    def test_order_follows_new_base_unless_approved_switches_it(self) -> None:
        order = check_restack.aggregate_hash_order
        self.assertFalse(order((False, False, False)))
        self.assertTrue(order((False, True, False)))
        self.assertTrue(order((False, False, True)))
        self.assertFalse(order((True, True, False)))
        self.assertFalse(order((None, None, False)))
        self.assertTrue(order((None, True, False)))
        self.assertTrue(order((None, None, None)))


class AggregateListTests(unittest.TestCase):
    def test_fixture_names_are_in_mk_all_order(self) -> None:
        # `aggregate` writes its names in the order given, which the tests pass alphabetically.
        names = ["Ant", "Bee", "Bees", "Cap", "Dart", "Emu"]
        self.assertEqual(sorted(names, key=lambda name: import_key(f"CslibFrontier.{name}")), names)

    def test_listed_aggregates_exist(self) -> None:
        for path in check_restack.AGGREGATES:
            self.assertTrue((ROOT / path).is_file(), path)

    @unittest.skipUnless(shutil.which("git") and (ROOT / ".git").exists(), "needs a git checkout")
    def test_committed_aggregates_are_what_mk_all_writes(self) -> None:
        # Keeps the derivation in step with `scripts/MkAll.lean` and the Lake layout.
        head = check_restack.out(ROOT, "rev-parse", "HEAD")
        canonical, wrong, underivable, switched = check_restack.check_aggregates(
            ROOT, (head, head, head), head, head)
        self.assertEqual(sorted(canonical), sorted(check_restack.AGGREGATES), (wrong, underivable))
        self.assertEqual(switched, {})


if __name__ == "__main__":
    unittest.main()
