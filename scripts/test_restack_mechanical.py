"""Temporary-repository tests for scripts/restack_mechanical.py: a local bare repository stands in
for GitHub, `gh` is stubbed, and the real resolvers and `scripts/check_restack.py` run from the
fixture's `main`."""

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
import reduction_witnesses_format as rwf  # noqa: E402
import restack_mechanical  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]

GIT_ENV = {
    "GIT_AUTHOR_NAME": "Test",
    "GIT_AUTHOR_EMAIL": "test@example.com",
    "GIT_COMMITTER_NAME": "Test",
    "GIT_COMMITTER_EMAIL": "test@example.com",
    "GIT_CONFIG_GLOBAL": os.devnull,
    "GIT_CONFIG_NOSYSTEM": "1",
}

LAKEFILE = 'name = "fixture"\n\n[[lean_lib]]\nname = "CslibFrontier"\n'
PREAMBLE = "module  -- shake: keep-all --deprecated_module: ignore\n\n"
ATTRIBUTES = ("CslibFrontier.lean merge=leanagg\nreferences.bib merge=bibkeys\n"
              "bib/*.bib merge=bibkeys\n"
              "manual/sources.md merge=sourcesmd\n"
              "manual/sources/*.md merge=sourcesmd\n"
              "manual/programs-crypto-and-probability/assumptions.md merge=assumptionsmd\n"
              "scripts/reduction_witnesses_baseline.json merge=witnessesjson\n")
LIB = "namespace Foo\ndef x := 1\nend Foo\n\nnamespace Bar\ndef y := 2\nend Bar\n"
# What the run uses from the fixture's `main`: the check, the resolvers and the modules that they
# import.
SCRIPTS = ("check_restack.py", "restack_mechanical.py", "merge_driver.py", "github_actions.py",
           "assumptions_format.py", "reduction_witnesses_format.py",
           "resolve_bib_conflict.py", "resolve_aggregate_conflict.py", "aggregate_order.py",
           "resolve_sources_conflict.py", "sources_format.py",
           "resolve_assumptions_conflict.py", "resolve_witnesses_conflict.py",
           "check_hygiene.py", "bib_loader.py", "proof_lengths.py", "lean_source.py", "upstream.py",
           "ci/select_checks.py", "ci/select_guide.py")
# `manual/sources.md` before its conversion to one sentence per line.
SOURCES = '# Sources\n\n<a id="alpha"></a>\n## alpha\n\nAlpha one. Alpha two. Alpha three.\n'
ASSUMPTIONS_PATH = restack_mechanical.ASSUMPTIONS
WITNESSES_PATH = restack_mechanical.WITNESSES
ASSUMPTIONS_HEAD = (
    "# Assumptions inventory\n\n## Group\n\n"
    "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
    "|---|---|---|---|---|\n"
)


def assumption_row(name: str, status: str = "standard", source: str = "[K1] Def 1",
                   relation: str = "—", nonvacuity: str = "—") -> str:
    return f"| `{name}` | {status} | {source} | {relation} | {nonvacuity} |"


def assumptions_doc(*rows: str) -> str:
    return ASSUMPTIONS_HEAD + "".join(f"{r}\n" for r in rows)


def witness_entry(module: str, kind: str = "gap", why: str = "tracked in #5293",
                  **extra: object) -> dict:
    return {"module": module, "kind": kind, **extra, "why": why}


def witnesses_doc(entries: dict[str, dict]) -> str:
    return rwf.baseline_text(entries)

def aggregate(*names: str) -> str:
    """`CslibFrontier.lean` importing `CslibFrontier.<name>` for each name, in the order given; as
    in `test_check_restack.py`, the fixture names' alphabetical order is `mk_all`'s hash order."""
    return PREAMBLE + "".join(f"public import CslibFrontier.{name}\n" for name in names)


def modules(*names: str) -> dict[str, str]:
    return {f"CslibFrontier/{name}.lean": f"theorem {name.lower()}_holds : True := trivial\n"
            for name in names}


def entry(key: str, title: str = "T") -> str:
    return f"@article{{{key},\n  author = {{A}},\n  title  = {{{title}}}\n}}"


def bib(*entries: str) -> str:
    return "\n\n".join(entries) + "\n"


@unittest.skipUnless(shutil.which("git"), "git is required")
class RestackMechanicalTests(unittest.TestCase):
    def setUp(self) -> None:
        agg_patch = mock.patch.object(restack_mechanical.cr, "AGGREGATES", ("CslibFrontier.lean",))
        gen_patch = mock.patch.object(
            restack_mechanical,
            "GENERATED",
            restack_mechanical.GENERATED | {"CslibFrontier.lean"},
        )
        agg_patch.start()
        gen_patch.start()
        self.addCleanup(gen_patch.stop)
        self.addCleanup(agg_patch.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name)
        # Inherited Git overrides could redirect config writes outside the fixture.
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        environment = mock.patch.dict(os.environ, {**env, **GIT_ENV}, clear=True)
        environment.start()
        self.addCleanup(environment.stop)
        self.origin = self.tmp / "origin.git"
        self.root = self.tmp / "clone"
        subprocess.run(["git", "init", "-q", "--bare", "-b", "main", str(self.origin)], check=True)
        self.root.mkdir()
        self.git("init", "-q", "-b", "main")
        # Keep auto-maintenance in both repositories from racing fixture cleanup.
        self.git("config", "maintenance.auto", "false")
        self.git("config", "gc.auto", "0")
        self.git("config", "receive.autogc", "false", root=self.origin)
        self.git("remote", "add", "origin", str(self.origin))
        scripts = {f"scripts/{name}": (ROOT / "scripts" / name).read_text() for name in SCRIPTS}
        scripts["scripts/check_restack.py"] = scripts["scripts/check_restack.py"].replace(
            "AGGREGATES: tuple[str, ...] = ()",
            'AGGREGATES: tuple[str, ...] = ("CslibFrontier.lean",)',
        )
        self.commit("base", {"lakefile.toml": LAKEFILE, ".gitattributes": ATTRIBUTES,
                             ".gitignore": ".lake/\n",
                             "CslibFrontier.lean": aggregate("Ant", "Cap", "Emu"),
                             **modules("Ant", "Cap", "Emu"), "Lib.lean": LIB,
                             "references.bib": bib(entry("a"), entry("c"), entry("e")), **scripts})
        self.git("push", "-q", "origin", "main")

    def git(self, *args: str, root: pathlib.Path | None = None) -> str:
        return subprocess.run(["git", "-C", str(root or self.root), *args], capture_output=True,
                              text=True, check=True).stdout.strip()

    def commit(self, message: str, files: dict[str, str | None]) -> str:
        for name, content in files.items():
            path = self.root / name
            if content is None:
                path.unlink()
            else:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(content)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD")

    def feature(self, files: dict[str, str | None] | None = None) -> str:
        """Push a PR branch (number 7) adding `CslibFrontier.Bee`; returns its head."""
        self.git("checkout", "-q", "-b", "feature", "main")
        head = self.commit("feature", files or {
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"), **modules("Bee")})
        self.publish(head)
        return head

    def publish(self, head: str) -> None:
        self.git("push", "-q", "-f", "origin", f"{head}:refs/heads/feature",
                 f"{head}:refs/pull/7/head")

    def on_main(self, files: dict[str, str | None]) -> str:
        self.git("checkout", "-q", "main")
        head = self.commit("main moves", files)
        self.git("push", "-q", "origin", "main")
        return head

    def remote(self, ref: str = "refs/heads/feature") -> str:
        return self.git("rev-parse", ref, root=self.origin)

    def run_script(self, approved: str, *extra: str, head: str | None = None,
                   info_overrides: dict | None = None) -> tuple[int, str]:
        info = {"number": 7, "state": "OPEN", "baseRefName": "main", "headRefName": "feature",
                "headRefOid": head or self.remote(), "isCrossRepository": False,
                **(info_overrides or {})}
        output = io.StringIO()
        with mock.patch.object(restack_mechanical, "pr_info", return_value=info), \
                contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            code = restack_mechanical.main(["7", "--approved-head", approved,
                                            "--repo", str(self.root), *extra])
        return code, output.getvalue()

    def state(self) -> tuple[str, ...]:
        """Everything a run must leave alone: refs, worktrees, HEAD and status of the checkout,
        and the remote's refs."""
        return (self.git("for-each-ref"), self.git("worktree", "list", "--porcelain"),
                self.git("rev-parse", "HEAD"), self.git("status", "--porcelain", "--ignored"),
                self.git("for-each-ref", root=self.origin))

    def aggregate_conflict(self) -> str:
        approved = self.feature()
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees")})
        return approved

    def assert_restacked(self, old: str, code: int, out: str) -> str:
        self.assertEqual(code, 0, out)
        new = self.remote()
        self.assertNotEqual(new, old)
        self.assertEqual(self.git("rev-parse", f"{new}^1", f"{new}^2").split(),
                         [old, self.remote("refs/heads/main")])
        verdict = "Restack check: identical to the approved change"
        self.assertTrue(
            f"restack_mechanical: approval pre-check: {verdict}" in out or
            f"approval pre-check: head exactly matches approved commit {old[:12]}" in out, out)
        self.assertEqual(sum(line.startswith(verdict) for line in out.splitlines()), 1, out)
        self.assertIn(f"python3 scripts/queue_pr.py 7 {new}", out)
        self.assertEqual(self.git("worktree", "list").count("\n"), 0, "a worktree was left behind")
        return new

    # Mechanical restacks.

    def test_aggregate_conflict_is_merged_regenerated_and_pushed(self) -> None:
        approved = self.aggregate_conflict()
        before = self.git("status", "--porcelain", "--ignored"), self.git("rev-parse", "HEAD")
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: CslibFrontier.lean", out)
        self.assertEqual(self.git("show", f"{new}:CslibFrontier.lean"),
                         aggregate("Ant", "Bee", "Bees", "Cap", "Emu").rstrip("\n"))
        self.assertEqual((self.git("status", "--porcelain", "--ignored"),
                          self.git("rev-parse", "HEAD")), before)

    def alphabetical_rollout_base(self) -> None:
        """Set `main` to a pre-#8486 commit without `aggregate_order.py` and with `A`, `C`, `D`, `E`
        in alphabetical order (`mk_all` hash order is `A`, `D`, `C`, `E`)."""
        self.on_main({"scripts/aggregate_order.py": None,
                      "CslibFrontier/Ant.lean": None, "CslibFrontier/Cap.lean": None,
                      "CslibFrontier/Emu.lean": None, **modules("A", "C", "D", "E"),
                      "CslibFrontier.lean": aggregate("A", "C", "D", "E")})

    def rollout_hash_order_on_main(self) -> None:
        self.on_main({"scripts/aggregate_order.py":
                      (ROOT / "scripts" / "aggregate_order.py").read_text(),
                      "CslibFrontier.lean": aggregate("A", "D", "C", "E")})

    def test_alphabetical_pr_adding_module_is_restacked_across_hash_rollout(self) -> None:
        self.alphabetical_rollout_base()
        approved = self.feature({"CslibFrontier.lean": aggregate("A", "B", "C", "D", "E"),
                                 **modules("B")})
        self.rollout_hash_order_on_main()
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: CslibFrontier.lean", out)
        self.assertEqual(self.git("show", f"{new}:CslibFrontier.lean"),
                         aggregate("A", "D", "C", "B", "E").rstrip("\n"))

    def test_alphabetical_pr_without_aggregate_change_crosses_hash_rollout(self) -> None:
        self.alphabetical_rollout_base()
        approved = self.feature({"Lib.lean": LIB.replace("y := 2", "y := 3")})
        self.rollout_hash_order_on_main()
        code, out = self.run_script(approved, "--push", "--allow-clean")
        new = self.assert_restacked(approved, code, out)
        self.assertEqual(self.git("show", f"{new}:CslibFrontier.lean"),
                         aggregate("A", "D", "C", "E").rstrip("\n"))

    def test_bibliography_conflict_is_merged_by_key_and_pushed(self) -> None:
        approved = self.feature({"references.bib": bib(entry("a"), entry("b"), entry("c"),
                                                       entry("e"))})
        resolver = "scripts/resolve_bib_conflict.py"
        code = (self.root / resolver).read_text()
        main_guard = 'if __name__ == "__main__":'
        self.assertIn(main_guard, code)
        code = code.replace(main_guard, "if pathlib.Path.cwd().resolve() != "
                            "pathlib.Path(__file__).resolve().parents[1]:\n"
                            "    raise SystemExit('resolver invoked outside its checkout')\n\n"
                            + main_guard)
        self.on_main({"references.bib": bib(entry("a"), entry("bb"), entry("c"), entry("e")),
                      resolver: code})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: references.bib", out)
        self.assertEqual(self.git("show", f"{new}:references.bib") + "\n",
                         bib(entry("a"), entry("b"), entry("bb"), entry("c"), entry("e")))

    def test_sharded_bib_conflict_is_merged_by_key(self) -> None:
        self.on_main({"bib/crypto.bib": bib(entry("a"), entry("c"), entry("e"))})
        approved = self.feature({"bib/crypto.bib": bib(entry("a"), entry("b"), entry("c"), entry("e"))})
        self.on_main({"bib/crypto.bib": bib(entry("a"), entry("bb"), entry("c"), entry("e"))})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: bib/crypto.bib", out)
        self.assertEqual(self.git("show", f"{new}:bib/crypto.bib") + "\n",
                         bib(entry("a"), entry("b"), entry("bb"), entry("c"), entry("e")))

    def test_sources_conflict_with_the_conversion_is_merged_by_sentence(self) -> None:
        self.on_main({"manual/sources.md": SOURCES})
        approved = self.feature({"manual/sources.md": SOURCES.replace(
            "Alpha two.", "Alpha two. Added by the PR.")})
        self.on_main({"manual/sources.md": SOURCES.replace(". A", ".\nA")})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: manual/sources.md", out)
        self.assertEqual(self.git("show", f"{new}:manual/sources.md") + "\n", SOURCES.replace(
            "Alpha two. Alpha three.", "Alpha two.\nAdded by the PR.\nAlpha three.").replace(
            "Alpha one. ", "Alpha one.\n"))

    def test_sharded_sources_conflict_is_merged_by_sentence(self) -> None:
        self.on_main({"manual/sources/crypto.md": SOURCES})
        approved = self.feature({"manual/sources/crypto.md": SOURCES.replace(
            "Alpha two.", "Alpha two. Added by the PR.")})
        self.on_main({"manual/sources/crypto.md": SOURCES.replace(". A", ".\nA")})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: manual/sources/crypto.md", out)
        self.assertEqual(self.git("show", f"{new}:manual/sources/crypto.md") + "\n", SOURCES.replace(
            "Alpha two. Alpha three.", "Alpha two.\nAdded by the PR.\nAlpha three.").replace(
            "Alpha one. ", "Alpha one.\n"))

    def test_assumptions_conflict_is_merged_and_pushed(self) -> None:
        base_doc = assumptions_doc(assumption_row("Alpha"), assumption_row("Zeta"))
        self.on_main({ASSUMPTIONS_PATH: base_doc})
        pr_row = assumption_row("Beta")
        main_row = assumption_row("Gamma")
        approved = self.feature({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha"), assumption_row("Zeta"), pr_row)})
        resolver = "scripts/resolve_assumptions_conflict.py"
        code_text = (self.root / resolver).read_text()
        main_guard = 'if __name__ == "__main__":'
        self.assertIn(main_guard, code_text)
        code_text = code_text.replace(
            main_guard,
            "if Path.cwd().resolve() != Path(__file__).resolve().parents[1]:\n"
            "    raise SystemExit('resolver invoked outside its checkout')\n\n" + main_guard,
        )
        self.on_main({
            ASSUMPTIONS_PATH: assumptions_doc(assumption_row("Alpha"), assumption_row("Zeta"),
                                              main_row),
            resolver: code_text,
        })
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn(f"in: {ASSUMPTIONS_PATH}", out)
        self.assertEqual(
            self.git("show", f"{new}:{ASSUMPTIONS_PATH}") + "\n",
            assumptions_doc(assumption_row("Alpha"), assumption_row("Zeta"), pr_row, main_row),
        )

    def test_assumptions_one_sided_edit_and_adjacent_append_merges(self) -> None:
        base_doc = assumptions_doc(
            assumption_row("Alpha", source="[K1] Def 1 (locator not verified)"),
        )
        self.on_main({ASSUMPTIONS_PATH: base_doc})
        edited = assumption_row("Alpha", source="[K1] Def 1")
        added = assumption_row("Beta")
        approved = self.feature({ASSUMPTIONS_PATH: assumptions_doc(edited)})
        self.on_main({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha", source="[K1] Def 1 (locator not verified)"), added)})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertEqual(self.git("show", f"{new}:{ASSUMPTIONS_PATH}") + "\n",
                         assumptions_doc(edited, added))

    def test_assumptions_deletion_and_new_section_restack_with_aggregate_conflict(self) -> None:
        base_doc = (
            assumptions_doc(assumption_row("Alpha"), assumption_row("Beta"))
            + "\n## Other\n\n"
            + "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
            + "|---|---|---|---|---|\n"
            + assumption_row("Zeta") + "\n"
        )
        self.on_main({ASSUMPTIONS_PATH: base_doc})
        pr_doc = (
            assumptions_doc(assumption_row("Alpha"))
            + "\n## Programmable\n\n"
            + "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
            + "|---|---|---|---|---|\n"
            + assumption_row("PPRF") + "\n"
            + "\n## Other\n\n"
            + "| Assumption | Status | Source definition | Deviations or relation | Nonvacuity |\n"
            + "|---|---|---|---|---|\n"
            + assumption_row("Zeta") + "\n"
        )
        approved = self.feature({
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"),
            **modules("Bee"),
            ASSUMPTIONS_PATH: pr_doc,
        })
        main_doc = base_doc + assumption_row("Omega") + "\n"
        self.on_main({
            "CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
            **modules("Bees"),
            ASSUMPTIONS_PATH: main_doc,
        })
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertEqual(
            self.git("show", f"{new}:{ASSUMPTIONS_PATH}") + "\n",
            pr_doc + assumption_row("Omega") + "\n",
        )

    def test_witnesses_deletion_restacks_with_unrelated_aggregate_and_baseline_add(self) -> None:
        base_entries = {
            "Cslib.Crypto.R01": witness_entry("CslibFrontier/Crypto/A.lean", why="stale"),
            "Cslib.Crypto.R02": witness_entry("CslibFrontier/Crypto/B.lean", why="keep"),
        }
        self.on_main({WITNESSES_PATH: witnesses_doc(base_entries)})
        approved = self.feature({
            "CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"),
            **modules("Bee"),
            WITNESSES_PATH: witnesses_doc({"Cslib.Crypto.R02": base_entries["Cslib.Crypto.R02"]}),
        })
        self.on_main({
            "CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
            **modules("Bees"),
            WITNESSES_PATH: witnesses_doc({
                **base_entries,
                "Cslib.Crypto.R21": witness_entry("CslibFrontier/Crypto/Z.lean", why="new"),
            }),
        })
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertEqual(
            self.git("show", f"{new}:{WITNESSES_PATH}") + "\n",
            witnesses_doc({
                "Cslib.Crypto.R02": base_entries["Cslib.Crypto.R02"],
                "Cslib.Crypto.R21": witness_entry("CslibFrontier/Crypto/Z.lean", why="new"),
            }),
        )

    def test_witnesses_conflict_is_merged_and_pushed(self) -> None:
        base_entries = {
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean"),
            "Cslib.Crypto.Z": witness_entry("CslibFrontier/Crypto/Z.lean"),
        }
        self.on_main({WITNESSES_PATH: witnesses_doc(base_entries)})
        pr_entry = witness_entry("CslibFrontier/Crypto/M.lean")
        main_entry = witness_entry(
            "CslibFrontier/Crypto/N.lean",
            kind="via_certified_program",
            program="Cslib.Crypto.p",
            certificate="Cslib.Crypto.cert",
            equality="Cslib.Crypto.eq",
            headline="Cslib.Crypto.hl",
            scope="instance",
            consumers={"Cslib.Crypto.c": "concrete", "Cslib.Crypto.hl": "headline"},
        )
        approved = self.feature({WITNESSES_PATH: witnesses_doc({
            **base_entries, "Cslib.Crypto.M": pr_entry,
        })})
        self.on_main({WITNESSES_PATH: witnesses_doc({
            **base_entries, "Cslib.Crypto.N": main_entry,
        })})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn(f"in: {WITNESSES_PATH}", out)
        self.assertEqual(
            self.git("show", f"{new}:{WITNESSES_PATH}") + "\n",
            witnesses_doc({**base_entries, "Cslib.Crypto.M": pr_entry,
                           "Cslib.Crypto.N": main_entry}),
        )

    def test_witnesses_one_sided_edit_and_adjacent_append_merges(self) -> None:
        base_entries = {"Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="old")}
        self.on_main({WITNESSES_PATH: witnesses_doc(base_entries)})
        approved = self.feature({WITNESSES_PATH: witnesses_doc({
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="updated"),
        })})
        self.on_main({WITNESSES_PATH: witnesses_doc({
            **base_entries,
            "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean"),
        })})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertEqual(
            self.git("show", f"{new}:{WITNESSES_PATH}") + "\n",
            witnesses_doc({
                "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="updated"),
                "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean"),
            }),
        )

    def test_dry_run_changes_nothing_but_origin_main(self) -> None:
        approved = self.aggregate_conflict()
        fetch_head = self.root / ".git" / "FETCH_HEAD"
        self.assertFalse(fetch_head.exists())
        before = self.state()
        code, out = self.run_script(approved)
        self.assertEqual(code, 0, out)
        self.assertIn("dry run: nothing pushed", out)
        self.assertIn("Restack check: identical to the approved change", out)
        self.assertIn("python3 scripts/queue_pr.py 7 ", out)
        fetched = f"{self.remote('refs/heads/main')} commit\trefs/remotes/origin/main"
        after = self.state()

        def without_fetch(state: tuple[str, ...]) -> tuple[object, ...]:
            return ([line for line in state[0].splitlines() if line != fetched], *state[1:])

        self.assertEqual(without_fetch(after), without_fetch(before))
        refs = after[0]
        self.assertIn(fetched, refs)
        self.assertFalse(fetch_head.exists())

    def test_already_up_to_date_and_clean_merges_are_left_alone(self) -> None:
        approved = self.feature()
        code, out = self.run_script(approved, "--push")
        self.assertEqual((code, self.remote()), (0, approved), out)
        self.assertIn("already contains origin/main", out)
        self.assertNotRegex(out, r"(?m)^Restack check:")
        self.on_main({"Other.lean": "def o := 0\n"})
        code, out = self.run_script(approved, "--push")
        self.assertEqual((code, self.remote()), (0, approved), out)
        self.assertIn("without conflicts", out)
        code, out = self.run_script(approved, "--push", "--allow-clean")
        self.assert_restacked(approved, code, out)

    def test_approved_upper_layer_restacks_after_lower_layer_lands(self) -> None:
        lower = self.feature({"Lower.lean": "def lower := 1\n"})
        approved = self.commit("upper layer", {"Upper.lean": "def upper := 2\n"})
        self.publish(approved)
        self.on_main({"Lower.lean": "def lower := 1\n"})
        code, out = self.run_script(approved, "--approved-base", lower,
                                    "--allow-clean", "--push")
        self.assert_restacked(approved, code, out)

    # Refusals.

    def test_exact_approved_head_does_not_bypass_unlanded_lower_layer(self) -> None:
        lower = self.feature({"Lower.lean": "def lower := 1\n"})
        approved = self.commit("upper layer", {"Upper.lean": "def upper := 2\n"})
        self.publish(approved)
        self.on_main({"Other.lean": "def other := 3\n"})
        code, out = self.run_script(approved, "--approved-base", lower,
                                    "--allow-clean", "--push")
        self.assertEqual(code, 1, out)
        self.assertEqual(self.remote(), approved)
        self.assertIn("Lower.lean", out)
        self.assertIn("check_restack.py did not pass, so nothing is pushed", out)

    def test_conflict_in_another_path_is_refused(self) -> None:
        approved = self.feature({"CslibFrontier.lean": aggregate("Ant", "Bee", "Cap", "Emu"),
                                 **modules("Bee"), "Lib.lean": LIB.replace("y := 2", "y := 3")})
        self.on_main({"CslibFrontier.lean": aggregate("Ant", "Bees", "Cap", "Emu"),
                      **modules("Bees"), "Lib.lean": LIB.replace("y := 2", "y := 4")})
        self.git("fetch", "-q", "origin")
        before = self.state()
        code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn("outside generated files: Lib.lean", out)
        self.assertEqual(self.state(), before)

    def test_bibliography_entry_changed_on_both_sides_is_refused(self) -> None:
        approved = self.feature({"references.bib": bib(entry("a"), entry("c", "X"), entry("e"))})
        self.on_main({"references.bib": bib(entry("a"), entry("c", "Y"), entry("e"))})
        self.git("fetch", "-q", "origin")
        before = self.state()
        code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn("left conflicts in references.bib", out)
        self.assertEqual(self.state(), before)

    def test_sentence_changed_on_both_sides_is_refused(self) -> None:
        self.on_main({"manual/sources.md": SOURCES.replace(". A", ".\nA")})
        approved = self.feature({"manual/sources.md": SOURCES.replace(". A", ".\nA").replace(
            "Alpha two.", "Alpha 2.")})
        self.on_main({"manual/sources.md": SOURCES.replace(". A", ".\nA").replace(
            "Alpha two.", "Alpha II.")})
        code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn("left conflicts in manual/sources.md", out)

    def test_assumptions_conflicting_edit_delete_vs_edit_and_malformed_are_refused(self) -> None:
        base_doc = assumptions_doc(assumption_row("Alpha"), assumption_row("Beta"))
        # 1. Both sides edit the same row differently.
        self.on_main({ASSUMPTIONS_PATH: base_doc})
        approved = self.feature({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha", nonvacuity="test_pr"), assumption_row("Beta"))})
        self.on_main({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha", nonvacuity="test_main"), assumption_row("Beta"))})
        self.git("fetch", "-q", "origin")
        before = self.state()
        code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {ASSUMPTIONS_PATH}", out)
        self.assertEqual(self.state(), before)

        # 2. One side deletes a row while main modifies that same row (delete-vs-edit).
        self.git("checkout", "-q", "-b", "feature-del", "main")
        approved_del = self.commit("delete row", {
            ASSUMPTIONS_PATH: assumptions_doc(assumption_row("Alpha", nonvacuity="test_main"))})
        self.git("push", "-q", "-f", "origin",
                 f"{approved_del}:refs/heads/feature", f"{approved_del}:refs/pull/7/head")
        self.on_main({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha", nonvacuity="test_main"),
            assumption_row("Beta", nonvacuity="edited_on_main"),
            assumption_row("Gamma"))})
        code, out = self.run_script(approved_del, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {ASSUMPTIONS_PATH}", out)
        self.assertEqual(self.remote(), approved_del)

        # 3. Malformed row (wrong cell count) is refused fail-closed.
        self.git("checkout", "-q", "-b", "feature-bad", "main")
        approved_bad = self.commit("bad row", {
            ASSUMPTIONS_PATH: assumptions_doc(
                assumption_row("Alpha", nonvacuity="test_main"),
                assumption_row("Beta", nonvacuity="edited_on_main"),
                assumption_row("Gamma"), "| `Broken` | standard |")})
        self.git("push", "-q", "-f", "origin",
                 f"{approved_bad}:refs/heads/feature", f"{approved_bad}:refs/pull/7/head")
        self.on_main({ASSUMPTIONS_PATH: assumptions_doc(
            assumption_row("Alpha", nonvacuity="test_main"),
            assumption_row("Beta", nonvacuity="edited_on_main"),
            assumption_row("Gamma"), assumption_row("Delta"))})
        code, out = self.run_script(approved_bad, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {ASSUMPTIONS_PATH}", out)
        self.assertEqual(self.remote(), approved_bad)

    def test_witnesses_conflicting_edit_delete_vs_edit_and_malformed_are_refused(self) -> None:
        base_entries = {
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="base"),
            "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean", why="base"),
        }
        self.on_main({WITNESSES_PATH: witnesses_doc(base_entries)})
        # 1. Both sides edit the same entry differently.
        approved = self.feature({WITNESSES_PATH: witnesses_doc({
            **base_entries,
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="pr"),
        })})
        self.on_main({WITNESSES_PATH: witnesses_doc({
            **base_entries,
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="main"),
        })})
        self.git("fetch", "-q", "origin")
        before = self.state()
        code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {WITNESSES_PATH}", out)
        self.assertEqual(self.state(), before)

        # 2. Deleting an entry while main edits that same entry is refused (delete-vs-edit).
        self.git("checkout", "-q", "-b", "feature-wdel", "main")
        approved_del = self.commit("delete entry", {
            WITNESSES_PATH: witnesses_doc({
                "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="main"),
            })})
        self.git("push", "-q", "-f", "origin",
                 f"{approved_del}:refs/heads/feature", f"{approved_del}:refs/pull/7/head")
        self.on_main({WITNESSES_PATH: witnesses_doc({
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="main"),
            "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean", why="edited"),
            "Cslib.Crypto.C": witness_entry("CslibFrontier/Crypto/C.lean", why="added"),
        })})
        code, out = self.run_script(approved_del, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {WITNESSES_PATH}", out)
        self.assertEqual(self.remote(), approved_del)

        # 3. Malformed JSON / schema is refused fail-closed.
        self.git("checkout", "-q", "-b", "feature-wbad", "main")
        approved_bad = self.commit("bad schema", {
            WITNESSES_PATH: json.dumps({
                "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="main"),
                "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean", why="edited"),
                "Cslib.Crypto.C": witness_entry("CslibFrontier/Crypto/C.lean", why="added"),
                "Cslib.Crypto.Bad": {"module": "M.lean", "kind": "unknown", "why": "x"},
            }) + "\n"})
        self.git("push", "-q", "-f", "origin",
                 f"{approved_bad}:refs/heads/feature", f"{approved_bad}:refs/pull/7/head")
        self.on_main({WITNESSES_PATH: witnesses_doc({
            "Cslib.Crypto.A": witness_entry("CslibFrontier/Crypto/A.lean", why="main"),
            "Cslib.Crypto.B": witness_entry("CslibFrontier/Crypto/B.lean", why="edited"),
            "Cslib.Crypto.C": witness_entry("CslibFrontier/Crypto/C.lean", why="added"),
            "Cslib.Crypto.D": witness_entry("CslibFrontier/Crypto/D.lean", why="added"),
        })})
        code, out = self.run_script(approved_bad, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"left conflicts in {WITNESSES_PATH}", out)
        self.assertEqual(self.remote(), approved_bad)

    def test_branch_moved_during_the_restack_is_not_overwritten(self) -> None:
        approved = self.aggregate_conflict()
        self.git("checkout", "-q", "feature")
        pushed = self.commit("a teammate's push", {"Notes.lean": "-- notes\n"})
        original = restack_mechanical.merge

        def merge_then_push(*args: object) -> str:
            new = original(*args)
            self.git("push", "-q", "origin", f"{pushed}:refs/heads/feature")
            return new

        with mock.patch.object(restack_mechanical, "merge", merge_then_push):
            code, out = self.run_script(approved, "--push")
        self.assertEqual(code, 1, out)
        self.assertIn(f"now points at {pushed[:12]}", out)
        self.assertEqual(self.remote(), pushed)

    def test_head_other_than_the_one_github_reports_is_refused(self) -> None:
        approved = self.aggregate_conflict()
        code, out = self.run_script(approved, "--push", head=self.remote("refs/heads/main"))
        self.assertEqual((code, self.remote()), (1, approved), out)
        self.assertIn("the PR moved during the run", out)

    def test_unapproved_head_is_refused_before_any_merge(self) -> None:
        approved = self.aggregate_conflict()
        self.git("checkout", "-q", "feature")
        changed = self.commit("pushed after the approval", {"Lib.lean": LIB + "-- more\n"})
        self.publish(changed)
        with mock.patch.object(restack_mechanical, "merge") as merge:
            code, out = self.run_script(approved, "--push")
        merge.assert_not_called()
        self.assertEqual((code, self.remote()), (1, changed), out)
        self.assertIn("Restack check: differs from the approved change", out)
        self.assertIn("is not the approved change", out)

    def test_failed_final_check_is_not_pushed(self) -> None:
        approved = self.aggregate_conflict()
        with mock.patch.object(restack_mechanical, "run_check", return_value=1):
            code, out = self.run_script(approved, "--push")
        self.assertEqual((code, self.remote()), (1, approved), out)
        self.assertIn("check_restack.py did not pass, so nothing is pushed", out)

    def test_locally_configured_drivers_are_not_used(self) -> None:
        # `true` would report every merge clean and keep the PR's side.
        self.git("config", "merge.bibkeys.driver", "true")
        self.git("config", "merge.leanagg.driver", "true")
        self.git("config", "merge.assumptionsmd.driver", "true")
        self.git("config", "merge.witnessesjson.driver", "true")
        approved = self.feature({"references.bib": bib(entry("a"), entry("b"), entry("c"),
                                                       entry("e"))})
        self.on_main({"references.bib": bib(entry("a"), entry("bb"), entry("c"), entry("e"))})
        code, out = self.run_script(approved, "--push")
        new = self.assert_restacked(approved, code, out)
        self.assertIn("in: references.bib", out)
        self.assertEqual(self.git("show", f"{new}:references.bib") + "\n",
                         bib(entry("a"), entry("b"), entry("bb"), entry("c"), entry("e")))

    def test_cross_repo_fork_pushes_with_origin_ssh_scheme(self) -> None:
        approved = self.aggregate_conflict()
        self.git("remote", "set-url", "--push", "origin",
                 "git@github.com:cslib-community/cslib-frontier.git")
        fork = {"isCrossRepository": True, "maintainerCanModify": True,
                "headRepositoryOwner": {"login": "alice"}, "headRepository": {"name": "fork"}}
        with mock.patch.object(restack_mechanical, "push") as push:
            code, out = self.run_script(approved, "--push", info_overrides=fork)
        self.assertEqual(code, 0, out)
        push.assert_called_once()
        self.assertEqual(push.call_args.args[1:4],
                         ("git@github.com:alice/fork.git", "feature", approved))


@unittest.skipUnless(shutil.which("git"), "git is required")
class PushTargetTests(unittest.TestCase):
    FORK = {"isCrossRepository": True, "maintainerCanModify": True,
            "headRepositoryOwner": {"login": "alice"}, "headRepository": {"name": "fork"}}

    def setUp(self) -> None:
        agg_patch = mock.patch.object(restack_mechanical.cr, "AGGREGATES", ("CslibFrontier.lean",))
        gen_patch = mock.patch.object(
            restack_mechanical,
            "GENERATED",
            restack_mechanical.GENERATED | {"CslibFrontier.lean"},
        )
        agg_patch.start()
        gen_patch.start()
        self.addCleanup(gen_patch.stop)
        self.addCleanup(agg_patch.stop)
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        environment = mock.patch.dict(os.environ, GIT_ENV)
        environment.start()
        self.addCleanup(environment.stop)
        self.git("init", "-q", "-b", "main")

    def git(self, *args: str) -> None:
        subprocess.run(["git", "-C", str(self.root), *args], capture_output=True, check=True)

    def test_same_repo_returns_origin(self) -> None:
        same = {"isCrossRepository": False}
        self.assertEqual(restack_mechanical.push_target(self.root, same), "origin")
        self.git("remote", "add", "origin", "git@github.com:cslib-community/cslib-frontier.git")
        self.assertEqual(restack_mechanical.push_target(self.root, same), "origin")

    def test_fork_without_maintainer_edits_is_refused(self) -> None:
        base = {k: v for k, v in self.FORK.items() if k != "maintainerCanModify"}
        for info in (base, {**base, "maintainerCanModify": False}):
            with self.subTest(maintainerCanModify=info.get("maintainerCanModify")), \
                    self.assertRaises(restack_mechanical.Refused):
                restack_mechanical.push_target(self.root, info)

    def test_fork_matches_origin_scheme_or_defaults_to_https(self) -> None:
        cases = (
            (None, "https://github.com/alice/fork.git"),
            ("git@github.com:cslib-community/cslib-frontier.git",
             "git@github.com:alice/fork.git"),
            ("ssh://git@github.com/cslib-community/cslib-frontier.git",
             "ssh://git@github.com/alice/fork.git"),
            ("https://github.com/cslib-community/cslib-frontier.git",
             "https://github.com/alice/fork.git"),
            ("git@github.com.example:cslib-community/cslib-frontier.git",
             "https://github.com/alice/fork.git"),
            ("ssh://git@gitlab.example/cslib-community/cslib-frontier.git",
             "https://github.com/alice/fork.git"),
            ("git@custom-alias:cslib-community/cslib-frontier.git",
             "https://github.com/alice/fork.git"),
            ("/tmp/local-origin.git", "https://github.com/alice/fork.git"),
        )
        for origin_url, expected in cases:
            with self.subTest(origin_url=origin_url):
                subprocess.run(["git", "-C", str(self.root), "remote", "remove", "origin"],
                               capture_output=True)
                if origin_url is not None:
                    self.git("remote", "add", "origin", origin_url)
                self.assertEqual(restack_mechanical.push_target(self.root, self.FORK), expected)

    def test_fork_prefers_origin_push_url(self) -> None:
        self.git("remote", "add", "origin",
                 "https://github.com/cslib-community/cslib-frontier.git")
        self.git("remote", "set-url", "--push", "origin",
                 "git@github.com:cslib-community/cslib-frontier.git")
        self.assertEqual(restack_mechanical.push_target(self.root, self.FORK),
                         "git@github.com:alice/fork.git")
        self.git("remote", "set-url", "origin",
                 "git@github.com:cslib-community/cslib-frontier.git")
        self.git("remote", "set-url", "--push", "origin",
                 "https://github.com/cslib-community/cslib-frontier.git")
        self.assertEqual(restack_mechanical.push_target(self.root, self.FORK),
                         "https://github.com/alice/fork.git")


if __name__ == "__main__":
    unittest.main()
