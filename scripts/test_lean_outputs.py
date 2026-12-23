"""Unit tests for scripts/lean_outputs.py."""

from __future__ import annotations

import hashlib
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
import lean_outputs as lo  # noqa: E402
import test_check_cache_restores as cache_tests  # noqa: E402


class ModuleTests(unittest.TestCase):
    def test_module_roles(self) -> None:
        self.assertEqual(lo.module_role("CslibFrontier.Foundations.Data.List.Basic"), "lib")
        self.assertEqual(lo.module_role("CslibFrontierTests.Smoke"), "test")


class ReferenceFormatTests(unittest.TestCase):
    def test_both_ilean_reference_formats(self) -> None:
        info = {"definition": [1, 0, 1, 3], "usages": []}
        legacy = {"references": {json.dumps({"c": {"m": "M", "n": "M.f"}}): info,
                                 json.dumps({"f": {"m": "M", "i": "_uniq.1"}}): info}}
        flat = {"references": [[0, "M", "M.f"], info, [1, "M", "_uniq.1"], info]}
        for ilean in (legacy, flat):
            self.assertEqual(list(lo.constant_references(ilean)), [("M.f", "M", info)])


class OutputCheckTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.reference = pathlib.Path(tmp.name) / "current"
        self.copy = pathlib.Path(tmp.name) / "copy"
        for directory in (self.reference, self.copy):
            self.write(directory, "CslibFrontier/A.ilean", "{}")
            self.write(directory, "CslibFrontier/A.olean", "a")
            self.write(directory, "CslibFrontier/A.c", "ignored")

    @staticmethod
    def write(directory: pathlib.Path, rel: str, text: str) -> None:
        path = directory / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def check(self, build_dir: pathlib.Path, skip: bool = False, current: bool = True) -> str:
        return lo.check_outputs(build_dir, skip, current=lambda: current, reference=self.reference)

    def test_identical_custom_directory_is_checked(self) -> None:
        self.write(self.copy, "CslibFrontier/A.c", "other files do not matter")
        self.assertIn("identical", self.check(self.copy))
        self.assertIn("lake build --no-build", self.check(self.reference))

    def test_stale_custom_directory_is_refused(self) -> None:
        # The current outputs gained a declaration that the copied directory lacks.
        self.write(self.reference, "CslibFrontier/A.olean", "a with a new declaration")
        self.write(self.reference, "CslibFrontier/B.ilean", "{}")
        with self.assertRaises(SystemExit) as error:
            self.check(self.copy)
        self.assertIn("2 file(s)", str(error.exception.code))
        self.assertEqual(lo.output_differences(self.copy, self.reference),
                         ["CslibFrontier/A.olean", "CslibFrontier/B.ilean"])

    def test_stale_default_outputs_are_refused(self) -> None:
        with self.assertRaises(SystemExit):
            self.check(self.reference, current=False)

    def test_missing_output_directory_is_refused_without_lake(self) -> None:
        missing = self.reference.parent / "missing"
        with mock.patch.object(lo.subprocess, "run", side_effect=AssertionError("Lake ran")) as run:
            with self.assertRaises(SystemExit) as error:
                lo.check_outputs(missing, False, reference=missing)
        self.assertIn("build outputs are missing", str(error.exception.code))
        run.assert_not_called()
        self.assertFalse(missing.exists())

    def test_unchecked_missing_directory_does_not_call_lake(self) -> None:
        missing = self.reference.parent / "missing"
        with mock.patch.object(lo.subprocess, "run", side_effect=AssertionError("Lake ran")) as run:
            status = lo.check_outputs(missing, True, reference=missing)
        self.assertIn("not checked", status)
        run.assert_not_called()
        self.assertFalse(missing.exists())

    def test_stale_root_output_is_refused(self) -> None:
        for directory in (self.reference, self.copy):
            self.write(directory, "CslibFrontier.ilean", "root")
        self.write(self.copy, "CslibFrontier.ilean", "stale root")
        self.assertEqual(lo.output_differences(self.copy, self.reference), ["CslibFrontier.ilean"])
        with self.assertRaises(SystemExit):
            self.check(self.copy)

    def test_unchecked_reports_say_so(self) -> None:
        self.write(self.reference, "CslibFrontier/A.olean", "changed")
        self.assertIn("not checked", self.check(self.copy, skip=True))

    def write_ileans(self, modules: dict[str, list[str]]) -> None:
        """Write an `.ilean` file for each module, with the given direct imports."""
        for module, imports in modules.items():
            self.write(self.reference, module.replace(".", "/") + ".ilean", json.dumps(
                {"module": module, "directImports": [[i, False, False, False] for i in imports]}))

    def test_outputs_of_deleted_modules_are_ignored(self) -> None:
        self.write_ileans({"CslibFrontier.A": ["Mathlib.Init"],
                           "CslibFrontier.Deleted": []})
        self.assertEqual(
            list(lo.load_ileans(
                self.reference,
                glob=lambda root: ["CslibFrontier.A"] if root == "CslibFrontier" else [],
            )),
            ["CslibFrontier.A"],
        )

    def test_glob_library_modules_are_read_from_sources(self) -> None:
        self.write_ileans({"CslibFrontier.A": [],
                           "CslibFrontierTests.T": ["CslibFrontier.B"], "CslibFrontier.B": [],
                           "CslibFrontierTests.Stale": []})
        glob = lambda root: {
            "CslibFrontier": ["CslibFrontier.A"],
            "CslibFrontierTests": ["CslibFrontierTests.T"],
        }.get(root, [])
        self.assertEqual(sorted(lo.load_ileans(self.reference, glob=glob)),
                         ["CslibFrontier.A", "CslibFrontier.B", "CslibFrontierTests.T"])
        self.assertEqual(lo.root_modules(glob),
                         ["CslibFrontier.A", "CslibFrontierTests.T"])

    def test_missing_reachable_output_is_refused(self) -> None:
        self.write_ileans({"CslibFrontier.Live": ["CslibFrontier.Missing"]})
        glob = lambda root: ["CslibFrontier.Live"] if root == "CslibFrontier" else []
        with self.assertRaises(SystemExit) as error:
            lo.load_ileans(self.reference, glob=glob)
        self.assertIn("Missing.ilean is missing (imported by CslibFrontier.Live)",
                      str(error.exception.code))

    def test_missing_root_output_is_refused(self) -> None:
        self.write_ileans({"CslibFrontier.A": []})
        glob = lambda root: ["CslibFrontier.MissingRoot"] if root == "CslibFrontier" else []
        with self.assertRaises(SystemExit) as error:
            lo.load_ileans(self.reference, glob=glob)
        self.assertIn("MissingRoot.ilean is missing (a root)", str(error.exception.code))

    def test_library_only_roots_skip_test_outputs_and_glob(self) -> None:
        self.write_ileans({"CslibFrontier.A": []})
        self.write(self.reference, "CslibFrontierTests/T.ilean", "unreadable test ilean")
        self.write(self.copy, "CslibFrontier/A.ilean",
                   (self.reference / "CslibFrontier/A.ilean").read_text())

        def lib_only_glob(root: str) -> list[str]:
            if root == "CslibFrontier":
                return ["CslibFrontier.A"]
            raise AssertionError(root)

        self.assertEqual(
            list(lo.load_ileans(self.reference, glob=lib_only_glob, roots=("CslibFrontier",))),
            ["CslibFrontier.A"])
        with mock.patch.object(lo, "glob_modules", side_effect=lib_only_glob):
            self.assertEqual(lo.output_differences(self.copy, self.reference, ("CslibFrontier",)), [])
            self.assertIn("identical",
                          lo.check_outputs(self.copy, False, current=lambda: True,
                                           reference=self.reference, roots=("CslibFrontier",)))
        with self.assertRaises(SystemExit) as error:
            lo.check_outputs(self.reference, False, current=lambda: False,
                             reference=self.reference, roots=("CslibFrontier",))
        self.assertIn("run `lake build CslibFrontier`", str(error.exception.code))
        self.assertNotIn("CslibFrontierTests", str(error.exception.code))

    def test_iter_ileans_and_definitions_only_trim_usages(self) -> None:
        self.write(self.reference, "CslibFrontier/A.ilean", json.dumps({
            "module": "CslibFrontier.A",
            "directImports": [],
            "references": [
                [0, "CslibFrontier.A", "A.kept"],
                {"definition": [1, 0, 1, 4], "usages": [[2, 0, 2, 4]]},
                [0, "CslibFrontier.A", "A.refOnly"],
                {"definition": None, "usages": [[3, 0, 3, 7]]},
                [1, "CslibFrontier.A", "localVar"],
                {"definition": [4, 0, 4, 8], "usages": []},
            ],
        }))
        self.write(self.reference, "CslibFrontier/B.ilean", json.dumps({
            "module": "CslibFrontier.B",
            "directImports": [],
            "references": {
                json.dumps({"c": {"m": "CslibFrontier.B", "n": "B.kept"}}):
                    {"definition": [1, 0, 1, 4], "usages": [[2, 0, 2, 4]]},
                json.dumps({"c": {"m": "CslibFrontier.B", "n": "B.refOnly"}}):
                    {"definition": None, "usages": [[3, 0, 3, 7]]},
            },
        }))
        ab_glob = lambda root: (
            ["CslibFrontier.A", "CslibFrontier.B"] if root == "CslibFrontier" else []
        )
        streamed = dict(lo.iter_ileans(
            self.reference, glob=ab_glob, roots=("CslibFrontier",), definitions_only=True
        ))
        self.assertEqual(sorted(streamed), ["CslibFrontier.A", "CslibFrontier.B"])
        a_refs = list(lo.constant_references(streamed["CslibFrontier.A"]))
        self.assertEqual(a_refs, [("A.kept", "CslibFrontier.A", {"definition": [1, 0, 1, 4]})])
        b_refs = list(lo.constant_references(streamed["CslibFrontier.B"]))
        self.assertEqual(b_refs, [("B.kept", "CslibFrontier.B", {"definition": [1, 0, 1, 4]})])
        with mock.patch.object(lo, "load_constants", return_value=({}, [])), \
             mock.patch.object(lo, "glob_modules", side_effect=ab_glob):
            lib = lo.Library(self.reference, roots=("CslibFrontier",), exported_only=True)
        self.assertTrue(lib.definitions_only)
        self.assertEqual(
            list(lib.references("CslibFrontier.A", definitions_only=True)),
            [("A.kept", "CslibFrontier.A", {"definition": [1, 0, 1, 4]})],
        )
        with self.assertRaisesRegex(ValueError, "definitions_only=True"):
            list(lib.references("CslibFrontier.A"))


class InventoryTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="audit-inventory-")
        self.addCleanup(tmp.cleanup)
        self.root = pathlib.Path(tmp.name)
        self.build = self.root / ".lake/build/lib/lean"

    def artifacts(self, module: str, split: bool = False, **extra) -> None:
        base = self.build / module.replace(".", "/")
        base.parent.mkdir(parents=True, exist_ok=True)
        parts = ["olean", "olean.server", "olean.private"] if split else ["olean"]
        outputs = {"m": split, "o": ["0" * 16 + "." + ext for ext in parts],
                   "i": "0" * 16 + ".ilean", **extra}
        base.with_suffix(".trace").write_text(json.dumps({"outputs": outputs}))
        for ext in [*parts, "ilean"]:
            pathlib.Path(str(base) + "." + ext).write_text("fixture")

    def test_legacy_and_module_outputs_and_optional_ir(self) -> None:
        for split in (False, True):
            with self.subTest(split=split):
                self.artifacts("Demo", split)
                self.assertTrue(lo.module_outputs_present(self.build, "Demo"))
                trace = self.build / "Demo.trace"
                data = json.loads(trace.read_text())
                del data["outputs"]["m"]  # Lake also infers the format from the OLean parts.
                trace.write_text(json.dumps(data))
                self.assertTrue(lo.module_outputs_present(self.build, "Demo"))
        (self.build / "Demo.olean.private").unlink()
        self.assertFalse(lo.module_outputs_present(self.build, "Demo"))
        self.artifacts("Demo", c="0" * 16 + ".c")
        self.assertFalse(lo.module_outputs_present(self.build, "Demo"))
        ir = self.root / ".lake/build/ir/Demo.c"
        ir.parent.mkdir(parents=True)
        ir.write_text("fixture")
        self.assertTrue(lo.module_outputs_present(self.build, "Demo"))
        # Merge-group build handoffs omit `ir/<mod>.ltar` while keeping its descriptor in `.trace`.
        self.artifacts("Demo", c="0" * 16 + ".c", l="a" * 16 + ".ltar")
        self.assertTrue(lo.module_outputs_present(self.build, "Demo"))
        self.artifacts("Demo", c="0" * 16 + ".c", l="bad.ltar")
        self.assertFalse(lo.module_outputs_present(self.build, "Demo"))

    def test_missing_and_malformed_trace_is_refused(self) -> None:
        self.assertFalse(lo.module_outputs_present(self.build, "Demo"))
        for bad in ({}, {"o": []}, {"o": "not parts", "i": "0" * 16 + ".ilean"},
                    {"m": True, "o": ["0" * 16 + ".olean"], "i": "0" * 16 + ".ilean"},
                    {"o": ["bad.olean"], "i": "0" * 16 + ".ilean"},
                    {"o": ["0" * 16 + ".olean"], "i": "0" * 16 + ".ilean", "unknown": 1}):
            with self.subTest(outputs=bad):
                self.artifacts("Demo")
                (self.build / "Demo.trace").write_text(json.dumps({"outputs": bad}))
                self.assertFalse(lo.module_outputs_present(self.build, "Demo"))
        (self.build / "Demo.trace").write_text("{")
        self.assertFalse(lo.module_outputs_present(self.build, "Demo"))

    def test_current_sources_include_new_imports_and_glob_tests(self) -> None:
        for module in ("Demo", "Demo.Base", "DemoTests.Client"):
            source = self.root / (module.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text("-- fixture\n")
            self.artifacts(module)
        with mock.patch.multiple(lo, ROOT=self.root, ROOTS=("Demo", "DemoTests"),
                                 GLOB_ROOTS=("DemoTests",)):
            self.assertTrue(lo.output_inventory_complete(self.build))
            (self.root / "Demo/New.lean").write_text("-- newly imported source\n")
            self.assertFalse(lo.output_inventory_complete(self.build))
            self.artifacts("Demo.New")
            self.assertTrue(lo.output_inventory_complete(self.build))
            (self.build / "Demo.olean").unlink()
            self.assertFalse(lo.output_inventory_complete(self.build))
            self.artifacts("Demo")
            (self.build / "DemoTests/Client.ilean").unlink()
            self.assertFalse(lo.output_inventory_complete(self.build))

    def test_incomplete_inventory_never_invokes_lake(self) -> None:
        with mock.patch.object(lo, "output_inventory_complete", return_value=False), \
             mock.patch.object(lo.subprocess, "run", side_effect=AssertionError("Lake ran")):
            self.assertFalse(lo.lake_outputs_current())

    def test_default_inventory_covers_results_registry_and_explicit_results_glob(self) -> None:
        modules = ("CslibFrontier.Base", "CslibFrontierTests.Client",
                   "CslibFrontierResults.Registry", "CslibFrontierResults.Entries")
        for module in modules:
            source = self.root / (module.replace(".", "/") + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            source.write_text("-- fixture\n")
            self.artifacts(module)
        with mock.patch.object(lo, "ROOT", self.root):
            self.assertTrue(lo.output_inventory_complete(self.build))
            self.assertTrue(lo.output_inventory_complete(self.build, ("CslibFrontierTests",)))
            self.assertTrue(lo.output_inventory_complete(
                self.build, ("CslibFrontier", "CslibFrontierResults")))
            (self.build / "CslibFrontier/Base.olean").unlink()
            self.assertFalse(lo.output_inventory_complete(self.build, ("CslibFrontierTests",)))
            self.artifacts("CslibFrontier.Base")
            # `CslibFrontierTests/ResultsRegistry.lean` imports `CslibFrontierResults.Registry`,
            # so default and test-only probes require it while library-only probes do not.
            (self.build / "CslibFrontierResults/Registry.olean").unlink()
            self.assertFalse(lo.output_inventory_complete(self.build))
            self.assertFalse(lo.output_inventory_complete(self.build, ("CslibFrontierTests",)))
            self.assertTrue(lo.output_inventory_complete(self.build, ("CslibFrontier",)))
            self.artifacts("CslibFrontierResults.Registry")
            # Unimported result entry modules are not prerequisites of `lake build CslibFrontier
            # CslibFrontierTests`, but are required whenever `CslibFrontierResults` is requested.
            (self.build / "CslibFrontierResults/Entries.olean").unlink()
            self.assertTrue(lo.output_inventory_complete(self.build))
            self.assertFalse(lo.output_inventory_complete(
                self.build, ("CslibFrontier", "CslibFrontierResults")))
            self.artifacts("CslibFrontierResults.Entries")
            (self.root / "CslibFrontierResults/New.lean").write_text("-- newly added result\n")
            self.assertTrue(lo.output_inventory_complete(self.build))
            self.assertFalse(lo.output_inventory_complete(
                self.build, ("CslibFrontier", "CslibFrontierResults")))


class InventoryLakeTests(cache_tests.IsolatedLakeFixture):
    """Exercise the actual preflight against cache entries and a build-local archive."""

    def setUp(self) -> None:
        super().setUp()
        self.write("Demo/Module.lean", "module\npublic def moduleValue : Nat := 2\n")
        self.write("Demo.lean", "import Demo.Base\nimport Demo.Module\n")
        with (self.root / "lakefile.toml").open("a") as config:
            config.write(
                '\n[[lean_lib]]\nname = "DemoResults"\nroots = []\nglobs = ["DemoResults.+"]\n'
            )
        self.write("DemoResults/Registry.lean", "def registryValue : Nat := 4\n")
        self.write("DemoResults/Entries.lean", "import DemoResults.Registry\ndef entryValue : Nat := 5\n")
        self.write("DemoTests/Client.lean", "import Demo.Base\nimport DemoResults.Registry\n"
                   "example : value = 1 := rfl\n")
        result = self.lake("build", "--wfail", "--iofail", "Demo", "DemoResults", "DemoTests")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.build = self.root / ".lake/build/lib/lean"
        patch = mock.patch.multiple(
            lo, ROOT=self.root, ROOTS=("Demo", "DemoTests"),
            GLOB_ROOTS=("DemoTests", "DemoResults"), DEFAULT_BUILD_DIR=self.build,
            ROOT_OUTPUT_DEPENDENCIES={"DemoTests": ("Demo", "DemoResults.Registry")},
        )
        patch.start()
        self.addCleanup(patch.stop)
        self.assertTrue(lo.lake_outputs_current())
        self.addCleanup(self.assert_small_fixture)

    def assert_small_fixture(self) -> None:
        paths = [self.root, pathlib.Path(os.environ["LAKE_CACHE_DIR"])]
        self.assertLess(sum(p.stat().st_size for root in paths for p in root.rglob("*")
                            if p.is_file()), 50 * 1024 * 1024)

    @staticmethod
    def snapshot(root: pathlib.Path) -> dict:
        return {str(p.relative_to(root)): (p.stat().st_mtime_ns,
                hashlib.sha256(p.read_bytes()).hexdigest())
                for p in root.rglob("*") if p.is_file()}

    def assert_refused_without_restore(self, output: pathlib.Path,
                                      roots: tuple[str, ...] | None = None) -> None:
        output.unlink()
        cache = pathlib.Path(os.environ["LAKE_CACHE_DIR"])
        before = self.snapshot(self.root / ".lake/build"), self.snapshot(cache)
        with self.assertRaises(SystemExit) as error:
            lo.check_outputs(self.build, False, reference=self.build,
                             current=lambda: lo.lake_outputs_current(roots))
        self.assertIn("missing or stale", str(error.exception.code))
        self.assertFalse(output.exists())
        self.assertEqual(before, (self.snapshot(self.root / ".lake/build"), self.snapshot(cache)))

    def test_seeded_cache_does_not_supply_missing_imported_output(self) -> None:
        output = self.build / "Demo/Module.olean"
        self.assert_refused_without_restore(output)
        # Control: the unchanged Lake probe really could restore this missing output.
        result = self.lake("build", "--no-build", "Demo")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(output.exists())

    def test_local_archive_does_not_supply_missing_output(self) -> None:
        result = self.lake("build", "+Demo.Module:ltar")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / ".lake/build/ir/Demo/Module.ltar").is_file())
        cache = tempfile.TemporaryDirectory(prefix="audit-archive-cache-")
        self.addCleanup(cache.cleanup)
        with mock.patch.dict(os.environ, {"LAKE_CACHE_DIR": cache.name}):
            output = self.build / "Demo/Module.olean"
            self.assert_refused_without_restore(output)
            result = self.lake("build", "--no-build", "Demo")
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertTrue(output.exists())

    def test_missing_glob_test_is_refused(self) -> None:
        self.assert_refused_without_restore(self.build / "DemoTests/Client.ilean")

    def test_library_only_probe_does_not_require_or_restore_tests(self) -> None:
        omitted = [self.build / p for p in ("DemoTests/Client.ilean", "DemoResults/Registry.olean",
                                            "DemoResults/Entries.olean")]
        for output in omitted:
            output.unlink()
        self.assertTrue(lo.lake_outputs_current(("Demo",)))
        self.assertFalse(any(output.exists() for output in omitted))
        self.assert_refused_without_restore(self.build / "Demo/Module.olean", ("Demo",))

    def test_missing_results_registry_and_explicit_results_glob_modules_are_refused(self) -> None:
        registry = self.build / "DemoResults/Registry.olean"
        self.assert_refused_without_restore(registry)
        result = self.lake("build", "--no-build", "DemoTests")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(registry.exists())
        entries = self.build / "DemoResults/Entries.olean"
        entries.unlink()
        self.assertTrue(lo.lake_outputs_current())
        self.assertFalse(entries.exists())
        result = self.lake("build", "--no-build", "DemoResults")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(entries.exists())
        self.assert_refused_without_restore(entries, ("Demo", "DemoResults"))

    def test_tests_only_probe_covers_both_imported_libraries(self) -> None:
        for path in ("Demo/Base.olean", "DemoResults/Registry.olean"):
            with self.subTest(path=path):
                output = self.build / path
                self.assert_refused_without_restore(output, ("DemoTests",))
                result = self.lake("build", "--no-build", "DemoTests")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertTrue(output.exists())

    def test_newly_added_results_source_is_refused_for_results_root(self) -> None:
        self.write("DemoResults/New.lean", "def newResult : Nat := 6\n")
        cache = pathlib.Path(os.environ["LAKE_CACHE_DIR"])
        before = self.snapshot(self.root / ".lake/build"), self.snapshot(cache)
        self.assertTrue(lo.lake_outputs_current())
        self.assertFalse(lo.lake_outputs_current(("Demo", "DemoResults")))
        self.assertEqual(before, (self.snapshot(self.root / ".lake/build"), self.snapshot(cache)))

    def test_complete_stale_sources_still_fail_lake_freshness(self) -> None:
        self.write("Demo/Base.lean", "def value : Nat := 3\n")
        self.assertTrue(lo.output_inventory_complete(self.build))
        self.assertFalse(lo.lake_outputs_current())


@unittest.skipUnless(shutil.which("lake") and (lo.ROOT / ".lake/packages").is_dir(),
                     "needs Lean and the repository's packages (skipped in Lean-free source-checks)")
class CompiledConstantsTests(unittest.TestCase):
    """Exercise `scripts/LeanOutputs.lean` on split `module` and classic `.olean` outputs."""

    @classmethod
    def setUpClass(cls) -> None:
        tmp = tempfile.TemporaryDirectory(prefix="lean-outputs-constants-")
        cls.addClassCleanup(tmp.cleanup)
        cls.root = pathlib.Path(tmp.name)
        cls.build = cls.root / "build"
        cls.build.mkdir()
        sources = {
            "SplitA": (
                "module\npublic import Init\npublic section\n"
                "@[expose] def ComputableTidilyProbe (n : Nat) : Prop := n = n\n"
                "theorem dupThm (n : Nat) : n = n := rfl\n"
                "@[expose] def dupDef (n : Nat) : Nat := n + 1\n"
                "@[expose] def tidyAlias (n : Nat) : Prop := ComputableTidilyProbe n\n"
                "private theorem hidden (n : Nat) : ComputableTidilyProbe n := rfl\n"
                "end\n"
            ),
            "SplitB": (
                "module\npublic import Init\npublic section\n"
                "theorem dupThm2 (m : Nat) : m = m := rfl\n"
                "@[expose] def dupDef2 (m : Nat) : Nat := m + 1\n"
                "end\n"
            ),
            "ClassicC": (
                "def classicVal : Nat := 7\n"
                "private theorem classicHidden : classicVal = 7 := rfl\n"
            ),
        }
        for mod, text in sources.items():
            src = cls.root / f"{mod}.lean"
            src.write_text(text)
            subprocess.run(["lake", "env", "lean", f"--root={cls.root}", "-o",
                            str(cls.build / f"{mod}.olean"), "-i",
                            str(cls.build / f"{mod}.ilean"), str(src)],
                           cwd=lo.ROOT, check=True, capture_output=True, text=True)
        cls.modules = ["SplitA", "SplitB", "ClassicC"]
        cls.full_constants, cls.full_dups = lo.load_constants(cls.build, cls.modules)

    @unittest.skipUnless((lo.DEFAULT_BUILD_DIR / "CslibFrontier.olean").is_file(), "needs the built library")
    def test_encoder_source_names_match_exports(self) -> None:
        import check_pr_names
        import check_root_namespaces

        module = "CslibFrontier.Logics.FirstOrder.Encoding"
        text = lo.source_path(module).read_text(encoding="utf-8")
        explicit = dict(check_root_namespaces.exported_declarations(text))
        names = check_pr_names.Declarations()
        check_pr_names.parse_source(text, names)
        constants, _ = lo.load_constants(lo.DEFAULT_BUILD_DIR, [module], exported_only=True)
        encoder = "Cslib.Logic.encStructure"
        for name in (encoder, encoder + "Fields", encoder + "_apply"):
            self.assertTrue(names.declared(name), name)
            self.assertIn(name, constants)
        self.assertEqual(explicit[encoder], constants[encoder]["r"][4])

    def test_exported_only_preserves_exported_surface_and_rejects_incomplete_splits(self) -> None:
        self.assertEqual({row["k"] for row in self.full_dups}, {"thm", "def"})
        constants, dups = lo.load_constants(self.build, self.modules, exported_only=True)
        self.assertEqual(dups, [])
        expected_names = {n for n, row in self.full_constants.items() if row["e"]}
        self.assertEqual(set(constants), expected_names)
        self.assertFalse(any("SplitA.0.hidden" in n for n in constants))
        for name in expected_names:
            full_row = self.full_constants[name]
            exp_row = constants[name]
            for key in ("n", "m", "e", "tidy", "tb", "r"):
                self.assertEqual(exp_row[key], full_row[key], (name, key))
            self.assertEqual(exp_row["k"], full_row["e"], name)
        # Missing `.olean.private`, missing `.olean.server`, or missing both must fail closed
        # in both full and `--exported-only` modes.
        for drop in ((".private",), (".server",), (".server", ".private")):
            for flags in ([], ["--exported-only"]):
                with self.subTest(drop=drop, flags=flags), \
                        tempfile.TemporaryDirectory(prefix="lean-outputs-incomplete-") as inc_dir:
                    inc = pathlib.Path(inc_dir)
                    for p in self.build.glob("SplitB.*"):
                        if not any(p.name.endswith(suffix) for suffix in drop):
                            shutil.copy2(p, inc / p.name)
                    proc = subprocess.run(
                        ["lake", "env", "lean", "--run", "scripts/LeanOutputs.lean",
                         *flags, str(inc)],
                        cwd=lo.ROOT, input="SplitB\n", text=True, capture_output=True)
                    self.assertNotEqual(proc.returncode, 0)
                    self.assertIn("incomplete split module outputs", proc.stderr)

    def test_read_module_parts_retains_all_compacted_regions(self) -> None:
        probe = """import LeanOutputs

open CslibFrontierScripts.LeanOutputs

unsafe def checkRegions (splitBase classicBase : System.FilePath) : IO Unit := do
  let (_, _, s1, r1) ← readModuleParts splitBase false
  unless s1 && r1.size == 3 do
    throw <| IO.userError s!"expected 3 regions for full split module, got split={s1} n={r1.size}"
  let (_, _, s2, r2) ← readModuleParts splitBase true
  unless s2 && r2.size == 2 do
    throw <| IO.userError s!"expected 2 regions for exported split, got split={s2} n={r2.size}"
  let (_, _, s3, r3) ← readModuleParts classicBase false
  unless !s3 && r3.size == 1 do
    throw <| IO.userError s!"expected 1 region for full classic, got split={s3} n={r3.size}"
  let (_, _, s4, r4) ← readModuleParts classicBase true
  unless !s4 && r4.size == 1 do
    throw <| IO.userError s!"expected 1 region for exported classic, got split={s4} n={r4.size}"
"""
        with tempfile.TemporaryDirectory(prefix="lean-outputs-regions-") as tmp:
            tdir = pathlib.Path(tmp)
            lean_out = tdir / "LeanOutputs.olean"
            subprocess.run(["lake", "env", "lean", f"--root={lo.ROOT / 'scripts'}",
                            "-o", str(lean_out), "scripts/LeanOutputs.lean"],
                           cwd=lo.ROOT, check=True, capture_output=True, text=True)
            probe_src = tdir / "Probe.lean"
            split_path = str(self.build / "SplitA.olean").replace("\\", "\\\\")
            classic_path = str(self.build / "ClassicC.olean").replace("\\", "\\\\")
            probe_src.write_text(
                probe + f'\n#eval checkRegions "{split_path}" "{classic_path}"\n'
            )
            env = {**os.environ}
            proc = subprocess.run(
                ["lake", "env", "sh", "-c", 'LEAN_PATH="$0:$LEAN_PATH" exec lean "$1"',
                 str(tdir), str(probe_src)],
                cwd=lo.ROOT, env=env, text=True, capture_output=True,
            )
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_invalid_arguments_report_usage(self) -> None:
        for bad in (["--unknown"], ["--no-duplicates"], ["--exported-only", "--exported-only"],
                    ["dir1", "dir2"]):
            proc = subprocess.run(
                ["lake", "env", "lean", "--run", "scripts/LeanOutputs.lean", *bad],
                cwd=lo.ROOT, input="", text=True, capture_output=True)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("usage: LeanOutputs [--exported-only] [<lib-dir>]", proc.stderr)


if __name__ == "__main__":
    unittest.main()
