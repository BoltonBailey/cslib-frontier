"""Regression fixtures for generated API documentation coverage (no Lean build)."""

from contextlib import closing, redirect_stdout
import io
import json
import os
from pathlib import Path
import sqlite3
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

if str(Path(__file__).resolve().parent) not in sys.path:
    sys.path.insert(0, str(Path(__file__).resolve().parent))

import check_docs


class CheckOutputTests(unittest.TestCase):
    # Both names survived in a reused doc-gen4 cache after their sources were removed.
    obsolete_modules = (
        "CslibFrontier.Computability.Circuit.Basic",
        "CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteWord",
    )

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.docs = self.root / "docbuild/.lake/build/doc"
        self.database = self.docs.parent / "api-docs.db"
        root_patch = patch.object(check_docs, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        for module in ("CslibFrontier", "CslibFrontier.Current"):
            self.write(self.root / (module.replace(".", "/") + ".lean"))
            self.write(self.page(module))
            self.write(self.module_data(module), "{}")
        with closing(sqlite3.connect(self.database)) as db, db:
            db.execute("CREATE TABLE modules (name TEXT PRIMARY KEY, source_url TEXT)")
            db.executemany("INSERT INTO modules (name) VALUES (?)",
                           [("CslibFrontier",), ("CslibFrontier.Current",)])
        for name in ("index.html", "search.html", "search.js", "declaration-data.js",
                     "references.html", "references.bib", "find/index.html"):
            self.write(self.docs / name)
        self.index = {"modules": {"CslibFrontier": {}, "CslibFrontier.Current": {}},
                      "declarations": {}}
        for name in ("Cslib.Complexity.CookLevin.SAT_npComplete",
                     "Cslib.Complexity.NP_eq_PCP_log",
                     "Cslib.Crypto.OneWay.exists_pseudorandomFunction"):
            self.index["declarations"][name] = {"docLink": "./CslibFrontier/Current.html#" + name}
        self.write(self.page("CslibFrontier.Current"), "\n".join(
            f'<div id="{name}"></div>' for name in self.index["declarations"]))
        self.published_index = None
        pub_patch = patch.object(
            check_docs, "fetch_published_external_index", side_effect=self.default_published_index
        )
        pub_patch.start()
        self.addCleanup(pub_patch.stop)

    def default_published_index(self):
        if self.published_index is not None:
            return self.published_index
        declarations = dict(self.index.get("declarations", {}))
        for module in self.index.get("modules", {}):
            if module.split(".", 1)[0] in check_docs.LOCAL_DOC_ROOTS:
                continue
            page = self.page(module)
            if page.is_file():
                rel = module.replace(".", "/") + ".html"
                for anchor in check_docs.page_anchors(page):
                    declarations.setdefault(anchor, {"docLink": f"./{rel}#{anchor}"})
        return {
            "modules": dict(self.index.get("modules", {})),
            "declarations": declarations,
        }

    def write(self, path, text=""):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def page(self, module):
        return self.docs / (module.replace(".", "/") + ".html")

    def module_data(self, module):
        return self.docs.parent / "doc-data" / f"declaration-data-{module}.bmp"

    def check(self):
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

    def assert_failure(self, message):
        with self.assertRaises(ValueError) as error:
            self.check()
        self.assertEqual(str(error.exception), message)

    def test_current_modules_and_other_roots_pass(self):
        for name in ("Cslib.Extra", "Mathlib.Extra", "CslibFrontierTests", "ComplexityExtra.Old"):
            self.index["modules"][name] = {}
            self.write(self.page(name))
            self.write(self.module_data(name), "{}")
            with closing(sqlite3.connect(self.database)) as db, db:
                db.execute("INSERT INTO modules (name) VALUES (?)", (name,))
        self.check()

    def test_obsolete_intermediate_data_only(self):
        for name in reversed(self.obsolete_modules):
            self.write(self.module_data(name), "{}")
        self.assert_failure("Obsolete modules in per-module declaration data: "
                            + ", ".join(self.obsolete_modules))
        for name in self.obsolete_modules:
            self.assertEqual(self.module_data(name).read_text(), "{}")

    def test_missing_intermediate_data(self):
        for name in ("CslibFrontier", "CslibFrontier.Current"):
            with self.subTest(module=name):
                self.module_data(name).unlink()
                self.assert_failure("Missing modules in per-module declaration data: " + name)
                self.write(self.module_data(name), "{}")

    def test_obsolete_database_modules_only(self):
        with closing(sqlite3.connect(self.database)) as db, db:
            db.executemany("INSERT INTO modules (name) VALUES (?)",
                           [(name,) for name in reversed(self.obsolete_modules)])
        before = self.database.read_bytes()
        self.assert_failure("Obsolete modules in documentation database: "
                            + ", ".join(self.obsolete_modules))
        self.assertEqual(self.database.read_bytes(), before)

    def test_missing_database_modules(self):
        for name in ("CslibFrontier", "CslibFrontier.Current"):
            with self.subTest(module=name):
                with closing(sqlite3.connect(self.database)) as db, db:
                    db.execute("DELETE FROM modules WHERE name = ?", (name,))
                self.assert_failure("Missing modules in documentation database: " + name)
                with closing(sqlite3.connect(self.database)) as db, db:
                    db.execute("INSERT INTO modules (name) VALUES (?)", (name,))

    def test_missing_database_is_not_created(self):
        self.database.unlink()
        self.assert_failure("Missing documentation database: api-docs.db")
        self.assertFalse(self.database.exists())

    def test_invalid_database_fails(self):
        self.database.write_bytes(b"not a database")
        with self.assertRaises(sqlite3.DatabaseError):
            self.check()

    def artifact_bytes(self):
        return {str(path.relative_to(self.docs.parent)): path.read_bytes()
                for path in self.docs.parent.rglob("*") if path.is_file()}

    def test_wal_database_does_not_create_sidecars(self):
        with closing(sqlite3.connect(self.database)) as db:
            db.execute("PRAGMA journal_mode=WAL")
        self.check()  # Also writes the fixture's assembled index before the snapshot.
        self.assertFalse(self.database.with_name("api-docs.db-wal").exists())
        self.assertFalse(self.database.with_name("api-docs.db-shm").exists())
        before = self.artifact_bytes()
        self.check()
        self.assertEqual(self.artifact_bytes(), before)

    def test_committed_wal_rows_are_checked_without_mutation(self):
        # Keep a connection open so committed changes remain solely in the WAL.
        with closing(sqlite3.connect(self.database)) as db:
            db.execute("PRAGMA journal_mode=WAL")
            db.execute("PRAGMA wal_autocheckpoint=0")
            self.check()
            db.execute("INSERT INTO modules (name) VALUES ('CslibFrontier.Removed')")
            db.commit()
            before = self.artifact_bytes()
            self.assert_failure("Obsolete modules in documentation database: CslibFrontier.Removed")
            self.assertEqual(self.artifact_bytes(), before)
            db.execute("DELETE FROM modules WHERE name IN ('CslibFrontier.Removed', 'CslibFrontier')")
            db.commit()
            before = self.artifact_bytes()
            self.assert_failure("Missing modules in documentation database: CslibFrontier")
            self.assertEqual(self.artifact_bytes(), before)

    def test_config_only_does_not_inspect_output(self):
        with patch.object(check_docs, "check_config") as config, \
                patch.object(check_docs, "check_output") as output, \
                patch("sys.argv", ["check_docs.py", "--config-only"]), \
                redirect_stdout(io.StringIO()):
            check_docs.main()
        config.assert_called_once_with()
        output.assert_not_called()

    def test_obsolete_index_only(self):
        for name in reversed(self.obsolete_modules):
            self.index["modules"][name] = {}
        self.assert_failure("Obsolete modules in search index: " + ", ".join(self.obsolete_modules))

    def test_obsolete_pages_only(self):
        for name in reversed(self.obsolete_modules):
            self.write(self.page(name))
        self.assert_failure("Obsolete module pages: " + ", ".join(self.obsolete_modules))
        for name in self.obsolete_modules:
            self.assertTrue(self.page(name).is_file())

    def test_obsolete_index_and_page(self):
        name = self.obsolete_modules[0]
        self.index["modules"][name] = {}
        self.write(self.page(name))
        self.assert_failure("Obsolete modules in search index: " + name)
        del self.index["modules"][name]
        self.assert_failure("Obsolete module pages: " + name)

    def test_missing_current_module(self):
        del self.index["modules"]["CslibFrontier.Current"]
        self.assert_failure("Missing module in search index: CslibFrontier.Current")

    def test_missing_current_page(self):
        self.page("CslibFrontier.Current").unlink()
        self.assert_failure("Missing module page: CslibFrontier.Current")

    def test_missing_root_module(self):
        del self.index["modules"]["CslibFrontier"]
        self.assert_failure("Missing module in search index: CslibFrontier")

    def test_missing_root_page(self):
        self.page("CslibFrontier").unlink()
        self.assert_failure("Missing module page: CslibFrontier")

    def test_missing_theorem_anchor(self):
        self.write(self.page("CslibFrontier.Current"))
        self.assert_failure("Missing theorem anchor: Cslib.Complexity.CookLevin.SAT_npComplete")

    def test_broken_internal_link_in_complexity_page_fails(self):
        self.write(self.page("CslibFrontier"), '<a href="./Missing/Page.html">bad</a>')
        self.assert_failure("Broken internal link in CslibFrontier.html: Missing/Page.html")

    def test_broken_internal_link_in_navbar_fails(self):
        self.write(self.docs / "navbar.html", '<div class="nav_link"><a href="./Lean/Gone.html">Gone</a></div>')
        self.assert_failure("Broken internal link in navbar.html: Lean/Gone.html")

    def test_broken_internal_link_in_retained_dependency_page_fails(self):
        self.index["modules"]["Std.Linked"] = {"importedBy": ["CslibFrontier.Current"], "url": "./Std/Linked.html"}
        self.write(self.page("Std.Linked"), '<a href="./LinkedElsewhere.html">bad</a>')
        self.assert_failure("Broken internal link in Std/Linked.html: Std/LinkedElsewhere.html")

    def test_outside_root_link_fails_even_when_sibling_file_exists(self):
        self.write(self.docs.parent / "outside.html", "<div>sibling outside docs root</div>")
        self.write(self.page("CslibFrontier"), '<a href="../outside.html">escape</a>')
        self.assert_failure("Broken internal link in CslibFrontier.html: ../outside.html")
        self.write(self.page("CslibFrontier"), '<a href="/outside.html">root-escape</a>')
        self.assert_failure("Broken internal link in CslibFrontier.html: /outside.html")

    def test_protocol_relative_external_link_passes(self):
        self.write(
            self.page("CslibFrontier"),
            '<a href="//example.org/documentation.html">protocol-relative</a>',
        )
        self.check()

    def test_html_escaped_numeric_entity_in_href_path_resolves(self):
        self.write(self.docs / "A'B.html", "<div>target</div>")
        self.write(
            self.page("CslibFrontier"),
            '<a href="./A&#39;B.html#frag">entity-link</a>',
        )
        self.check()

    def test_trim_externalizes_dependencies_and_filters_index(self):
        self.index["modules"]["Init.Prelude"] = {"importedBy": ["CslibFrontier.Current"], "url": "./Init/Prelude.html"}
        self.index["modules"]["Lean"] = {"importedBy": [], "url": "./Lean.html"}
        self.index["modules"]["Std.Linked"] = {"importedBy": [], "url": "./Std/Linked.html"}
        self.index["modules"]["Std.LinkedElsewhere"] = {"importedBy": [], "url": "./Std/LinkedElsewhere.html"}
        self.index["modules"]["Std.FromCslib"] = {"importedBy": [], "url": "./Std/FromCslib.html"}
        self.index["modules"]["Mathlib.Data.List"] = {"importedBy": ["CslibFrontier.Current"], "url": "./Mathlib/Data/List.html"}
        self.index["modules"]["Lake.Unused"] = {"importedBy": [], "url": "./Lake/Unused.html"}
        self.index["modules"]["Lean.Unused"] = {"importedBy": ["Lake.Unused", "Lean"], "url": "./Lean/Unused.html"}
        self.index["modules"]["Cslib.Base"] = {"importedBy": ["CslibFrontier.Current"], "url": "./Cslib/Base.html"}
        self.index["declarations"]["Nat"] = {"docLink": "./Init/Prelude.html#Nat", "kind": "inductive"}
        self.index["declarations"]["List.map"] = {"docLink": "./Mathlib/Data/List.html#List.map", "kind": "def"}
        self.index["declarations"]["Cslib.Base.foo"] = {"docLink": "./Cslib/Base.html#Cslib.Base.foo", "kind": "def"}
        self.index["instances"] = {
            "Inhabited": ["Nat", "Cslib.Base.foo"],
            "UnusedClass": ["Nat"],
        }
        self.index["instancesFor"] = {
            "Unit": ["Cslib.Base.foo"],
            "Nat": ["Nat"],
        }
        for mod in ("Std.LinkedElsewhere", "Std.FromCslib", "Lake.Unused", "Lean.Unused"):
            self.write(self.page(mod), f'<div id="{mod}">core</div>')
        self.write(
            self.page("Init.Prelude"),
            '<div id="Nat"></div><code>import <a href=".././Lean.html">Lean</a></code>',
        )
        self.write(
            self.page("Lean"),
            '<div class="imports"><details><summary>Imports</summary><ul>'
            '<li><a href="./Init/Prelude.html">Init.Prelude</a></li>'
            '<li><a href="./Lean/Unused.html">Lean.Unused</a></li>'
            '</ul></details></div><main></main>',
        )
        self.write(
            self.page("Std.Linked"),
            '<div id="Std.Linked"></div><a href="./LinkedElsewhere.html#Std.LinkedElsewhere">transitive core</a>',
        )
        self.write(
            self.page("Mathlib.Data.List"),
            '<div id="List.map"></div>',
        )
        self.write(
            self.page("Cslib.Base"),
            '<code><a href=".././Std/FromCslib.html">Std/FromCslib.lean</a></code> '
            '<code><a href=".././Cslib/Unimported.html">Cslib/Unimported.lean</a></code>',
        )
        self.write(
            self.page("CslibFrontier"),
            '<a href="./Std/Linked.html#Std.Linked">linked core</a> '
            '<a href="./Mathlib/Data/List.html#List.map">mathlib decl</a> '
            '<a href="./Init/Prelude.html#Eq.rec">kernel recursor</a>',
        )
        self.write(
            self.docs / "navbar.html",
            '<div class="nav_link"><a href="./">index</a></div>'
            '<details class="nav_sect" data-path="./CslibFrontier.html"><summary>CslibFrontier (<a href="./CslibFrontier.html">file</a>)</summary>'
            '<div class="nav_link"><a href="./CslibFrontier/Current.html">Current</a></div></details>'
            '<details class="nav_sect" data-path="./Init.html"><summary>Init</summary>'
            '<div class="nav_link"><a href="./Init/Prelude.html">Prelude</a></div></details>'
            '<details class="nav_sect" data-path="./Lake.html"><summary>Lake (<a href="./Lake/Unused.html">file</a>)</summary>'
            '<div class="nav_link"><a href="./Lake/Unused.html">Unused</a></div></details>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

        for ext_mod in ("Init.Prelude", "Lean", "Std.Linked", "Std.LinkedElsewhere",
                        "Std.FromCslib", "Mathlib.Data.List", "Lake.Unused", "Lean.Unused"):
            self.assertFalse(self.page(ext_mod).exists(), ext_mod)
        self.assertTrue(self.page("CslibFrontier").is_file())
        self.assertTrue(self.page("Cslib.Base").is_file())
        self.assertEqual(
            self.page("Cslib.Base").read_text(),
            f'<code><a href="{check_docs.MATHLIB_DOCS_URL}Std/FromCslib.html">Std/FromCslib.lean</a></code> '
            '<code>Cslib/Unimported.lean</code>',
        )
        self.assertEqual(
            self.page("CslibFrontier").read_text(),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Std/Linked.html#Std.Linked">linked core</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html#List.map">mathlib decl</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Eq.rec">kernel recursor</a>',
        )
        trimmed = json.loads((self.docs / "declarations/declaration-data.bmp").read_text())
        self.assertEqual(set(trimmed["modules"]), {"CslibFrontier", "CslibFrontier.Current", "Cslib.Base"})
        self.assertNotIn("Nat", trimmed["declarations"])
        self.assertNotIn("List.map", trimmed["declarations"])
        self.assertIn("Cslib.Base.foo", trimmed["declarations"])
        self.assertEqual(trimmed["instances"], {"Inhabited": ["Cslib.Base.foo"]})
        self.assertEqual(trimmed["instancesFor"], {"Unit": ["Cslib.Base.foo"]})
        navbar = (self.docs / "navbar.html").read_text()
        self.assertNotIn("Init/Prelude.html", navbar)
        self.assertNotIn("Lake/Unused.html", navbar)
        self.assertIn("CslibFrontier/Current.html", navbar)

        # Repeated trimming on an already-trimmed tree is idempotent.
        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

    def test_trim_rejects_broken_dependency_page_or_anchor(self):
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        self.write(self.page("CslibFrontier"), '<a href="./Init/Missing.html">unindexed page</a>')
        with self.assertRaises(ValueError) as error:
            check_docs.trim_output()
        self.assertEqual(
            str(error.exception),
            "Broken dependency link in CslibFrontier.html: Init/Missing.html",
        )

        self.index["modules"]["Mathlib.Data.List"] = {
            "importedBy": ["CslibFrontier.Current"], "url": "./Mathlib/Data/List.html",
        }
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        self.write(self.page("CslibFrontier"), '<a href="./Mathlib/Data/List.html#List.map">missing page</a>')
        with self.assertRaises(ValueError) as error:
            check_docs.trim_output()
        self.assertEqual(
            str(error.exception),
            "Broken dependency link in CslibFrontier.html: Mathlib/Data/List.html",
        )

        self.write(self.page("Mathlib.Data.List"), '<div id="List.filter"></div>')
        self.write(self.page("CslibFrontier"), '<a href="./Mathlib/Data/List.html#List.renamed">missing anchor</a>')
        with self.assertRaises(ValueError) as error:
            check_docs.trim_output()
        self.assertEqual(
            str(error.exception),
            "Broken dependency anchor in CslibFrontier.html: Mathlib/Data/List.html#List.renamed",
        )

    def test_check_output_rejects_broken_external_dependency_link_or_anchor(self):
        (self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE).write_text(json.dumps({
            "source": "published",
            "pages": ["Mathlib/Data/List.html"],
            "anchors": {"Mathlib/Data/List.html": ["List.map"]},
        }))
        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Gone.html">gone</a>',
        )
        self.assert_failure("Broken external dependency link in CslibFrontier.html: Mathlib/Gone.html")

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}CslibFrontier/Current.html">local as mathlib</a>',
        )
        self.assert_failure(
            "Broken external dependency link in CslibFrontier.html: CslibFrontier/Current.html"
        )

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html#List.renamed">renamed</a>',
        )
        self.assert_failure(
            "Broken external dependency anchor in CslibFrontier.html: Mathlib/Data/List.html#List.renamed"
        )

    def test_legacy_local_only_external_targets_manifest_is_upgraded_or_rejected(self):
        legacy_manifest = self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE
        legacy_manifest.write_text(json.dumps({
            "pages": [
                "Mathlib/LinearAlgebra/Matrix/Defs.html",
                "Mathlib/Tactic/TautoSet.html",
            ],
            "anchors": {
                "Mathlib/LinearAlgebra/Matrix/Defs.html": ["Matrix.ofArray"],
                "Mathlib/Tactic/TautoSet.html": ["Mathlib.Tactic.TautoSet.specialize_all"],
            },
        }))
        self.published_index = {
            "modules": {
                "Mathlib.LinearAlgebra.Matrix.Defs": {},
                "Mathlib.LinearAlgebra.Matrix.Array": {},
                "Mathlib.Tactic.TautoSet": {},
            },
            "declarations": {
                "Matrix.ofArray": {
                    "docLink": "./Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray",
                },
            },
        }
        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray">ofArray</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all">specialize_all</a>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        # Running check_output directly on an old-trimmed tree does not trust the legacy manifest.
        with patch.object(
            check_docs, "fetch_published_external_index", wraps=self.default_published_index
        ) as fetch_mock:
            self.assert_failure(
                "Broken external dependency anchor in CslibFrontier.html: "
                "Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray"
            )
            self.assertEqual(fetch_mock.call_count, 1)

        # Running trim_output then check_output on an old-trimmed tree fetches the published
        # index, remaps/repairs the links, and upgrades the manifest to source="published".
        with patch.object(
            check_docs, "fetch_published_external_index", wraps=self.default_published_index
        ) as fetch_mock:
            check_docs.trim_output()
            with redirect_stdout(io.StringIO()):
                check_docs.check_output()
            self.assertEqual(fetch_mock.call_count, 1)

        upgraded = json.loads(legacy_manifest.read_text())
        self.assertEqual(upgraded.get("source"), "published")
        self.assertEqual(
            self.page("CslibFrontier").read_text(),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray">ofArray</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html">specialize_all</a>',
        )

    def test_trim_redirects_omitted_recursors_to_the_documented_type(self):
        self.index["modules"]["Init.Core"] = {}
        self.index["modules"]["Init.Prelude"] = {}
        self.index["declarations"]["Sum"] = {
            "docLink": "./Init/Core.html#Sum", "kind": "inductive",
        }
        self.index["declarations"]["Prod"] = {
            "docLink": "./Init/Core.html#Prod", "kind": "structure",
        }
        self.index["declarations"]["List"] = {
            "docLink": "./Init/Prelude.html#List", "kind": "inductive",
        }
        self.write(self.page("Init.Core"), '<div id="Sum"></div><div id="Prod"></div>')
        self.write(self.page("Init.Prelude"), '<div id="List"></div>')
        prefixes = ("./", check_docs.API_DOCS_URL, check_docs.MATHLIB_DOCS_URL)
        suffixes = ("rec", "recOn", "casesOn", "brecOn", "below", "ndrec", "noConfusion")
        links = [f'<a href="{prefix}Init/Core.html#{name}.{suffix}">{name}.{suffix}</a>'
                 for prefix in prefixes for name in ("Sum", "Prod") for suffix in suffixes]
        links.append('<a href="./Init/Prelude.html#List.casesOn">List.casesOn</a>')
        self.write(self.page("CslibFrontier"), "\n".join(links))
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()
        expected = [
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Core.html#{name}">{name}.{suffix}</a>'
            for _ in prefixes for name in ("Sum", "Prod") for suffix in suffixes
        ]
        expected.append(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#List">List.casesOn</a>'
        )
        expected_text = "\n".join(expected)
        self.assertEqual(self.page("CslibFrontier").read_text(), expected_text)
        check_docs.trim_output()
        self.assertEqual(self.page("CslibFrontier").read_text(), expected_text)

    def test_trim_recursor_fallback_rejects_unproved_targets(self):
        for module in ("Init.Core", "Init.Other"):
            self.index["modules"][module] = {}
            self.write(self.page(module), '<div id="Sum"></div><div id="ordinary"></div>')
        self.index["declarations"]["Sum"] = {
            "docLink": "./Init/Core.html#Sum", "kind": "inductive",
        }
        self.index["declarations"]["ordinary"] = {
            "docLink": "./Init/Core.html#ordinary", "kind": "def",
        }
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        for target in ("Init/Core.html#Missing.rec", "Init/Core.html#Missing.casesOn",
                       "Init/Core.html#ordinary.rec", "Init/Core.html#ordinary.casesOn",
                       "Init/Core.html#Sum.missing", "Init/Other.html#Sum.rec",
                       "Init/Other.html#Sum.casesOn"):
            with self.subTest(target=target):
                self.write(self.page("CslibFrontier"), f'<a href="./{target}">bad</a>')
                with self.assertRaisesRegex(ValueError, "Broken dependency anchor"):
                    check_docs.trim_output()

    def test_trim_preserves_a_documented_recursor_anchor(self):
        self.index["modules"]["Init.Core"] = {}
        self.index["declarations"]["Sum"] = {
            "docLink": "./Init/Core.html#Sum", "kind": "inductive",
        }
        self.write(self.page("Init.Core"), '<div id="Sum"></div><div id="Sum.rec"></div>')
        self.write(self.page("CslibFrontier"), '<a href="./Init/Core.html#Sum.rec">rec</a>')
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        check_docs.trim_output()
        self.assertEqual(self.page("CslibFrontier").read_text(),
                         f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Core.html#Sum.rec">rec</a>')

    def test_trim_remaps_moved_and_falls_back_for_omitted_published_declarations(self):
        self.index["modules"]["Mathlib.LinearAlgebra.Matrix.Defs"] = {
            "importedBy": ["CslibFrontier.Current"],
            "url": "./Mathlib/LinearAlgebra/Matrix/Defs.html",
        }
        self.index["modules"]["Mathlib.Tactic.TautoSet"] = {
            "importedBy": ["CslibFrontier.Current"],
            "url": "./Mathlib/Tactic/TautoSet.html",
        }
        self.index["declarations"]["Matrix.ofArray"] = {
            "docLink": "./Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray",
            "kind": "def",
        }
        self.index["declarations"]["Mathlib.Tactic.TautoSet.specialize_all"] = {
            "docLink": "./Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all",
            "kind": "def",
        }
        self.write(
            self.page("Mathlib.LinearAlgebra.Matrix.Defs"),
            '<div id="Matrix.ofArray"></div>',
        )
        self.write(
            self.page("Mathlib.Tactic.TautoSet"),
            '<div id="Mathlib.Tactic.TautoSet.specialize_all"></div>',
        )
        self.published_index = {
            "modules": {
                "Mathlib.LinearAlgebra.Matrix.Defs": {},
                "Mathlib.LinearAlgebra.Matrix.Array": {},
                "Mathlib.Tactic.TautoSet": {},
            },
            "declarations": {
                "Matrix.ofArray": {
                    "docLink": "./Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray",
                },
            },
        }
        self.write(
            self.page("CslibFrontier"),
            '<a href="./Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray">ofArray</a> '
            '<a href="./Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all">specialize_all</a>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

        self.assertEqual(
            self.page("CslibFrontier").read_text(),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray">ofArray</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html">specialize_all</a>',
        )

    def test_check_output_rejects_local_only_or_unremapped_published_anchor(self):
        self.index["modules"]["Mathlib.LinearAlgebra.Matrix.Defs"] = {}
        self.index["modules"]["Mathlib.Tactic.TautoSet"] = {}
        self.write(
            self.page("Mathlib.LinearAlgebra.Matrix.Defs"),
            '<div id="Matrix.ofArray"></div>',
        )
        self.write(
            self.page("Mathlib.Tactic.TautoSet"),
            '<div id="Mathlib.Tactic.TautoSet.specialize_all"></div>',
        )
        self.write(self.module_data("Mathlib.LinearAlgebra.Matrix.Defs"), "{}")
        self.write(self.module_data("Mathlib.Tactic.TautoSet"), "{}")
        self.published_index = {
            "modules": {
                "Mathlib.LinearAlgebra.Matrix.Defs": {},
                "Mathlib.LinearAlgebra.Matrix.Array": {},
                "Mathlib.Tactic.TautoSet": {},
            },
            "declarations": {
                "Matrix.ofArray": {
                    "docLink": "./Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray",
                },
            },
        }
        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray">stale moved</a>',
        )
        self.assert_failure(
            "Broken external dependency anchor in CslibFrontier.html: "
            "Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray"
        )

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all">omitted</a>',
        )
        self.assert_failure(
            "Broken external dependency anchor in CslibFrontier.html: "
            "Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all"
        )

    def test_url_query_preservation_and_api_docs_dependency_normalization(self):
        self.index["modules"]["Mathlib.Data.List"] = {
            "importedBy": ["CslibFrontier.Current"], "url": "./Mathlib/Data/List.html",
        }
        self.index["declarations"]["List.map"] = {
            "docLink": "./Mathlib/Data/List.html#List.map", "kind": "def",
        }
        self.write(self.page("Mathlib.Data.List"), '<div id="List.map"></div>')
        self.write(
            self.page("CslibFrontier"),
            '<a href="./Mathlib/Data/List.html?foo=1#List.map">rel query</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html?bar=2#List.map">abs mathlib query</a> '
            f'<a href="{check_docs.API_DOCS_URL}Mathlib/Data/List.html?baz=3#List.map">api docs dep</a>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

        self.assertEqual(
            self.page("CslibFrontier").read_text(),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html?foo=1#List.map">rel query</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html?bar=2#List.map">abs mathlib query</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html?baz=3#List.map">api docs dep</a>',
        )

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.API_DOCS_URL}Mathlib/Data/List.html">unrewritten api docs dep</a>',
        )
        self.assert_failure("Broken internal link in CslibFrontier.html: Mathlib/Data/List.html")

    def test_trim_resolves_unimported_published_mathlib_module_and_anchor_links(self):
        measure = "CslibFrontier.Foundations.Analysis.LaplaceTransform.Measure"
        self.write(self.root / (measure.replace(".", "/") + ".lean"))
        self.write(self.module_data(measure), "{}")
        self.index["modules"][measure] = {}
        with closing(sqlite3.connect(self.database)) as db, db:
            db.execute("INSERT INTO modules (name) VALUES (?)", (measure,))
        self.published_index = {
            "modules": {
                "Init.Prelude": {},
                "Mathlib.MeasureTheory.VectorMeasure.Integral": {},
            },
            "declarations": {
                "MeasureTheory.VectorMeasure.integral": {
                    "docLink": (
                        "./Mathlib/MeasureTheory/VectorMeasure/Integral.html"
                        "#MeasureTheory.VectorMeasure.integral"
                    ),
                },
            },
        }
        self.write(
            self.page(measure),
            '<code><a href="../../../../Mathlib/MeasureTheory/VectorMeasure/Integral.html">'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.lean</a></code> '
            '<a href="../../../.././Mathlib/MeasureTheory/VectorMeasure/Integral.html'
            '#MeasureTheory.VectorMeasure.integral">integral</a> '
            '<a href="../../../../Init/Prelude.html#Eq.rec">Eq.rec</a> '
            f'<a href="{check_docs.API_DOCS_URL}Mathlib/MeasureTheory/VectorMeasure/Integral.html">'
            'api-docs</a>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()

        expected = (
            f'<code><a href="{check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html">'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.lean</a></code> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html'
            '#MeasureTheory.VectorMeasure.integral">integral</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Eq.rec">Eq.rec</a> '
            f'<a href="{check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html">api-docs</a>'
        )
        self.assertEqual(self.page(measure).read_text(), expected)

        # Re-trimming an already-trimmed tree is idempotent and stays valid.
        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()
        self.assertEqual(self.page(measure).read_text(), expected)

    def test_trim_rejects_unimported_mathlib_missing_module_or_invalid_anchor(self):
        self.published_index = {
            "modules": {
                "Init.Prelude": {},
                "Mathlib.MeasureTheory.VectorMeasure.Integral": {},
            },
            "declarations": {
                "Nat": {"docLink": "./Init/Prelude.html#Nat"},
                "MeasureTheory.VectorMeasure.integral": {
                    "docLink": (
                        "./Mathlib/MeasureTheory/VectorMeasure/Integral.html"
                        "#MeasureTheory.VectorMeasure.integral"
                    ),
                },
            },
        }
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        for href, expected_norm in (
            ("./Mathlib/NoSuchModule.html", "Mathlib/NoSuchModule.html"),
            (
                "./Mathlib/MeasureTheory/VectorMeasure/Integral.html#NoSuchAnchor",
                "Mathlib/MeasureTheory/VectorMeasure/Integral.html",
            ),
            (
                "./Mathlib/MeasureTheory/VectorMeasure/Integral.html#Nat",
                "Mathlib/MeasureTheory/VectorMeasure/Integral.html",
            ),
            (
                f"{check_docs.API_DOCS_URL}Mathlib/MeasureTheory/VectorMeasure/Integral.html#NoSuchAnchor",
                "Mathlib/MeasureTheory/VectorMeasure/Integral.html",
            ),
        ):
            with self.subTest(href=href):
                self.write(self.page("CslibFrontier"), f'<a href="{href}">bad</a>')
                with self.assertRaises(ValueError) as error:
                    check_docs.trim_output()
                self.assertEqual(
                    str(error.exception),
                    f"Broken dependency link in CslibFrontier.html: {expected_norm}",
                )


class CheckGuideLinksTests(unittest.TestCase):
    page = "CslibFrontier/Reduction.html"

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        root_patch = patch.object(check_docs, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        self.docs = self.root / "docbuild/.lake/build/doc"
        self.guide = self.root / "guide/.lake/build/site/html-multi"
        (self.docs / "CslibFrontier").mkdir(parents=True)
        (self.docs / "index.html").write_text("")
        (self.docs / self.page).write_text(
            '<div class="decl" id="Cslib.Complexity.NPComplete"></div>'
            '<div class="decl" id="Cslib.«term_&lt;=p_»"></div>')
        self.guide.mkdir(parents=True)
        pub_patch = patch.object(check_docs, "fetch_published_external_index", return_value=None)
        pub_patch.start()
        self.addCleanup(pub_patch.stop)

    def link(self, target):
        return f'<a href="{check_docs.API_DOCS_URL}{target}">x</a>'

    def check(self, *targets):
        (self.guide / "index.html").write_text("".join(map(self.link, targets)))
        with redirect_stdout(io.StringIO()):
            check_docs.check_guide_links()

    def assert_failure(self, message, *targets):
        with self.assertRaises(ValueError) as error:
            self.check(*targets)
        self.assertEqual(str(error.exception), message)

    def test_existing_pages_and_anchors_pass(self):
        self.check("", f"{self.page}#Cslib.Complexity.NPComplete",
                   f"{self.page}#Cslib.«term_&lt;=p_»")

    def test_missing_page(self):
        self.assert_failure("Guide links to a missing documentation page: CslibFrontier/Gone.html",
                            "CslibFrontier/Gone.html#Cslib.Complexity.NPComplete")

    def test_missing_anchor(self):
        self.assert_failure(
            f"Guide links to a missing documentation anchor: {self.page}#Cslib.Complexity.NP",
            f"{self.page}#Cslib.Complexity.NP")

    def test_external_mathlib_links_and_anchors(self):
        (self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE).write_text(json.dumps({
            "source": "published",
            "pages": ["Mathlib/Data/Finset/Defs.html"],
            "anchors": {"Mathlib/Data/Finset/Defs.html": ["Finset"]},
        }))
        (self.guide / "index.html").write_text(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/Finset/Defs.html#Finset">Finset</a>'
        )
        with redirect_stdout(io.StringIO()):
            check_docs.check_guide_links()

        (self.guide / "index.html").write_text(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Gone.html#Finset">Gone</a>'
        )
        with self.assertRaises(ValueError) as error:
            check_docs.check_guide_links()
        self.assertEqual(
            str(error.exception),
            "Guide links to a missing documentation page: Mathlib/Gone.html",
        )

        (self.guide / "index.html").write_text(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/Finset/Defs.html#Finset.Renamed">Renamed</a>'
        )
        with self.assertRaises(ValueError) as error:
            check_docs.check_guide_links()
        self.assertEqual(
            str(error.exception),
            "Guide links to a missing documentation anchor: Mathlib/Data/Finset/Defs.html#Finset.Renamed",
        )

    def test_missing_guide(self):
        (self.guide).rmdir()
        with self.assertRaises(ValueError) as error:
            check_docs.check_guide_links()
        self.assertEqual(str(error.exception), "Missing guide output")

    def test_directory_and_subsite_links_resolve_index_and_anchors(self):
        for sub in ("viz", "stats", "class-inclusions", "maps", "playground", "workflows"):
            (self.docs / sub).mkdir(parents=True, exist_ok=True)
            (self.docs / sub / "index.html").write_text(f'<section id="{sub}-sec"></section>')
        (self.docs / "api.html").write_text('<main id="top"></main>')
        (self.docs / "site-search.json").write_text("[]")
        (self.docs / "site-shell.css").write_text("")
        (self.docs / "site-shell.js").write_text("")
        self.check(
            "api.html#top",
            "viz/",
            "viz/#viz-sec",
            "stats/",
            "class-inclusions/",
            "class-inclusions/#class-inclusions-sec",
            "maps/",
            "playground/",
            "workflows/",
            "workflows/#workflows-sec",
        )
        (self.docs / "empty-dir").mkdir()
        self.assert_failure(
            "Guide links to a missing documentation page: empty-dir/",
            "empty-dir/",
        )
        self.assert_failure(
            "Guide links to a missing documentation anchor: viz/#missing",
            "viz/#missing",
        )


class CompactionAndSubsiteLinkTests(unittest.TestCase):
    """Lossless doc-gen4 HTML compaction and assembled sub-site link validation."""

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.docs = self.root / "docbuild/.lake/build/doc"
        root_patch = patch.object(check_docs, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        pub_patch = patch.object(
            check_docs, "fetch_published_external_index",
            return_value={
                "modules": {"Init.Prelude": {}},
                "declarations": {"Nat": {"docLink": "./Init/Prelude.html#Nat"}},
            },
        )
        pub_patch.start()
        self.addCleanup(pub_patch.stop)

    def write(self, path, text=""):
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def test_non_external_roots_and_shell_pages_cover_all_site_surfaces(self):
        for rel in (
            "api.html",
            "index.html",
            "404.html",
            "site-search.json",
            "site-shell.css",
            "site-shell.js",
            "viz/index.html",
            "viz/results.html",
            "stats/index.html",
            "class-inclusions/index.html",
            "maps/index.html",
            "playground/sql.html",
            "workflows/getting-started.html",
            "guide/SQL-Query-Semantics/index.html",
        ):
            self.assertFalse(check_docs.is_external_doc_relpath(rel), rel)
        self.assertTrue(check_docs.is_external_doc_relpath("Mathlib/Data/List.html"))
        self.assertTrue(check_docs.is_external_doc_relpath("Init/Prelude.html"))

    def test_check_internal_links_handles_verso_base_tag_site_path_and_scripts(self):
        self.write(self.docs / "index.html", '<main id="top"></main>')
        self.write(self.docs / "search.html", "<main></main>")
        self.write(self.docs / "site-shell.css", "/* css */")
        self.write(self.docs / "viz/index.html", (
            '<link rel="stylesheet" href="../site-shell.css">'
            '<script id="data" type="application/json">{"note":"<a href=\\"missing.html\\">x</a>"}</script>'
        ))
        self.write(self.docs / "guide/index.html", '<base href="./"/><a href="Sub/">sub</a>')
        self.write(self.docs / "guide/Peer/index.html", '<base href="./../"/><main></main>')
        self.write(self.docs / "guide/Sub/index.html", (
            '<head><base href="./../"/><link rel="stylesheet" href="../site-shell.css"/></head>'
            '<body><a href="Peer/#top">peer</a><a href="../viz/">viz</a><a href="../">home</a></body>'
        ))
        self.write(self.docs / "404.html", (
            '<a href="/cslib-frontier/">Home</a>'
            '<a href="/cslib-frontier/guide/">Guide</a>'
            '<a href="/cslib-frontier/viz/">Viz</a>'
            '<a href="/cslib-frontier/search.html">Search</a>'
        ))
        check_docs.check_internal_links(self.docs)

        self.write(self.docs / "404.html", '<a href="/cslib-frontier/missing/">Gone</a>')
        with self.assertRaises(ValueError) as error:
            check_docs.check_internal_links(self.docs)
        self.assertEqual(str(error.exception), "Broken internal link in 404.html: missing")

    def test_trim_compacts_docgen_html_preserves_links_and_is_idempotent(self):
        self.write(self.docs / "style.css", ":root { --header-height: 3em; }\n")
        self.write(self.docs / "favicon.svg", "<svg/>")
        self.write(self.docs / "search.html", '<html><head><script>const SITE_ROOT="./";</script></head><body></body></html>')
        self.write(self.docs / "CslibFrontier/A/Peer.html", '<html lang="en"><body><div id="Peer.def"></div></body></html>')
        sample_page = (
            '<html lang="en"><head>'
            '<link rel="stylesheet" href="../.././style.css"/>'
            '<link rel="icon" href="../.././favicon.svg"/>'
            '<link rel="prefetch" href="../.././/declarations/declaration-data.bmp" as="image"/>'
            '<script defer="true" src="../.././mathjax-config.js"></script>'
            '<script defer="true" src="https://cdnjs.cloudflare.com/polyfill/v3/polyfill.min.js?features=es6"></script>'
            '<script defer="true" src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"></script>'
            '<script>const SITE_ROOT="../.././";</script>'
            '</head><body>'
            '<header><h2 class="header_filename break_within"><span class="name">CslibFrontier</span>.<span class="name">A</span>.<span class="name">Mod</span></h2>'
            '<form id="search_form"><input type="text" name="q"/>&#32;'
            '<button id="search_button" onclick="javascript: form.action=\'../.././search.html\';">Search</button></form></header>'
            '<nav class="internal_nav"><div class="nav_link"><a class="break_within" href="#My.thm"><span class="name">My</span>.<span class="name">thm</span></a></div></nav>'
            '<main><div class="decl" id="My.thm"><div class="theorem">'
            '<div class="gh_link"><a href="https://github.com/cslib-community/cslib-frontier/blob/abc/Mod.lean#L1">source</a></div>'
            '<div class="decl_header"><span class="decl_kind">theorem</span>'
            '<span class="decl_name"><a class="break_within" href="../.././CslibFrontier/A/Mod.html#My.thm"><span class="name">My</span>.<span class="name">thm</span></a></span>'
            '<span class="impl_arg"><span class="decl_args"><span class="fn">{<span class="fn">n</span> : '
            '<a href="../.././Init/Prelude.html#Nat">ℕ</a>}</span></span></span>'
            '<div class="decl_type"><a href="../.././CslibFrontier/A/Peer.html#Peer.def">Peer.def</a></div></div>'
            '<details id="instances-for-list-EmptyType" class="instances-for-list"><summary>Instances For</summary><ul class="instances-for-enum"></ul></details>'
            '<details id="instances-for-list-KeptType" class="instances-for-list"><summary>Instances For</summary><ul class="instances-for-enum"></ul></details>'
            '</div></div></main></body></html>'
        )
        math_page = (
            '<html lang="en"><head>'
            '<script defer="true" src="../.././mathjax-config.js"></script>'
            '<script defer="true" src="https://cdnjs.cloudflare.com/polyfill/v3/polyfill.min.js?features=es6"></script>'
            '<script defer="true" src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"></script>'
            '</head><body><p>Inline math $x + 1$ stays active.</p></body></html>'
        )
        self.write(self.docs / "mathjax-config.js", "")
        self.write(self.docs / "Init/Prelude.html", '<div id="Nat"></div>')
        self.write(self.docs / "CslibFrontier/A/Mod.html", sample_page)
        self.write(self.docs / "CslibFrontier/A/Math.html", math_page)
        self.write(self.docs / "index.html", '<html data-site-shell="home"><body><span class="fn">keep</span></body></html>')
        self.write(self.docs / "viz/index.html", '<html><body><span class="fn">keep viz</span></body></html>')
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps({
            "modules": {
                "CslibFrontier.A.Mod": {},
                "CslibFrontier.A.Peer": {},
                "CslibFrontier.A.Math": {},
                "Init.Prelude": {},
            },
            "declarations": {
                "My.thm": {"docLink": "./CslibFrontier/A/Mod.html#My.thm", "kind": "theorem"},
                "Nat": {"docLink": "./Init/Prelude.html#Nat", "kind": "inductive"},
            },
            "instancesFor": {
                "KeptType": ["My.thm"],
                "EmptyType": ["Nat"],
            },
        }))

        with redirect_stdout(io.StringIO()):
            check_docs.trim_output()

        compacted = (self.docs / "CslibFrontier/A/Mod.html").read_text()
        self.assertLess(len(compacted), len(sample_page))
        self.assertIn('href="../../style.css"', compacted)
        self.assertIn('href="Peer.html#Peer.def"', compacted)
        self.assertIn('href="#My.thm"', compacted)
        self.assertIn(f'href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat"', compacted)
        self.assertIn('<u class=f>{<u class=f>n</u>', compacted)
        self.assertIn('id="My.thm"', compacted)
        self.assertIn('class="gh_link"', compacted)
        self.assertNotIn("instances-for-list-EmptyType", compacted)
        self.assertIn("instances-for-list-KeptType", compacted)
        self.assertNotIn("mathjax", compacted)
        self.assertIn("const SITE_ROOT=\"../../\";", compacted)
        self.assertIn("form.action='../../search.html';", compacted)

        math_out = (self.docs / "CslibFrontier/A/Math.html").read_text()
        self.assertIn("mathjax-config.js", math_out)
        self.assertNotIn("polyfill.min.js", math_out)

        # Homepage and sub-site pages are untouched; style.css receives compact alias rules once.
        self.assertIn('<span class="fn">keep</span>', (self.docs / "index.html").read_text())
        self.assertIn('<span class="fn">keep viz</span>', (self.docs / "viz/index.html").read_text())
        css_once = (self.docs / "style.css").read_text()
        self.assertEqual(css_once.count(check_docs.COMPACT_CSS_MARKER), 1)

        check_docs.check_internal_links(self.docs)

        # Re-running trim_output is byte-for-byte idempotent.
        with redirect_stdout(io.StringIO()):
            check_docs.trim_output()
        self.assertEqual((self.docs / "CslibFrontier/A/Mod.html").read_text(), compacted)
        self.assertEqual((self.docs / "style.css").read_text(), css_once)

    def test_compact_docgen_page_preserves_parent_dirs_in_search_form_action(self):
        cases = (
            ("api.html", "./", "./"),
            ("CslibFrontier/A.html", "../", "../"),
            ("CslibFrontier/A.html", ".././", "../"),
            ("CslibFrontier/A/B/C.html", "../../../", "../../../"),
            ("CslibFrontier/A/B/C.html", "../../.././", "../../../"),
        )
        for rel_page, raw_prefix, expected_prefix in cases:
            raw = (
                f'<button id="search_button" '
                f"onclick=\"javascript: form.action='{raw_prefix}search.html';\">Search</button>"
            )
            once = check_docs.compact_docgen_page(rel_page, raw)
            self.assertIn(f"form.action='{expected_prefix}search.html';", once, (rel_page, raw_prefix))
            self.assertEqual(check_docs.compact_docgen_page(rel_page, once), once)

    def test_unbalanced_spans_fall_back_safely_and_trim_only_skips_check_output(self):
        raw = '<div><span class="fn">x</span></span></div>'
        self.assertEqual(check_docs.compact_docgen_spans(raw), raw)
        # RFC 3986 §4.2: first relative segment containing `:` keeps `./` so it is not a scheme.
        colon_short = check_docs.shorten_relative_attr(
            "CslibFrontier/Mod.html", "href", ".././CslibFrontier/Foo:Bar.html#decl",
        )
        self.assertEqual(colon_short, "./Foo:Bar.html#decl")
        self.assertEqual(
            check_docs.resolve_relative_href("CslibFrontier/Mod.html", colon_short),
            "CslibFrontier/Foo:Bar.html",
        )
        # `<base href>` outside `<head>` is ignored.
        self.assertEqual(
            check_docs.effective_page_dir(
                "guide/Chap/index.html",
                '<html><head><title>t</title></head><body><base href="./../"/></body></html>',
            ),
            "guide/Chap",
        )
        with patch.object(check_docs, "check_config") as cfg, \
                patch.object(check_docs, "trim_output") as trim_fn, \
                patch.object(check_docs, "check_output") as out_fn, \
                patch("sys.argv", ["check_docs.py", "--trim-only"]):
            check_docs.main()
        cfg.assert_called_once_with()
        trim_fn.assert_called_once_with()
        out_fn.assert_not_called()


class CheckConfigTests(unittest.TestCase):
    """The guide and the API documentation share the library's toolchain and package checkouts."""

    toolchain = "leanprover/lean4:v4.36.0-rc1"

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        root_patch = patch.object(check_docs, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        bibliography = "@book{AroraBarak09,\n}\n"
        (self.root / "references.bib").write_text(bibliography)
        (self.root / "docbuild/docs").mkdir(parents=True)
        (self.root / "docbuild/docs/references.bib").write_text(bibliography)
        (self.root / "guide").mkdir()
        self.manifests = {
            "": [self.package("cslib", "a")],
            "docbuild": [self.package("doc-gen4", "d", "v4.36.0-rc1"), self.package("cslib", "a"),
                         self.package("MD4Lean", "m")],
            "guide": [self.package("verso", "v", "v4.36.0-rc1"), self.package("cslib", "a"),
                      self.package("MD4Lean", "m")],
        }
        self.generators = {"docbuild": "doc-gen4", "guide": "verso"}
        for project, generator in self.generators.items():
            (self.root / project / "lean-toolchain").write_text(self.toolchain + "\n")
            (self.root / project / "lakefile.toml").write_text(
                f'[[require]]\nname = "{generator}"\nrev = "v4.36.0-rc1"\n')
        (self.root / "lean-toolchain").write_text(self.toolchain + "\n")

    @staticmethod
    def package(name, rev, input_rev="main"):
        return {"name": name, "type": "git", "url": f"https://example.com/{name}", "rev": rev,
                "inputRev": input_rev, "subDir": None}

    def write_manifests(self):
        for project, packages in self.manifests.items():
            (self.root / project / "lake-manifest.json").write_text(
                json.dumps({"packages": packages}))

    def check(self):
        self.write_manifests()
        check_docs.check_config()

    def assert_failure(self, message):
        with self.assertRaises(ValueError) as error:
            self.check()
        self.assertEqual(str(error.exception), message)

    def test_consistent_projects_pass(self):
        self.check()

    def test_guide_lockfile_follows_the_library(self):
        self.manifests["guide"][1]["rev"] = "b"
        self.assert_failure(
            'Guide lockfile differs for cslib: rev is "b" in guide/lake-manifest.json but "a" in '
            "lake-manifest.json; update guide/lake-manifest.json to match the root pin")

    def test_root_pin_bump_requires_documentation_lockfiles(self):
        # #1372 moved the root cslib pin without the docs projects' lockfiles (#1397).
        self.manifests[""][0]["rev"] = "b"
        self.assert_failure(
            'Documentation lockfile differs for cslib: rev is "a" in docbuild/lake-manifest.json '
            'but "b" in lake-manifest.json; update docbuild/lake-manifest.json to match the '
            "root pin")

    def test_root_dependency_must_be_locked(self):
        self.manifests[""].append(self.package("mathlib", "x"))
        self.assert_failure(
            "Documentation lockfile omits mathlib; copy its entry from lake-manifest.json into "
            "docbuild/lake-manifest.json")

    def test_command_line_reports_drift(self):
        self.manifests[""][0]["rev"] = "b"
        stderr = io.StringIO()
        with patch("sys.argv", ["check_docs.py", "--config-only"]), \
                patch("sys.stderr", stderr), self.assertRaises(SystemExit) as raised:
            self.write_manifests()
            check_docs.main()
        self.assertEqual(raised.exception.code, 1)
        self.assertIn("Documentation check failed: Documentation lockfile differs for cslib: rev",
                      stderr.getvalue())

    def test_verso_tag_follows_the_toolchain(self):
        (self.root / "guide/lakefile.toml").write_text(
            '[[require]]\nname = "verso"\nrev = "v4.35.0"\n')
        self.assert_failure("verso tag must match the Lean version")

    def test_guide_lockfile_has_a_current_verso_tag(self):
        self.manifests["guide"][0]["inputRev"] = "v4.35.0"
        self.assert_failure("Guide lockfile has a stale verso tag")

    def test_shared_packages_agree(self):
        self.manifests["guide"][2]["rev"] = "n"
        self.assert_failure("Guide and documentation lockfiles differ for MD4Lean: rev")


class DocsCachePreparationTests(unittest.TestCase):
    obsolete_modules = (
        "CslibFrontier.Removed.One",
        "CslibFrontier.Removed.Two",
    )

    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.build = self.root / "docbuild/.lake/build"
        self.data_dir = self.build / "doc-data"
        self.database = self.build / "api-docs.db"
        root_patch = patch.object(check_docs, "ROOT", self.root)
        root_patch.start()
        self.addCleanup(root_patch.stop)
        for module in ("CslibFrontier", "CslibFrontier.Current"):
            lean_file = self.root / (module.replace(".", "/") + ".lean")
            lean_file.parent.mkdir(parents=True, exist_ok=True)
            lean_file.write_text("")
        self.data_dir.mkdir(parents=True, exist_ok=True)

    def create_schema_db(self):
        with closing(sqlite3.connect(self.database)) as db:
            db.executescript(
                """
                PRAGMA journal_mode = WAL;
                PRAGMA foreign_keys = ON;
                CREATE TABLE modules (name TEXT PRIMARY KEY, source_url TEXT);
                CREATE TABLE module_imports (
                    importer TEXT NOT NULL,
                    imported TEXT NOT NULL,
                    FOREIGN KEY (importer) REFERENCES modules(name) ON DELETE CASCADE
                );
                CREATE TABLE name_info (
                    module_name TEXT NOT NULL,
                    position INTEGER NOT NULL,
                    name TEXT NOT NULL,
                    PRIMARY KEY (module_name, position),
                    FOREIGN KEY (module_name) REFERENCES modules(name) ON DELETE CASCADE
                );
                CREATE TABLE internal_names (
                    name TEXT NOT NULL,
                    target_module TEXT NOT NULL,
                    target_position INTEGER NOT NULL,
                    FOREIGN KEY (target_module, target_position)
                        REFERENCES name_info(module_name, position) ON DELETE CASCADE
                );
                CREATE TABLE tactics (
                    module_name TEXT NOT NULL,
                    internal_name TEXT NOT NULL,
                    PRIMARY KEY (module_name, internal_name),
                    FOREIGN KEY (module_name) REFERENCES modules(name) ON DELETE CASCADE
                );
                CREATE TABLE tactic_tags (
                    module_name TEXT NOT NULL,
                    internal_name TEXT NOT NULL,
                    tag TEXT NOT NULL,
                    FOREIGN KEY (module_name, internal_name)
                        REFERENCES tactics(module_name, internal_name) ON DELETE CASCADE
                );
                """
            )

    def test_prepare_cache_prunes_obsolete_modules_markers_and_non_markers(self):
        self.create_schema_db()
        kept_modules = ("CslibFrontier", "CslibFrontier.Current", "Cslib.Dep", "Mathlib.Dep", "Init")
        with closing(sqlite3.connect(self.database)) as db, db:
            db.execute("PRAGMA foreign_keys = ON")
            for name in kept_modules + self.obsolete_modules:
                db.execute("INSERT INTO modules (name, source_url) VALUES (?, ?)", (name, "u"))
                db.execute("INSERT INTO module_imports (importer, imported) VALUES (?, ?)",
                           (name, "Init"))
                db.execute("INSERT INTO name_info (module_name, position, name) VALUES (?, ?, ?)",
                           (name, 0, name + ".decl"))
                db.execute("INSERT INTO internal_names (name, target_module, target_position) "
                           "VALUES (?, ?, ?)", (name + ".decl", name, 0))
                db.execute("INSERT INTO tactics (module_name, internal_name) VALUES (?, ?)",
                           (name, name + ".tac"))
                db.execute("INSERT INTO tactic_tags (module_name, internal_name, tag) VALUES (?, ?, ?)",
                           (name, name + ".tac", "finishing"))

        kept_markers = [
            "CslibFrontier.doc",
            "CslibFrontier.doc.hash",
            "CslibFrontier.doc.trace",
            "CslibFrontier.Current.doc",
            "core-Init.doc",
            "core-Init.doc.hash",
            "Cslib.Dep.doc",
            "Mathlib.Dep.doc.trace",
        ]
        stale_markers = [
            f"{mod}{ext}"
            for mod in self.obsolete_modules
            for ext in (".doc", ".doc.hash", ".doc.trace")
        ]
        non_markers = [
            "references.json",
            "references.json.hash",
            "CslibFrontier.docs_built",
            "declaration-data-CslibFrontier.Current.bmp",
            "declaration-data-CslibFrontier.Removed.One.bmp",
        ]
        for rel in kept_markers + stale_markers + non_markers:
            (self.data_dir / rel).write_text("x")

        with patch.object(check_docs, "check_config"), \
                patch("sys.argv", ["check_docs.py", "--prepare-cache"]):
            check_docs.main()

        for rel in kept_markers:
            self.assertTrue((self.data_dir / rel).is_file(), rel)
        for rel in stale_markers + non_markers:
            self.assertFalse((self.data_dir / rel).exists(), rel)

        with closing(sqlite3.connect(self.database)) as db:
            modules = {row[0] for row in db.execute("SELECT name FROM modules")}
            self.assertEqual(modules, set(kept_modules))
            for table, col in (
                ("module_imports", "importer"),
                ("name_info", "module_name"),
                ("internal_names", "target_module"),
                ("tactics", "module_name"),
                ("tactic_tags", "module_name"),
            ):
                rows = {row[0] for row in db.execute(f"SELECT {col} FROM {table}")}
                self.assertEqual(rows, set(kept_modules), table)
        wal = self.database.with_name("api-docs.db-wal")
        self.assertTrue(not wal.exists() or wal.stat().st_size == 0)

    def test_prepare_cache_handles_corrupt_db_only_when_discard_corrupt_is_set(self):
        self.database.parent.mkdir(parents=True, exist_ok=True)
        self.database.write_bytes(b"truncated sqlite")
        (self.database.with_name("api-docs.db-wal")).write_bytes(b"wal")
        (self.data_dir / "CslibFrontier.Current.doc").write_text("ok")

        with self.assertRaises(sqlite3.DatabaseError):
            check_docs.prepare_cache(discard_corrupt=False)
        self.assertTrue(self.database.is_file())

        with redirect_stdout(io.StringIO()), \
                patch.object(check_docs, "check_config"), \
                patch("sys.argv", ["check_docs.py", "--prepare-cache", "--discard-corrupt"]):
            check_docs.main()

        self.assertFalse(self.database.exists())
        self.assertFalse(self.database.with_name("api-docs.db-wal").exists())
        self.assertFalse(self.data_dir.exists())

    def test_checkpoint_cache_flushes_committed_wal_rows_to_main_database(self):
        self.create_schema_db()
        conn = sqlite3.connect(self.database)
        self.addCleanup(conn.close)
        conn.execute("PRAGMA wal_autocheckpoint = 0")
        conn.execute("INSERT INTO modules (name, source_url) VALUES ('CslibFrontier', 'u')")
        conn.execute(
            "INSERT INTO modules (name, source_url) VALUES ('CslibFrontier.Current', 'u')"
        )
        conn.commit()
        wal = self.database.with_name("api-docs.db-wal")
        self.assertTrue(wal.is_file() and wal.stat().st_size > 0)

        with patch.object(check_docs, "check_config"), \
                patch("sys.argv", ["check_docs.py", "--checkpoint-cache"]):
            check_docs.main()

        self.assertTrue(not wal.exists() or wal.stat().st_size == 0)
        conn.close()
        for sidecar in ("api-docs.db-wal", "api-docs.db-shm"):
            sidecar_path = self.database.with_name(sidecar)
            if sidecar_path.exists():
                sidecar_path.unlink()
        with closing(sqlite3.connect(self.database)) as db:
            modules = {row[0] for row in db.execute("SELECT name FROM modules")}
        self.assertEqual(modules, {"CslibFrontier", "CslibFrontier.Current"})


class DocsWorkflowCacheTests(unittest.TestCase):
    @staticmethod
    def step(text, name):
        lines = text.splitlines(keepends=True)
        start = next(i for i, line in enumerate(lines) if line.strip() == "- name: " + name)
        indent = len(lines[start]) - len(lines[start].lstrip())
        end = next(
            (i for i in range(start + 1, len(lines))
             if lines[i].strip() and len(lines[i]) - len(lines[i].lstrip()) <= indent),
            len(lines),
        )
        return textwrap.dedent("".join(lines[start:end]))

    def test_docgen_db_cache_key_cleanup_and_main_only_save(self):
        repo_root = Path(__file__).resolve().parents[1]
        docs = (repo_root / ".github/workflows/docs.yml").read_text()
        restore = self.step(docs, "Restore the documentation database")
        discard = self.step(docs, "Discard an incomplete documentation cache restore")
        generate = self.step(docs, "Generate API documentation")
        save = self.step(docs, "Save the documentation database")

        expected_prefix = (
            "docgen-db-v1-${{ env.CACHE_RECOVERY_GENERATION }}-"
            "${{ hashFiles('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', "
            "'docbuild/lakefile.toml', 'docbuild/lake-manifest.json') }}"
        )
        self.assertIn(f"key: {expected_prefix}-${{{{ github.sha }}}}-${{{{ github.run_id }}}}", restore)
        self.assertIn(f"restore-keys: |\n      {expected_prefix}-", restore)
        self.assertIn(f"key: {expected_prefix}-${{{{ github.sha }}}}-${{{{ github.run_id }}}}", save)

        self.assertNotIn("${{", discard.split("run: |\n", 1)[1])
        self.assertIn("DOCGEN_RESTORE_OUTCOME: ${{ steps.docgen-db.outcome }}", discard)
        self.assertIn("DOCGEN_MATCHED_KEY: ${{ steps.docgen-db.outputs.cache-matched-key }}", discard)

        discard_script = textwrap.dedent(discard.split("run: |\n", 1)[1])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            db = root / "docbuild/.lake/build/api-docs.db"
            wal = root / "docbuild/.lake/build/api-docs.db-wal"
            marker = root / "docbuild/.lake/build/doc-data/CslibFrontier.doc"
            for outcome, matched, kept in (
                ("success", "docgen-db-v1-abc", True),
                ("success", "", False),
                ("failure", "docgen-db-v1-abc", False),
                ("skipped", "", False),
            ):
                for path in (db, wal, marker):
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text("data")
                env = {
                    **os.environ,
                    "DOCGEN_RESTORE_OUTCOME": outcome,
                    "DOCGEN_MATCHED_KEY": matched,
                }
                subprocess.run(["bash", "-eu", "-c", discard_script], cwd=root, env=env, check=True)
                self.assertEqual(db.exists(), kept, (outcome, matched))
                self.assertEqual(wal.exists(), kept, (outcome, matched))
                self.assertEqual(marker.exists(), kept, (outcome, matched))

        self.assertIn("python3 -B scripts/check_docs.py --prepare-cache --discard-corrupt", generate)
        self.assertIn("python3 -B scripts/check_docs.py --checkpoint-cache", generate)
        self.assertLess(
            generate.index("--prepare-cache"),
            generate.index("lake -d docbuild build CslibFrontier:docs"),
        )
        self.assertLess(
            generate.index("lake -d docbuild build CslibFrontier:docs"),
            generate.index("--checkpoint-cache"),
        )

        condition = save.split("if: >-\n", 1)[1].split("continue-on-error:", 1)[0].strip()
        values = {
            "github.ref": "refs/heads/main",
            "vars.DISABLE_CACHE_RESTORE": "",
            "steps.docgen-db.outputs.cache-hit": "false",
        }

        def enabled(**overrides):
            expr = condition
            for key, value in (values | overrides).items():
                expr = expr.replace(key, repr(value))
            return eval(expr.replace("&&", " and ").replace("\n", " "), {"__builtins__": {}})

        self.assertTrue(enabled())
        self.assertFalse(enabled(**{"github.ref": "refs/heads/feature"}))
        self.assertFalse(enabled(**{"vars.DISABLE_CACHE_RESTORE": "true"}))
        self.assertFalse(enabled(**{"vars.DISABLE_CACHE_RESTORE": "1"}))
        self.assertFalse(enabled(**{"steps.docgen-db.outputs.cache-hit": "true"}))


if __name__ == "__main__":
    unittest.main()
