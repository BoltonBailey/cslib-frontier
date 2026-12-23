"""Regression fixtures for generated API documentation coverage (no Lean build)."""

from contextlib import closing, redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import re
import shutil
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

    def assert_external_warning(self, message):
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))
        output = io.StringIO()
        with redirect_stdout(output):
            check_docs.check_output()
        self.assertIn("::warning title=Broken links to Mathlib documentation::", output.getvalue())
        self.assertIn(message, output.getvalue().splitlines())

    def test_current_modules_and_other_roots_pass(self):
        for name in ("Cslib.Extra", "Mathlib.Extra", "CslibFrontierTests", "ComplexityExtra.Old"):
            self.index["modules"][name] = {}
            self.write(self.page(name))
            self.write(self.module_data(name), "{}")
            with closing(sqlite3.connect(self.database)) as db, db:
                db.execute("INSERT INTO modules (name) VALUES (?)", (name,))
        self.check()

    def test_pack_declaration_index_round_trip(self):
        path = self.docs / check_docs.DECLARATION_INDEX
        source = json.dumps(self.index)
        self.write(path, source)
        loader = self.docs / "declaration-data.js"
        with self.assertRaisesRegex(ValueError, "loader changed"):
            check_docs.pack_declaration_index(self.docs)
        self.assertEqual(path.read_text(), source)
        self.write(loader, "const data = await dataListRes.json();")
        with redirect_stdout(io.StringIO()):
            check_docs.pack_declaration_index(self.docs)
            check_docs.check_output()
        packed, script = path.read_bytes(), loader.read_text()
        self.assertTrue(packed.startswith(b"\x1f\x8b"))
        self.assertLess(len(packed), len(source))
        self.assertEqual(check_docs.read_declaration_index(path), self.index)
        self.assertIn('new DecompressionStream("gzip")', script)
        check_docs.pack_declaration_index(self.docs)
        self.assertEqual((path.read_bytes(), loader.read_text()), (packed, script))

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

    def test_glob_layout_without_root_barrel_prunes_ephemeral_doc_barrel(self):
        # Simulate Stage 2b layout: no `CslibFrontier.lean`, stale `CslibFrontier` cache row,
        # and ephemeral `CslibFrontierDoc` root emitted by `doc-gen4`.
        (self.root / "CslibFrontier.lean").unlink()
        self.page("CslibFrontier").unlink()
        self.module_data("CslibFrontier").unlink()
        del self.index["modules"]["CslibFrontier"]
        self.index["modules"]["CslibFrontierDoc"] = {"importedBy": [], "url": "./CslibFrontierDoc.html"}
        self.write(self.page("CslibFrontierDoc"), "<html>ephemeral umbrella</html>")
        self.write(
            self.docs / "navbar.html",
            '<div class="nav_link"><a href="./">index</a></div>'
            '<details class="nav_sect" data-path="./CslibFrontierDoc.html"><summary>CslibFrontierDoc</summary></details>'
            '<details class="nav_sect" data-path="./CslibFrontier/Current.html"><summary>Current</summary></details>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        check_docs.prepare_cache()
        # Simulate `doc-gen4` writing fresh per-module declaration data after cache prep.
        self.write(self.module_data("CslibFrontier.Current"), "{}")
        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()
        self.assertFalse(self.page("CslibFrontierDoc").exists())
        trimmed = json.loads((self.docs / "declarations/declaration-data.bmp").read_text())
        self.assertEqual(set(trimmed["modules"]), {"CslibFrontier.Current"})
        self.assertNotIn("CslibFrontierDoc", (self.docs / "navbar.html").read_text())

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
        self.write(self.docs / "A'B.html", '<div id="frag">target</div>')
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
            f'<code><a href={check_docs.MATHLIB_DOCS_URL}Std/FromCslib.html>Std/FromCslib.lean</a></code> '
            '<code>Cslib/Unimported.lean</code>',
        )
        self.assertEqual(
            self.page("CslibFrontier").read_text(),
            f'<a href={check_docs.MATHLIB_DOCS_URL}Std/Linked.html#Std.Linked>linked core</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html#List.map>mathlib decl</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Eq.rec>kernel recursor</a>',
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

    def test_check_output_warns_about_broken_external_dependency_link_or_anchor(self):
        (self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE).write_text(json.dumps({
            "source": "published",
            "pages": ["Mathlib/Data/List.html"],
            "anchors": {"Mathlib/Data/List.html": ["List.map"]},
        }))
        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Gone.html">gone</a>',
        )
        self.assert_external_warning("Broken external dependency link in CslibFrontier.html: Mathlib/Gone.html")

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}CslibFrontier/Current.html">local as mathlib</a>',
        )
        self.assert_external_warning(
            "Broken external dependency link in CslibFrontier.html: CslibFrontier/Current.html"
        )

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html#List.renamed">renamed</a>',
        )
        self.assert_external_warning(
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
            self.assert_external_warning(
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
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray>ofArray</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html>specialize_all</a>',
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
            f'<a href={check_docs.MATHLIB_DOCS_URL}Init/Core.html#{name}>{name}.{suffix}</a>'
            for _ in prefixes for name in ("Sum", "Prod") for suffix in suffixes
        ]
        expected.append(
            f'<a href={check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#List>List.casesOn</a>'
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
                         f'<a href={check_docs.MATHLIB_DOCS_URL}Init/Core.html#Sum.rec>rec</a>')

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
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/LinearAlgebra/Matrix/Array.html#Matrix.ofArray>ofArray</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html>specialize_all</a>',
        )

    def test_every_broken_link_is_reported_and_many_external_ones_fail(self):
        url = check_docs.MATHLIB_DOCS_URL
        self.write(self.page("CslibFrontier"),
                   '<a href="Gone.html">x</a><a href="AlsoGone.html">y</a>'
                   f'<a href="{url}Mathlib/Gone.html">z</a>')
        local = ("Broken internal link in CslibFrontier.html: Gone.html\n"
                 "Broken internal link in CslibFrontier.html: AlsoGone.html")
        self.assert_failure(local)
        with patch.object(check_docs, "MAX_REPORTED_LINKS", 1):
            self.assert_failure(local.splitlines()[0] + "\n... and 1 more")
        with patch.object(check_docs, "MAX_EXTERNAL_WARNINGS", 0):
            self.assert_failure(
                f"{local}\nBroken external dependency link in CslibFrontier.html: Mathlib/Gone.html")

    def test_check_output_warns_about_local_only_or_unremapped_published_anchor(self):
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
        self.assert_external_warning(
            "Broken external dependency anchor in CslibFrontier.html: "
            "Mathlib/LinearAlgebra/Matrix/Defs.html#Matrix.ofArray"
        )

        self.write(
            self.page("CslibFrontier"),
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Tactic/TautoSet.html#Mathlib.Tactic.TautoSet.specialize_all">omitted</a>',
        )
        self.assert_external_warning(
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
            f'<code><a href={check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html>'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.lean</a></code> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html'
            '#MeasureTheory.VectorMeasure.integral>integral</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Eq.rec>Eq.rec</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}'
            'Mathlib/MeasureTheory/VectorMeasure/Integral.html>api-docs</a>'
        )
        self.assertEqual(self.page(measure).read_text(), expected)

        # Re-trimming an already-trimmed tree is idempotent and stays valid.
        check_docs.trim_output()
        with redirect_stdout(io.StringIO()):
            check_docs.check_output()
        self.assertEqual(self.page(measure).read_text(), expected)

    def test_trim_keeps_linked_dependency_pages_absent_from_the_published_site(self):
        # Mathlib split `Mathlib.GroupTheory.Perm.Support` after our pin (#9847): the pinned
        # build still has the module, but the published site no longer does.
        support = "Mathlib.GroupTheory.Perm.Support"
        helper = "Mathlib.GroupTheory.Perm.Helper"
        for module in (support, helper, "Mathlib.Data.List", "Mathlib.Unlinked"):
            self.index["modules"][module] = {"importedBy": ["CslibFrontier.Current"]}
        for name, module in (("Equiv.Perm.support", support), ("Equiv.Perm.removed", support),
                             ("List.map", "Mathlib.Data.List")):
            self.index["declarations"][name] = {
                "docLink": f"./{module.replace('.', '/')}.html#{name}", "kind": "def",
            }
        self.write(
            self.page(support),
            '<div id="Equiv.Perm.support"></div><div id="Equiv.Perm.removed"></div>'
            '<a href="../../.././Mathlib/Data/List.html#List.map">published</a> '
            '<a href="../../.././Mathlib/GroupTheory/Perm/Helper.html">also unpublished</a> '
            '<code><a href="../../.././Mathlib/NoSuchFile.html">Mathlib/NoSuchFile.lean</a></code>',
        )
        self.write(self.page(helper), '<a href="./Support.html">back</a>')
        self.write(self.page("Mathlib.Data.List"), '<div id="List.map"></div>')
        self.write(self.page("Mathlib.Unlinked"), "unpublished, but nothing links to it")
        self.published_index = {
            "modules": {
                "Mathlib.Data.List": {},
                "Mathlib.GroupTheory.Perm.Support.Finset.Basic": {},
            },
            "declarations": {
                "List.map": {"docLink": "./Mathlib/Data/List.html#List.map"},
                "Equiv.Perm.support": {
                    "docLink": (
                        "./Mathlib/GroupTheory/Perm/Support/Finset/Basic.html#Equiv.Perm.support"
                    ),
                },
            },
        }
        anchors = self.page("CslibFrontier.Current").read_text()
        self.write(
            self.page("CslibFrontier.Current"),
            anchors
            + '<a href=".././Mathlib/GroupTheory/Perm/Support.html">import</a> '
            '<a href=".././Mathlib/GroupTheory/Perm/Support.html#Equiv.Perm.support">moved</a> '
            '<a href=".././Mathlib/GroupTheory/Perm/Support.html?q=1#Equiv.Perm.removed">removed</a> '
            f'<a href="{check_docs.API_DOCS_URL}Mathlib/GroupTheory/Perm/Support.html">absolute</a>',
        )
        self.write(self.docs / "declarations/declaration-data.bmp", json.dumps(self.index))

        output = io.StringIO()
        with redirect_stdout(output):
            check_docs.trim_output()
            check_docs.check_output()

        self.assertIn(
            "Kept 2 dependency pages that the published Mathlib documentation lacks: "
            "Mathlib/GroupTheory/Perm/Helper.html, Mathlib/GroupTheory/Perm/Support.html",
            output.getvalue(),
        )
        self.assertFalse(self.page("Mathlib.Data.List").exists())
        self.assertFalse(self.page("Mathlib.Unlinked").exists())
        expected_current = (
            anchors
            + '<a href=../Mathlib/GroupTheory/Perm/Support.html>import</a> '
            f'<a href={check_docs.MATHLIB_DOCS_URL}Mathlib/GroupTheory/Perm/Support/Finset/Basic.html'
            '#Equiv.Perm.support>moved</a> '
            '<a href="../Mathlib/GroupTheory/Perm/Support.html?q=1#Equiv.Perm.removed">removed</a> '
            '<a href=../Mathlib/GroupTheory/Perm/Support.html>absolute</a>'
        )
        expected_support = (
            '<div id="Equiv.Perm.support"></div><div id="Equiv.Perm.removed"></div>'
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/List.html#List.map">published</a> '
            '<a href="Helper.html">also unpublished</a> '
            '<code>Mathlib/NoSuchFile.lean</code>'
        )
        self.assertEqual(self.page("CslibFrontier.Current").read_text(), expected_current)
        self.assertEqual(self.page(support).read_text(), expected_support)
        self.assertEqual(self.page(helper).read_text(), '<a href="Support.html">back</a>')

        # Re-trimming an already-trimmed tree keeps the retained pages and their links.
        with redirect_stdout(io.StringIO()):
            check_docs.trim_output()
            check_docs.check_output()
        self.assertEqual(self.page("CslibFrontier.Current").read_text(), expected_current)
        self.assertEqual(self.page(support).read_text(), expected_support)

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
            check_docs.check_guide_mathlib_links()

        (self.guide / "index.html").write_text(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Gone.html#Gone">Gone</a>'
        )
        with self.assertRaises(ValueError) as error:
            check_docs.check_guide_mathlib_links()
        self.assertEqual(
            str(error.exception),
            "Guide links to a missing documentation page: Mathlib/Gone.html",
        )

        (self.guide / "index.html").write_text(
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Mathlib/Data/Finset/Defs.html#Finset.Renamed">Renamed</a>'
        )
        with self.assertRaises(ValueError) as error:
            check_docs.check_guide_mathlib_links()
        self.assertEqual(
            str(error.exception),
            "Guide links to a missing documentation anchor: Mathlib/Data/Finset/Defs.html#Finset.Renamed",
        )

    def test_guide_links_follow_moved_mathlib_declarations(self):
        url = check_docs.MATHLIB_DOCS_URL
        targets = {
            "pages": {"Mathlib/Logic/Equiv/Defs.html", "Batteries/Logic/Equiv.html"},
            "anchors": {
                "Mathlib/Logic/Equiv/Defs.html": {"Equiv"},
                "Batteries/Logic/Equiv.html": {"Equiv.Perm"},
            },
            "declarations": {"Equiv.Perm": ("Batteries/Logic/Equiv.html", "Equiv.Perm")},
        }
        page = self.guide / "index.html"
        page.write_text(
            f'<a href="{url}Mathlib/Logic/Equiv/Defs.html#Equiv.Perm">moved</a>'
            f'<a href="{url}Mathlib/Logic/Equiv/Defs.html#Equiv">kept</a>'
            f'<a href="{url}Mathlib/Logic/Equiv/Defs.html#Equiv.Gone">missing</a>'
        )
        self.assertEqual(check_docs.rewrite_guide_dependency_links(self.guide, targets), 1)
        self.assertEqual(
            page.read_text(),
            f'<a href="{url}Batteries/Logic/Equiv.html#Equiv.Perm">moved</a>'
            f'<a href="{url}Mathlib/Logic/Equiv/Defs.html#Equiv">kept</a>'
            f'<a href="{url}Mathlib/Logic/Equiv/Defs.html#Equiv.Gone">missing</a>',
        )

    def test_guide_links_to_generated_declarations_use_the_documented_parent(self):
        url = check_docs.MATHLIB_DOCS_URL
        prelude = "Init/Prelude.html"
        anchors = ["Option", "Option.some"]
        (self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE).write_text(json.dumps({
            "source": "published",
            "pages": ["Init/Core.html", prelude],
            "anchors": {prelude: anchors},
        }))
        targets = check_docs.load_external_targets(self.docs)
        page = self.guide / "index.html"

        def rewrite(target):
            page.write_text(f'<a href="{url}{target}">x</a>')
            count = check_docs.rewrite_guide_dependency_links(self.guide, targets)
            return count, page.read_text()

        for target, parent in (
            ("Init/Core.html#Option.some.injEq", "Option.some"),
            (f"{prelude}#Option.casesOn", "Option"),
        ):
            with self.subTest(target=target):
                self.assertEqual(
                    rewrite(target), (1, f'<a href="{url}{prelude}#{parent}">x</a>'))
                with redirect_stdout(io.StringIO()):
                    check_docs.check_guide_mathlib_links()

        # An undocumented parent, or a suffix that people also write by hand, still fails.
        for target in ("Init/Core.html#Gone.mk.injEq", "Init/Core.html#Option.some.inj"):
            with self.subTest(target=target):
                self.assertEqual(rewrite(target), (0, f'<a href="{url}{target}">x</a>'))
                with self.assertRaises(ValueError) as error:
                    check_docs.check_guide_mathlib_links()
                self.assertEqual(str(error.exception),
                                 f"Guide links to a missing documentation anchor: {target}")

    def test_all_broken_guide_links_are_reported(self):
        self.assert_failure(
            "Guide links to a missing documentation page: CslibFrontier/A.html\n"
            "Guide links to a missing documentation page: CslibFrontier/B.html",
            "CslibFrontier/B.html", "CslibFrontier/A.html")

    def test_guide_workflow_checks_mathlib_links_before_uploading(self):
        guide = (Path(__file__).resolve().parents[1] / ".github/workflows/guide.yml").read_text()
        check = guide.index("run: python3 -B scripts/check_docs.py --guide-mathlib-links")
        self.assertLess(guide.index("run: scripts/guide.sh"), check)
        self.assertLess(check, guide.index("name: guide\n"))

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
            "site-search-textbooks.json",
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

    def test_check_internal_links_validates_form_actions_assets_and_static_anchors(self):
        self.write(self.docs / "search.html", "<main></main>")
        self.write(self.docs / "navbar.html", "<nav></nav>")
        self.write(self.docs / "app.js", "console.log(1);")
        self.write(self.docs / "diagram.svg", "<svg/>")
        self.write(self.docs / "it's.svg", "<svg/>")
        self.write(self.docs / "clip.mp4", "")
        self.write(self.docs / "audio.ogg", "")
        self.write(self.docs / "class-inclusions/index.html", '<main id="zoo"></main>')
        self.write(
            self.docs / "CslibFrontier/A/Peer.html",
            '<div id="Peer.T"></div><div id="Peer.T\'"></div><a name="legacy"></a><a name="legacy\'"></a>',
        )
        valid_page = (
            '<html><head>'
            '<script src="../../app.js"></script>'
            '<script src="https://cdn.example.org/lib.js"></script>'
            '<script>var fake = "<img src=\\"missing.png\\"><a href=\\"nope.html\\"></a>";</script>'
            '</head><body>'
            '<form action="../../search.html"></form>'
            '<form action="https://example.org/ext"></form>'
            '<button onclick="javascript: form.action=\'../../search.html\';">Search</button>'
            '<img src="../../diagram.svg" data-src="ignored.png"/>'
            '<img src="../../it\'s.svg"/>'
            '<img src="data:image/png;base64,AA=="/>'
            '<img src="blob:https://example.org/123"/>'
            '<img src=""/>'
            '<iframe src="../../navbar.html"></iframe>'
            '<video src="../../clip.mp4"><source src="../../clip.mp4"/></video>'
            '<audio src="../../audio.ogg"></audio>'
            '<div id="self-sec"></div>'
            '<div id="Foo.bar\'"></div>'
            '<a href="#self-sec">self</a>'
            '<a href="#Foo.bar\'">primed-self</a>'
            '<a href="#top">top-no-id</a>'
            '<a href="#TOP">top-upper</a>'
            '<a href="#">empty-frag</a>'
            '<a href="Peer.html#Peer.T">id</a>'
            '<a href="Peer.html#Peer.T\'">primed-id</a>'
            '<a href="Peer.html#legacy">a-name</a>'
            '<a href="Peer.html#legacy\'">primed-a-name</a>'
            '<a href="Peer.html#Peer.T.casesOn">omitted-recursor</a>'
            '<a href="../../class-inclusions/index.html#tab=uniform&amp;cls=NP">spa</a>'
            '<a href="javascript:void(0)">js</a>'
            '</body></html>'
        )
        mod_path = self.docs / "CslibFrontier/A/Mod.html"
        self.write(mod_path, valid_page)
        check_docs.check_internal_links(self.docs)

        failure_cases = (
            (
                '<button onclick="javascript: form.action=\'....search.html\';">Search</button>',
                "Broken internal form action in CslibFrontier/A/Mod.html: CslibFrontier/A/....search.html",
            ),
            (
                '<form action="../../missing-search.html"></form>',
                "Broken internal form action in CslibFrontier/A/Mod.html: missing-search.html",
            ),
            (
                '<script src="../../missing.js"></script>',
                "Broken internal asset in CslibFrontier/A/Mod.html: missing.js",
            ),
            (
                '<img src="/cslib-frontier/missing.png"/>',
                "Broken internal asset in CslibFrontier/A/Mod.html: missing.png",
            ),
            (
                '<iframe src="../../missing-nav.html"></iframe>',
                "Broken internal asset in CslibFrontier/A/Mod.html: missing-nav.html",
            ),
            (
                '<a href="Peer.html#no-such-anchor">bad</a>',
                "Broken internal anchor in CslibFrontier/A/Mod.html: CslibFrontier/A/Peer.html#no-such-anchor",
            ),
            (
                '<a href="#missing-self">bad-self</a>',
                "Broken internal anchor in CslibFrontier/A/Mod.html: CslibFrontier/A/Mod.html#missing-self",
            ),
            (
                '<a href="Peer.html#Missing.casesOn">unparented-recursor</a>',
                "Broken internal anchor in CslibFrontier/A/Mod.html: CslibFrontier/A/Peer.html#Missing.casesOn",
            ),
            (
                '<a href="Peer.html#Peer.missing\'">bad-primed</a>',
                "Broken internal anchor in CslibFrontier/A/Mod.html: CslibFrontier/A/Peer.html#Peer.missing'",
            ),
        )
        for html_body, expected_msg in failure_cases:
            with self.subTest(expected=expected_msg):
                self.write(mod_path, html_body)
                with self.assertRaises(ValueError) as error:
                    check_docs.check_internal_links(self.docs)
                self.assertEqual(str(error.exception), expected_msg)

    def test_check_internal_links_handles_angle_brackets_in_quoted_attributes(self):
        # Regression for doc-gen4 citation anchors whose `title` contains Wiley SICI DOIs
        # with literal `<` and `>` before `id="_backref_0"` (docs.yml run 46675012675).
        self.write(self.docs / "search.html", "<main></main>")
        self.write(self.docs / "app.js", "console.log(1);")
        self.write(
            self.docs / "CslibFrontier/Algorithms/PlantedClique/Eigenvector.html",
            '<a href="../../../references.html#ref_AKS98" '
            'title="doi:10.1002/(SICI)1098-2418(199810/12)13:3/4<457::AID-RSA14>3.0.CO;2-W." '
            'id="_backref_0">[AKS98]</a>'
            '<a title="x > y" name="named-gt"></a>'
            '<div id="a&amp;quot;b"></div>'
            '<script id="data" type="application/json">{}</script>',
        )
        self.write(
            self.docs / "references.html",
            '<html><head>'
            '<title>Refs <a href="missing-in-title.html"></title>'
            '<script data-expr="1>0" src="app.js"></script>'
            '</head><body>'
            '<li id="ref_AKS98">'
            '<a title="a > b" href="CslibFrontier/Algorithms/PlantedClique/Eigenvector.html#_backref_0">[1]</a>'
            '<a href="CslibFrontier/Algorithms/PlantedClique/Eigenvector.html#named-gt">[2]</a>'
            '<a href="CslibFrontier/Algorithms/PlantedClique/Eigenvector.html#a&amp;quot;b">[3]</a>'
            '</li>'
            '<form title="a > b" action="search.html">'
            '<button title="form.action=\'missing.html\'" '
            'onclick="if (x > 0) form.action=\'search.html\';">Go</button>'
            '</form>'
            '<textarea><a href="missing-in-textarea.html"></a></textarea>'
            '</body></html>',
        )
        self.write(
            self.docs / "guide/Chap/index.html",
            '<html><head><base data-x="1>0" href="./../"/></head>'
            '<body><a href="../search.html">Search</a></body></html>',
        )
        check_docs.check_internal_links(self.docs)
        self.assertEqual(
            check_docs.effective_page_dir(
                "guide/Chap/index.html",
                '<html><head><base data-x="1>0" href="./../"/></head><body></body></html>',
            ),
            "guide",
        )
        self.assertNotIn(
            "data",
            check_docs.page_anchors(
                self.docs / "CslibFrontier/Algorithms/PlantedClique/Eigenvector.html"
            ),
        )

        # Broken targets that appear after a quoted `>` must still be reported.
        for html_body, expected_msg in (
            (
                '<a title="a > b" href="missing.html">bad</a>',
                "Broken internal link in references.html: missing.html",
            ),
            (
                '<script data-expr="1>0" src="missing.js"></script>',
                "Broken internal asset in references.html: missing.js",
            ),
            (
                '<form title="a > b" action="missing-search.html"></form>',
                "Broken internal form action in references.html: missing-search.html",
            ),
            (
                '<button title="a > b" onclick="if (x > 0) form.action=\'missing.html\';">Go</button>',
                "Broken internal form action in references.html: missing.html",
            ),
            (
                '<a href="CslibFrontier/Algorithms/PlantedClique/Eigenvector.html#data">script-id</a>',
                "Broken internal anchor in references.html: "
                "CslibFrontier/Algorithms/PlantedClique/Eigenvector.html#data",
            ),
        ):
            with self.subTest(expected=expected_msg):
                self.write(self.docs / "references.html", f'<li id="ref_AKS98"></li>{html_body}')
                with self.assertRaises(ValueError) as error:
                    check_docs.check_internal_links(self.docs)
                self.assertEqual(str(error.exception), expected_msg)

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
        self.assertIn('href=Peer.html#Peer.def', compacted)
        self.assertIn('href=#My.thm', compacted)
        self.assertIn(f'href={check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat', compacted)
        self.assertIn('<x-i><x-a><x-f>{<x-f>n</x-f>', compacted)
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

    def test_compact_docgen_page_unquotes_only_safe_urls(self):
        source = (
            '<a title=\'a > b with href="./not-a-link"\' href="./Peer.html#decl">Peer</a>'
            '<img src="./picture.svg"/>'
            '<img src="./picture.svg" alt="Math"/>'
            '<a href="./Peer.html?left=1&amp;right=2">Query</a>'
        )
        compacted = check_docs.compact_docgen_page("CslibFrontier/Mod.html", source)
        self.assertEqual(compacted, (
            '<a title=\'a > b with href="./not-a-link"\' href=Peer.html#decl>Peer</a>'
            '<img src="picture.svg"/>'
            '<img src=picture.svg alt="Math"/>'
            '<a href="Peer.html?left=1&amp;right=2">Query</a>'
        ))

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

    def test_packed_api_page_preserves_the_introduction_and_declaration_targets(self):
        page = self.docs / "CslibFrontier/A/Mod.html"
        scripts = (
            '<script type="module" src="../../jump-src.js?compact-v2"></script>'
            '<script type="module" src="../../instances.js"></script>'
            '<script defer src="../../mathjax-config.js"></script>'
        )
        intro = '<div class="mod_doc" id="intro">Introduction</div>'
        declaration = '<div class="decl" id="My.thm"><a href="#intro">Intro</a> ∀ n : ℕ</div>'
        body = intro + declaration + '<p>Hypotheses and formal statements.</p>' * 30
        source = f"<html><head>{scripts}</head><body><main>{body}</main></body></html>"
        self.write(page, source)
        self.write(self.docs / "jump-src.js", 'document.addEventListener("DOMContentLoaded", () => {});')
        self.write(self.docs / "instances.js", "// doc-gen4 instance rendering")
        self.write(self.docs / "mathjax-config.js", "MathJax = {};")

        with redirect_stdout(io.StringIO()):
            check_docs.pack_api_pages(self.docs)
        packed = page.read_text()
        self.assertIn(intro, packed)
        self.assertIn('src="../../packed-jump-src.js"', packed)
        self.assertIn('src="../../packed-instances.js"', packed)
        self.assertIn('src="../../packed-mathjax-config.js"', packed)
        self.assertNotIn(declaration, packed)
        self.assertLess(len(packed), len(source))
        self.assertIn(f"<main>{body}</main>", check_docs.read_api_page(page))
        self.assertEqual(check_docs.page_anchors(page), {"intro", "My.thm"})
        self.assertIn('queueMicrotask(', (self.docs / "packed-jump-src.js").read_text())
        self.assertTrue((self.docs / "api-content.js").is_file())
        self.assertEqual(check_docs.pack_api_main(packed), packed)
        with redirect_stdout(io.StringIO()):
            check_docs.check_internal_links(self.docs)

        scripted = source.replace(declaration, declaration + "<script>custom();</script>")
        self.assertEqual(check_docs.pack_api_main(scripted), scripted)

        sorried = source.replace('class="decl"', 'class="decl sorried"')
        packed_sorried = check_docs.pack_api_main(sorried)
        self.assertIn(intro, packed_sorried)
        self.assertNotIn('id="My.thm"', packed_sorried)

    def test_packed_api_pages_are_not_trimmed_or_compacted_again(self):
        page = self.docs / "CslibFrontier/A/Mod.html"
        mathjax = (
            '<script defer="true" src="../../mathjax-config.js"></script>'
            '<script defer="true" '
            'src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js"></script>'
        )
        scripts = '<script type="module" src="../../jump-src.js"></script>' + mathjax
        # The only math on the page is inside a declaration, which packing hides.
        body = ('<div class="mod_doc">Introduction</div>'
                + '<div class="decl" id="My.thm"><p>$x + 1 = 2$</p></div>'
                + '<p>Hypotheses and formal statements.</p>' * 30)
        self.write(page, f"<html><head>{scripts}</head><body><main>{body}</main></body></html>")
        self.write(self.docs / "jump-src.js", 'document.addEventListener("DOMContentLoaded", () => {});')
        self.write(self.docs / "instances.js", "")
        self.write(self.docs / "mathjax-config.js", "MathJax = {};")
        with redirect_stdout(io.StringIO()):
            check_docs.pack_api_pages(self.docs)
        packed = page.read_text()
        self.assertIn('src="../../packed-mathjax-config.js"', packed)
        self.assertIn("tex-mml-chtml.js", packed)
        self.assertNotIn("$x + 1", packed)

        self.assertEqual(check_docs.compact_docgen_page(
            "CslibFrontier/A/Mod.html", packed, alias_classes=True, hydrate_links=True,
        ), packed)
        self.assertIsNone(check_docs.JUMP_SRC_SCRIPT_RE.search(packed))
        self.assertIsNone(check_docs.MATHJAX_SCRIPT_RE.search(
            '<script defer="true" src="../../packed-mathjax-config.js"></script>'))
        message = "The API documentation is already packed. Regenerate it before trimming or compacting."
        for rerun in (check_docs.trim_output, lambda: check_docs.compact_docgen_site(self.docs)):
            with self.subTest(rerun=rerun), self.assertRaises(ValueError) as error:
                rerun()
            self.assertEqual(str(error.exception), message)
        self.assertEqual(page.read_text(), packed)

    def test_compact_docgen_page_reuses_heading_links_in_sidebar(self):
        link = '<a class="break_within" href="#My.thm"><span class="name">My.thm</span></a>'
        entry = '<div class="nav_link">' + link + '</div>'
        nav = '<nav class="internal_nav"><p>Imports</p>' + entry + '</nav>'
        declaration = '<div class="decl" id="My.thm"><span class="decl_name"> ' + link + ' </span></div>'
        text = (
            '<html><head><script type="module" src="../../jump-src.js"></script></head>'
            f'<body>{nav}<main>{declaration}</main></body></html>'
        )
        page = "CslibFrontier/A/Mod.html"
        packed = check_docs.compact_docgen_page(page, text, alias_classes=True, hydrate_links=True)
        self.assertIn('<nav class="internal_nav" data-decl-nav><p>Imports</p></nav>', packed)
        self.assertIn('src="../../jump-src.js?compact-v2"', packed)
        self.assertIn('<span class=dn> <a class=bw href=#My.thm><x-n>My.thm</x-n></a>', packed)
        self.assertEqual(packed.count("href=#My.thm"), 1)
        self.assertEqual(check_docs._scan_html_page(packed).anchors, {"My.thm"})
        self.assertEqual(check_docs.compact_docgen_page(
            page, packed, alias_classes=True, hydrate_links=True,
        ), packed)

        for original in (text.replace(entry, entry.replace("My.thm", "Other")),
                         text.replace(entry, entry + '<p>Extra sidebar content</p>'),
                         text.replace("jump-src.js", "another-script.js")):
            with self.subTest(original=original):
                compact = check_docs.compact_docgen_page(
                    page, original, alias_classes=True, hydrate_links=True,
                )
                self.assertIn('<div class=nl>', compact)
                self.assertNotIn('data-decl-nav', compact)

    def test_compact_docgen_site_hydrates_external_mathlib_and_gh_links(self):
        self.write(self.docs / "style.css", ":root { --header-height: 3em; }\n")
        # Real doc-gen4 static/jump-src.js ends in `})` with no trailing semicolon.
        self.write(
            self.docs / "jump-src.js",
            'document.addEventListener("DOMContentLoaded", () => {\n  const x = 1;\n})\n',
        )
        self.write(
            self.docs.parent / check_docs.EXTERNAL_TARGETS_FILE,
            json.dumps({
                "source": "published",
                "pages": ["Init/Prelude.html"],
                "anchors": {"Init/Prelude.html": ["Nat", "Nat.add_comm'"]},
            }),
        )
        gh_file = "https://github.com/cslib-community/cslib-frontier/blob/abc/CslibFrontier/A/Mod.lean"
        other_gh = "https://github.com/cslib-community/cslib-frontier/blob/abc/Other.lean#L9"
        page_html = (
            '<html lang="en"><head>'
            '<script type="module" src="../.././jump-src.js"></script>'
            '</head><body>'
            f'<nav class="internal_nav"><p class="gh_nav_link"><a href="{gh_file}">source</a></p></nav>'
            '<main><div class="decl" id="My.thm">'
            f'<div class="gh_link"><a href="{gh_file}#L10-L12">source</a></div>'
            f'<div class="gh_link"></div><a href="{gh_file}#L99">outside</a>'
            f'<div class="gh_link"><a href="{other_gh}">source</a></div>'
            f'<div class="decl_type"><a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat">Nat</a>'
            f' <a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat.add_comm\'">add_comm\'</a>'
            f' <a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html?a=1&amp;b=2">Query</a></div>'
            '</div></main></body></html>'
        )
        self.write(self.docs / "CslibFrontier/A/Mod.html", page_html)
        self.write(
            self.docs / "CslibFrontier/A/EmptyNav.html",
            '<html lang="en"><head><script src="../.././jump-src.js" type="module"></script></head>'
            '<body><nav class="internal_nav"><p class="gh_nav_link"><a href="">source</a></p></nav>'
            f'<div class="gh_link"><a href="{gh_file}#L10">source</a></div>'
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat">Nat</a></body></html>',
        )
        self.write(
            self.docs / "CslibFrontier/A/NoJump.html",
            '<html lang="en"><body><!-- mentions jump-src.js -->'
            f'<a href="{check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat">Nat</a></body></html>',
        )
        self.write(
            self.docs / "declarations/declaration-data.bmp",
            json.dumps({
                "modules": {
                    "CslibFrontier.A.Mod": {},
                    "CslibFrontier.A.EmptyNav": {},
                    "CslibFrontier.A.NoJump": {},
                },
                "declarations": {
                    "My.thm": {"docLink": "./CslibFrontier/A/Mod.html#My.thm", "kind": "theorem"},
                },
            }),
        )

        with redirect_stdout(io.StringIO()):
            check_docs.trim_output()

        compacted = (self.docs / "CslibFrontier/A/Mod.html").read_text()
        self.assertIn('<div class="gh_link"><a data-l=L10-L12>source</a></div>', compacted)
        self.assertIn(f'<div class="gh_link"></div><a href={gh_file}#L99>outside</a>', compacted)
        self.assertIn(f'<div class="gh_link"><a href={other_gh}>source</a></div>', compacted)
        self.assertIn('<a data-m=Init/Prelude.html#Nat>Nat</a>', compacted)
        self.assertIn('<a data-m="Init/Prelude.html#Nat.add_comm&#x27;">add_comm\'</a>', compacted)
        self.assertIn('<a data-m="Init/Prelude.html?a=1&amp;b=2">Query</a>', compacted)
        self.assertIn(f'<p class="gh_nav_link"><a href={gh_file}>source</a></p>', compacted)

        empty_nav = (self.docs / "CslibFrontier/A/EmptyNav.html").read_text()
        self.assertIn(f'<div class="gh_link"><a href={gh_file}#L10>source</a></div>', empty_nav)
        self.assertIn('<a data-m=Init/Prelude.html#Nat>Nat</a>', empty_nav)

        no_jump = (self.docs / "CslibFrontier/A/NoJump.html").read_text()
        self.assertIn(f'href={check_docs.MATHLIB_DOCS_URL}Init/Prelude.html#Nat', no_jump)
        self.assertNotIn("data-m=", no_jump)

        js_once = (self.docs / "jump-src.js").read_text()
        self.assertEqual(js_once.count(check_docs.COMPACT_JS_MARKER), 1)
        self.assertIn("\n;(() => {", js_once)
        self.assertIn("site-cite.js", js_once)
        self.assertIn("data-csf-cite-decl", js_once)
        self.assertNotIn("data-csf-cite-decl", compacted)
        css_once = (self.docs / "style.css").read_text()
        self.assertIn(".csf-docgen-cite-btn", css_once)
        self.assertIn(".csf-decl-cite", css_once)
        check_docs.check_internal_links(self.docs)

        # Missing external targets encoded via data-m are still caught by the link checker.
        self.write(self.docs / "CslibFrontier/A/Bad.html", '<a data-m=Init/Prelude.html#Missing>x</a>')
        output = io.StringIO()
        with redirect_stdout(output):
            check_docs.check_internal_links(self.docs)
        self.assertIn("Init/Prelude.html#Missing", output.getvalue())
        (self.docs / "CslibFrontier/A/Bad.html").unlink()

        # Re-running trim_output is byte-for-byte idempotent.
        with redirect_stdout(io.StringIO()):
            check_docs.trim_output()
        self.assertEqual((self.docs / "CslibFrontier/A/Mod.html").read_text(), compacted)
        self.assertEqual((self.docs / "CslibFrontier/A/EmptyNav.html").read_text(), empty_nav)
        self.assertEqual((self.docs / "jump-src.js").read_text(), js_once)

    def test_packed_compacted_page_preserves_decl_nav_hydration_and_citation_controls(self):
        # Cached style.css with an older compact CSS block is upgraded in place.
        self.write(
            self.docs / "style.css",
            ":root { --header-height: 3em; }\n"
            f"{check_docs.COMPACT_CSS_MARKER}\n.old{{color:red}}\n",
        )
        self.write(
            self.docs / "jump-src.js",
            'document.addEventListener("DOMContentLoaded", () => {});\n',
        )
        self.write(self.docs / "instances.js", "// doc-gen4 instance rendering\n")
        gh_file = (
            "https://github.com/cslib-community/cslib-frontier/"
            "blob/0123456789abcdef/CslibFrontier/A/Mod.lean"
        )
        decls = [f"My.thm{i}" for i in range(30)]
        nav_items = "".join(
            f'<div class="nav_link"><a class="break_within" href="../../CslibFrontier/A/Mod.html#{name}">'
            f'<span class="name">{name}</span></a></div>'
            for name in decls
        )
        decl_blocks = "".join(
            f'<div class="decl" id="{name}"><div class="theorem">'
            f'<div class="gh_link"><a href="{gh_file}#L{10 + i}-L{15 + i}">source</a></div>'
            f'<div class="decl_header"><span class="decl_kind">theorem</span> '
            f'<span class="decl_name"> <a class="break_within" href="../../CslibFrontier/A/Mod.html#{name}">'
            f'<span class="name">{name}</span></a> </span></div>'
            f'<p>{"Formalized statement text. " * 25}</p></div></div>'
            for i, name in enumerate(decls)
        )
        page = self.docs / "CslibFrontier/A/Mod.html"
        self.write(
            page,
            '<!DOCTYPE html><html lang="en"><head><meta charset="UTF-8"><title>Mod</title>'
            '<link rel="stylesheet" href="../../style.css">'
            '<script type="module" src="../../jump-src.js"></script>'
            '<script type="module" src="../../instances.js"></script></head>'
            '<body><header><h1 class="header_filename break_within">CslibFrontier.A.Mod</h1></header>'
            '<nav class="internal_nav"><p><a href="#top">return to top</a></p>'
            f'<p class="gh_nav_link"><a href="{gh_file}">source</a></p>{nav_items}</nav>'
            f'<main><div class="mod_doc"><p>Intro</p></div>{decl_blocks}</main></body></html>',
        )

        with redirect_stdout(io.StringIO()):
            check_docs.compact_docgen_site(self.docs)
            check_docs.pack_api_pages(self.docs)

        packed = page.read_text(encoding="utf-8")
        self.assertIn(check_docs.PACKED_API_MAIN_START, packed)
        self.assertIn('data-decl-nav', packed)
        self.assertIn('src="../../packed-jump-src.js"', packed)
        unpacked = check_docs.read_api_page(page)
        self.assertIn('<div class="gh_link"><a data-l=L10-L15>source</a></div>', unpacked)

        packed_js = (self.docs / "packed-jump-src.js").read_text(encoding="utf-8")
        self.assertTrue(packed_js.startswith('import "./api-content.js";\n'))
        self.assertIn("queueMicrotask(", packed_js)
        # Source-link and declaration-nav hydration must both run before the topbar early return
        # and before citation controls wire up `.decl[id]` buttons.
        idx_gh = packed_js.index('.gh_link a[data-l]')
        idx_decl_nav = packed_js.index('.internal_nav[data-decl-nav]')
        idx_topbar = packed_js.index('if (document.getElementById("csf-topbar")) return;')
        idx_cite_decl = packed_js.index('data-csf-cite-decl')
        idx_cite_src = packed_js.index('declBtn.closest(".gh_link")?.querySelector("a[href]")')
        self.assertLess(idx_gh, idx_decl_nav)
        self.assertLess(idx_decl_nav, idx_topbar)
        self.assertLess(idx_topbar, idx_cite_decl)
        self.assertLess(idx_cite_decl, idx_cite_src)
        self.assertEqual(check_docs.COMPACT_JS_BLOCK.count("const nav ="), 1)

        css = (self.docs / "style.css").read_text(encoding="utf-8")
        self.assertEqual(css.count(check_docs.COMPACT_CSS_MARKER), 1)
        self.assertIn(".csf-docgen-cite-btn", css)
        self.assertNotIn(".old{color:red}", css)
        check_docs.check_internal_links(self.docs)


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
        (self.root / "CITATION.cff").write_text(
            (Path(__file__).resolve().parents[1] / "CITATION.cff").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        (self.root / "guide").mkdir()
        (self.root / "docbuild").mkdir()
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

    def test_allow_toolchain_lag_warns_only_when_docs_toolchain_lags(self):
        # Advance root toolchain + root cslib rev while docbuild/guide stay cleanly on v4.36.0-rc1.
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
        self.manifests[""][0]["rev"] = "b"
        self.write_manifests()
        # Strict mode MUST still fail.
        with self.assertRaises(ValueError):
            check_docs.check_config()
        # Lag-tolerant mode succeeds and reports both lagging projects.
        lagging = check_docs.check_config(allow_toolchain_lag=True)
        self.assertEqual(lagging, [
            ("docbuild", "doc-gen4", "leanprover/lean4:v4.36.0-rc1"),
            ("guide", "verso", "leanprover/lean4:v4.36.0-rc1"),
        ])
        stdout = io.StringIO()
        with patch("sys.argv", ["check_docs.py", "--config-only", "--allow-toolchain-lag"]), \
                redirect_stdout(stdout):
            check_docs.main()
        self.assertIn("::warning title=Documentation pins lagging::", stdout.getvalue())
        self.assertIn("leanprover/lean4:v4.37.0-rc1", stdout.getvalue())
        self.assertIn("doc-gen4", stdout.getvalue())
        self.assertIn("verso", stdout.getvalue())

    def test_allow_toolchain_lag_still_enforces_self_consistency_and_bib(self):
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
        self.manifests[""][0]["rev"] = "b"
        # A bibliography that invalidates the documentation cache still fails.
        (self.root / "docbuild/docs").mkdir(parents=True)
        (self.root / "docbuild/docs/references.bib").write_text("")
        self.write_manifests()
        with self.assertRaisesRegex(ValueError, "bibliography"):
            check_docs.check_config(allow_toolchain_lag=True)
        (self.root / "docbuild/docs/references.bib").unlink()
        (self.root / "docbuild/docs/references.bib").symlink_to("missing")
        with self.assertRaisesRegex(ValueError, "bibliography"):
            check_docs.check_config(allow_toolchain_lag=True)
        (self.root / "docbuild/docs/references.bib").unlink()
        # Same-toolchain cslib manifest drift still fails even with --allow-toolchain-lag.
        (self.root / "lean-toolchain").write_text(self.toolchain + "\n")
        with self.assertRaisesRegex(ValueError, "Documentation lockfile differs for cslib"):
            check_docs.check_config(allow_toolchain_lag=True)
        # Flag requires --config-only.
        with patch("sys.argv", ["check_docs.py", "--allow-toolchain-lag"]), \
                redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as raised:
            check_docs.main()
        self.assertEqual(raised.exception.code, 2)

    def test_citation_cff_validation(self):
        repo_root = Path(__file__).resolve().parents[1]
        check_docs.check_citation_cff(repo_root)

        # Stdlib-only path (when PyYAML is absent) validates the real file cleanly.
        with patch.dict(sys.modules, {"yaml": None}):
            check_docs.check_citation_cff(repo_root)

        # Missing CITATION.cff fails check_config.
        cff = self.root / "CITATION.cff"
        valid_text = cff.read_text(encoding="utf-8")
        cff.unlink()
        self.assert_failure("Missing CITATION.cff at repository root")

        # Tab indentation is rejected.
        cff.write_text(valid_text.replace("  - name:", "\t- name:"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "tab indentation"):
            self.check()

        # Wrong cff-version is rejected.
        cff.write_text(valid_text.replace("cff-version: 1.2.0", "cff-version: 1.1.0"), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "cff-version"):
            self.check()

        # Missing upstream CSLib reference is rejected.
        cff.write_text(
            valid_text.replace("https://github.com/leanprover/cslib", "https://example.org/other"),
            encoding="utf-8",
        )
        with self.assertRaisesRegex(ValueError, "leanprover/cslib"):
            self.check()

        # Empty folded block scalar (`message: >-` with no indented lines) is rejected in both paths.
        empty_msg = re.sub(
            r"(?ms)^message: >-\n(?:  [^\n]*\n)+",
            "message: >-\n",
            valid_text,
        )
        self.assertNotEqual(empty_msg, valid_text)
        cff.write_text(empty_msg, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "message"):
            self.check()
        with patch.dict(sys.modules, {"yaml": None}):
            with self.assertRaisesRegex(ValueError, "message"):
                self.check()

        # Restoring valid CFF passes again.
        cff.write_text(valid_text, encoding="utf-8")
        self.check()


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
        discard = self.step(docs, "Unpack the documentation database")
        generate = self.step(docs, "Generate API documentation")
        pack = self.step(docs, "Pack the documentation database")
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
            archive = root / "docbuild/.lake/api-docs-cache.tar"
            for outcome, matched, corrupt, kept in (
                ("success", "docgen-db-v1-abc", False, True),
                ("success", "docgen-db-v1-abc", True, False),
                ("success", "", False, False),
                ("failure", "docgen-db-v1-abc", False, False),
                ("skipped", "", False, False),
            ):
                for path in (db, marker):
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_text("cached")
                subprocess.run(["tar", "-cf", archive, "-C", db.parent, "api-docs.db", "doc-data"],
                               check=True)
                if corrupt:
                    archive.write_bytes(archive.read_bytes()[:700])
                for path in (db, wal, marker):
                    path.write_text("left over")
                env = {
                    **os.environ,
                    "DOCGEN_RESTORE_OUTCOME": outcome,
                    "DOCGEN_MATCHED_KEY": matched,
                }
                subprocess.run(["bash", "-eu", "-c", discard_script], cwd=root, env=env, check=True)
                for path in (db, marker):
                    self.assertEqual(path.read_text() if path.exists() else None,
                                     "cached" if kept else None, (outcome, matched, corrupt))
                self.assertFalse(wal.exists() or archive.exists(), (outcome, matched))

        self.assertIn("python3 -B scripts/check_docs.py --prepare-cache --discard-corrupt", generate)
        self.assertIn("python3 -B scripts/check_docs.py --checkpoint-cache", generate)
        order = [generate.index(part) for part in (
            "--prepare-cache", "scripts/build_api_docs.sh", "--checkpoint-cache")]
        self.assertEqual(order, sorted(order))
        # One file: actions/cache cannot save a directory with as many entries as `doc-data`.
        for text in (restore, save):
            self.assertIn("path: docbuild/.lake/api-docs-cache.tar\n", text)

        self.assertIn("tar -cf docbuild/.lake/api-docs-cache.tar ", pack)
        self.assertIn("continue-on-error: true\n", pack)
        self.assertIn("if: steps.docgen-pack.outcome == 'success'\n", save)
        condition = pack.split("if: >-\n", 1)[1].split("continue-on-error:", 1)[0].strip()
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

    def test_fast_tests_pinned_subsite_caches_and_clean_copies(self):
        repo_root = Path(__file__).resolve().parents[1]
        docs = (repo_root / ".github/workflows/docs.yml").read_text()
        self.assertNotIn("actions/cache@v4", docs)
        fast = self.step(docs, "Run fast website unit tests")
        self.assertLess(
            docs.index("- name: Run fast website unit tests"),
            docs.index("- name: Install pinned Tokei"),
        )
        for needle in (
            "scripts/test_site_shell.py scripts/test_check_docs.py",
            "discover -s tools/class_inclusions -p 'test_*.py'",
            "discover -s tools/maps -p 'test_*.py'",
            "discover -s tools/playground -p 'test_*.py'",
        ):
            self.assertIn(needle, fast)
        pin = "caa296126883cff596d87d8935842f9db880ef25"
        for restore_name, save_name, step_id, path in (
            ("Restore source history cache", "Save source history cache", "stats-cache", "tools/stats/.cache"),
            ("Restore codebase visualization cache", "Save codebase visualization cache", "viz-cache", "tools/viz/.cache"),
        ):
            restore = self.step(docs, restore_name)
            save = self.step(docs, save_name)
            self.assertIn(f"uses: actions/cache/restore@{pin}", restore)
            self.assertIn(f"id: {step_id}", restore)
            self.assertIn(f"path: {path}", restore)
            self.assertIn(f"uses: actions/cache/save@{pin}", save)
            self.assertIn("github.ref == 'refs/heads/main'", save)
            self.assertIn(f"steps.{step_id}.outputs.cache-hit != 'true'", save)
            self.assertIn(f"path: {path}", save)
        self.assertIn("rm -rf docbuild/.lake/build/doc/stats\n          cp -R tools/stats/_site", docs)
        self.assertIn("rm -rf docbuild/.lake/build/doc/viz\n          cp -R tools/viz/_site", docs)
        self.assertIn('rm -rf "$dest"\n              cp -R "$dir/_site" "$dest"', docs)


    def test_frequent_schedule_matches_the_partial_site_condition(self):
        docs = (Path(__file__).resolve().parents[1] / ".github/workflows/docs.yml").read_text()
        crons = re.findall(r'(?m)^    - cron: "(.+)"$', docs)
        self.assertEqual(len(crons), 2)
        self.assertIn(f"FULL_SITE: ${{{{ github.event.schedule != '{crons[1]}' }}}}", docs)
        hours = sorted(int(hour) for cron in crons for hour in cron.split()[1].split(","))
        self.assertEqual(hours, list(range(0, 24, 3)))
        self.assertIn("cancel-in-progress: ${{ github.ref != 'refs/heads/main' }}", docs)

    @unittest.skipUnless(shutil.which("jq"), "needs jq")
    def test_scheduled_builds_keep_one_failure_issue_without_giving_the_build_write_access(self):
        docs = (Path(__file__).resolve().parents[1] / ".github/workflows/docs.yml").read_text()
        build, report = docs.split("\n  report-status:\n")
        self.assertIn("needs: [docs, deploy]\n"
                      "    if: ${{ !cancelled() && github.event_name == 'schedule' }}\n", report)
        self.assertIn("permissions:\n      issues: write\n", report)
        self.assertNotIn("issues: write", build)
        self.assertIn("synced: ${{ steps.sync.outcome == 'success' }}\n", build)
        self.assertIn("id: sync\n", self.step(docs, "Sync site to external object storage"))
        script = textwrap.dedent(report[report.index("run: |\n") + len("run: |\n"):])
        marker = re.search(r'MARKER: "(.+)"', report)[1]

        def expression(name, docs_result, deploy_result, synced):
            text = re.search(rf"{name}: \${{{{ (.+) }}}}", report)[1]
            for key, value in (("needs.*.result", [docs_result, deploy_result]),
                               ("needs.deploy.result", deploy_result),
                               ("needs.docs.outputs.synced", synced)):
                text = text.replace(key, repr(value))
            return str(eval(text.replace("||", " or "), {
                "__builtins__": {}, "contains": lambda values, item: item in values})).lower()

        def issue(number, login, body):
            return {"number": number, "user": {"login": login}, "body": body,
                    "title": "ci: documentation site build failed on main"}

        others = [issue(1, "someone", f"{marker}\ncopied"), issue(2, "github-actions[bot]", "x"),
                  issue(3, "github-actions[bot]", None)]
        ours = [*others, issue(7, "github-actions[bot]", f"{marker}\nfailed")]
        for docs_result, deploy_result, synced, issues, expected in (
            ("failure", "skipped", "false", [], "issue create"),
            ("failure", "skipped", "false", others, "issue create"),
            ("failure", "skipped", "false", ours, ""),
            ("cancelled", "skipped", "false", others, "issue create"),  # out of time
            ("success", "failure", "true", ours, ""),
            ("success", "success", "false", ours, "issue close 7"),
            ("success", "skipped", "true", ours, "issue close 7"),  # external storage only
            ("success", "skipped", "false", ours, ""),  # built, but published nowhere
            ("success", "success", "false", others, ""),
        ):
            with self.subTest(docs=docs_result, deploy=deploy_result, synced=synced,
                              issues=len(issues)), tempfile.TemporaryDirectory() as tmp:
                log, gh = Path(tmp) / "log", Path(tmp) / "gh"
                (Path(tmp) / "issues").write_text(json.dumps(issues))
                gh.write_text(f'#!/bin/sh\nif [ "$1" = api ]; then cat "{tmp}/issues"; '
                              f'elif [ "$2" = close ]; then echo "$1 $2 $3" >> "{log}"; '
                              f'else echo "$1 $2" >> "{log}"; fi\n')
                gh.chmod(0o755)
                results = (docs_result, deploy_result, synced)
                subprocess.run(["bash", "-c", script], check=True, env={
                    "PATH": f"{tmp}:{os.environ['PATH']}", "MARKER": marker, "RUN_URL": "u",
                    "FAILED": expression("FAILED", *results),
                    "PUBLISHED": expression("PUBLISHED", *results),
                    "GITHUB_REPOSITORY": "o/r", "GITHUB_SHA": "s"})
                self.assertEqual(log.read_text().strip() if log.exists() else "", expected)


class ModuleDocstringPrChatterTests(unittest.TestCase):
    def test_detects_pr_review_chatter_in_candidate_module_docstrings(self):
        decoy_like = textwrap.dedent("""\
            /-
            Copyright (c) 2026 Example.
            -/

            module
            -- upstream: candidate

            public import CslibFrontier.Init

            /-!
            # Decoy cores

            * `discrete_mixture` (#12535, in review when this was written): coupling bound.
              The instance is left for when
              #12535 has merged.
            * `fisher_bound` (#12564, under review): needs density.
            * Remaining parts are deferred to a separate follow-up PR under `#4088`.
            * Mirrors Mathlib's `Foo`, and this PR adds `Bar` (opened in PR #9999).
            * Wait for the merge queue after #777 lands; passed CI and agent review.
            -/
        """)
        hits = check_docs.find_pr_chatter_in_text(
            decoy_like, "CslibFrontier/Probability/DecoyCores.lean"
        )
        self.assertEqual(
            [(h["line"], h["match"]) for h in hits],
            [
                (13, "in review"),
                (14, "when #12535 has merged"),
                (16, "under review"),
                (17, "follow-up PR"),
                (18, "this PR"),
                (19, "merge queue"),
            ],
        )

    def test_excludes_upstream_repo_prefixes_and_non_candidate_modules(self):
        # Upstream repo references inside a candidate module docstring produce 0 hits.
        upstream_refs = textwrap.dedent("""\
            module
            -- upstream: candidate

            /-!
            # Clean upstream references

            * Follows leanprover/cslib#1068, in review upstream.
            * Companion to Mathlib PR #1234 is under review and cslib PR (pending review).
            * Further lemmas live in a Mathlib follow-up PR and cslib separate PR.
            * Ported from cslib-community/EpsilonEridani PR #39 and Complexitylib PR #72.
            -/

            /-- Body docstring mentioning this PR in review is outside the module docstring. -/
            theorem ok : True := trivial
        """)
        self.assertEqual(
            check_docs.find_pr_chatter_in_text(upstream_refs, "CslibFrontier/Clean.lean"),
            [],
        )

        # Case-sensitive `PR`/`CI` avoids flagging probability notation (`Pr[...]`) or lowercase text,
        # while upstream citations like `upstream Mathlib PR #1234` also produce 0 hits.
        clean_math = textwrap.dedent("""\
            module
            -- upstream: candidate

            /-!
            # Probability bounds

            * By monotonicity, this Pr[X = 1] bound holds.
            * Similarly this pr holds, passed ci checks nothing, and follow-up Pr[A] ≤ 1.
            * Matches upstream Mathlib PR #1234.
            -/
        """)
        self.assertEqual(
            check_docs.find_pr_chatter_in_text(clean_math, "CslibFrontier/Prob.lean"),
            [],
        )

        # Local-only chatter phrases must NOT be suppressed even right after an upstream repo name.
        local_after_upstream = textwrap.dedent("""\
            module
            -- upstream: candidate

            /-!
            # Local chatter after upstream mentions

            * Matches cslib, this PR proves X.
            * For Mathlib: this PR adds Y.
            * Unlike leanprover/cslib (this PR adds Z).
            * For Mathlib, merge queue holds this.
            * Matches cslib: passed CI today.
            * After Mathlib: opened in PR #999.
            * Matches cslib, agent review note pending.
            * For Mathlib: review note for reviewers.
            * For Mathlib, when this was written.
            -/
        """)
        local_hits = check_docs.find_pr_chatter_in_text(
            local_after_upstream, "CslibFrontier/LocalChatter.lean"
        )
        self.assertEqual(
            [(h["line"], h["match"]) for h in local_hits],
            [
                (7, "this PR"),
                (8, "this PR"),
                (9, "this PR"),
                (10, "merge queue"),
                (11, "passed CI"),
                (12, "opened in PR"),
                (13, "agent review"),
                (14, "review note"),
                (15, "when this was written"),
            ],
        )

        # Non-candidate modules (including `submitted`/`vendored` even with a later `-- upstream: candidate`
        # comment, and candidate markers hidden inside block comments) are skipped.
        for label, src in (
            (
                "submitted-with-later-candidate-comment",
                "module\n-- upstream: submitted #1069\n/-!\nThis PR is in review.\n-/\n"
                "-- upstream: candidate\n",
            ),
            (
                "local-module",
                "module\n-- upstream: local\n/-!\nThis PR is in review.\n-/\n",
            ),
            (
                "unmarked-module",
                "module\n/-!\nThis PR is in review.\n-/\n",
            ),
            (
                "marker-inside-block-comment",
                "/- -- upstream: candidate -/\nmodule\n/-!\nThis PR is in review.\n-/\n",
            ),
            (
                "fake-doc-in-line-comment-and-string",
                'module\n-- upstream: candidate\n-- /-! this PR -/\n'
                'def s := "/-! in review -/"\n/-!\n# Clean module docstring\n-/\n',
            ),
        ):
            with self.subTest(case=label):
                self.assertEqual(
                    check_docs.find_pr_chatter_in_text(src, f"CslibFrontier/{label}.lean"),
                    [],
                )

    def test_scan_pr_chatter_reads_long_module_docstrings_past_4kb(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "CslibFrontier" / "LongDoc.lean"
            target.parent.mkdir(parents=True)
            padding = ("This is clean mathematical documentation prose.\n" * 120)
            self.assertGreater(len(padding), 4096)
            target.write_text(
                "module\n-- upstream: candidate\n\n/-!\n# Long doc\n\n"
                + padding
                + "Deferred to a follow-up PR.\n-/\n",
                encoding="utf-8",
            )
            hits = check_docs.scan_pr_chatter(root=root)
            self.assertEqual(len(hits), 1)
            self.assertEqual(hits[0]["file"], "CslibFrontier/LongDoc.lean")
            self.assertEqual(hits[0]["match"], "follow-up PR")

    def test_scan_pr_chatter_handles_upstream_marker_split_across_4kb_boundary(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Reproducer: 4079-byte `/- ... -/\n` header followed by `-- upstream: candidate\n`
            # cuts byte 4096 right after `-- upstream: cand`!
            header = "/- " + ("x" * 4072) + " -/\n"
            self.assertEqual(len(header), 4079)
            body = "-- upstream: candidate\n/-!\nThis PR is in review.\n-/\n"
            full_text = header + body
            self.assertEqual(full_text[:4096].splitlines()[-1], "-- upstream: cand")
            target = root / "CslibFrontier" / "Boundary.lean"
            target.parent.mkdir(parents=True)
            target.write_text(full_text, encoding="utf-8")
            self.assertEqual(
                check_docs.scan_pr_chatter(root=root),
                check_docs.find_pr_chatter_in_text(full_text, "CslibFrontier/Boundary.lean"),
            )
            self.assertEqual(len(check_docs.scan_pr_chatter(root=root)), 1)

            # Also check when `-- upstream: candidate` ends at exact byte 4096 before `\n`.
            header2 = "/- " + ("x" * 4067) + " -/\n"
            self.assertEqual(len(header2), 4074)
            full_text2 = header2 + body
            self.assertEqual(full_text2[:4096].splitlines()[-1], "-- upstream: candidate")
            target.write_text(full_text2, encoding="utf-8")
            self.assertEqual(
                check_docs.scan_pr_chatter(root=root),
                check_docs.find_pr_chatter_in_text(full_text2, "CslibFrontier/Boundary.lean"),
            )
            self.assertEqual(len(check_docs.scan_pr_chatter(root=root)), 1)

    def test_pr_chatter_rejects_option_like_base_and_ref_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.invalid",
            }
            subprocess.check_call(["git", "init", "-q", "-b", "main"], cwd=repo, env=env)
            lean = repo / "CslibFrontier" / "Mod.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text("module\n-- upstream: candidate\n/-!\nClean.\n-/\n", encoding="utf-8")
            subprocess.check_call(["git", "add", "."], cwd=repo, env=env)
            subprocess.check_call(["git", "commit", "-qm", "base"], cwd=repo, env=env)

            for bad_base, bad_ref in (
                ("--independent", None),
                ("--octopus", "HEAD"),
                ("HEAD", "--all"),
            ):
                with self.subTest(base=bad_base, ref=bad_ref):
                    with self.assertRaises(subprocess.CalledProcessError):
                        check_docs._pr_chatter_git_sources(bad_base, bad_ref, [], root=repo)
                    argv = ["check_docs.py", "--pr-chatter", f"--base={bad_base}"]
                    if bad_ref is not None:
                        argv.append(f"--ref={bad_ref}")
                    err = io.StringIO()
                    with patch.object(check_docs, "ROOT", repo), \
                         patch("sys.argv", argv), \
                         redirect_stderr(err), \
                         self.assertRaises(SystemExit) as cm:
                        check_docs.main()
                    self.assertEqual(cm.exception.code, 1)
                    self.assertIn("Documentation check failed:", err.getvalue())

            # Git timeout also exits cleanly instead of raising an unhandled traceback.
            err = io.StringIO()
            with patch.object(check_docs, "ROOT", repo), \
                 patch.object(
                     check_docs.subprocess,
                     "run",
                     side_effect=subprocess.TimeoutExpired(cmd=["git"], timeout=60.0),
                 ), \
                 patch("sys.argv", ["check_docs.py", "--pr-chatter", "--base=HEAD"]), \
                 redirect_stderr(err), \
                 self.assertRaises(SystemExit) as cm:
                check_docs.main()
            self.assertEqual(cm.exception.code, 1)
            self.assertIn("Documentation check failed:", err.getvalue())

    def test_pr_chatter_diff_and_cli_are_strictly_advisory(self):
        old_text = (
            "module\n-- upstream: candidate\n\n/-!\n"
            "Existing deferred to a follow-up PR.\n-/\n"
        )
        new_text = (
            "module\n-- upstream: candidate\n\n/-!\n"
            "Existing deferred to a follow-up PR.\n"
            "Added (#12535, in review when this was written).\n-/\n"
        )
        diff_hits = check_docs.pr_chatter_changes(
            {"CslibFrontier/A.lean": old_text},
            {"CslibFrontier/A.lean": new_text},
        )
        self.assertEqual([(h["line"], h["match"]) for h in diff_hits], [(6, "in review")])

        # End-to-end CLI `--pr-chatter --base ... --github` emits ::notice and exits 0.
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            env = {
                **os.environ,
                "GIT_AUTHOR_NAME": "Test",
                "GIT_AUTHOR_EMAIL": "test@example.invalid",
                "GIT_COMMITTER_NAME": "Test",
                "GIT_COMMITTER_EMAIL": "test@example.invalid",
            }
            subprocess.check_call(["git", "init", "-q", "-b", "main"], cwd=repo, env=env)
            lean = repo / "CslibFrontier" / "Mod.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text(old_text, encoding="utf-8")
            subprocess.check_call(["git", "add", "."], cwd=repo, env=env)
            subprocess.check_call(["git", "commit", "-qm", "base"], cwd=repo, env=env)
            base = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()

            lean.write_text(new_text, encoding="utf-8")
            summary = repo / "summary.md"
            out = io.StringIO()
            with patch.object(check_docs, "ROOT", repo), \
                 patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(summary)}), \
                 patch("sys.argv", ["check_docs.py", "--pr-chatter", "--base", base, "--github"]), \
                 redirect_stdout(out):
                check_docs.main()
            stdout = out.getvalue()
            self.assertIn("### Module docstring PR-chatter notice (advisory)", stdout)
            self.assertIn("CslibFrontier/Mod.lean:6", stdout)
            self.assertNotIn("follow-up PR", stdout)
            self.assertIn("::notice file=CslibFrontier/Mod.lean,line=6,", stdout)
            self.assertNotIn("::error", stdout)
            self.assertIn("Module docstring PR-chatter notice (advisory)", summary.read_text())

    def test_pr_chatter_scanners_stay_linear_on_adversarial_inputs(self):
        import time

        prefix = "module\n-- upstream: candidate\n\n"
        payloads = (
            ("unclosed-mod-doc", prefix + "/-!" * 5500),
            ("nested-block-comments", prefix + "/- " * 5500),
            ("repeated-when", prefix + "/-!\n" + "when " * 3200 + "\n-/\n"),
            ("repeated-in", prefix + "/-!\n" + "in " * 5500 + "\n-/\n"),
        )
        for label, src in payloads:
            with self.subTest(case=label):
                t0 = time.perf_counter()
                check_docs.find_pr_chatter_in_text(src, "CslibFrontier/Adv.lean")
                elapsed_ms = (time.perf_counter() - t0) * 1000.0
                self.assertLess(elapsed_ms, 150.0, f"{label} took {elapsed_ms:.2f}ms")



class BuildApiDocsTests(unittest.TestCase):
    def test_every_bibliography_file_reaches_docgen(self):
        """doc-gen4 takes one file, so `bib/*.bib` entries must be joined to `references.bib`."""
        for shards in ({"a": "@book{A,}", "b": "@book{B,}\n"}, {}):
            with self.subTest(shards=shards), tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                (root / "scripts").mkdir()
                script = shutil.copy(
                    Path(__file__).with_name("build_api_docs.sh"), root / "scripts")
                (root / "references.bib").write_text("@book{Main,}")
                for name, text in shards.items():
                    (root / "bib").mkdir(exist_ok=True)
                    (root / f"bib/{name}.bib").write_text(text)
                stub = root / "stub/lake"
                stub.parent.mkdir()
                stub.write_text(
                    '#!/usr/bin/env bash\n'
                    'if [[ " $* " == *" bibPrepass "* ]]; then cat "${@: -1}" > received.bib; fi\n')
                stub.chmod(0o755)
                env = {**os.environ, "DOCS_ROOT_MODULE": "Example",
                       "PATH": f"{stub.parent}{os.pathsep}{os.environ['PATH']}"}
                subprocess.run(["bash", script], env=env, check=True)
                self.assertEqual((root / "received.bib").read_text().splitlines(),
                                 ["@book{Main,}", *(text.strip() for text in shards.values())])


if __name__ == "__main__":
    unittest.main()
