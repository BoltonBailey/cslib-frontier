# Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Samuel Schlesinger
"""Checks of the visualization data against this repository's own bibliography and library.

A library change can break these without touching `tools/viz/`, so `source-checks` runs them on every
pull request. Keep this file free of the plotting packages in `requirements.txt`.
"""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))


class LiveRepositoryTests(unittest.TestCase):
    def test_bibliography_has_no_uncleaned_tex(self):
        import repo_meta as rm

        # Verify the repository's entire `references.bib` parses with zero corrupted macros.
        live_repo = Path(__file__).resolve().parents[2]
        if (live_repo / "references.bib").is_file():
            live_bib = rm.parse_bib(live_repo)
            self.assertGreater(len(live_bib), 100)
            for key, entry in live_bib.items():
                for fld in ("authors", "title", "venue", "note"):
                    val = entry.get(fld, "")
                    self.assertNotIn("\\", val, f"uncleaned TeX command in {key}.{fld}: {val!r}")
                    for bad in ("łog", "ømega", "łdots", "łambda", "Standards & Technology"):
                        self.assertNotIn(bad, val, f"corrupted TeX in {key}.{fld}: {val!r}")

    def test_repository_standards_catalogs_are_valid(self):
        import repo_meta as rm
        import standards

        repo = Path(__file__).resolve().parents[2]
        raw_payload = standards.build_payload(repo)
        self.assertGreaterEqual(raw_payload["counts"]["total"], 25)
        self.assertEqual(raw_payload["counts"]["formalized"], 28)
        self.assertEqual(raw_payload["counts"]["foundations_only"], 4)
        self.assertEqual(
            {b["key"] for b in raw_payload["bodies"]},
            {"ietf-cfrg", "nist", "c2sp"},
        )
        # All three per-body Spec-Author Review Guides are preserved and non-empty.
        self.assertEqual(set(raw_payload["review_guides"]), {"ietf-cfrg", "nist", "c2sp"})
        for bkey, steps in raw_payload["review_guides"].items():
            self.assertGreaterEqual(len(steps), 5, f"review guide too short for {bkey}")
        c2sp_body = next(b for b in raw_payload["bodies"] if b["key"] == "c2sp")
        self.assertIn("Honest status on main", c2sp_body["note"])

        referenced_paths: set[str] = set()
        for s in raw_payload["standards"]:
            self.assertTrue(s["spec_id"], s)
            self.assertTrue(s["title"], s)
            self.assertTrue(s["badges"], s)
            self.assertFalse(
                s["id"].startswith(f"{s['body']}-{s['body']}-"),
                f"double-prefixed slug: {s['id']}",
            )
            if s["body"] == "c2sp":
                self.assertTrue(s["foundations_only"], s["id"])
                for disallowed in ("Security Proof", "Asymptotic PPT", "Test Vectors"):
                    self.assertNotIn(disallowed, s["badges"], s["id"])
            if "pqpake" in s["id"]:
                self.assertNotIn("Asymptotic PPT", s["badges"], s["id"])
            if s["id"] == "nist-fips-180-4":
                self.assertNotIn("Security Proof", s["badges"], s["id"])
                self.assertNotIn("Asymptotic PPT", s["badges"], s["id"])
            for mod in s["modules"]:
                rel = Path("CslibFrontier") / (mod.replace(".", "/") + ".lean")
                self.assertTrue((repo / rel).is_file(), f"{s['id']}: missing {rel}")
                referenced_paths.add(rel.as_posix())
            for tp in s["tests"]:
                self.assertTrue((repo / tp).is_file(), f"{s['id']}: missing {tp}")

        # Verify EVERY listed declaration resolves to one of that row's listed modules!
        lib = rm.LibraryIndex(repo, sorted(referenced_paths))
        payload = standards.build_payload(repo, ctx={"lib": lib, "assumptions": rm.parse_assumptions(repo)})
        for s in payload["standards"]:
            row_mods = {f"CslibFrontier.{m}" for m in s["modules"]}
            for raw_decl, full_mod, full_name, line in s["decls"]:
                self.assertTrue(full_mod, f"{s['id']}: unresolved declaration `{raw_decl}`")
                self.assertIn(
                    full_mod,
                    row_mods,
                    f"{s['id']}: `{raw_decl}` resolved to `{full_mod}` ({full_name}:{line}), "
                    f"which is not among this row's modules {sorted(row_mods)}",
                )


if __name__ == "__main__":
    unittest.main()
