"""Unit tests for `scripts/check_bib_sources.py`."""

from __future__ import annotations

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import time
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_bib_sources as cbs  # noqa: E402

SAMPLE_BIB = r"""% Leading comment line

@article{Aaronson2020,
  author  = {Aaronson, Scott},
  title   = {The {Busy Beaver} Frontier},
  journal = {{ACM} {SIGACT} News},
  year    = {2020},
  doi     = {10.1145/3427361.3427369},
  note    = {Locators follow the author's version, https://www.scottaaronson.com/papers/bb.pdf}
}

@techreport{CookMertz2024,
  author      = {Cook, James and Mertz, Ian},
  title       = {Tree Evaluation is in Space {$O(\log n \cdot \log\log n)$}},
  institution = {Electronic Colloquium on Computational Complexity},
  number      = {TR23-174},
  year        = {2023},
  note        = {Conference version in STOC 2024}
}

@book{Hopcroft2006,
  author    = {Hopcroft, John E. and Motwani, Rajeev and Ullman, Jeffrey D.},
  title     = {Introduction to Automata Theory, Languages, and Computation (3rd Edition)},
  publisher = {Addison-Wesley},
  edition   = {3rd},
  year      = {2006},
  isbn      = {0321455363}
}

@article{HoyerLeeSpalek2007,
  author  = {H{\o}yer, Peter and Lee, Troy and {\v{S}}palek, Robert},
  title   = {Negative weights make adversaries stronger},
  journal = {STOC},
  year    = {2007},
  eprint  = {quant-ph/0611054},
  archivePrefix = {arXiv}
}

@book{NisanRoughgardenTardosVazirani2007,
  editor    = {Nisan, Noam and Roughgarden, Tim and Tardos, {\'E}va and Vazirani, Vijay V.},
  title     = {Algorithmic Game Theory},
  publisher = {Cambridge University Press},
  year      = {2007},
  isbn      = {978-0-521-87282-9}
}

@misc{OpenAIDraft2026,
  author       = {{OpenAI}},
  title        = {Matrix Multiplication Draft},
  year         = {2026},
  howpublished = {Preprint},
  note         = {Cited by Pass (arXiv:2610.28627) as the original draft}
}

@misc{Pass2026,
  author        = {Pass, Rafael},
  title         = {Matrix Multiplication from Polynomial Packings},
  year          = {2026},
  eprint        = {2610.28627},
  archivePrefix = {arXiv},
  note          = {Locators follow arXiv:2610.28627v2}
}

@misc{Regev2004,
  author = {Regev, Oded},
  title  = {Lattices in Computer Science, Lecture 3},
  year   = "2004",
  url    = {https://cims.nyu.edu/~regev/teaching/cvp.pdf}
}

@book{Sangiorgi2011,
  author    = {Sangiorgi, Davide},
  title     = {Introduction to Bisimulation and Coinduction},
  publisher = {Cambridge University Press},
  date      = {2011},
  doi       = {10.1017/CBO9780511777110}
}

@incollection{Suri2007,
  author    = {Suri, Siddharth},
  title     = {Computational Evolutionary Game Theory},
  booktitle = {Algorithmic Game Theory},
  year      = {2007},
  isbn      = {0521872820}
}

@article{vanAardenneEhrenfestDeBruijn1951,
  author  = {van Aardenne-Ehrenfest, T. and de Bruijn, N. G.},
  title   = {Circuits and trees in oriented linear graphs},
  journal = {Simon Stevin},
  year    = {1951}
}
"""

SAMPLE_SOURCES = """# Primary sources and provenance

Preamble sentence.

<a id="aaronson20"></a>
## aaronson20

Scott Aaronson.
*The Busy Beaver Frontier*.
ACM SIGACT News, 2020. https://doi.org/10.1145/3427361.3427369 .
Checked firsthand on 2026-11-08: Proposition 1 and Proposition 2.

<a id="cookmertz24"></a>
## cookmertz24

James Cook and Ian Mertz.
*Tree Evaluation is in Space O(log n · log log n)*.
STOC 2024; full report ECCC TR23-174. https://eccc.weizmann.ac.il/report/2023/174/ .
The full text was not inspected.

<a id="cslib"></a>
## cslib

CSLib contributors.
*CSLib*, pinned dependency snapshot.

<a id="hmu06"></a>
## hmu06

John E. Hopcroft, Rajeev Motwani and Jeffrey D. Ullman.
*Introduction to Automata Theory, Languages, and Computation*, third edition.
Addison-Wesley, 2006.
ISBN 0-321-45536-3.

<a id="hls07"></a>
## hls07

Peter Høyer, Troy Lee and Robert Špalek.
"Negative weights make adversaries stronger."
STOC 2007, arXiv:quant-ph/0611054v2.

<a id="pass26"></a>
## pass26

Rafael Pass.
*Matrix Multiplication from Polynomial Packings*.
Preprint, 2026 (bibliography key `Pass2026`).
Checked against the PDF (SHA-256 `deadbeef`), tracking key `hk` in Lemma 2; see also [aaronson20](#aaronson20).

<a id="regev04"></a>
## regev04

Oded Regev.
*Lattices in Computer Science*, Lecture 3, Fall 2004. https://cims.nyu.edu/~regev/teaching/cvp.pdf .
Inspected the lecture notes on 2026-11-08.

<a id="suri07"></a>
## suri07

Siddharth Suri.
"Computational Evolutionary Game Theory."
Chapter 29 of N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, 2007.
ISBN 0521872820.

<a id="vanaardenneehrenfestdebruijn51"></a>
## vanaardenneehrenfestdebruijn51

T. van Aardenne-Ehrenfest and N. G. de Bruijn.
"Circuits and trees in oriented linear graphs."
*Simon Stevin* 28, 203–217, 1951.
"""


class BibParserTests(unittest.TestCase):
    def test_parses_metadata_identifiers_and_tilde_urls(self) -> None:
        entries, errors = cbs.parse_bibtex(SAMPLE_BIB)
        self.assertEqual(errors, [])
        self.assertEqual(len(entries), 11)
        by_key = {e.key: e for e in entries}

        self.assertEqual(by_key["Aaronson2020"].doi, "10.1145/3427361.3427369")
        self.assertIn("Locators follow", by_key["Aaronson2020"].locator_note)
        self.assertEqual(by_key["CookMertz2024"].eccc, "23-174")
        self.assertEqual(by_key["Hopcroft2006"].edition, "3rd")
        self.assertEqual(by_key["HoyerLeeSpalek2007"].arxiv, "quant-ph/0611054")
        self.assertEqual(by_key["HoyerLeeSpalek2007"].authors[0], "Hoyer, Peter")
        self.assertEqual(by_key["Pass2026"].arxiv, "2610.28627")
        self.assertEqual(by_key["Pass2026"].arxiv_version, "v2")
        # Secondary citation in `note` does not claim Pass's arXiv ID for OpenAIDraft2026.
        self.assertEqual(by_key["OpenAIDraft2026"].arxiv, "")
        self.assertEqual(by_key["Regev2004"].url, "https://cims.nyu.edu/~regev/teaching/cvp.pdf")
        self.assertEqual(by_key["Regev2004"].year, "2004")
        self.assertEqual(by_key["Sangiorgi2011"].year, "2011")

        dup_errors, warnings = cbs.check_bib_duplicates(entries)
        self.assertEqual(dup_errors, [])
        self.assertEqual(warnings, [])

    def test_rejects_malformed_unsorted_and_duplicate_entries(self) -> None:
        bad_cases = (
            ("stray text\n@book{A2020, title={T}, year={2020}}\n", "unexpected text"),
            ("@bogus{A2020, title={T}, year={2020}}\n", "non-standard type"),
            ("@book{A2020, title={{unclosed}\n", "unbalanced braces"),
            ("@book{A2020, title={unclosed, year={2020}}\n", "missing its closing"),
            ('@book{A2020, title="unclosed}\n', "unclosed quote"),
            ("@book{A2020, title={T}, title={T2}, year={2020}}\n", "repeats field `title`"),
            ("@book{A2020, title={T} year={2020}}\n", "missing a comma"),
            ("@book{A2020, author={X}, year={2020}}\n", "missing a non-empty `title`"),
            ("@book{A2020, title={T}, year={20xx}}\n", "malformed `year`"),
            (
                "@article{A2020, title={T}, year={2020}, doi={https://doi.org/10.1000/xyz}}\n",
                "URL/prefix in `doi`",
            ),
            ("@article{A2020, title={T}, year={2020}, doi={not-a-doi}}\n", "malformed `doi`"),
            (
                "@misc{A2020, title={T}, year={2020}, eprint={arXiv:2401.01234}, archivePrefix={arXiv}}\n",
                "includes `arXiv:` prefix",
            ),
            (
                "@misc{A2020, title={T}, year={2020}, eprint={bad}, archivePrefix={arXiv}}\n",
                "malformed arXiv `eprint`",
            ),
            (
                "@book{B2020, title={B}, year={2020}}\n@book{A2020, title={A}, year={2020}}\n",
                "sorted case-insensitively",
            ),
            (
                "@book{Alpha2020, title={A}, year={2020}}\n@book{alpha2020, title={B}, year={2020}}\n",
                "duplicate key",
            ),
        )
        for text, expected in bad_cases:
            with self.subTest(expected=expected):
                _, errors = cbs.parse_bibtex(text)
                self.assertTrue(any(expected in e for e in errors), errors)

    def test_detects_and_allowlists_duplicate_identifiers(self) -> None:
        bib = """
@article{Alpha2020,
  title = {Part I},
  year  = {2020},
  doi   = {10.1145/1234.5678},
  eprint = {2001.00001},
  archivePrefix = {arXiv}
}

@article{Beta2021,
  title = {Part II},
  year  = {2021},
  doi   = {10.1145/1234.5678},
  eprint = {2001.00001v3},
  archivePrefix = {arXiv}
}
"""
        entries, parse_errors = cbs.parse_bibtex(bib)
        self.assertEqual(parse_errors, [])
        dup_errors, _ = cbs.check_bib_duplicates(entries)
        self.assertEqual(len(dup_errors), 2)
        self.assertTrue(any("duplicate DOI `10.1145/1234.5678`" in e for e in dup_errors))
        self.assertTrue(any("ALLOWED_DUPLICATE_DOIS" in e for e in dup_errors))
        self.assertTrue(any("duplicate arXiv ID `2001.00001`" in e for e in dup_errors))
        self.assertTrue(any("ALLOWED_DUPLICATE_ARXIV" in e for e in dup_errors))

        dup_errors, warnings = cbs.check_bib_duplicates(
            entries,
            allowed_dois={"10.1145/1234.5678": "two-part paper"},
            allowed_arxiv={"2001.00001": "conference and journal share preprint", "9999.99999": "old"},
        )
        self.assertEqual(dup_errors, [])
        self.assertTrue(any("allowlisted duplicate DOI" in w for w in warnings))
        self.assertTrue(any("stale allowlisted duplicate arXiv ID `9999.99999`" in w for w in warnings))

    def test_clean_latex_preserves_macros_relations_and_escaped_braces(self) -> None:
        cases = (
            (
                r"Tree Evaluation is in Space {$O(\log n \cdot \log\log n)$}",
                "Tree Evaluation is in Space O(log n · log log n)",
            ),
            (
                r"Formulae in the Basis {$\{\wedge, \vee, \neg\}$}",
                "Formulae in the Basis {wedge, vee, neg}",
            ),
            (
                r"Separating {$\mathrm{NP}^A \cap \mathrm{coNP}^A$} from {$\mathrm{P}^A$}",
                "Separating NP^A cap coNP^A from P^A",
            ),
            (
                r"Proof of {$\omega \le 9/4$} and {$a \leq b \neq c \ge d \ne e$}",
                "Proof of omega <= 9/4 and a <= b != c >= d != e",
            ),
            (
                r"Predicting {\{0, 1\}}-Functions and {\{0, \ldots, n\}}-Classes",
                "Predicting {0, 1}-Functions and {0, ..., n}-Classes",
            ),
            (
                r"Norms in {$\ell_2$} and {$\ell_\infty$} with {\L}ukasiewicz and {\l}ojasiewicz",
                "Norms in l_2 and l_infty with Lukasiewicz and lojasiewicz",
            ),
            (
                r"{\v{S}}palek, \v s, \c{c}, \H{o}, V\'{\i}ctor, Fra\"{\i}sse, {$\delta + \rho$}",
                "Spalek, s, c, o, Victor, Fraisse, delta + rho",
            ),
            (
                r"\href{https://x.org}{Title}",
                "Title",
            ),
            (
                r"See \href{https://x.org/a{b}c}{The {Busy Beaver} Frontier} and \emph{\href{https://y.org}{Notes}}",
                "See The Busy Beaver Frontier and Notes",
            ),
            (
                r"\href{https://x.org}{\emph{Nested} \href{https://y.org}{Link}} and \href{https://z.org}{\{0, 1\}}",
                "Nested Link and {0, 1}",
            ),
        )
        for raw, expected in cases:
            with self.subTest(raw=raw):
                self.assertEqual(cbs.clean_latex(raw), expected)

        # Linear-time safety on adversarial unclosed `\href{` sequences.
        t0 = time.monotonic()
        cbs.clean_latex(r"\href{" * 500)
        self.assertLess(time.monotonic() - t0, 0.5)

    def test_legacy_multiletter_arxiv_and_wrapped_urls(self) -> None:
        bib = r"""
@article{StatMech2001,
  author        = {Doe, Jane},
  title         = {Spin Glasses},
  year          = {2001},
  eprint        = {cond-mat.stat-mech/0102034},
  archivePrefix = {arXiv}
}

@misc{WrappedArxiv2024,
  author = {Smith, Alex},
  title  = {Wrapped ArXiv URL},
  year   = {2024},
  url    = {\url{https://arxiv.org/abs/2401.12345v2}}
}

@article{WrappedDoi2024,
  author = {Smith, Alex},
  title  = {Wrapped DOI URL},
  year   = {2024},
  url    = {\url{https://doi.org/10.1145/1234\_5678}}
}
"""
        entries, errors = cbs.parse_bibtex(bib)
        self.assertEqual(errors, [])
        by_key = {e.key: e for e in entries}
        self.assertEqual(by_key["StatMech2001"].arxiv, "cond-mat.stat-mech/0102034")
        self.assertEqual(by_key["WrappedArxiv2024"].arxiv, "2401.12345")
        self.assertEqual(by_key["WrappedArxiv2024"].arxiv_version, "v2")
        self.assertEqual(by_key["WrappedDoi2024"].doi, "10.1145/1234_5678")

        for legacy in ("cond-mat.stat-mech/0102034", "cond-mat.mes-hall/0501234",
                       "physics.comp-ph/0601001", "cs.CC/0102034"):
            with self.subTest(legacy=legacy):
                self.assertIsNotNone(cbs.ARXIV_ID_RE.fullmatch(legacy))
        # Linear-time safety on adversarial hyphenated inputs.
        t0 = time.monotonic()
        self.assertIsNone(cbs.ARXIV_ID_RE.fullmatch("a-" * 150 + "a!"))
        self.assertLess(time.monotonic() - t0, 0.5)

    def test_split_people_preserves_braced_corporate_authors(self) -> None:
        self.assertEqual(
            cbs.split_people("{National Institute of Standards and Technology}"),
            ("National Institute of Standards and Technology",),
        )
        self.assertEqual(
            cbs.split_people(
                "{ACM} and {National Institute of Standards and Technology} and H{\\o}yer, Peter"
            ),
            ("ACM", "National Institute of Standards and Technology", "Hoyer, Peter"),
        )

    def test_parse_bibtex_trailing_backslash_inline_comments_and_unclosed_after_error(self) -> None:
        good = (
            "@article{Alpha2020,\n"
            "  title = {Trailing Backslash\\\\} % inline comment before comma\n"
            "  ,\n"
            "  author = {{National Institute of Standards and Technology}}, % trailing comment\n"
            "  year = {2020} % comment before closing brace\n"
            "}\n"
        )
        entries, errors = cbs.parse_bibtex(good)
        self.assertEqual(errors, [])
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0].title, "Trailing Backslash")
        self.assertEqual(entries[0].authors, ("National Institute of Standards and Technology",))

        # An error in an earlier entry must not suppress a missing closing brace on a later entry.
        two_errors = (
            "@book{Alpha2020, title = {First}, year = {20xx}}\n"
            "@book{Beta2021, title = {Unclosed}, year = {2021}\n"
        )
        _, errs = cbs.parse_bibtex(two_errors)
        self.assertTrue(any("Alpha2020" in e and "malformed `year`" in e for e in errs), errs)
        self.assertTrue(any("Beta2021" in e and "missing its closing `}`" in e for e in errs), errs)


class SourceMatchTests(unittest.TestCase):
    def test_deterministic_multi_signal_matching_and_chapter_isbn_safety(self) -> None:
        bib_entries, bib_errors = cbs.parse_bibtex(SAMPLE_BIB)
        src_entries, src_errors = cbs.parse_sources_md(SAMPLE_SOURCES)
        self.assertEqual((bib_errors, src_errors), ([], []))

        matches, match_errors = cbs.match_sources_to_bib(bib_entries, src_entries)
        self.assertEqual(match_errors, [])

        pairs = {sid: (m.bib_key, m.method) for sid, m in matches.items()}
        self.assertEqual(pairs["aaronson20"], ("Aaronson2020", "doi"))
        self.assertEqual(pairs["cookmertz24"], ("CookMertz2024", "eccc"))
        self.assertEqual(pairs["hmu06"], ("Hopcroft2006", "title_author_year"))
        self.assertEqual(pairs["hls07"], ("HoyerLeeSpalek2007", "arxiv"))
        self.assertEqual(pairs["pass26"], ("Pass2026", "explicit_key"))
        self.assertEqual(pairs["regev04"], ("Regev2004", "url"))
        # Chapter sharing the volume ISBN matches Suri2007, never NisanRoughgardenTardosVazirani2007.
        self.assertEqual(pairs["suri07"], ("Suri2007", "title_author_year"))
        self.assertEqual(
            pairs["vanaardenneehrenfestdebruijn51"],
            ("vanAardenneEhrenfestDeBruijn1951", "title_author_year"),
        )
        self.assertNotIn("cslib", pairs)

        by_id = {s.source_id: s for s in src_entries}
        self.assertTrue(by_id["aaronson20"].checked_firsthand)
        self.assertTrue(by_id["pass26"].checked_firsthand)
        self.assertFalse(by_id["cookmertz24"].checked_firsthand)

    def test_reports_broken_source_anchors_links_and_explicit_keys(self) -> None:
        bad_sources = """# Sources

<a id="alpha"></a>
## wrong_heading

Author. *Title*, 2020 (bibliography key `NoSuchKey`). See [missing](#gone).

<a id="empty"></a>
## empty
"""
        bib_entries, _ = cbs.parse_bibtex(SAMPLE_BIB)
        src_entries, src_errors = cbs.parse_sources_md(bad_sources)
        _, match_errors = cbs.match_sources_to_bib(bib_entries, src_entries)
        all_errors = src_errors + match_errors
        self.assertTrue(any("does not match anchor `alpha`" in e for e in all_errors), all_errors)
        self.assertTrue(any("empty body" in e for e in all_errors), all_errors)
        self.assertTrue(any("missing anchor `#gone`" in e for e in all_errors), all_errors)
        self.assertTrue(any("`NoSuchKey`" in e for e in all_errors), all_errors)


class EndToEndAndCliTests(unittest.TestCase):
    def _make_repo(self, root: Path, extra_source: str = "") -> None:
        (root / "references.bib").write_text(SAMPLE_BIB, encoding="utf-8")
        (root / "manual" / "programs-crypto-and-probability").mkdir(parents=True)
        (root / "manual" / "sources.md").write_text(SAMPLE_SOURCES + extra_source, encoding="utf-8")
        (root / "manual" / "programs-crypto-and-probability" / "assumptions.md").write_text(
            "| `A` | standard | [Regev2004] | — | — |\n",
            encoding="utf-8",
        )
        mod = root / "CslibFrontier" / "Sample.lean"
        mod.parent.mkdir(parents=True)
        mod.write_text(
            "/-! # Sample\n"
            "Cites [Aaronson2020, Proposition 1] and [CookMertz2024; Pass2026].\n"
            "Ignores code `[Suri2007]`, link [Sangiorgi2011](https://example.com),\n"
            "and /- nested comment -/ cites [Hopcroft2006].\n"
            "> Blockquote [Regev2004] is ignored.\n"
            "-/\n"
            'def notADoc : String := "/-- string literal [Sangiorgi2011] -/"\n'
            "-- Line comment [Sangiorgi2011] is not a docstring citation.\n"
            "/- Ordinary block comment [Sangiorgi2011] is ignored too. -/\n",
            encoding="utf-8",
        )
        res = root / "CslibFrontierResults" / "Entries" / "Sample.lean"
        res.parent.mkdir(parents=True)
        res.write_text(
            'register_result "busy-beaver" where\n'
            '  title := "Busy Beaver"\n'
            '  sources := [{ paper := Aaronson2020, theorem := "Prop 1", locator := "p. 2" }]\n'
            '  -- paper := CookMertz2024\n'
            '  /- paper := Pass2026 -/\n'
            '  scope := "-- fake paper := Hopcroft2006 and register_result \\"ghost\\" paper := Suri2007"\n'
            '-- register_result "commented-out" where sources := [{ paper := Sangiorgi2011 }]\n',
            encoding="utf-8",
        )

    def test_cli_check_report_summary_and_export_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._make_repo(root)
            export_path = root / "out" / "bib.json"

            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cbs.main(["--root", str(root), "--check", "--export-json", str(export_path)])
            self.assertEqual((rc, err.getvalue()), (0, ""))
            self.assertIn("bibliography hygiene ok", out.getvalue())

            exported = json.loads(export_path.read_text(encoding="utf-8"))
            self.assertEqual(exported["schema_version"], 1)
            self.assertEqual(exported["summary"]["bib_entries"], 11)
            self.assertEqual(exported["summary"]["sources_matched"], 8)
            self.assertEqual(exported["summary"]["sources_non_bib_anchors"], 1)
            entries = {e["key"]: e for e in exported["entries"]}
            self.assertEqual(entries["Aaronson2020"]["citing_modules"], ["CslibFrontier/Sample.lean"])
            self.assertEqual(entries["Aaronson2020"]["citing_results"], ["busy-beaver"])
            # Comments and string literals in CslibFrontierResults/ must not count as citations.
            for fake_key in ("CookMertz2024", "Pass2026", "Hopcroft2006", "Suri2007", "Sangiorgi2011"):
                self.assertEqual(entries[fake_key]["citing_results"], [], fake_key)
            self.assertEqual(entries["Aaronson2020"]["source_notes"][0]["source_id"], "aaronson20")
            self.assertEqual(entries["Hopcroft2006"]["citing_module_count"], 1)
            self.assertEqual(entries["Suri2007"]["citing_module_count"], 0)
            self.assertEqual(entries["Sangiorgi2011"]["citing_module_count"], 0)
            self.assertTrue(entries["Regev2004"]["cited_in_assumptions"])
            self.assertIn("Sangiorgi2011", exported["unused_bib_keys"])
            self.assertNotIn("Regev2004", exported["unused_bib_keys"])

            rep_out = io.StringIO()
            with contextlib.redirect_stdout(rep_out):
                self.assertEqual(cbs.main(["--root", str(root), "--report"]), 0)
            self.assertIn("# Bibliography Cross-Index Report", rep_out.getvalue())
            self.assertIn("`Aaronson2020`", rep_out.getvalue())

            sum_out = io.StringIO()
            with contextlib.redirect_stdout(sum_out):
                self.assertEqual(
                    cbs.main(["--root", str(root), "--summary-json", "--with-citations"]), 0
                )
            summary = json.loads(sum_out.getvalue())
            self.assertTrue(summary["ok"])
            self.assertEqual(summary["bib_cited_in_library"], 4)
            self.assertEqual(summary["bib_cited_in_results"], 1)

    def test_new_unmatched_source_entry_fails_check(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._make_repo(
                root,
                extra_source=(
                    "\n<a id=\"brandnew26\"></a>\n## brandnew26\n\n"
                    "Jane Doe.\n*Completely Unregistered Paper*, 2026.\n"
                ),
            )
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cbs.main(["--root", str(root), "--check"])
            self.assertEqual(rc, 1)
            self.assertIn("`brandnew26` does not match any entry", err.getvalue())


class ShardedBibliographyTests(unittest.TestCase):
    def _write_minimal_sources(self, root: Path, content: str) -> None:
        (root / "manual").mkdir(parents=True, exist_ok=True)
        (root / "manual" / "sources.md").write_text(content, encoding="utf-8")

    def test_loads_references_bib_plus_sorted_bib_shards_deterministically(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@article{Middle2020,\n"
                "  author = {Miller, Ada},\n"
                "  title  = {Middle Paper},\n"
                "  year   = {2020}\n"
                "}\n",
                encoding="utf-8",
            )
            bib_dir = root / "bib"
            bib_dir.mkdir()
            (bib_dir / "crypto.bib").write_text(
                "@inproceedings{Zeta2025,\n"
                "  author    = {Zhang, Bo},\n"
                "  title     = {Zero-Knowledge Shard},\n"
                "  booktitle = {CRYPTO},\n"
                "  year      = {2025},\n"
                "  doi       = {10.1007/978-3-031-00001-0_1}\n"
                "}\n",
                encoding="utf-8",
            )
            (bib_dir / "complexity.bib").write_text(
                "@article{Alpha2024,\n"
                "  author = {Alon, Noga},\n"
                "  title  = {Alpha Complexity Shard},\n"
                "  year   = {2024},\n"
                "  eprint = {2401.99999},\n"
                "  archivePrefix = {arXiv}\n"
                "}\n",
                encoding="utf-8",
            )
            self._write_minimal_sources(
                root,
                "# Sources\n\n"
                '<a id="alpha24"></a>\n## alpha24\n\n'
                "Noga Alon.\n*Alpha Complexity Shard*, arXiv:2401.99999, 2024.\n\n"
                '<a id="zeta25"></a>\n## zeta25\n\n'
                "Bo Zhang.\n*Zero-Knowledge Shard*, https://doi.org/10.1007/978-3-031-00001-0_1 .\n",
            )
            mod = root / "CslibFrontier" / "Crypto" / "ShardDemo.lean"
            mod.parent.mkdir(parents=True)
            mod.write_text("/-! Cites [Alpha2024] and [Zeta2025]. -/\n", encoding="utf-8")

            export_path = root / "export.json"
            out, err = io.StringIO(), io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                rc = cbs.main(["--root", str(root), "--check", "--export-json", str(export_path)])
            self.assertEqual((rc, err.getvalue()), (0, ""))
            self.assertIn("3 bibliography entries (3 files)", out.getvalue())

            exported = json.loads(export_path.read_text(encoding="utf-8"))
            self.assertEqual(
                exported["summary"]["bib_files"],
                ["references.bib", "bib/complexity.bib", "bib/crypto.bib"],
            )
            self.assertEqual(
                [e["key"] for e in exported["entries"]],
                ["Alpha2024", "Middle2020", "Zeta2025"],
            )
            by_key = {e["key"]: e for e in exported["entries"]}
            self.assertEqual(by_key["Alpha2024"]["file"], "bib/complexity.bib")
            self.assertEqual(by_key["Middle2020"]["file"], "references.bib")
            self.assertEqual(by_key["Zeta2025"]["file"], "bib/crypto.bib")
            self.assertEqual(by_key["Zeta2025"]["citing_modules"], ["CslibFrontier/Crypto/ShardDemo.lean"])
            self.assertEqual(by_key["Alpha2024"]["source_notes"][0]["source_id"], "alpha24")
            self.assertEqual(by_key["Zeta2025"]["source_notes"][0]["source_id"], "zeta25")

            # Verify tools/viz/repo_meta.py loads the same sharded layout deterministically.
            viz_dir = cbs.ROOT / "tools" / "viz"
            sys.path.insert(0, str(viz_dir))
            try:
                import repo_meta as rm  # noqa: E402
            finally:
                if sys.path and sys.path[0] == str(viz_dir):
                    sys.path.pop(0)
            viz_bib = rm.parse_bib(root)
            self.assertEqual(list(viz_bib), ["Alpha2024", "Middle2020", "Zeta2025"])
            self.assertEqual(viz_bib["Alpha2024"]["file"], "bib/complexity.bib")
            self.assertEqual(viz_bib["Alpha2024"]["line"], 1)
            self.assertEqual(viz_bib["Middle2020"]["file"], "references.bib")
            self.assertEqual(viz_bib["Zeta2025"]["file"], "bib/crypto.bib")
            self.assertEqual(viz_bib["Zeta2025"]["doi"], "10.1007/978-3-031-00001-0_1")

    def test_rejects_cross_file_duplicate_keys_and_identifiers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@article{Regev2009,\n"
                "  author = {Regev, Oded},\n"
                "  title  = {On Lattices},\n"
                "  year   = {2009},\n"
                "  doi    = {10.1145/1568318.1568324}\n"
                "}\n",
                encoding="utf-8",
            )
            bib_dir = root / "bib"
            bib_dir.mkdir()
            (bib_dir / "crypto.bib").write_text(
                "@article{DuplicateDoi2009,\n"
                "  author = {Regev, Oded},\n"
                "  title  = {On Lattices Copy},\n"
                "  year   = {2009},\n"
                "  doi    = {10.1145/1568318.1568324}\n"
                "}\n\n"
                "@article{regev2009,\n"
                "  author = {Regev, Oded},\n"
                "  title  = {Case Folded Duplicate},\n"
                "  year   = {2009}\n"
                "}\n",
                encoding="utf-8",
            )
            self._write_minimal_sources(root, "# Sources\n")

            index = cbs.analyze(root=root)
            self.assertTrue(
                any(
                    "bib/crypto.bib:" in e
                    and "duplicate key `regev2009`" in e
                    and "references.bib:1" in e
                    for e in index.errors
                ),
                index.errors,
            )
            self.assertTrue(
                any(
                    "duplicate DOI `10.1145/1568318.1568324`" in e
                    and "references.bib:L1" in e
                    and "bib/crypto.bib:L1" in e
                    for e in index.errors
                ),
                index.errors,
            )

            viz_dir = cbs.ROOT / "tools" / "viz"
            sys.path.insert(0, str(viz_dir))
            try:
                import repo_meta as rm  # noqa: E402
            finally:
                if sys.path and sys.path[0] == str(viz_dir):
                    sys.path.pop(0)
            with self.assertRaisesRegex(ValueError, "Duplicate BibTeX key `regev2009`"):
                rm.parse_bib(root)

    def test_rejects_unsorted_shard_nested_shard_and_symlinked_shard(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@book{Base2020, title = {Base}, year = {2020}}\n",
                encoding="utf-8",
            )
            bib_dir = root / "bib"
            (bib_dir / "nested").mkdir(parents=True)
            (bib_dir / "misc.bib").write_text(
                "@book{Zeta2020, title = {Z}, year = {2020}}\n"
                "@book{Alpha2020, title = {A}, year = {2020}}\n",
                encoding="utf-8",
            )
            (bib_dir / "nested" / "sub.bib").write_text(
                "@book{Sub2020, title = {S}, year = {2020}}\n",
                encoding="utf-8",
            )
            outside = root / "outside.bib"
            outside.write_text("@book{Out2020, title = {O}, year = {2020}}\n", encoding="utf-8")
            (bib_dir / "link.bib").symlink_to(outside)
            self._write_minimal_sources(root, "# Sources\n")

            index = cbs.analyze(root=root)
            self.assertTrue(any("bib/misc.bib:2:" in e and "sorted" in e for e in index.errors), index.errors)
            self.assertTrue(any("nested bibliography shards" in e for e in index.errors), index.errors)
            self.assertTrue(any("bib/link.bib: bibliography shard must not be a symlink" in e for e in index.errors), index.errors)

    def test_explicit_bib_override_stays_isolated_and_shards_only_layout_works(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bib_dir = root / "bib"
            bib_dir.mkdir()
            (bib_dir / "crypto.bib").write_text(
                "@article{ShardOnly2026,\n"
                "  author = {Doe, Jane},\n"
                "  title  = {Shard Only Entry},\n"
                "  year   = {2026}\n"
                "}\n",
                encoding="utf-8",
            )
            custom = root / "single.bib"
            custom.write_text(
                "@article{SingleOnly2026,\n"
                "  author = {Smith, Alex},\n"
                "  title  = {Single Override},\n"
                "  year   = {2026}\n"
                "}\n",
                encoding="utf-8",
            )
            self._write_minimal_sources(root, "# Sources\n")

            # Without references.bib, shards alone still load cleanly.
            shard_index = cbs.analyze(root=root)
            self.assertEqual(shard_index.errors, [])
            self.assertEqual([e.key for e in shard_index.bib_entries], ["ShardOnly2026"])

            # Passing `--bib` without `--bib-dir` loads only that file.
            single_index = cbs.analyze(root=root, bib_path=custom)
            self.assertEqual(single_index.errors, [])
            self.assertEqual([e.key for e in single_index.bib_entries], ["SingleOnly2026"])


class CommittedBibliographyTests(unittest.TestCase):
    def test_committed_bibliography_and_sources_pass_check(self) -> None:
        index = cbs.analyze(cbs.ROOT, include_citations=False)
        self.assertEqual(index.errors, [], "\n".join(index.errors))
        self.assertGreater(len(index.bib_entries), 1500)
        self.assertGreater(len(index.matches), 600)
        self.assertEqual(index.stale_legacy_allowlist, [])
        by_key = {e.key: e for e in index.bib_entries}
        self.assertEqual(
            by_key["NISTFIPS203"].authors,
            ("National Institute of Standards and Technology",),
        )
        self.assertIn("· log log n", by_key["CookMertz2024"].title)
        self.assertIn("omega <= 9/4", by_key["Pass2026"].title)
        self.assertIn("{0, 1}-Functions", by_key["HausslerLittlestoneWarmuth1994"].title)

    def test_committed_bibliography_parses_cleanly_in_viz_repo_meta(self) -> None:
        viz_dir = cbs.ROOT / "tools" / "viz"
        sys.path.insert(0, str(viz_dir))
        try:
            import repo_meta as rm  # noqa: E402
        finally:
            if sys.path and sys.path[0] == str(viz_dir):
                sys.path.pop(0)
        live_bib = rm.parse_bib(cbs.ROOT)
        self.assertGreater(len(live_bib), 100)
        for key, entry in live_bib.items():
            for fld in ("authors", "title", "venue", "note"):
                val = entry.get(fld, "")
                self.assertNotIn("\\", val, f"uncleaned TeX command in {key}.{fld}: {val!r}")
                for bad in ("łog", "ømega", "łdots", "łambda", "Standards & Technology"):
                    self.assertNotIn(bad, val, f"corrupted TeX in {key}.{fld}: {val!r}")

    def test_sharded_sources_md_matching_and_duplicate_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "references.bib").write_text(
                "@article{Alpha2024,\n  author = {Alon, Noga},\n  title = {Alpha},\n  year = {2024}\n}\n\n"
                "@article{Beta2025,\n  author = {Boppana, Ravi},\n  title = {Beta},\n  year = {2025}\n}\n",
                encoding="utf-8",
            )
            (root / "manual" / "sources").mkdir(parents=True)
            (root / "manual" / "sources.md").write_text(
                '<a id="alpha2024"></a>\n## alpha2024\nNoga Alon, Alpha (2024). Key `Alpha2024`.\n',
                encoding="utf-8",
            )
            (root / "manual" / "sources" / "complexity.md").write_text(
                '<a id="beta2025"></a>\n## beta2025\nRavi Boppana, Beta (2025). Key `Beta2025`.\n',
                encoding="utf-8",
            )
            report = cbs.analyze(root=root, legacy_unmatched=frozenset(), non_bib_anchors=frozenset())
            self.assertEqual(report.errors, [])
            self.assertEqual(report.sources_files, ("manual/sources.md", "manual/sources/complexity.md"))
            self.assertEqual(set(report.matches), {"alpha2024", "beta2025"})
            exported = cbs.build_export_json(report)
            beta_rec = next(e for e in exported["entries"] if e["key"] == "Beta2025")
            self.assertEqual(beta_rec["source_notes"][0]["file"], "manual/sources/complexity.md")

            (root / "manual" / "sources" / "dup.md").write_text(
                '<a id="alpha2024"></a>\n## alpha2024\nDuplicate. Key `Alpha2024`.\n',
                encoding="utf-8",
            )
            dup_report = cbs.analyze(root=root, legacy_unmatched=frozenset(), non_bib_anchors=frozenset())
            self.assertTrue(
                any("duplicate source anchor `alpha2024`" in e and "manual/sources.md" in e for e in dup_report.errors),
                dup_report.errors,
            )


if __name__ == "__main__":
    unittest.main()
