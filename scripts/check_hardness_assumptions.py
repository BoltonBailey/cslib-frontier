#!/usr/bin/env python3
"""Keep the named assumptions of security theorems cited, or documented as novel (#5578).

Usage: python3 scripts/check_hardness_assumptions.py [--report | --list] [--update-baseline]
           [--json FILE] [--summary-json] [--no-build-check] [--scan-output FILE]
           [--results-export FILE] [--baseline FILE]
       python3 scripts/check_hardness_assumptions.py --check-locator-ratchet [--base REF]
           [--root DIR] [--baseline FILE] [--inventory FILE]

This checks the rule on named assumptions in AGENTS.md, "Security theorems". A security theorem
may assume named hardness assumptions: Prop-valued definitions documented as assumptions, such as
`F.DDH setup`, `DecisionLWE …` or `OneWay f`, including security notions of a component that the
caller supplies. Each is registered in the assumptions inventory,
`manual/programs-crypto-and-probability/assumptions.md`, as *standard* (its docstring cites the
source definition, with a locator checked at the source), *novel* (its docstring says that it is
novel to this library and how it relates to standard assumptions) or *vocabulary* (a generic notion
parameterized by the objects whose security it states, such as `Game.Indistinguishable` or
`ComputationallyIndistinguishable`, which becomes an assumption only through the instance a theorem
supplies; never a primitive's own security notion). A theorem that rests on a novel assumption
names it, and is not presented as a cited result.

`scripts/SecurityPremises.lean --assumptions` reads the built `.olean` files of the library, with
CSLib's as context. A *named assumption* is a Prop-valued definition or `structure` whose
definition mentions negligibility, an advantage or indistinguishability, directly or through
other Prop-valued declarations. No declaration is excluded by its name: generic notions are named
assumptions too, and their inventory rows mark them as vocabulary. The reader reports each one,
and each public theorem under `CslibFrontier/Crypto` or in `Cslib.Crypto` whose premises, through
their own `∀`s and premises, `∧`, `∃` and `∀ᶠ`, are headed by one.

The check fails when
* an inventory row is malformed, names no named assumption, or repeats one; a standard row cites no
  key of `references.bib`; a novel or vocabulary row does not say how it relates to standard
  assumptions; or a nonvacuity file or test it names does not exist;
* a named assumption that some scanned theorem assumes is not in the inventory;
* a standard assumption's docstring cites none of its row's keys (for upstream CSLib context
  modules outside `CslibFrontier.`, the assumption's module docstring also counts), or a novel
  assumption's docstring does not say "novel to this library";
* a row of any status says "locator not verified";
* a theorem that rests on a novel assumption does not mention it in its name, or its docstring
  presents a cited result (it cites a `references.bib` key, or its first sentence says "theorem" or
  opens with a bold title) without opening as a step or helper: its first sentence must contain
  the word "step" or "helper";
* a results-inventory module (`CslibFrontierResults/`) lists a theorem that rests on a
  novel assumption.

`scripts/hardness_assumptions_baseline.json` records the existing gaps of the third, fourth and
fifth kinds, one per line with a justification, under `docstrings`, `locators` and `headlines`.
An entry that no longer matches a gap fails too, so the baseline only shrinks unless a change adds
an entry on purpose. The check covers the whole library, so pull requests and merge groups both
enforce it: a merge group whose pull requests conflict only in meaning (two of them registering
the same assumption, say) fails, and the queue ejects the pull request that broke it instead of
landing it on `main`. Pushes to `main` run `--report`, which prints the differences and succeeds.
`--list` prints the inventory with the theorems that rest on each assumption. `--update-baseline`
rewrites the baseline for the current gaps, keeping existing justifications and leaving new ones
empty; fill them in, or the check fails.

This is a post-build check: the full audit (and `--report` / `--update-baseline`) needs the
outputs of `lake build CslibFrontier CslibFrontierResults`, while `--list` needs only
`lake build CslibFrontier`; stale outputs are refused unless `--no-build-check` is given. It
supplements review: it does not judge whether a
definition matches its cited source, whether a locator is right, or whether a standard assumption
under a headline, with the instance the theorem supplies, is the one the cited result assumes. It
does not see a cited result that a docstring names without a bibliography key, the word "theorem"
or a bold title in its first sentence, nor one that only a theorem's name claims. Conversely, an
original result on a novel assumption, which the rule allows, is flagged when its docstring
presents a cited result in that sense, and then passes only through a justified baseline entry.

The inventory is not complete. The reader misses a premise written inline, such as a
hypothesis `∀ A, Negligible (advantage A)`, which no named declaration heads. It also misses an
assumption whose definition reaches no security atom through Prop-valued declarations within five
levels: a bound on a quantity not named like an advantage (a success probability, an agreement
fraction), an advantage behind a helper that is not Prop-valued, or an atom reached only through a
longer chain of Prop-valued declarations. A row for such an assumption fails as naming no named
assumption. The known cases (#5578 finding 9) are `Cslib.Complexity.MildlyHardOnAverage` and
`MildlyHardOnAverageENat` (the Liu–Pass converse, `OneWay/LiuPassConverse.lean`),
`Cslib.Crypto.Pseudoentropy.SamplablePair.HasGap` and `HasGapWithAdvice` (`Pseudoentropy/`), and
`Cslib.Circuits.Boolean.IsAverageCaseHard` (the Nisan–Wigderson generator).
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Iterable
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from assumptions_format import (  # noqa: E402
    CODE,
    HEADER,
    INVENTORY_REL,
    STATUSES,
    cells,
    is_separator_line,
    parse_row_cells,
)
import bib_loader  # noqa: E402
import check_security_premises as csp  # noqa: E402
import lean_outputs as lo  # noqa: E402
import results_registry as rr  # noqa: E402

INVENTORY = ROOT / INVENTORY_REL
BASELINE = ROOT / "scripts/hardness_assumptions_baseline.json"
BIBLIOGRAPHY = ROOT / "references.bib"
UPSTREAM_BUILD = ROOT / ".lake/packages/cslib/.lake/build/lib/lean"
SECTIONS = ("docstrings", "locators", "headlines")
NOVEL = "novel to this library"
UNVERIFIED = "locator not verified"
UNVERIFIED_LOCATOR_RE = re.compile(
    r"(?<![A-Za-z0-9])(?:"
    r"(?P<explicit>locators?(?:\s*:\s*|\s+(?:(?:is|are)\s+)?)(?:still\s+)?(?:not\s+(?:yet\s+)?verified|unverified)"
    r"|unverified\s+locators?)"
    r"|(?P<bare>(?:still\s+)?(?:unverified|not\s+(?:yet\s+)?verified))"
    r")(?![A-Za-z0-9])",
    re.I,
)
_QUOTED_TITLE_RE = re.compile(r'"[^"\n]*"|“[^”\n]*”')
_UNVERIFIED_PAST_OR_NEG_RE = re.compile(
    r"\b(?:previously|formerly|no\s+longer|was|were|not)(?:\s+an?)?\s+[*_`]*$",
    re.I,
)
_IDENT_UNDERSCORE_LEFT_RE = re.compile(r"[A-Za-z0-9]_+$")
_IDENT_UNDERSCORE_RIGHT_RE = re.compile(r"^_+[A-Za-z0-9]")
_UNVERIFIED_BARE_LEFT_RE = re.compile(r"(?:(?:^|[(\[,;:—–]|\s-)\s*|\.\s+)[*_`]*$")
_UNVERIFIED_BARE_RIGHT_RE = re.compile(r"^[*_`]*\s*(?:[)\],;—–]|\.(?!\w)|-\s|$)")
UPDATE = "python3 scripts/check_hardness_assumptions.py --update-baseline"
SOURCES_TARGET_RE = re.compile(
    r"^(?!//|/|[a-zA-Z][a-zA-Z0-9+.-]*:)(?:(?:\.\.?|[A-Za-z0-9._-]+)/)*"
    r"(?:sources\.md|sources/[A-Za-z0-9_-]+\.md)(?:#[^\s]*)?$"
)
BRACKET = re.compile(r"(?<![\\!])\[([^\[\]]*)\](?!\()")
STEP = re.compile(r"\b(?:step|helper)\b", re.I)
THEOREM = re.compile(r"\btheorem\b", re.I)
SENTENCE_END = re.compile(r"[.!?][*_)\"']*(?:\s|$)")
LINK = re.compile(r"\]\(([^)\s]+)\)")
BIB_KEY = bib_loader.BIB_KEY_RE


@dataclass(frozen=True)
class Row:
    """An inventory row: the assumption's full name, its status, the cell texts and the line."""
    name: str
    status: str
    source: str
    relation: str
    nonvacuity: str
    line: int


@dataclass
class Reading:
    """The reader's output: named assumptions as `name -> (module, line, docstring)`, upstream
    context module docstrings as `module -> docstring`, and the scanned theorems that rest on them
    as `name -> (module, line, docstring, assumptions)`."""
    assumptions: dict[str, tuple[str, int, str]] = field(default_factory=dict)
    theorems: dict[str, tuple[str, int, str, tuple[str, ...]]] = field(default_factory=dict)
    module_docs: dict[str, str] = field(default_factory=dict)
    summary: dict = field(default_factory=dict)


def parse_inventory(text: str) -> tuple[list[Row], list[str]]:
    """The rows of every table with the inventory header, and the format errors."""
    rows, errors, in_table = [], [], False
    for number, line in enumerate(text.splitlines(), 1):
        if not line.lstrip().startswith("|"):
            in_table = False
            continue
        row = cells(line)
        if row == HEADER:
            in_table = True
            continue
        if not in_table or is_separator_line(line):
            continue
        try:
            name, status, source, relation, nonvacuity = parse_row_cells(line)
        except ValueError as err:
            errors.append(f"line {number}: {err}")
            continue
        rows.append(Row(name, status, source, relation, nonvacuity, number))
    return rows, errors


def bibliography_keys(text: str) -> set[str]:
    return set(BIB_KEY.findall(text))


def unverified_locator_match(source: str) -> re.Match[str] | None:
    """Return the unverified-locator marker match in `source`, if any.

    Matches explicit locator-unverified phrases (`locator(s) [:] [is/are] [still] not [yet]
    verified`, `locator(s) [:] [still] unverified`, `unverified locator(s)`) unless negated or
    past-tense, and standalone/delimited status markers (`(unverified)`, `(not verified)`,
    `(not yet verified)`, `(still unverified)`, `(status: unverified)`, `(*unverified*)`,
    `[unverified]`, etc.) without false-firing on verified-row provenance prose or quoted titles.
    """
    unquoted = _QUOTED_TITLE_RE.sub(lambda m: " " * len(m.group(0)), source)
    for m in UNVERIFIED_LOCATOR_RE.finditer(unquoted):
        prefix = unquoted[:m.start()]
        suffix = unquoted[m.end():]
        if m.group("explicit") is not None:
            if (not _IDENT_UNDERSCORE_LEFT_RE.search(prefix)
                    and not _IDENT_UNDERSCORE_RIGHT_RE.match(suffix)
                    and not _UNVERIFIED_PAST_OR_NEG_RE.search(prefix)):
                return m
            continue
        if _UNVERIFIED_BARE_LEFT_RE.search(prefix) and _UNVERIFIED_BARE_RIGHT_RE.search(suffix):
            return m
    return None


def exported_result_theorems(manifest: dict) -> set[str]:
    """The fully resolved theorem and corollary names exported by `scripts/ExportResults.lean`."""
    results = manifest.get("results")
    if not isinstance(results, list):
        raise ValueError("Registry results must be a list")
    names: set[str] = set()
    for entry in results:
        if not isinstance(entry, dict) or not isinstance(entry.get("theorems"), list):
            raise ValueError(f"Invalid registry entry: {entry!r}")
        corollaries = entry.get("corollaries")
        if corollaries is not None and not isinstance(corollaries, list):
            raise ValueError(f"Invalid corollaries list in registry entry: {entry!r}")
        for field_name, items in (("theorem", entry["theorems"]),
                                  ("corollary", corollaries or ())):
            for theorem in items:
                if not isinstance(theorem, str) or not theorem:
                    raise ValueError(f"Invalid {field_name} name in registry: {theorem!r}")
                names.add(theorem)
    return names


def registered_result_theorems(
    root: Path = ROOT,
    check_build: bool = True,
    results_export: Path | None = None,
) -> set[str]:
    """Load resolved registered theorem names from the compiled `CslibFrontierResults` library,
    covering `Entries.lean`, topic submodules under `CslibFrontierResults/Entries/`, and short
    identifiers resolved under `open` or `namespace`."""
    if results_export is not None:
        try:
            manifest = json.loads(results_export.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            sys.exit(f"{results_export}: failed to read ExportResults output: {exc}")
        if not isinstance(manifest, dict):
            sys.exit(f"{results_export}: expected JSON object from ExportResults")
    elif check_build:
        manifest = rr.load_lean_registry(root)
    else:
        exported = subprocess.run(["lake", "env", "lean", "--run", "scripts/ExportResults.lean"],
                                  cwd=root, text=True, capture_output=True)
        if exported.returncode:
            sys.exit("scripts/ExportResults.lean failed; run `lake build CslibFrontierResults` "
                     "first:\n" + (exported.stderr or exported.stdout))
        manifest = json.loads(exported.stdout)
    return exported_result_theorems(manifest)


def _mask_span(chars: list[str], start: int, end: int) -> None:
    for idx in range(start, end):
        if chars[idx] != "\n":
            chars[idx] = " "


def _mask_fenced_blocks(text: str, chars: list[str]) -> None:
    """Mask CommonMark §4.5 fenced code blocks (0–3 leading spaces, `>= 3` `` ` `` or `~`) in O(n)."""
    fence_char: str | None = None
    fence_len = 0
    offset = 0
    for line in text.splitlines(keepends=True):
        body = line.rstrip("\r\n")
        body_len = len(body)
        indent = 0
        while indent < body_len and indent < 4 and body[indent] == " ":
            indent += 1
        if fence_char is None:
            if indent <= 3 and indent < body_len and body[indent] in ("`", "~"):
                ch = body[indent]
                end = indent
                while end < body_len and body[end] == ch:
                    end += 1
                run = end - indent
                info = body[end:]
                # CommonMark §4.5 forbids backticks in a backtick fence's info string, so a
                # line-initial inline code span like ```` ```foo``` ```` does not open a fence.
                if run >= 3 and (ch == "~" or "`" not in info):
                    fence_char = ch
                    fence_len = run
                    _mask_span(chars, offset, offset + body_len)
        else:
            _mask_span(chars, offset, offset + body_len)
            if indent <= 3 and indent < body_len and body[indent] == fence_char:
                end = indent
                while end < body_len and body[end] == fence_char:
                    end += 1
                if end - indent >= fence_len and not body[end:].strip(" \t"):
                    fence_char = None
                    fence_len = 0
        offset += len(line)


def _paragraph_ids(text: str) -> list[int]:
    """Assign each character index a paragraph ID incremented across blank lines."""
    para = [0] * len(text)
    pid = 0
    offset = 0
    for line in text.splitlines(keepends=True):
        if not line.strip():
            pid += 1
        for idx in range(offset, offset + len(line)):
            para[idx] = pid
        offset += len(line)
    return para


def _code_span_ends(text: str, para: list[int]) -> dict[int, int]:
    """Return `{start: end}` for CommonMark inline backtick code spans in `text` in O(n) time."""
    n = len(text)
    by_key: dict[tuple[int, int], list[int]] = {}
    i = 0
    while i < n:
        if text[i] == "`":
            j = i
            while j < n and text[j] == "`":
                j += 1
            by_key.setdefault((para[i], j - i), []).append(i)
            i = j
        else:
            i += 1
    cursors: dict[tuple[int, int], int] = {k: 0 for k in by_key}

    spans: dict[int, int] = {}
    i = 0
    while i < n:
        if text[i] == "\\" and i + 1 < n and text[i + 1] not in ("\n", "\r"):
            i += 2
            continue
        if text[i] == "`":
            j = i
            while j < n and text[j] == "`":
                j += 1
            length = j - i
            key = (para[i], length)
            positions = by_key.get(key)
            if positions is not None:
                c = cursors[key]
                while c < len(positions) and positions[c] < j:
                    c += 1
                cursors[key] = c
                if c < len(positions):
                    end = positions[c] + length
                    spans[i] = end
                    i = end
                    continue
            i = j
            continue
        i += 1
    return spans


def _skip_link_ws(text: str, i: int) -> int | None:
    """Advance past spaces/tabs and at most one newline; return `None` on a blank line."""
    n = len(text)
    newlines = 0
    while i < n:
        ch = text[i]
        if ch in (" ", "\t"):
            i += 1
        elif ch == "\r":
            i += 2 if (i + 1 < n and text[i + 1] == "\n") else 1
            newlines += 1
            if newlines > 1:
                return None
        elif ch == "\n":
            i += 1
            newlines += 1
            if newlines > 1:
                return None
        else:
            break
    return i


def _parse_inline_link_tail(text: str, open_paren: int) -> tuple[str, int] | None:
    """Parse CommonMark `(destination [title])` starting at `(`; return `(dest, end)` or `None`."""
    n = len(text)
    if open_paren >= n or text[open_paren] != "(":
        return None
    j = _skip_link_ws(text, open_paren + 1)
    if j is None or j >= n:
        return None
    if text[j] == "<":
        j += 1
        dest_start = j
        while j < n:
            ch = text[j]
            if ch == "\\" and j + 1 < n and text[j + 1] not in ("\n", "\r"):
                j += 2
            elif ch == ">":
                dest = text[dest_start:j]
                j += 1
                break
            elif ch in ("<", "\n", "\r"):
                return None
            else:
                j += 1
        else:
            return None
    else:
        dest_start = j
        depth = 0
        while j < n:
            ch = text[j]
            if ch == "\\" and j + 1 < n and text[j + 1] not in ("\n", "\r"):
                j += 2
            elif ch in (" ", "\t", "\n", "\r") or ord(ch) < 0x20:
                break
            elif ch == "(":
                depth += 1
                if depth > 32:
                    return None
                j += 1
            elif ch == ")":
                if depth == 0:
                    break
                depth -= 1
                j += 1
            else:
                j += 1
        if depth != 0:
            return None
        dest = text[dest_start:j]

    after_dest = j
    j = _skip_link_ws(text, j)
    if j is None or j >= n:
        return None
    if text[j] == ")":
        return dest, j + 1
    if j == after_dest or text[j] not in ('"', "'", "("):
        return None
    close_ch = ")" if text[j] == "(" else text[j]
    j += 1
    saw_nl = False
    while j < n:
        ch = text[j]
        if ch == "\\" and j + 1 < n and text[j + 1] not in ("\n", "\r"):
            saw_nl = False
            j += 2
        elif ch == close_ch:
            j += 1
            break
        elif close_ch == ")" and ch == "(":
            return None
        elif ch == "\n":
            if saw_nl:
                return None
            saw_nl = True
            j += 1
        elif ch in (" ", "\t", "\r"):
            j += 1
        else:
            saw_nl = False
            j += 1
    else:
        return None
    j = _skip_link_ws(text, j)
    if j is None or j >= n or text[j] != ")":
        return None
    return dest, j + 1


def _mask_escapes_and_links(masked: str, chars: list[str]) -> None:
    """Mask backslash escapes and inline Markdown links/images in `chars` in O(n) time."""
    n = len(masked)
    if not n:
        return
    para = _paragraph_ids(masked)
    spans = _code_span_ends(masked, para)
    open_brackets: list[tuple[int, bool]] = []
    mask_delta = [0] * (n + 1)
    min_active_link_pos = -1
    prev_para = para[0]
    i = 0
    while i < n:
        if para[i] != prev_para:
            open_brackets.clear()
            prev_para = para[i]
        end = spans.get(i)
        if end is not None:
            # Jump over inline code spans without masking standalone ones (until backticked
            # citations such as `WordPreimageResistant` are cleaned up), preventing brackets or
            # backticks inside code spans from corrupting link parsing or causing backtracking.
            i = end
            if i < n:
                prev_para = para[i]
            continue
        ch = masked[i]
        if ch == "\\" and i + 1 < n and masked[i + 1] not in ("\n", "\r"):
            mask_delta[i] += 1
            mask_delta[i + 2] -= 1
            i += 2
            continue
        if ch == "!" and i + 1 < n and masked[i + 1] == "[":
            open_brackets.append((i, True))
            i += 2
            continue
        if ch == "[":
            open_brackets.append((i, False))
            i += 1
            continue
        if ch == "]" and open_brackets:
            start, is_image = open_brackets.pop()
            if (is_image or start > min_active_link_pos) and i + 1 < n and masked[i + 1] == "(":
                parsed = _parse_inline_link_tail(masked, i + 1)
                if parsed is not None:
                    dest, link_end = parsed
                    if not is_image:
                        # CommonMark §6.3: links may not contain other links; deactivate
                        # enclosing non-image `[` openers in O(1) while keeping `![` active.
                        min_active_link_pos = i
                    if not is_image and SOURCES_TARGET_RE.match(dest):
                        # Keep `[Key]` citation labels linking to relative `sources.md`, while
                        # masking `(dest ...)` so brackets inside targets/titles never match.
                        mask_delta[i + 1] += 1
                        mask_delta[link_end] -= 1
                    else:
                        mask_delta[start] += 1
                        mask_delta[link_end] -= 1
                    i = link_end
                    continue
            i += 1
            continue
        i += 1
    depth = 0
    for idx in range(n):
        depth += mask_delta[idx]
        if depth > 0 and chars[idx] != "\n":
            chars[idx] = " "


def cited_keys(text: str, keys: set[str]) -> list[str]:
    """The bibliography keys that `text` cites, in the forms that `scripts/check_hygiene.py`
    accepts: `[Key]`, `[Key, Theorem 2]`, `[Key; Other]`, the reference of `[text][Key]`, and
    linked `sources.md` citations (`[Key](../sources.md#...)`) used in `assumptions.md`.

    Fenced code blocks, escaped brackets, non-`sources.md` Markdown links `[Key](url)`, and all
    Markdown link targets `(...)` are masked in linear time before extraction. Inline code spans
    are currently left unmasked until existing backticked docstring citations (e.g.
    `WordPreimageResistant`) are cleaned up in a follow-up.
    """
    chars = list(text)
    _mask_fenced_blocks(text, chars)
    masked = "".join(chars)
    _mask_escapes_and_links(masked, chars)
    masked = "".join(chars)
    found: list[str] = []
    for segment in BRACKET.findall(masked):
        for part in segment.split(";"):
            key = part.split(",")[0].strip()
            if key in keys and key not in found:
                found.append(key)
    return found


def first_sentence(doc: str) -> str:
    """A docstring's opening sentence: its text up to the first `.`, `!` or `?` outside code spans
    that is followed, after closing emphasis, brackets or quotes, by whitespace or the end. An
    abbreviation such as "Thm." can end it early, which only makes the step test stricter."""
    text = " ".join(doc.split())
    outside = re.sub(r"`[^`]*`", lambda m: "x" * len(m.group(0)), text)
    m = SENTENCE_END.search(outside)
    return text[:m.end()].strip() if m else text


def presents_cited_result(doc: str, keys: set[str]) -> bool:
    """Whether a theorem's docstring presents a cited result: it cites a bibliography key, or its
    first sentence calls it a theorem or opens with a bold title, as named results do ("**The GMW
    theorem**", "**Soundness-amplified GMW for NP relations.**"). An original result with a bold
    title is caught too; its docstring says "step" or "helper", or the baseline records why not."""
    opening = first_sentence(doc)
    return bool(cited_keys(doc, keys) or THEOREM.search(opening) or opening.startswith("**"))


def opens_as_step(doc: str) -> bool:
    """Whether a docstring opens by saying that its theorem is a step or a helper: its first
    sentence contains the word "step" or "helper" (not, say, "steps")."""
    return bool(STEP.search(first_sentence(doc)))


def read(output: str) -> Reading:
    reading = Reading()
    for line in output.splitlines():
        row = json.loads(line)
        if not isinstance(row, dict):
            raise TypeError(f"expected JSON object row, got {type(row).__name__}")
        if "a" in row:
            reading.assumptions[row["a"]] = (row["m"], row["l"], row["doc"])
            if row.get("mdoc"):
                reading.module_docs[row["m"]] = row["mdoc"]
        elif "t" in row:
            reading.theorems[row["t"]] = (row["m"], row["l"], row["doc"], tuple(row["u"]))
        elif {"theorems", "modules", "missing"} <= row.keys():
            reading.summary = row
        else:
            raise ValueError(f"unexpected assumptions scan row keys: {sorted(row)}")
    return reading


def context_modules(build: Path) -> list[str]:
    """CSLib's modules, as `<dir>\\t<module>` lines: definitions are followed into them."""
    return [f"{build}\t{'.'.join(p.relative_to(build).with_suffix('').parts)}"
            for p in sorted(build.glob("Cslib/**/*.olean"))]


def _reading_from_output(output: str, source: str = csp.TOOL) -> Reading:
    """Parse `scripts/SecurityPremises.lean --assumptions` output and fail closed on missing
    build outputs."""
    reading = read(output)
    if not reading.summary or "missing" not in reading.summary:
        sys.exit(f"{source} produced incomplete output (missing summary row)")
    if reading.summary.get("missing"):
        sys.exit(f"build outputs are missing for {len(reading.summary['missing'])} module(s), "
                 f"e.g. {reading.summary['missing'][0]}; run `lake build CslibFrontier` first")
    return reading


def load_scan_output(path: Path) -> Reading:
    """Read precomputed `scripts/SecurityPremises.lean --assumptions` stdout from `path`."""
    try:
        output = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        sys.exit(f"cannot read scan output {path}: {exc}")
    try:
        return _reading_from_output(output, source=str(path))
    except (ValueError, KeyError, TypeError) as exc:
        sys.exit(f"{path}: invalid SecurityPremises --assumptions scan output: {exc}")


def scan(root: Path, build_dir: Path, upstream: Path) -> Reading:
    """Run the Lean reader over the library, with CSLib as context."""
    lines = context_modules(upstream) + csp.library_modules(root)
    out = subprocess.run(["lake", "env", "lean", "--run", csp.TOOL, str(build_dir),
                          "--assumptions"], cwd=root, input="\n".join(lines) + "\n",
                         capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"{csp.TOOL} failed:\n{out.stderr or out.stdout}")
    return _reading_from_output(out.stdout)


def short(name: str) -> str:
    return name.removeprefix("Cslib.Crypto.")


def nonvacuity_errors(row: Row, base: Path) -> list[str]:
    """A nonvacuity cell links test files (`[…](path)`, relative to the inventory's directory
    `base`, with optional `#L…` anchors) and may name tests in backticks; each file must exist
    and contain each named test."""
    texts, errors = [], []
    for p in LINK.findall(row.nonvacuity):
        file_part = p.split("#", 1)[0]
        path = (base / file_part).resolve()
        if not file_part or not path.is_file():
            errors.append(f"{short(row.name)}: nonvacuity file {p} does not exist")
        else:
            texts.append(path.read_text(encoding="utf-8"))
    for test in CODE.findall(row.nonvacuity):
        short_test = test.split(".")[-1]
        pattern = rf"(?<![\w'!?]){re.escape(short_test)}(?![\w'!?])"
        if not any(re.search(pattern, t) for t in texts):
            errors.append(f"{short(row.name)}: nonvacuity test `{test}` is not in the linked files")
    return errors


@dataclass
class Problems:
    errors: list[str]
    gaps: dict[str, dict[str, str]]  # section -> name -> description

    def baseline_differences(self, baseline: dict[str, dict[str, str]]) -> tuple[list, list, list]:
        """Unrecorded gaps, stale entries and entries without a justification."""
        new = [(s, n, d) for s in SECTIONS for n, d in sorted(self.gaps[s].items())
               if n not in baseline.get(s, {})]
        stale = [(s, n) for s in SECTIONS for n in sorted(baseline.get(s, {}))
                 if n not in self.gaps[s]]
        unjustified = [(s, n) for s in SECTIONS for n, why in sorted(baseline.get(s, {}).items())
                       if not why.strip()]
        return new, stale, unjustified


def check(rows: list[Row], format_errors: list[str], reading: Reading, keys: set[str],
          results: Iterable[str], base: Path) -> Problems:
    errors = list(format_errors)
    gaps: dict[str, dict[str, str]] = {s: {} for s in SECTIONS}
    registered: dict[str, Row] = {}
    for row in rows:
        if row.name in registered:
            errors.append(f"line {row.line}: `{short(row.name)}` is registered twice")
            continue
        registered[row.name] = row
        if row.name not in reading.assumptions:
            errors.append(f"line {row.line}: `{short(row.name)}` is not a named assumption of the "
                          "library or CSLib (a Prop-valued declaration stating a security claim)")
        if row.status == "standard" and not cited_keys(row.source, keys):
            errors.append(f"line {row.line}: standard `{short(row.name)}` cites no key of "
                          "references.bib in its source cell")
        if row.status != "standard" and not row.relation.strip(" —-"):
            errors.append(f"line {row.line}: {row.status} `{short(row.name)}` needs its relation "
                          "to standard assumptions")
        errors += nonvacuity_errors(row, base)
    used: dict[str, list[str]] = {}
    for theorem, (_, _, _, heads) in reading.theorems.items():
        for h in heads:
            used.setdefault(h, []).append(theorem)
    for name, theorems in sorted(used.items()):
        if name not in registered:
            module, line, _ = reading.assumptions.get(name, ("?", 0, ""))
            errors.append(f"`{short(name)}` ({module}:{line}) is assumed by {len(theorems)} "
                          f"theorem(s), e.g. `{short(sorted(theorems)[0])}`, but is not in the "
                          "assumptions inventory")
    results_names = set(results)
    for name, row in registered.items():
        if name not in reading.assumptions:
            continue
        mod, _, doc = reading.assumptions[name]
        if unverified_locator_match(row.source):
            gaps["locators"][name] = "locator not verified"
        if row.status == "standard":
            row_keys = cited_keys(row.source, keys)
            doc_keys = set(cited_keys(doc, keys))
            if not mod.startswith("CslibFrontier."):
                doc_keys |= set(cited_keys(reading.module_docs.get(mod, ""), keys))
            if row_keys and not set(row_keys) & doc_keys:
                gaps["docstrings"][name] = f"docstring cites none of {', '.join(row_keys)}"
        elif row.status == "novel":
            if NOVEL not in " ".join(doc.split()).lower():
                gaps["docstrings"][name] = f'docstring does not say "{NOVEL}"'
            stem = name.split(".")[-1].lower()
            for theorem in sorted(used.get(name, [])):
                tdoc = reading.theorems[theorem][2]
                problems = []
                if stem not in theorem.lower():
                    problems.append(f"name does not mention `{name.split('.')[-1]}`")
                if presents_cited_result(tdoc, keys) and not opens_as_step(tdoc):
                    problems.append("docstring presents a cited result but does not open as a "
                                    "step or helper")
                if problems:
                    msg = f"rests on novel `{short(name)}`: " + "; ".join(problems)
                    prev = gaps["headlines"].get(theorem)
                    gaps["headlines"][theorem] = f"{prev}; {msg}" if prev else msg
                if theorem in results_names:
                    errors.append(f"results inventory lists `{short(theorem)}`, which rests on "
                                  f"the novel assumption `{short(name)}`")
    return Problems(errors, gaps)


def _parse_baseline(text: str, label: str) -> dict[str, dict[str, str]]:
    data = json.loads(text)
    ok = (isinstance(data, dict) and set(data) <= set(SECTIONS) and all(
        isinstance(v, dict) and all(isinstance(k, str) and isinstance(w, str)
                                    for k, w in v.items()) for v in data.values()))
    if not ok:
        sys.exit(f"{label}: expected {{section: {{name: justification}}}} with sections "
                 f"{', '.join(SECTIONS)}")
    return {s: data.get(s, {}) for s in SECTIONS}


def load_baseline(path: Path) -> dict[str, dict[str, str]]:
    return _parse_baseline(path.read_text(encoding="utf-8"), str(path))


def _git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True)


def _comparison_base(root: Path, ref: str) -> str:
    """The merge base of `ref` and `HEAD`, or `ref` itself when there is none."""
    resolved = _git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {ref}: {resolved.stderr.strip()}")
    commit = resolved.stdout.strip()
    base = _git(root, "merge-base", commit, "HEAD")
    if base.returncode == 0 and base.stdout.strip():
        return base.stdout.strip()
    return commit


def _git_show_optional(root: Path, rev: str, rel: str) -> str | None:
    """Return file contents at `rev:rel`, or `None` when the path did not exist at `rev`."""
    res = _git(root, "show", f"{rev}:{rel}")
    if res.returncode == 0:
        return res.stdout
    exists = _git(root, "cat-file", "-e", f"{rev}:{rel}")
    if exists.returncode != 0:
        return None
    sys.exit(f"git show {rev}:{rel} failed: {res.stderr.strip()}")


def check_locator_ratchet(
    root: Path,
    base_ref: str,
    *,
    baseline_path: Path | None = None,
    inventory_path: Path | None = None,
) -> list[str]:
    """Pure-Python/git ratchet blocking net-new `locators` baseline entries and net-new
    `"locator not verified"` rows in the assumptions inventory relative to `base_ref`."""
    resolved_root = root.resolve()
    b_path = (
        (baseline_path if baseline_path.is_absolute() else resolved_root / baseline_path)
        if baseline_path is not None
        else resolved_root / "scripts/hardness_assumptions_baseline.json"
    )
    i_path = (
        (inventory_path if inventory_path.is_absolute() else resolved_root / inventory_path)
        if inventory_path is not None
        else resolved_root / "manual/programs-crypto-and-probability/assumptions.md"
    )
    cmp_base = _comparison_base(resolved_root, base_ref)
    errors: list[str] = []

    rel_baseline = b_path.resolve().relative_to(resolved_root).as_posix()
    cur_baseline = load_baseline(b_path) if b_path.exists() else {s: {} for s in SECTIONS}
    base_baseline_text = _git_show_optional(resolved_root, cmp_base, rel_baseline)
    base_baseline = (
        _parse_baseline(base_baseline_text, f"{cmp_base}:{rel_baseline}")
        if base_baseline_text is not None
        else {s: {} for s in SECTIONS}
    )
    for name in sorted(set(cur_baseline.get("locators", ())) - set(base_baseline.get("locators", ()))):
        errors.append(
            f"{rel_baseline}: net-new `locators` baseline entry `{short(name)}` is blocked; "
            f'verify the locator at the primary source and remove "{UNVERIFIED}" instead of '
            "adding baseline debt"
        )

    rel_inventory = i_path.resolve().relative_to(resolved_root).as_posix()
    cur_rows, cur_fmt_errors = (
        parse_inventory(i_path.read_text(encoding="utf-8")) if i_path.exists() else ([], [])
    )
    for fmt_err in cur_fmt_errors:
        errors.append(f"{rel_inventory}: {fmt_err}")
    base_inv_text = _git_show_optional(resolved_root, cmp_base, rel_inventory)
    base_rows, _ = parse_inventory(base_inv_text) if base_inv_text is not None else ([], [])
    base_unverified = {row.name for row in base_rows if unverified_locator_match(row.source)}
    seen_new: set[str] = set()
    for row in cur_rows:
        match = unverified_locator_match(row.source)
        if match and row.name not in base_unverified:
            if row.name not in seen_new:
                seen_new.add(row.name)
                errors.append(
                    f"{rel_inventory}:{row.line}: net-new unverified locator for "
                    f'`{short(row.name)}` ("{match.group(0)}"); verify the locator at the primary '
                    "source and remove that marker instead of adding baseline debt"
                )
    return errors


def baseline_text(baseline: dict[str, dict[str, str]]) -> str:
    """One entry per line, so that concurrent edits rarely touch the same lines."""
    parts = []
    for s in SECTIONS:
        entries = baseline.get(s, {})
        lines = [f"  {json.dumps(n, ensure_ascii=False)}: "
                 + json.dumps(entries[n], ensure_ascii=False) for n in sorted(entries)]
        body = ("{\n" + ",\n".join(lines) + "\n }") if lines else "{}"
        parts.append(f" {json.dumps(s)}: {body}")
    return "{\n" + ",\n".join(parts) + "\n}\n"


def report(problems: Problems, baseline: dict[str, dict[str, str]]) -> str:
    out = []
    if problems.errors:
        out += ["Assumptions inventory errors (AGENTS.md, Security theorems):"]
        out += [f"  {e}" for e in problems.errors]
    new, stale, unjustified = problems.baseline_differences(baseline)
    if new:
        out += ([""] if out else []) + [
            "Named assumptions cite their source definition with a checked locator, or say that "
            f'they are "{NOVEL}"; a theorem resting on a novel assumption names it and is not '
            "presented as a cited result (AGENTS.md, Security theorems). Fix these, or record a "
            f"deliberate exception with a justification (`{UPDATE}`, then fill in the entry):"]
        out += [f"  {s}: `{short(n)}`: {d}" for s, n, d in new]
    if stale:
        out += ([""] if out else []) + [
            f"Baseline entries that no longer match a gap; remove them (`{UPDATE}`):"]
        out += [f"  {s}: `{short(n)}`" for s, n in stale]
    if unjustified:
        out += ([""] if out else []) + ["Baseline entries without a justification:"]
        out += [f"  {s}: `{short(n)}`" for s, n in unjustified]
    return "\n".join(out)


def _used_by(reading: Reading) -> dict[str, list[str]]:
    used: dict[str, list[str]] = {}
    for theorem, (_, _, _, heads) in reading.theorems.items():
        for h in heads:
            used.setdefault(h, []).append(theorem)
    return {h: sorted(ts) for h, ts in used.items()}


def summary_data(rows: list[Row], reading: Reading, problems: Problems | None = None,
                 baseline: dict[str, dict[str, str]] | None = None,
                 results: set[str] | None = None) -> dict:
    """Machine-readable assumption, theorem, baseline, and stale-entry counts."""
    counts = Counter(row.status for row in rows)
    data: dict = {
        "registered_assumptions": len(rows),
        "scanned_assumptions": len(reading.assumptions),
        "status_counts": {s: counts[s] for s in STATUSES},
        "theorems_with_assumptions": len(reading.theorems),
        "scanned_theorems": reading.summary.get("theorems", len(reading.theorems)),
    }
    if results is not None:
        data["registered_result_theorems"] = len(results)
    if problems is not None and baseline is not None:
        new, stale, unjustified = problems.baseline_differences(baseline)
        by_section = {s: len(baseline.get(s, {})) for s in SECTIONS}
        data.update({
            "baseline_total": sum(by_section.values()),
            "baseline_by_section": by_section,
            "errors_count": len(problems.errors),
            "new_gaps_count": len(new),
            "stale_baseline_count": len(stale),
            "stale_baseline": [
                {"section": s, "name": n, "short_name": short(n)} for s, n in stale
            ],
            "unjustified_baseline_count": len(unjustified),
            "ok": not (problems.errors or new or stale or unjustified),
        })
    return data


def json_report(mode: str, rows: list[Row], reading: Reading, keys: set[str],
                problems: Problems | None = None,
                baseline: dict[str, dict[str, str]] | None = None,
                results: set[str] | None = None) -> dict:
    """Full structured export joining inventory rows, theorems, baseline, and drift."""
    used = _used_by(reading)
    assumptions = []
    for row in rows:
        mod, line, _ = reading.assumptions.get(row.name, ("", 0, ""))
        row_gaps = (
            [s for s in ("docstrings", "locators") if row.name in baseline.get(s, {})]
            if baseline is not None else []
        )
        theorems = used.get(row.name, [])
        assumptions.append({
            "name": row.name,
            "short_name": short(row.name),
            "status": row.status,
            "module": csp.module_path(mod) if mod else None,
            "line": line,
            "inventory_line": row.line,
            "source": row.source,
            "cited_keys": cited_keys(row.source, keys),
            "relation": row.relation,
            "nonvacuity": row.nonvacuity,
            "locator_verified": not unverified_locator_match(row.source),
            "baseline_sections": row_gaps,
            "theorem_count": len(theorems),
            "theorems": theorems,
        })
    theorems_out = []
    for tname in sorted(reading.theorems):
        mod, line, _, heads = reading.theorems[tname]
        entry: dict = {
            "name": tname,
            "short_name": short(tname),
            "module": csp.module_path(mod) if mod else None,
            "line": line,
            "assumptions": sorted(heads),
        }
        if results is not None:
            entry["in_results_registry"] = tname in results
        theorems_out.append(entry)
    payload: dict = {
        "schema_version": 1,
        "tool": "check_hardness_assumptions",
        "mode": mode,
        "summary": summary_data(rows, reading, problems, baseline, results),
        "assumptions": assumptions,
        "theorems": theorems_out,
    }
    if problems is not None and baseline is not None:
        new, stale, unjustified = problems.baseline_differences(baseline)
        payload["baseline"] = {s: dict(sorted(baseline.get(s, {}).items())) for s in SECTIONS}
        payload["differences"] = {
            "errors": list(problems.errors),
            "new_gaps": [
                {"section": s, "name": n, "short_name": short(n), "description": d}
                for s, n, d in new
            ],
            "stale_baseline": [
                {"section": s, "name": n, "short_name": short(n), "why": baseline[s][n]}
                for s, n in stale
            ],
            "unjustified_baseline": [
                {"section": s, "name": n, "short_name": short(n)} for s, n in unjustified
            ],
        }
    return payload


def listing(rows: list[Row], reading: Reading) -> str:
    used = _used_by(reading)
    out = []
    for row in rows:
        users = used.get(row.name, [])
        out.append(f"{short(row.name)} [{row.status}]: {len(users)} theorem(s)")
        out += [f"  {short(u)}" for u in users]
    return "\n".join(out)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--report", action="store_true",
                      help="print every difference and succeed")
    mode.add_argument("--list", action="store_true",
                      help="print the inventory with the theorems that rest on each assumption")
    mode.add_argument(
        "--check-locator-ratchet",
        action="store_true",
        help="source-only check blocking net-new `locators` baseline debt and net-new "
             '`"locator not verified"` inventory rows relative to --base',
    )
    parser.add_argument("--base", default="origin/main",
                        help="comparison ref for --check-locator-ratchet (default: origin/main)")
    parser.add_argument("--update-baseline", action="store_true",
                        help="record the current gaps, keeping existing justifications")
    parser.add_argument("--json", metavar="FILE",
                        help="write structured assumption, theorem, and baseline JSON to FILE "
                             "(or `-` for stdout)")
    parser.add_argument("--summary-json", action="store_true",
                        help="print compact JSON metrics and stale-baseline entries to stdout")
    parser.add_argument("--no-build-check", action="store_true",
                        help="do not check that the build outputs are current")
    parser.add_argument("--scan-output", type=Path, default=None, metavar="FILE",
                        help="read precomputed `scripts/SecurityPremises.lean --assumptions` "
                             "output from FILE instead of spawning Lean")
    parser.add_argument("--results-export", type=Path, default=None, metavar="FILE",
                        help="read precomputed `scripts/ExportResults.lean` JSON output from FILE "
                             "instead of spawning Lean")
    parser.add_argument("--root", type=Path, default=None,
                        help="repository root (default: checkout root)")
    parser.add_argument("--baseline", type=Path, default=None)
    parser.add_argument("--inventory", type=Path, default=None)
    args = parser.parse_args(argv)
    if (args.report or args.list or args.json or args.summary_json) and args.update_baseline:
        parser.error("--report, --list, --json and --summary-json do not combine with "
                     "--update-baseline")
    if args.check_locator_ratchet and (
        args.update_baseline or args.json or args.summary_json
        or args.scan_output is not None or args.results_export is not None
    ):
        parser.error("--check-locator-ratchet does not combine with "
                     "--update-baseline, --json, --summary-json, --scan-output or --results-export")
    if args.root is not None and not args.check_locator_ratchet:
        parser.error("--root requires --check-locator-ratchet")
    if args.json == "-" and args.summary_json:
        parser.error("--json - and --summary-json both write JSON to stdout")
    root = args.root if args.root is not None else ROOT
    if args.root is not None:
        baseline_path = (
            args.baseline
            if args.baseline is not None
            else root / "scripts/hardness_assumptions_baseline.json"
        )
        inventory_path = (
            args.inventory
            if args.inventory is not None
            else root / "manual/programs-crypto-and-probability/assumptions.md"
        )
    else:
        baseline_path = args.baseline if args.baseline is not None else BASELINE
        inventory_path = args.inventory if args.inventory is not None else INVENTORY
    if args.check_locator_ratchet:
        ratchet_errors = check_locator_ratchet(
            root, args.base, baseline_path=baseline_path, inventory_path=inventory_path
        )
        if ratchet_errors:
            print(
                "Hardness-assumptions locator ratchet failed (AGENTS.md, Security theorems).\n"
                "Verify each new assumption's locator at the primary source and remove "
                f'"{UNVERIFIED}" instead of adding baseline debt:',
                file=sys.stderr,
            )
            for err in ratchet_errors:
                print(f"  {err}", file=sys.stderr)
            return 1
        print("Hardness-assumptions locator ratchet passed (no net-new unverified locators).")
        return 0
    targets = ("CslibFrontier",) if args.list else ("CslibFrontier", "CslibFrontierResults")
    if not args.no_build_check and not lo.lake_outputs_current(targets):
        sys.exit(f"build outputs are missing or stale; run `lake build {' '.join(targets)}` "
                 "(or pass --no-build-check)")
    reading = (load_scan_output(args.scan_output)
               if args.scan_output is not None else scan(root, lo.DEFAULT_BUILD_DIR, UPSTREAM_BUILD))
    rows, format_errors = parse_inventory(inventory_path.read_text(encoding="utf-8"))
    keys = (
        bibliography_keys(BIBLIOGRAPHY.read_text(encoding="utf-8"))
        if BIBLIOGRAPHY != ROOT / "references.bib"
        else set(bib_loader.load_bibliography_keys(root))
    )
    stdout_json = args.json == "-" or args.summary_json
    if args.list:
        if args.json:
            csp.write_json(args.json, json_report("list", rows, reading, keys))
        if args.summary_json:
            csp.write_json("-", summary_data(rows, reading))
        elif not stdout_json:
            print(listing(rows, reading))
        return 0
    results = (
        registered_result_theorems(
            root, check_build=not args.no_build_check, results_export=args.results_export
        )
        if args.results_export is not None
        else registered_result_theorems(root, check_build=not args.no_build_check)
    )
    problems = check(rows, format_errors, reading, keys, results, inventory_path.parent)
    baseline = load_baseline(baseline_path) if baseline_path.exists() else \
        {s: {} for s in SECTIONS}
    if args.update_baseline:
        updated = {s: {n: baseline[s].get(n, "") for n in problems.gaps[s]} for s in SECTIONS}
        baseline_path.write_text(baseline_text(updated), encoding="utf-8")
        empty = [f"{s}: {n}" for s in SECTIONS for n, w in updated[s].items() if not w.strip()]
        print(f"Wrote {baseline_path}." + (f" Fill in: {', '.join(empty)}." if empty else ""))
        return 0 if not problems.errors else 1
    mode_name = "report" if args.report else "enforce"
    if args.json:
        csp.write_json(args.json, json_report(mode_name, rows, reading, keys, problems, baseline,
                                              results))
    if args.summary_json:
        csp.write_json("-", summary_data(rows, reading, problems, baseline, results))
    text = report(problems, baseline)
    status = (f"{len(rows)} registered assumption(s), {len(reading.theorems)} theorem(s) resting "
              f"on named assumptions, {sum(len(v) for v in baseline.values())} baseline entries")
    if args.report:
        if not stdout_json:
            print((text + "\n\n" if text else "") + f"{status}; report only, nothing is enforced.")
        return 0
    if text:
        print(text, file=sys.stderr)
        return 1
    if not stdout_json:
        print(f"{status}; every named assumption is registered and documented.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
