#!/usr/bin/env python3
"""Count handwritten theorem/lemma body lines in the library's Lean sources.

Usage: python3 scripts/proof_lengths.py [--ref REV] [--path PATH ...] [--json OUTPUT] [--top N]
       python3 scripts/proof_lengths.py --base REF [--ref REV] [--warn-over N] [--limit N] [--github]
       python3 scripts/proof_lengths.py --file-totals REF [--ref REV] [--path PATH ...] [--top N]

With `--base`, it lists only the proofs with more than `LONG_PROOF` lines that the change since
the merge base of REF adds, or lengthens by more than `LONG_GROWTH` lines; a proof moved or renamed
with the same body is not listed. Reviewers name these in the review record (policy/review.md,
"Review record"). Proofs over `--warn-over` (default `200`, `0` disables) that the change adds,
pushes over `--warn-over`, or lengthens by more than `LONG_GROWTH` lines are additionally
highlighted as compression-pass targets alongside per-file body-line deltas, and `--base` ignores
untracked working-tree files (`include_untracked=False`). When any added or modified proof (or unnamed `example` proof under `CslibFrontier/` or
`CslibFrontierTests/`) uses
sequential `;`-packing (excluding `<;>`, `<;> [...]` goal-arm separators, `ram[...]`/`ram_exact[...]`/
`pm[...]` DSL statement separators, bracketed math notations `!![...]`, `≈[...; ...]`, `≈ᶠ[...; ...]`,
`[T;T⁻¹]`, `cov[...; ...]`, `Var[...; ...]`, `eVar[...; ...]`, trailing end-of-line `;`, and idiomatic
single- or multi-line terminal `simp`/`dsimp`/`simp_all`/`wram_simp ...; <closing tactic>` pairs) heavily, to
stay at or below review thresholds (`60` / `100` / `--warn-over`), or to add net-new `;`-packing to a
modified proof without reducing unpacked lines, it appends an advisory
`Semicolon-packing notice` reporting unpacked line estimates. When any added or modified proof
calls added or lengthened unattributed `private theorem`/`private lemma` helpers (`>= 15` lines,
referenced exactly once across the file) whose combined proof-body length crosses `60` / `100` /
`--warn-over` while the caller itself stays at or below that threshold, it appends an advisory
`Single-use private proof-split notice` (policy/review.md, "Review record"). Added or lengthened unnamed `example`
proofs over `LONG_PROOF` lines across `EXAMPLE_ROOTS` are also reported in an advisory
`Long unnamed example proofs` section (without entering `long_proofs()` or `queue_pr.py`'s `Proofs:`
gate). When any changed file adds more than
`LARGE_FILE_DELTA` net proof-body lines, it also appends an advisory per-file proof-body summary table
for the files crossing that threshold. The list is advisory: it always exits 0. With `--github` it
also writes the job summary and emits up to `--limit` (default `10`) `::warning` annotations (for
compression-pass targets) and `::notice` annotations (for long unnamed `example` proofs,
semicolon-packed proofs, and single-use `private` proof-split chains) to stdout.

With `--path`, the scan is restricted to the named file(s) or directory prefix(es) under
`CslibFrontier/` (repeatable), skipping unrelated files for fast area triage. With `--file-totals`,
it reports before/after proof-body line totals per changed file (including untracked files in the
working tree) and the largest declaration-level deltas since the merge base of REF. A comparison
path must name a Lean file or directory on at least one side of the comparison.

This is a source-layout metric, not proof-term size or elaboration cost. Blank
lines, comments, statements, and the initial "by" are excluded. Term proofs are
included. Proofs inside definitions/instances and generated declarations are not.
The scanner relies on the project's unindented top-level command convention;
unrecognized theorem bodies cause an error rather than being silently omitted.

Command boundaries come from lean_source, also used by the hygiene and namespace checks.
"""

from __future__ import annotations

import argparse
import bisect
import io
import json
import math
import os
import re
import statistics
import subprocess
import tarfile
from collections import Counter, defaultdict
from collections.abc import Iterator
from pathlib import Path

# Keep existing scanner imports working for downstream tooling.
if __package__:
    from .github_actions import escape_github
    from .lean_source import (
        CHAR_LITERAL, COMMAND, COMMENT_SPECIAL, MODIFIERS, NORMAL_SPECIAL, STRING_SPECIAL,
        command_starts, masks,
    )
else:
    from github_actions import escape_github
    from lean_source import (
        CHAR_LITERAL, COMMAND, COMMENT_SPECIAL, MODIFIERS, NORMAL_SPECIAL, STRING_SPECIAL,
        command_starts, masks,
    )


ROOT = Path(__file__).resolve().parents[1]
LONG_PROOF = 60  # policy/review.md, "Review record", item 4
RATIONALE_PROOF = 100  # policy/review.md, "Review record", item 4 (>100 lines requires rationale)
LONG_GROWTH = 10
COMPRESSION_PASS_PROOF = 200  # policy/workflow.md, "Authoring and compressing long proofs"
DEFAULT_WARNING_LIMIT = 10
FILE_SUMMARY_LIMIT = 15
LARGE_FILE_DELTA = 100
# Advisory semicolon-packing thresholds (policy/workflow.md, "Targeting long proofs").
SEMICOLON_MIN_BODY_LINES = 20
SEMICOLON_MOD_CROSSING_MIN = 1
SEMICOLON_MOD_CROSSING_DELTA = 2
SEMICOLON_NEW_CROSSING_MIN = 1
SEMICOLON_MOD_JUMP_MIN = 4
SEMICOLON_NEW_HEAVY_MIN = 8
# Minimum proof-body lines for an unattributed single-use `private` helper in split-chain notices.
SINGLE_USE_HELPER_MIN_LINES = 15
_OPEN_TO_CLOSE = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
_CLOSE_BRACKETS = frozenset(_OPEN_TO_CLOSE.values())
_BRACKET_SCAN_BUDGET = 256
_INLINE_PREFIX_START = re.compile(
    r"(?:open|set_option|attribute|include|omit|variable|universe|unseal|seal|#[A-Za-z_]\w*)(?=[ \t\[({⦃])"
)
_IN_WORD_BEFORE = re.compile(r"[\w'!?«.`]")


def _find_matching_bracket(
    text: str,
    open_pos: int,
    open_ch: str,
    close_ch: str,
    cache: dict[tuple[str, str], dict[int, int]],
) -> int:
    """Index of the matching `close_ch` for `text[open_pos] == open_ch`, or `-1` if unclosed.

    Short balanced groups resolve directly within `_BRACKET_SCAN_BUDGET` characters; once a scan
    exceeds that budget or hits EOF unclosed, one O(n) stack pass caches every `(open_ch, close_ch)`
    pair in `text` so nested balanced or unclosed groups stay O(n) overall.
    """
    key = (open_ch, close_ch)
    table = cache.get(key)
    if table is not None:
        return table.get(open_pos, -1)
    size = len(text)
    limit = min(size, open_pos + 1 + _BRACKET_SCAN_BUDGET)
    depth = 1
    i = open_pos + 1
    while i < limit:
        ch = text[i]
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return i
        i += 1
    table = {}
    stack: list[int] = []
    for k in range(size):
        ch = text[k]
        if ch == open_ch:
            stack.append(k)
        elif ch == close_ch and stack:
            table[stack.pop()] = k
    cache[key] = table
    return table.get(open_pos, -1)


def _skip_inline_prefix(
    text: str, pos: int, cache: dict[tuple[str, str], dict[int, int]]
) -> int | None:
    """If an inline `open`/`set_option`/`attribute`/`include`/`omit`/`variable`/`universe`/
    `unseal`/`seal`/`#… … in <rest>` prefix starts at `pos`, return the offset of `<rest>` on the
    same logical line (allowing newlines inside balanced brackets), else `None`."""
    head = _INLINE_PREFIX_START.match(text, pos)
    if not head:
        return None
    size = len(text)
    i = head.end()
    while i < size:
        ch = text[i]
        if ch == "\n" or ch in _CLOSE_BRACKETS:
            return None
        close_ch = _OPEN_TO_CLOSE.get(ch)
        if close_ch is not None:
            close = _find_matching_bracket(text, i, ch, close_ch, cache)
            if close < 0:
                return None
            i = close + 1
            continue
        if (
            ch == "i"
            and i + 1 < size
            and text[i + 1] == "n"
            and (i == pos or not _IN_WORD_BEFORE.match(text[i - 1]))
            and i + 2 < size
            and text[i + 2] in " \t"
        ):
            nxt = i + 2
            while nxt < size and text[nxt] in " \t":
                nxt += 1
            if nxt < size and text[nxt] not in "\r\n":
                return nxt
            return None
        i += 1
    return None


class _DeclMatch:
    """Regex-compatible match object returned by `_DeclMatcher`."""

    __slots__ = ("_start", "_end", "_groups", "_tail_start")

    def __init__(
        self,
        start: int,
        end: int,
        groups: tuple[str | None, ...],
        *,
        tail_start: int | None = None,
    ) -> None:
        self._start = start
        self._end = end
        self._groups = groups
        self._tail_start = start if tail_start is None else tail_start

    @property
    def tail_start(self) -> int:
        return self._tail_start

    def start(self) -> int:
        return self._start

    def end(self) -> int:
        return self._end

    def span(self) -> tuple[int, int]:
        return self._start, self._end

    def group(self, index: int = 0) -> str | None:
        return self._groups[index]

    def groups(self) -> tuple[str | None, ...]:
        return self._groups[1:]

    def __getitem__(self, index: int) -> str | None:
        return self._groups[index]


class _DeclMatcher:
    """Linear-time matcher for top-level Lean declarations prefixed by multiline/nested `@[...]`
    attributes and/or chained inline `… in` command prefixes."""

    def __init__(self, tail: re.Pattern[str], *, allow_inline_prefix: bool = True) -> None:
        self._tail = tail
        self._allow_inline_prefix = allow_inline_prefix

    def _match_at(
        self, text: str, pos: int, cache: dict[tuple[str, str], dict[int, int]]
    ) -> tuple[_DeclMatch | None, int]:
        size = len(text)
        cur = pos
        while cur < size:
            if text.startswith("@[", cur):
                close = _find_matching_bracket(text, cur + 1, "[", "]", cache)
                if close < 0:
                    return None, cur
                cur = close + 1
                while cur < size and text[cur].isspace():
                    cur += 1
                continue
            if self._allow_inline_prefix:
                nxt = _skip_inline_prefix(text, cur, cache)
                if nxt is not None:
                    cur = nxt
                    continue
            break
        tail = self._tail.match(text, cur)
        if tail is None:
            return None, cur
        end = tail.end()
        return _DeclMatch(pos, end, (text[pos:end], *tail.groups()), tail_start=cur), end

    def match(self, text: str, pos: int = 0) -> _DeclMatch | None:
        matched, _ = self._match_at(text, pos, {})
        return matched

    def finditer(self, text: str) -> Iterator[_DeclMatch]:
        size = len(text)
        pos = 0
        cache: dict[tuple[str, str], dict[int, int]] = {}
        while pos < size:
            matched, reached = self._match_at(text, pos, cache)
            if matched is not None:
                yield matched
                nl = text.find("\n", matched.end())
                if nl < 0:
                    break
                pos = nl + 1
                continue
            if reached > pos and text[reached - 1] == "\n":
                pos = reached
            else:
                nl = text.find("\n", max(pos, reached))
                if nl < 0:
                    break
                pos = nl + 1


DECL = _DeclMatcher(re.compile(MODIFIERS + r"(theorem|lemma)\s+((?:(?!\.\{)\S)+)"))
EXAMPLE_DECL = _DeclMatcher(re.compile(MODIFIERS + r"(example)(?![\w'!?]|\.(?!\{))"))
EXAMPLE_ROOTS = ("CslibFrontier/", "CslibFrontierTests/")
# Tokens that decide where a theorem statement ends: brackets, `:=`, binders in the statement
# that take their own `:=`, `←` (`do`-bind), or equation clauses `| pattern => …`, `match … with`/
# `fun` alternatives, a `where` body, and equation clauses.
STATEMENT_TOKEN = re.compile(
    r"(?P<open>[([{⟨⦃])|(?P<close>[)\]}⟩⦄])|(?P<assign>:=)|(?P<bind_arrow>←)"
    r"|(?P<arrow>=>)|(?P<bar>\|(?![|>]))"
    r"|(?<![\w'.!?])(?:(?P<binder>let|letI|have|haveI)"
    r"|(?P<alternatives>match|fun(?=\s*\|))|(?P<fun_kw>fun)|(?P<where>where)|(?P<with>with))(?![\w'!?])"
)
# The commands that open or close a scope, with the scope's name.
SCOPE = _DeclMatcher(
    re.compile(MODIFIERS + r"(namespace|section|mutual|end)\b(?:[ \t]+([^\s«]+))?"),
    allow_inline_prefix=False,
)
# The last character of a complete term, after which a line starting with `|` may begin
# equation clauses rather than continue the statement (as in `:\n    |x| ≤ 1`).
TERM_END = "_'!?)]}⟩⦄|⊤⊥∅"
GROUPS = [
    ("Circuits: frontier", "Computability/Circuit/Frontier/"),
    ("Circuits: Boolean", "Computability/Circuit/Boolean/"),
    ("Circuits: monotone", "Computability/Circuit/Monotone/"),
    ("Circuits: arithmetic", "Computability/Circuit/Arithmetic/"),
    ("Circuits: shared infrastructure", "Computability/Circuit/"),
    ("Machines: universal interpreter", "Computability/Machines/Turing/MultiTape/Universal/"),
    ("Machines: complexity calculus", "Computability/Machines/Turing/MultiTape/Complexity/"),
    ("Machines: other", "Computability/Machines/"),
    ("Cook-Levin", "Computability/Complexity/CookLevin/"),
    ("Complexity classes and reductions", "Computability/Complexity/"),
    ("PCP", "Computability/PCP/"),
    ("Logspace derandomization", "Computability/LogSpaceDerandomization/"),
    ("Decision trees", "Computability/DecisionTree/"),
    ("Communication complexity", "Computability/Communication/"),
    ("Distributed computing", "Computability/Distributed/"),
    ("Polynomial-time computability", "Computability/PolyTime/"),
    ("Word RAM", "Computability/WordRAM/"),
    ("Query complexity", "Computability/QueryComplexity/"),
    ("MCSP", "Computability/MCSP/"),
    ("Wang tiles", "Computability/WangTile/"),
    ("Probabilistic computability", "Computability/Probabilistic/"),
    ("Computability: other", "Computability/"),
    ("Boolean analysis", "Foundations/BooleanAnalysis/"),
    ("Expanders", "Foundations/Combinatorics/Expander/"),
    ("Linear algebra", "Foundations/LinearAlgebra/"),
    ("Combinatorics: other", "Foundations/Combinatorics/"),
    ("Shared data structures", "Foundations/Data/"),
    ("Probability foundations", "Foundations/Probability/"),
    ("Geometry foundations", "Foundations/Geometry/"),
    ("Analysis foundations", "Foundations/Analysis/"),
    ("Quantum foundations", "Foundations/Quantum/"),
    ("Algebra foundations", "Foundations/Algebra/"),
    ("Foundations: other", "Foundations/"),
    ("Probability constructions", "Probability/"),
    ("Propositional logic", "Logics/Propositional/"),
    ("First/second-order logic", "Logics/"),
    ("Algorithms: Word RAM", "Algorithms/WordRAM/"),
    ("Algorithms: Lean", "Algorithms/Lean/"),
    ("Algorithms: other", "Algorithms/"),
    ("Data structures: dictionaries", "DataStructure/Dictionary/"),
    ("Data structures: other", "DataStructure/"),
    ("Databases", "Databases/"),
    ("Cryptography", "Crypto/"),
    ("Game theory", "GameTheory/"),
    ("Machine learning", "MachineLearning/"),
    ("Languages", "Languages/"),
    ("Privacy", "Privacy/"),
    ("Systems", "Systems/"),
    ("Tactics", "Tactic/"),
]


def signature_end(statement: str) -> tuple[int, int]:
    """Return where a theorem's statement ends and its body begins, in masked source.

    The body begins at the first `:=` outside brackets that does not complete a `let`, `letI`,
    `have` or `haveI` in the statement; at a `where` structure-instance body; or at a line that
    begins equation clauses `| pattern => …`. A `let x ← e` in `do` notation has no `:=`, and a
    `let`/`letI`/`have`/`haveI` may also be defined by equation clauses `| pattern => …` instead of
    `:=`. A `|` after `match … with` or `fun` begins one of its alternatives; a `|` in the
    discriminants, as in `match a || b with`, does not. Later alternatives may not start left of
    the first one (or, for an inline `let … |`, left of the `let`), so a line that starts with `|`
    further left closes that block, and once every open binder and alternatives block is closed it
    may begin the theorem's equation clauses, as after
    `… = match acc with | some x => … | none => …`.
    """
    # Lazy depth-0 token stream with monotonic lookahead so both common-case theorems (stopping at
    # the first `:=` without scanning the proof body) and adversarial statements stay O(n).
    token_iter = STATEMENT_TOKEN.finditer(statement)
    depth = 0
    tokens: list[tuple[str, int, int, str]] = []

    def token_at(index: int) -> tuple[str, int, int, str] | None:
        nonlocal depth
        while len(tokens) <= index:
            match = next(token_iter, None)
            if match is None:
                return None
            kind = match.lastgroup
            if kind == "open":
                depth += 1
            elif kind == "close":
                depth = max(0, depth - 1)
            elif depth == 0:
                assert kind is not None
                tokens.append((kind, match.start(), match.end(), match[0]))
        return tokens[index]

    lookahead_end = -1
    lookahead_kind: str | None = None

    def next_non_bar_kind(bar_index: int) -> str | None:
        nonlocal lookahead_end, lookahead_kind
        if lookahead_end <= bar_index:
            j = bar_index + 1
            while True:
                tok = token_at(j)
                if tok is None or tok[0] != "bar":
                    lookahead_end = j
                    lookahead_kind = tok[0] if tok is not None else None
                    break
                j += 1
        return lookahead_kind

    # Monotonic line/column tracker for `binder` and `bar` tokens (strictly increasing offsets,
    # where `statement[scan_pos]` is non-whitespace whenever `scan_pos > 0`).
    scan_pos = 0
    line_start = 0
    line_has_nonspace = False
    prev_line_last_char = ""

    def line_info(pos: int) -> tuple[int, bool, str]:
        nonlocal scan_pos, line_start, line_has_nonspace, prev_line_last_char
        nl = statement.rfind("\n", scan_pos, pos)
        if nl >= 0:
            seg = statement[scan_pos:nl].rstrip()
            if seg:
                prev_line_last_char = seg[-1]
            line_start = nl + 1
            line_has_nonspace = bool(statement[line_start:pos].strip())
        elif not line_has_nonspace:
            line_has_nonspace = bool(statement[scan_pos:pos].strip())
        scan_pos = pos
        return pos - line_start, line_has_nonspace, prev_line_last_char

    # Unified stack of open depth-0 constructs, innermost last:
    # - `("binder", "let" | "have", col)`: pending `let`/`letI`/`have`/`haveI` waiting for `:=`,
    #   `←` (for `let`/`letI`), or equation clauses `| pat => …`;
    # - `("match",)`: open `match` waiting for `with`;
    # - `("alt", None | int)`: open `match … with`, `fun |`, or `let`/`have |` alternatives block.
    stack: list[tuple] = []
    binder_indices: list[int] = []
    match_indices: list[int] = []

    def truncate(size: int) -> None:
        del stack[size:]
        while binder_indices and binder_indices[-1] >= size:
            binder_indices.pop()
        while match_indices and match_indices[-1] >= size:
            match_indices.pop()

    idx = 0
    while (tok := token_at(idx)) is not None:
        kind, start, end, text = tok
        if kind == "binder":
            col, _, _ = line_info(start)
            binder_indices.append(len(stack))
            stack.append(("binder", "let" if text.startswith("let") else "have", col))
        elif kind == "bind_arrow":
            if binder_indices:
                k = binder_indices[-1]
                if not (match_indices and match_indices[-1] > k) and stack[k][1] == "let":
                    truncate(k)
        elif kind == "assign":
            if not binder_indices:
                return start, end
            truncate(binder_indices[-1])
        elif kind == "alternatives":
            if text == "match":
                match_indices.append(len(stack))
                stack.append(("match",))
            else:
                stack.append(("alt", None))
        elif kind == "with":
            if match_indices:
                truncate(match_indices[-1])
                stack.append(("alt", None))
        elif kind == "where":
            return start, end
        elif kind == "bar":
            if stack and stack[-1][0] == "match":
                idx += 1
                continue
            column, has_code, prev_char = line_info(start)
            if stack and stack[-1] == ("alt", None):
                stack[-1] = ("alt", column)
                idx += 1
                continue
            if not has_code:
                while stack and stack[-1][0] == "alt" and isinstance(stack[-1][1], int) and column < stack[-1][1]:
                    stack.pop()
            if stack and stack[-1][0] == "binder":
                if (
                    start > 0
                    and statement[start - 1].isspace()
                    and statement[start + 1:start + 2].isspace()
                    and next_non_bar_kind(idx) == "arrow"
                ):
                    binder_col = stack[-1][2]
                    binder_indices.pop()
                    stack[-1] = ("alt", min(column, binder_col) if has_code else column)
            elif not stack and not has_code and prev_char and (
                prev_char.isalnum() or prev_char in TERM_END
            ):
                if next_non_bar_kind(idx) == "arrow":
                    if statement[start + 1:start + 2].isspace():
                        return start, start
                    raise ValueError(
                        "Ambiguous `|` starting a statement line: write an absolute value "
                        "inside parentheses, or an equation clause as `| pattern => …`"
                    )
        idx += 1
    raise ValueError("Theorem has neither a top-level := body nor equation clauses")


def scope_prefixes(syntax: str) -> list[tuple[int, str]]:
    """The namespace prefix (`A.B.` or empty) in force after each offset where it may change."""
    prefixes: list[tuple[int, str]] = [(0, "")]
    scopes: list[str] = []  # one entry per open scope: a namespace component, or "" for a section
    for match in SCOPE.finditer(syntax):
        components = match[2].split(".") if match[2] else [""]
        if match[1] == "end":
            del scopes[max(0, len(scopes) - len(components)):]
        elif match[1] == "namespace":
            scopes += components
        else:
            scopes += [""] * len(components)
        prefixes.append((match.start(), "".join(scope + "." for scope in scopes if scope)))
    return prefixes


# Semicolons with non-whitespace code after them on the same line, excluding `<;>`.
PACKED_SEMICOLON = re.compile(r"(?<!<);(?!>)(?=[ \t]*\S)")
# Bracketed constructs whose `;` separates DSL statements, goal arms, matrix rows, or notation
# arguments rather than sequential proof tactics.
NON_PACKING_BRACKET = re.compile(
    r"(?P<dsl>(?<![\w'.!?])(?:ram|ram_exact|pm))\[|"
    r"(?:<;>\s*|(?<![\w'!])!!|≈ᶠ?|(?<![\w'.!?])(?:cov|Var|eVar))\[|"
    r"\[(?=T;\s*T⁻¹\])"
)
# Idiomatic terminal `simp`/`dsimp`/`simp_all`/`wram_simp ...; <closing tactic>` pair.
# Note: `check_hygiene.py`'s `FINISHING_RE` intentionally remains restricted to the tactics
# accepted by Lean's `linter.flexible` after bare `simp`; here we only exempt semicolon-packing
# for `simp ...; <closer>` (including `simp only`/`dsimp only`/`wram_simp`) closed by strict
# goal-closing core, Mathlib, or `CslibFrontier/Tactic/` tactics (never partial/simplifier tactics
# such as `update_simp`, `ennreal_to_real`, `supp_cases`, `pmf_swap`, `wram_simp`, or `peel_binds`).
SIMP_HEAD = re.compile(
    r"(?<![\w'.!?])(?:d?simp(?:[ \t]+only)?|simp_all|wram_simp)(?![\w'!?])"
)
TERMINAL_CLOSER = re.compile(
    r"[ \t]*(?:"
    r"omega|norm_num|ring|grind|tauto|(?:cast_)?n?linarith!?"
    r"|fits|wram_omega|stride_omega|finset_card|enc_len|fin_index|circuit_bound"
    r"|negligible|lrat_tauto|decide_parse|decide_step_band"
    r"|polytime|logspace|space|degree|ppt|realize_ppt"
    r")(?![\w'!?])"
)
_OPEN_DELIMS = "([{⟨⦃⟪"
_CLOSE_DELIMS = ")]}⟩⦄⟫"


def _mask_non_packing_bracket_semicolons(body_syntax: str) -> str:
    """Blank non-packing `;` separators in DSL blocks and bracketed math/tactic notations.

    In imperative DSL blocks (`ram[...]`, `ram_exact[...]`, `pm[...]`), nested `[...]` blocks
    (`if ... then [...] else [...]`, `while ... do [...]`) also use `;` as statement separators,
    while embedded Lean terms/subproofs inside `⟪...⟫`, `(...)`, `{...}`, `⟨...⟩`, `⦃...⦄` keep
    their `;` counted. In `<;> [...]`, `!![...]`, `≈[...; ...]`, `≈ᶠ[...; ...]`, `[T;T⁻¹]`,
    `cov[...; ...]`, `Var[...; ...]`, and `eVar[...; ...]`, only top-level `;` are blanked.
    """
    matches = list(NON_PACKING_BRACKET.finditer(body_syntax))
    if not matches:
        return body_syntax
    chars = list(body_syntax)
    size = len(body_syntax)
    for match in matches:
        is_dsl = match.group("dsl") is not None
        i = match.end()
        bracket_depth = 1
        term_depth = 0
        while i < size and bracket_depth > 0:
            ch = body_syntax[i]
            if ch == "[":
                bracket_depth += 1
            elif ch == "]":
                bracket_depth -= 1
            elif ch in "({⟨⦃⟪":
                term_depth += 1
            elif ch in ")}⟩⦄⟫":
                term_depth = max(0, term_depth - 1)
            elif (
                ch == ";"
                and term_depth == 0
                and (bracket_depth >= 1 if is_dsl else bracket_depth == 1)
                and not (i > 0 and body_syntax[i - 1] == "<" and i + 1 < size and body_syntax[i + 1] == ">")
            ):
                chars[i] = " "
            i += 1
    return "".join(chars)


def _followed_by_semicolon(text: str, pos: int, end: int) -> bool:
    """Whether `text[pos:end]` contains another same-line non-`<;>` semicolon in the same group."""
    depth = 0
    for i in range(pos, end):
        ch = text[i]
        if ch in _OPEN_DELIMS:
            depth += 1
        elif ch in _CLOSE_DELIMS:
            depth -= 1
            if depth < 0:
                return False
        elif depth == 0:
            if ch == ",":
                return False
            if (
                ch == ";"
                and not (i > 0 and text[i - 1] == "<" and i + 1 < end and text[i + 1] == ">")
                and bool(text[i + 1:end].strip())
            ):
                return True
    return False


_SIMP_AT_KW = re.compile(r"at(?![\w'!?])")
_SIMP_PRE_BRACKET_CONT = re.compile(r"(?:only(?![\w'!?])|\[|\((?:config|disch)[ \t]*:=|[+-][A-Za-z_])")
_SIMP_AT_ITEM = re.compile(r"(?:[^\W\d][\w'!?]*|⊢|\*)(?:[ \t]+(?:[^\W\d][\w'!?]*|⊢|\*))*[ \t]*(?=;|\n|$)")
_PRIVATE_MOD_RE = re.compile(r"\bprivate\b")
# Linear identifier tokenizer (`[^«»\n]+` avoids quadratic backtracking on repeated unclosed `«`).
_IDENT_TOKEN = re.compile(r"«[^«»\n]+»|[^\W\d][\w'!?]*")


def _terminal_simp_semicolon_offsets(text: str) -> set[int]:
    """Offsets of `;` in idiomatic single- or multi-line `simp`/`dsimp`/`simp_all`/`wram_simp ...; <closer>` pairs."""
    excluded: set[int] = set()
    matches = list(SIMP_HEAD.finditer(text))
    if not matches:
        return excluded
    size = len(text)
    close_of: dict[int, int] = {}
    stack: list[int] = []
    for idx, ch in enumerate(text):
        if ch in _OPEN_DELIMS:
            stack.append(idx)
        elif ch in _CLOSE_DELIMS and stack:
            close_of[stack.pop()] = idx
    head_starts = {m.start() for m in matches}
    covered: set[int] = set()
    for match in matches:
        if match.start() in covered:
            continue
        simp_line = text.rfind("\n", 0, match.start()) + 1
        simp_col = match.start() - simp_line
        i = match.end()
        seen_brackets = False
        seen_at = False
        while i < size:
            ch = text[i]
            if ch in _OPEN_DELIMS:
                if ch == "[":
                    seen_brackets = True
                close = close_of.get(i)
                if close is None:
                    break
                i = close + 1
                continue
            if ch in _CLOSE_DELIMS:
                break
            if i in head_starts:
                covered.add(i)
            if ch == ",":
                break
            if ch == "\n":
                j = i + 1
                line_start = j
                while j < size and text[j] in " \t\n":
                    if text[j] == "\n":
                        line_start = j + 1
                    j += 1
                if j >= size:
                    break
                next_col = j - line_start
                if text[j] == ";":
                    i = j
                    continue
                if not seen_at and _SIMP_AT_KW.match(text, j):
                    seen_at = True
                    i = j + 2
                    continue
                if not seen_at and not seen_brackets and _SIMP_PRE_BRACKET_CONT.match(text, j):
                    i = j
                    continue
                if seen_at and next_col > simp_col and _SIMP_AT_ITEM.match(text, j):
                    i = j
                    continue
                break
            if (
                not seen_at
                and ch == "a"
                and _SIMP_AT_KW.match(text, i)
                and (i == 0 or not _IN_WORD_BEFORE.match(text[i - 1]))
            ):
                seen_at = True
                i += 2
                continue
            if ch == ";":
                if not (i > 0 and text[i - 1] == "<" and i + 1 < size and text[i + 1] == ">"):
                    closer = TERMINAL_CLOSER.match(text, i + 1)
                    if closer:
                        line_end = text.find("\n", closer.end())
                        if line_end < 0:
                            line_end = size
                        if not _followed_by_semicolon(text, closer.end(), line_end):
                            excluded.add(i)
                break
            i += 1
    return excluded


def count_packed_semicolons(body_syntax: str) -> int:
    """Count same-line sequential `;`-packing joins in a masked theorem/lemma body.

    Excludes `<;>`, DSL statement separators in `ram[...]`/`ram_exact[...]`/`pm[...]` (including
    nested `[...]` blocks while still counting packed subproofs inside `⟪...⟫` or `(...)`),
    top-level `;` separators in `<;> [...]`, `!![...]`, `≈[...; ...]`, `≈ᶠ[...; ...]`, `[T;T⁻¹]`,
    `cov[...; ...]`, `Var[...; ...]`, and `eVar[...; ...]`, trailing end-of-line `;`, and idiomatic
    single- or multi-line terminal `simp`/`dsimp`/`simp_all`/`wram_simp ...; <closing tactic>` pairs
    (`AGENTS.md`, "Proof hygiene").
    """
    if ";" not in body_syntax:
        return 0
    masked = _mask_non_packing_bracket_semicolons(body_syntax)
    matches = list(PACKED_SEMICOLON.finditer(masked))
    if not matches:
        return 0
    excluded = _terminal_simp_semicolon_offsets(masked)
    return sum(1 for m in matches if m.start() not in excluded)


def scan(text: str, path: str) -> list[dict]:
    return [row for row, _ in scan_bodies(text, path)]


def scan_bodies(text: str, path: str) -> list[tuple[dict, str]]:
    """Each proof's row and its body without comments, blank lines and indentation."""
    code, syntax = masks(text)
    boundaries = command_starts(syntax) + [len(syntax)]
    upstream = re.search(r"^-- upstream: (\S+)", text, re.M)
    status = upstream[1] if upstream else "unmarked"
    relative = path.removeprefix("CslibFrontier/")
    group = next((name for name, prefix in GROUPS if relative.startswith(prefix)), "Other library modules")
    prefixes = scope_prefixes(syntax)
    rows = []
    for match in DECL.finditer(syntax):
        start = match.start()
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            offset = start + signature_end(syntax[start:end])[1]
        except ValueError as error:
            raise ValueError(f"{match[2]}: {error}") from error
        body = re.sub(r"^\s*by\b", "", code[offset:end], count=1)
        body_syntax = re.sub(r"^\s*by\b", "", syntax[offset:end], count=1)
        body_lines = [line.strip() for line in body.splitlines() if line.strip()]
        packed_semicolons = count_packed_semicolons(body_syntax)
        prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
        name = match[2]
        rows.append(({
            "full_name": name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name,
            "file": path, "line": text.count("\n", 0, start) + 1,
            "name": name, "kind": match[1], "status": status, "group": group,
            "body_lines": len(body_lines),
            "packed_semicolons": packed_semicolons,
            "unpacked_lines": len(body_lines) + packed_semicolons,
            "statement_lines": text.count("\n", start, offset) + 1,
        }, "\n".join(body_lines)))
    return rows


def scan_example_bodies(text: str, path: str) -> list[tuple[dict, str]]:
    """Each unnamed `example` proof's row and its body without comments, blank lines and indentation."""
    try:
        code, syntax = masks(text)
    except ValueError:
        return []
    boundaries = command_starts(syntax) + [len(syntax)]
    upstream = re.search(r"^-- upstream: (\S+)", text, re.M)
    status = upstream[1] if upstream else "unmarked"
    if path.startswith("CslibFrontier/"):
        relative = path.removeprefix("CslibFrontier/")
        group = next((name for name, prefix in GROUPS if relative.startswith(prefix)), "Other library modules")
    else:
        group = "Tests"
    prefixes = scope_prefixes(syntax)
    rows = []
    for match in EXAMPLE_DECL.finditer(syntax):
        start = match.start()
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            offset = start + signature_end(syntax[start:end])[1]
        except ValueError:
            continue
        body = re.sub(r"^\s*by\b", "", code[offset:end], count=1)
        body_syntax = re.sub(r"^\s*by\b", "", syntax[offset:end], count=1)
        body_lines = [line.strip() for line in body.splitlines() if line.strip()]
        packed_semicolons = count_packed_semicolons(body_syntax)
        prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
        line = text.count("\n", 0, start) + 1
        name = f"example (line {line})"
        rows.append(({
            "full_name": f"{prefix}{name}",
            "file": path, "line": line,
            "name": name, "kind": "example", "status": status, "group": group,
            "body_lines": len(body_lines),
            "packed_semicolons": packed_semicolons,
            "unpacked_lines": len(body_lines) + packed_semicolons,
            "statement_lines": text.count("\n", start, offset) + 1,
        }, "\n".join(body_lines)))
    return rows


def _example_deltas(old: dict[str, str], new: dict[str, str]) -> list[tuple[dict, dict | None]]:
    """Changed or added unnamed `example` proofs (excluding verbatim unchanged/moved bodies,
    counting multiplicities without double-counting surviving paired examples) with old row."""
    old_by_file = {path: scan_example_bodies(text, path) for path, text in old.items()}
    new_by_file = {path: scan_example_bodies(text, path) for path, text in new.items()}
    paired_paths = {
        path for path, new_entries in new_by_file.items()
        if path in old_by_file and len(old_by_file[path]) == len(new_entries)
    }
    # Only examples from deleted or count-changed files remain available to excuse unpaired moves.
    available = Counter(
        body for path, entries in old_by_file.items()
        if path not in paired_paths
        for _, body in entries
    )
    deltas: list[tuple[dict, dict | None]] = []
    for path, new_entries in new_by_file.items():
        if path in paired_paths:
            old_entries = old_by_file[path]
            for idx, (row, body) in enumerate(new_entries):
                if old_entries[idx][1] == body:
                    continue
                deltas.append((row, old_entries[idx][0]))
        else:
            for row, body in new_entries:
                if available[body] > 0:
                    available[body] -= 1
                    continue
                deltas.append((row, None))
    return deltas


def _proof_deltas(old: dict[str, str], new: dict[str, str]) -> list[tuple[dict, dict | None]]:
    """Changed or added proofs (excluding verbatim unchanged/moved/renamed bodies, consuming
    each `before` declaration at most once) with their old row."""
    def declarations(sources: dict[str, str]) -> dict[tuple[str, str], tuple[dict, str]]:
        return {(path, row["full_name"]): (row, body) for path, text in sources.items()
                for row, body in scan_bodies(text, path)}

    before, after = declarations(old), declarations(new)
    deltas: list[tuple[dict, dict | None]] = []

    # Pass 1: surviving same-(path, full_name) declarations consume their own `before` entry
    # (whether unchanged or edited), so their old body cannot also excuse another declaration.
    added_keys: list[tuple[str, str]] = []
    for key, (row, body) in after.items():
        if key in before:
            if before[key][1] != body:
                deltas.append((row, before[key][0]))
        else:
            added_keys.append(key)

    # Only removed `before` declarations can excuse added declarations as moves or renames.
    removed_by_name_body: dict[tuple[str, str], list[dict]] = defaultdict(list)
    for key, (prev_row, prev_body) in before.items():
        if key not in after:
            removed_by_name_body[(key[1], prev_body)].append(prev_row)

    # Pass 2: verbatim same-name moves consume a matching removed `(full_name, body)` entry.
    unmatched_added: list[tuple[str, str]] = []
    for key in added_keys:
        _, body = after[key]
        bucket = removed_by_name_body.get((key[1], body))
        if bucket:
            bucket.pop()
        else:
            unmatched_added.append(key)

    # Remaining unused removed entries, grouped by `full_name` for unambiguous modified moves.
    rem_by_name: dict[str, list[tuple[dict, str]]] = defaultdict(list)
    for (full_name, prev_body), prev_rows in removed_by_name_body.items():
        for prev_row in prev_rows:
            rem_by_name[full_name].append((prev_row, prev_body))
    add_by_name: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for key in unmatched_added:
        add_by_name[key[1]].append(key)

    # Pass 3: unambiguous 1-to-1 modified same-name moves consume their removed entry.
    remaining_added: list[tuple[str, str]] = []
    for key in unmatched_added:
        full_name = key[1]
        if len(rem_by_name[full_name]) == len(add_by_name[full_name]) == 1:
            prev_row, _ = rem_by_name[full_name].pop()
            deltas.append((after[key][0], prev_row))
        else:
            remaining_added.append(key)

    # Pass 4: remaining unused removed bodies may excuse verbatim renames at most once each.
    available = Counter(
        prev_body for entries in rem_by_name.values() for _, prev_body in entries
    )
    for key in remaining_added:
        row, body = after[key]
        if available[body] > 0:
            available[body] -= 1
            continue
        deltas.append((row, None))
    return deltas


def _select_long_proofs(
    deltas: list[tuple[dict, dict | None]],
    threshold: int,
    *,
    include_crossings: bool = False,
) -> list[dict]:
    found = []
    for row, prev in deltas:
        length = prev["body_lines"] if prev is not None else None
        if row["body_lines"] > threshold and (
            length is None
            or row["body_lines"] > length + LONG_GROWTH
            or (include_crossings and length <= threshold)
        ):
            found.append(row)
    return sorted(found, key=lambda row: (-row["body_lines"], row["file"], row["line"]))


def _semicolon_thresholds(warn_over: int) -> tuple[int, ...]:
    thresholds = [LONG_PROOF, RATIONALE_PROOF]
    if warn_over > 0 and warn_over not in thresholds:
        thresholds.append(warn_over)
    return tuple(sorted(thresholds))


def _semicolon_packed_sort_key(item: dict) -> tuple:
    return (
        -(max(item["crossed_thresholds"]) if item["crossed_thresholds"] else 0),
        -item["unpacked_lines"],
        -(item["delta_packed_semicolons"] if item["delta_packed_semicolons"] is not None
          else item["packed_semicolons"]),
        item["file"],
        item["line"],
    )


def _select_semicolon_packed(
    deltas: list[tuple[dict, dict | None]],
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
) -> list[dict]:
    thresholds = _semicolon_thresholds(warn_over)
    found: list[dict] = []
    for row, prev in deltas:
        body_lines = row["body_lines"]
        packed = row["packed_semicolons"]
        if packed == 0:
            continue
        unpacked = row["unpacked_lines"]
        old_packed = prev["packed_semicolons"] if prev is not None else None
        old_lines = prev["body_lines"] if prev is not None else None
        old_unpacked = prev["unpacked_lines"] if prev is not None else None
        delta_packed = packed - old_packed if old_packed is not None else None
        crossed = tuple(t for t in thresholds if body_lines <= t < unpacked)
        if old_packed is not None:
            newly_crossed = old_unpacked is not None and any(
                old_unpacked <= t < unpacked for t in crossed
            )
            grew_crossing = (
                bool(crossed)
                and old_lines is not None
                and old_unpacked is not None
                and body_lines > old_lines
                and unpacked > old_unpacked
            )
            crossing_trigger = (
                bool(crossed)
                and packed >= SEMICOLON_MOD_CROSSING_MIN
                and (
                    newly_crossed
                    or grew_crossing
                    or (
                        delta_packed is not None
                        and delta_packed >= SEMICOLON_MOD_CROSSING_DELTA
                    )
                )
            )
            heavy_trigger = (
                body_lines >= SEMICOLON_MIN_BODY_LINES
                and delta_packed is not None
                and delta_packed >= SEMICOLON_MOD_JUMP_MIN
            )
            packing_regression = (
                delta_packed is not None
                and delta_packed > 0
                and old_unpacked is not None
                and unpacked >= old_unpacked
            )
        else:
            crossing_trigger = bool(crossed) and packed >= SEMICOLON_NEW_CROSSING_MIN
            heavy_trigger = (
                body_lines >= SEMICOLON_MIN_BODY_LINES
                and packed >= SEMICOLON_NEW_HEAVY_MIN
            )
            packing_regression = False
        if crossing_trigger or heavy_trigger or packing_regression:
            found.append({
                **row,
                "old_body_lines": old_lines,
                "old_packed_semicolons": old_packed,
                "old_unpacked_lines": old_unpacked,
                "delta_packed_semicolons": delta_packed,
                "crossed_thresholds": crossed,
                "packing_regression": packing_regression,
            })
    return sorted(found, key=_semicolon_packed_sort_key)


def scan_single_use_private_chains(
    text: str,
    path: str,
    *,
    min_helper_lines: int = SINGLE_USE_HELPER_MIN_LINES,
) -> list[dict]:
    """Find proofs in `text` that exclusively own single-use `private` helper chains.

    An unattributed `private theorem`/`private lemma` with `>= min_helper_lines` proof-body lines
    whose leaf identifier occurs exactly once in the entire masked file (outside its own declared
    name) and strictly inside another theorem/lemma's proof body is folded into that caller's tree.
    Runs in O(n) single-pass identifier scanning with O(k) memoized root resolution.
    """
    code, syntax = masks(text)
    if "private" not in syntax:
        return []
    boundaries = command_starts(syntax) + [len(syntax)]
    prefixes = scope_prefixes(syntax)
    decls: list[dict] = []
    line_no = 1
    line_pos = 0
    for match in DECL.finditer(syntax):
        start = match.start()
        line_no += text.count("\n", line_pos, start)
        line_pos = start
        end = boundaries[bisect.bisect_right(boundaries, match.end())]
        try:
            offset = start + signature_end(syntax[start:end])[1]
        except ValueError as error:
            raise ValueError(f"{match[2]}: {error}") from error
        body = re.sub(r"^\s*by\b", "", code[offset:end], count=1)
        body_lines = [line.strip() for line in body.splitlines() if line.strip()]
        prefix = prefixes[bisect.bisect_right(prefixes, start, key=lambda item: item[0]) - 1][1]
        name = match[2]
        assert name is not None and match[1] is not None
        full_name = name.removeprefix("_root_.") if name.startswith("_root_.") else prefix + name
        has_attr = "@[" in syntax[start:match.tail_start]
        decl_head = syntax[match.tail_start:match.end()]
        kw_idx = decl_head.rfind(match[1], 0, len(decl_head) - len(name))
        is_private = kw_idx >= 0 and bool(_PRIVATE_MOD_RE.search(decl_head[:kw_idx]))
        short = name.rsplit(".", 1)[-1]
        leaf_end = match.end()
        leaf_start = leaf_end - len(short)
        decls.append({
            "full_name": full_name,
            "name": name,
            "short": short,
            "kind": match[1],
            "file": path,
            "line": line_no,
            "body_lines": len(body_lines),
            "body_start": offset,
            "end": end,
            "leaf_span": (leaf_start, leaf_end),
            "is_private": is_private,
            "has_attr": has_attr,
        })

    cand_indices = [
        i for i, d in enumerate(decls)
        if d["is_private"] and not d["has_attr"] and d["body_lines"] >= min_helper_lines
    ]
    if not cand_indices:
        return []

    cand_shorts = {decls[i]["short"] for i in cand_indices}
    occurrences: dict[str, list[tuple[int, int]]] = {}
    for tok in _IDENT_TOKEN.finditer(syntax):
        ident = tok.group(0)
        if ident in cand_shorts:
            bucket = occurrences.setdefault(ident, [])
            if len(bucket) < 3:
                bucket.append((tok.start(), tok.end()))

    body_starts = [d["body_start"] for d in decls]
    parent_of: dict[int, int] = {}
    for i in cand_indices:
        d = decls[i]
        refs = [span for span in occurrences.get(d["short"], ()) if span != d["leaf_span"]]
        if len(refs) != 1:
            continue
        ref_pos = refs[0][0]
        p_idx = bisect.bisect_right(body_starts, ref_pos) - 1
        if p_idx >= 0 and p_idx != i and decls[p_idx]["body_start"] <= ref_pos < decls[p_idx]["end"]:
            parent_of[i] = p_idx
    if not parent_of:
        return []

    # Memoized root resolution keeps deep single-use chains strictly O(k) and cycle-safe.
    root_of: dict[int, int | None] = {}
    for i in parent_of:
        if i in root_of:
            continue
        trail: list[int] = []
        seen: set[int] = set()
        cur = i
        while cur in parent_of and cur not in root_of and cur not in seen:
            seen.add(cur)
            trail.append(cur)
            cur = parent_of[cur]
        if cur in root_of:
            resolved = root_of[cur]
        elif cur in seen:
            resolved = None
        else:
            resolved = cur
        for node in trail:
            root_of[node] = resolved

    children_by_root: dict[int, list[dict]] = defaultdict(list)
    for i, root_idx in root_of.items():
        if root_idx is not None:
            children_by_root[root_idx].append(decls[i])

    chains: list[dict] = []
    for root_idx, helpers in children_by_root.items():
        root = decls[root_idx]
        helpers.sort(key=lambda h: (-h["body_lines"], h["line"], h["full_name"]))
        combined = root["body_lines"] + sum(h["body_lines"] for h in helpers)
        chains.append({
            "full_name": root["full_name"],
            "name": root["name"],
            "file": path,
            "line": root["line"],
            "kind": root["kind"],
            "body_lines": root["body_lines"],
            "combined_lines": combined,
            "helpers": [
                {
                    "full_name": h["full_name"],
                    "name": h["name"],
                    "line": h["line"],
                    "body_lines": h["body_lines"],
                }
                for h in helpers
            ],
        })
    chains.sort(key=lambda item: (-item["combined_lines"], item["file"], item["line"]))
    return chains


def single_use_private_splits(
    old: dict[str, str],
    new: dict[str, str],
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
    min_helper_lines: int = SINGLE_USE_HELPER_MIN_LINES,
    deltas: list[tuple[dict, dict | None]] | None = None,
) -> list[dict]:
    """Added or modified proofs whose single-use `private` helper chains duck review thresholds."""
    if deltas is None:
        deltas = _proof_deltas(old, new)
    delta_map = {(row["file"], row["full_name"]): prev for row, prev in deltas}
    thresholds = _semicolon_thresholds(warn_over)

    def old_len(path: str, full_name: str, current_lines: int) -> int:
        key = (path, full_name)
        if key not in delta_map:
            # `_proof_deltas` omits only verbatim unchanged/moved/renamed proofs.
            return current_lines
        prev = delta_map[key]
        return prev["body_lines"] if prev is not None else 0

    found: list[dict] = []
    for path, text in new.items():
        for chain in scan_single_use_private_chains(text, path, min_helper_lines=min_helper_lines):
            crossed = tuple(
                t for t in thresholds if chain["body_lines"] <= t < chain["combined_lines"]
            )
            if not crossed:
                continue
            has_new_helper = False
            has_grown_helper = False
            for h in chain["helpers"]:
                key = (path, h["full_name"])
                if key not in delta_map:
                    continue
                prev = delta_map[key]
                if prev is None:
                    has_new_helper = True
                elif h["body_lines"] > prev["body_lines"]:
                    has_grown_helper = True
            if not (has_new_helper or has_grown_helper):
                continue
            if not has_new_helper:
                old_combined = old_len(path, chain["full_name"], chain["body_lines"]) + sum(
                    old_len(path, h["full_name"], h["body_lines"]) for h in chain["helpers"]
                )
                if not (
                    any(old_combined <= t < chain["combined_lines"] for t in crossed)
                    or chain["combined_lines"] > old_combined + LONG_GROWTH
                ):
                    continue
            found.append({
                **chain,
                "crossed_thresholds": crossed,
                "has_new_helper": has_new_helper,
            })
    found.sort(
        key=lambda item: (
            -max(item["crossed_thresholds"]),
            -item["combined_lines"],
            item["file"],
            item["line"],
        )
    )
    return found


def long_proofs(old: dict[str, str], new: dict[str, str]) -> list[dict]:
    """The long proofs that a change of these sources (text by path) adds or lengthens.

    A proof's old length is that of the declaration with the same path and full name, or, when there
    is none, of the only declaration with that full name that the change takes from another path."""
    return _select_long_proofs(_proof_deltas(old, new), LONG_PROOF)


def semicolon_packed_proofs(
    old: dict[str, str],
    new: dict[str, str],
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
) -> list[dict]:
    """Added or modified proofs whose sequential `;`-packing crosses review thresholds, jumps sharply, or adds packing without reducing unpacked lines."""
    return _select_semicolon_packed(_proof_deltas(old, new), warn_over=warn_over)


def long_examples(old: dict[str, str], new: dict[str, str]) -> list[dict]:
    """Long unnamed `example` proofs that a change of these sources adds or lengthens."""
    return _select_long_proofs(_example_deltas(old, new), LONG_PROOF)


def semicolon_packed_examples(
    old: dict[str, str],
    new: dict[str, str],
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
) -> list[dict]:
    """Added or modified unnamed `example` proofs whose sequential `;`-packing crosses thresholds, jumps sharply, or adds packing without reducing unpacked lines."""
    return _select_semicolon_packed(_example_deltas(old, new), warn_over=warn_over)


def _comparison_example_sources(
    base: str,
    head_commit: str | None,
    lib_old: dict[str, str],
    lib_new: dict[str, str],
) -> tuple[dict[str, str], dict[str, str]]:
    """Changed Lean sources across `EXAMPLE_ROOTS`, reusing `lib_old`/`lib_new` for `CslibFrontier/`."""
    extra_roots = [root for root in EXAMPLE_ROOTS if root != "CslibFrontier/"]
    old = dict(lib_old)
    new = dict(lib_new)
    if not extra_roots:
        return old, new

    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True)

    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base]
    if head_commit:
        diff_args.append(head_commit)
    diff_args += ["--", *extra_roots]
    changed = git(*diff_args).split("\0")
    files = [
        (status, path)
        for status, path in zip(changed[0::2], changed[1::2])
        if path.endswith(".lean")
    ]
    for status, path in files:
        if status != "A":
            old[path] = git("show", f"{base}:{path}")
        if status != "D":
            new[path] = (
                git("show", f"{head_commit}:{path}")
                if head_commit
                else (ROOT / path).read_text(encoding="utf-8")
            )
    return old, new


def report_changes(
    ref: str,
    github: bool,
    head_ref: str | None = None,
    *,
    warn_over: int = COMPRESSION_PASS_PROOF,
    limit: int = DEFAULT_WARNING_LIMIT,
) -> None:
    base, head_commit, old, new = comparison_sources(ref, head_ref, [])
    deltas = _proof_deltas(old, new)
    rows = _select_long_proofs(deltas, LONG_PROOF)
    severe = _select_long_proofs(deltas, warn_over, include_crossings=True) if warn_over > 0 else []
    packed_rows = _select_semicolon_packed(deltas, warn_over=warn_over)
    split_rows = single_use_private_splits(old, new, warn_over=warn_over, deltas=deltas)
    ex_old, ex_new = _comparison_example_sources(base, head_commit, old, new)
    ex_deltas = _example_deltas(ex_old, ex_new)
    ex_rows = _select_long_proofs(ex_deltas, LONG_PROOF)
    ex_packed = _select_semicolon_packed(ex_deltas, warn_over=warn_over)
    if ex_packed:
        packed_rows = sorted(packed_rows + ex_packed, key=_semicolon_packed_sort_key)
    per_file, _ = file_totals(old, new)
    blocks: list[str] = []
    if severe:
        delta_by_file = {item["file"]: item for item in per_file}
        warn_lines = [
            f"### Compression-pass target (> {warn_over} lines, advisory)\n\n"
            f"{len(severe)} added or lengthened proofs over {warn_over} lines; run a post-green "
            "compression pass before review "
            "(policy/workflow.md, \"Authoring and compressing long proofs\").\n"
        ]
        for row in severe:
            info = delta_by_file.get(row["file"])
            ctx = (f" [file proof lines: {info['before_lines']} -> {info['after_lines']}, "
                   f"{info['delta']:+d}]" if info else "")
            warn_lines.append(
                f'- {row["body_lines"]} lines: `{row["full_name"]}` ({row["file"]}:{row["line"]}){ctx}'
            )
        blocks.append("\n".join(warn_lines))
    lines = [f"### Long-proof notice (advisory)\n\n{len(rows)} added or lengthened proofs over "
             f"{LONG_PROOF} lines. The review record's *Proofs* answer names each of them "
             "(policy/review.md, \"Review record\").\n"]
    lines += [f'- {row["body_lines"]} lines: `{row["full_name"]}` ({row["file"]}:{row["line"]})'
              for row in rows]
    blocks.append("\n".join(lines))

    if ex_rows:
        ex_lines = [
            "### Long unnamed example proofs (advisory)\n\n"
            f"{len(ex_rows)} added or lengthened unnamed `example` proof(s) over {LONG_PROOF} "
            "lines; compress or factor long `example` proofs into helpers "
            "(advisory only; does not enter `queue_pr.py`'s `Proofs:` gate).\n"
        ]
        ex_lines += [
            f'- {row["body_lines"]} lines: `{row["full_name"]}` ({row["file"]}:{row["line"]})'
            for row in ex_rows
        ]
        blocks.append("\n".join(ex_lines))

    if packed_rows:
        packed_lines = [
            "### Semicolon-packing notice (advisory)\n\n"
            f"{len(packed_rows)} added or modified proof(s) use sequential `;`-packing that "
            "hides line count, jumps sharply, or adds `;`-packing without reducing unpacked lines; "
            "joining lines with `;` does not make a proof "
            "shorter (policy/workflow.md, \"Targeting long proofs\"; policy/review.md, \"Review record\").\n"
        ]
        for item in packed_rows:
            if item["old_packed_semicolons"] is not None:
                semi_detail = (
                    f"packed `;`: {item['old_packed_semicolons']} -> "
                    f"{item['packed_semicolons']}, {item['delta_packed_semicolons']:+d}"
                )
            else:
                semi_detail = f"packed `;`: {item['packed_semicolons']}"
            if item["crossed_thresholds"]:
                crossed_str = ", ".join(f">{t}" for t in item["crossed_thresholds"])
                semi_detail += f"; crosses {crossed_str}"
            if item.get("packing_regression"):
                semi_detail += (
                    f"; unpacked {item['old_unpacked_lines']} -> {item['unpacked_lines']}, "
                    "net-new `;`-packing without reducing unpacked lines"
                )
            packed_lines.append(
                f'- {item["body_lines"]} lines (~{item["unpacked_lines"]} unpacked, '
                f'{semi_detail}): `{item["full_name"]}` ({item["file"]}:{item["line"]})'
            )
        blocks.append("\n".join(packed_lines))

    if split_rows:
        split_lines = [
            "### Single-use private proof-split notice (advisory)\n\n"
            f"{len(split_rows)} added or modified proof(s) call single-use `private` helper(s) "
            f"(>= {SINGLE_USE_HELPER_MIN_LINES} lines, 1 reference in file) whose combined body "
            "length crosses a review threshold; count single-use private splits as one proof "
            '(policy/review.md, "Review record").\n'
        ]
        for item in split_rows:
            helpers_str = ", ".join(
                f"`{h['name']}` {h['body_lines']}L" for h in item["helpers"]
            )
            crossed_str = ", ".join(f">{t}" for t in item["crossed_thresholds"])
            noun = "helper" if len(item["helpers"]) == 1 else "helpers"
            split_lines.append(
                f'- {item["body_lines"]} lines ({item["combined_lines"]} combined with '
                f'{len(item["helpers"])} single-use `private` {noun}: {helpers_str}; '
                f'crosses {crossed_str}): `{item["full_name"]}` ({item["file"]}:{item["line"]})'
            )
        blocks.append("\n".join(split_lines))

    large_delta_files = sorted(
        (item for item in per_file if item["delta"] > LARGE_FILE_DELTA),
        key=lambda item: (-item["delta"], item["file"]),
    )
    if large_delta_files:
        total_before = sum(item["before_lines"] for item in per_file)
        total_after = sum(item["after_lines"] for item in per_file)
        total_delta = total_after - total_before
        summary_lines = [
            "### Per-file proof-body summary (advisory)\n",
            f"Net proof-body lines across {len(per_file)} changed file(s): "
            f"{total_before} -> {total_after} ({total_delta:+d}); "
            f"{len(large_delta_files)} file(s) adding > {LARGE_FILE_DELTA} lines.",
        ]
        if not rows:
            summary_lines.append(
                f"Note: {len(large_delta_files)} file(s) add > {LARGE_FILE_DELTA} net proof-body "
                f"lines despite 0 added or lengthened proofs > {LONG_PROOF} lines."
            )
        shown = large_delta_files[:FILE_SUMMARY_LIMIT]
        summary_lines.append("")
        summary_lines.append("| File | Proof lines (before -> after) | Delta |")
        summary_lines.append("|---|---|---|")
        for item in shown:
            summary_lines.append(
                f"| `{item['file']}` | {item['before_lines']} -> {item['after_lines']} "
                f"| {item['delta']:+d} |"
            )
        if len(large_delta_files) > FILE_SUMMARY_LIMIT:
            summary_lines.append(
                f"\nShowing top {FILE_SUMMARY_LIMIT} of {len(large_delta_files)} files adding "
                f"> {LARGE_FILE_DELTA} net proof-body lines."
            )
        blocks.append("\n".join(summary_lines))

    report = "\n\n".join(blocks) + "\n"
    print(report, end="")
    if github and os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
            summary.write(report)
    if github and limit > 0:
        for row in severe[:limit]:
            msg = (f"`{row['full_name']}` has {row['body_lines']} proof-body lines (> {warn_over}). "
                   "Run a post-green compression pass before review "
                   "(policy/workflow.md#authoring-and-compressing-long-proofs).")
            print(
                f"::warning file={escape_github(row['file'], prop=True)},line={row['line']},"
                f"title={escape_github(f'Long proof (>{warn_over} lines)', prop=True)}::"
                f"{escape_github(msg)}"
            )
        for row in ex_rows[:limit]:
            msg = (
                f"`{row['full_name']}` has {row['body_lines']} proof-body lines (> {LONG_PROOF}). "
                "Compress or factor long unnamed `example` proofs into helpers."
            )
            print(
                f"::notice file={escape_github(row['file'], prop=True)},line={row['line']},"
                f"title={escape_github('Long unnamed example proof', prop=True)}::"
                f"{escape_github(msg)}"
            )
        for item in packed_rows[:limit]:
            if item["old_packed_semicolons"] is not None:
                semi_detail = (
                    f"{item['old_packed_semicolons']} -> {item['packed_semicolons']} "
                    f"({item['delta_packed_semicolons']:+d}) packed `;`"
                )
            else:
                semi_detail = f"{item['packed_semicolons']} packed `;`"
            notes: list[str] = []
            if item["crossed_thresholds"]:
                crossed_str = ", ".join(f">{t}" for t in item["crossed_thresholds"])
                notes.append(f"crossing {crossed_str}")
            if item.get("packing_regression"):
                notes.append(
                    f"unpacked {item['old_unpacked_lines']} -> {item['unpacked_lines']}, "
                    "net-new `;`-packing without reducing unpacked lines"
                )
            extra_note = f", {'; '.join(notes)}" if notes else ""
            msg = (
                f"`{item['full_name']}` has {item['body_lines']} proof-body lines "
                f"(~{item['unpacked_lines']} unpacked with {semi_detail}{extra_note}). "
                "Joining lines with `;` does not make a proof shorter "
                "(policy/workflow.md#targeting-long-proofs)."
            )
            print(
                f"::notice file={escape_github(item['file'], prop=True)},line={item['line']},"
                f"title={escape_github('Semicolon-packed proof', prop=True)}::"
                f"{escape_github(msg)}"
            )
        for item in split_rows[:limit]:
            helpers_str = ", ".join(
                f"`{h['name']}` ({h['body_lines']}L)" for h in item["helpers"]
            )
            crossed_str = ", ".join(f">{t}" for t in item["crossed_thresholds"])
            msg = (
                f"`{item['full_name']}` has {item['body_lines']} proof-body lines "
                f"({item['combined_lines']} combined with single-use `private` helper(s) "
                f"{helpers_str}, crossing {crossed_str}). Count single-use private splits "
                "as one proof (policy/review.md#review-record)."
            )
            print(
                f"::notice file={escape_github(item['file'], prop=True)},line={item['line']},"
                f"title={escape_github('Single-use private proof split', prop=True)}::"
                f"{escape_github(msg)}"
            )


def normalize_path_filters(raw_paths: list[str]) -> list[str]:
    """Normalize `--path` arguments to repository-relative paths under `CslibFrontier`."""
    filters: list[str] = []
    for raw in raw_paths:
        candidate = Path(raw)
        if candidate.is_absolute():
            try:
                rel = candidate.resolve().relative_to(ROOT.resolve())
            except ValueError as error:
                raise ValueError(f"path outside repository: {raw}") from error
        else:
            rel = Path(os.path.normpath(raw))
        posix = rel.as_posix().rstrip("/")
        if posix == "." or posix.startswith("..") or not (
                posix == "CslibFrontier" or posix.startswith("CslibFrontier/")):
            raise ValueError(f"path must lie under CslibFrontier/: {raw}")
        if posix not in filters:
            filters.append(posix)
    return filters


def matches_paths(rel_path: str, filters: list[str]) -> bool:
    """Whether a repository-relative path matches any `--path` filter (or all if empty)."""
    return not filters or any(rel_path == f or rel_path.startswith(f + "/") for f in filters)


def file_totals(old: dict[str, str], new: dict[str, str]) -> tuple[list[dict], list[dict]]:
    """Per-file and per-declaration proof-body line deltas between `old` and `new` sources."""
    per_file: list[dict] = []
    changed_decls: list[dict] = []
    for path in sorted(set(old) | set(new)):
        old_rows = scan(old[path], path) if path in old else []
        new_rows = scan(new[path], path) if path in new else []
        before_lines = sum(row["body_lines"] for row in old_rows)
        after_lines = sum(row["body_lines"] for row in new_rows)
        per_file.append({
            "file": path,
            "before_proofs": len(old_rows),
            "after_proofs": len(new_rows),
            "before_lines": before_lines,
            "after_lines": after_lines,
            "delta": after_lines - before_lines,
        })
        old_by_name: dict[str, int] = defaultdict(int)
        new_by_name: dict[str, int] = defaultdict(int)
        for row in old_rows:
            old_by_name[row["full_name"]] += row["body_lines"]
        for row in new_rows:
            new_by_name[row["full_name"]] += row["body_lines"]
        for name in sorted(set(old_by_name) | set(new_by_name)):
            before_n, after_n = old_by_name[name], new_by_name[name]
            if before_n != after_n:
                changed_decls.append({
                    "file": path,
                    "full_name": name,
                    "before_lines": before_n,
                    "after_lines": after_n,
                    "delta": after_n - before_n,
                })
    changed_decls.sort(key=lambda row: (-abs(row["delta"]), row["file"], row["full_name"]))
    return per_file, changed_decls


def comparison_path_exists(path: str, base: str, head: str | None) -> bool:
    """Accept existing directories and Lean files, including those added or removed."""
    revisions = (base, head) if head is not None else (base,)
    for revision in revisions:
        kind = subprocess.run(["git", "cat-file", "-t", f"{revision}:{path}"], cwd=ROOT,
                              capture_output=True, text=True).stdout.strip()
        if kind == "tree" or (kind == "blob" and path.endswith(".lean")):
            return True
    local = ROOT / path
    return head is None and (local.is_dir() or (local.is_file() and local.suffix == ".lean"))


def comparison_sources(
    base_ref: str, head_ref: str | None, filters: list[str], *, include_untracked: bool = False,
) -> tuple[str, str | None, dict[str, str], dict[str, str]]:
    """Return the comparison revisions and changed Lean sources on each side."""
    def git(*args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=ROOT, text=True)

    target = head_ref or "HEAD"
    merge_base = subprocess.run(["git", "merge-base", base_ref, target], cwd=ROOT,
                                capture_output=True, text=True).stdout.strip()
    base = merge_base or git("rev-parse", "--verify", "--end-of-options",
                             base_ref + "^{commit}").strip()
    diff_args = ["diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base]
    if head_ref:
        head_commit = git("rev-parse", "--verify", "--end-of-options",
                          head_ref + "^{commit}").strip()
        diff_args.append(head_commit)
    else:
        head_commit = None
    for path in filters:
        if not comparison_path_exists(path, base, head_commit):
            raise ValueError(f"no Lean file or directory at comparison path: {path}")
    diff_args += ["--", "CslibFrontier/"]
    changed = git(*diff_args).split("\0")
    files = [(status, path) for status, path in zip(changed[0::2], changed[1::2])
             if path.endswith(".lean") and matches_paths(path, filters)]
    old = {path: git("show", f"{base}:{path}") for status, path in files if status != "A"}
    if head_commit:
        new = {path: git("show", f"{head_commit}:{path}")
               for status, path in files if status != "D"}
    else:
        new = {path: (ROOT / path).read_text() for status, path in files if status != "D"}
    if head_commit is None and include_untracked:
        untracked = git("ls-files", "--others", "--exclude-standard", "-z", "--",
                        "CslibFrontier/").split("\0")
        for path in untracked:
            if path.endswith(".lean") and matches_paths(path, filters) and path not in new:
                new[path] = (ROOT / path).read_text()
    return base, head_commit, old, new


def report_file_totals(base_ref: str, head_ref: str | None, top: int, filters: list[str]) -> None:
    base, head_commit, old, new = comparison_sources(
        base_ref, head_ref, filters, include_untracked=True)
    source = f"commit {head_commit[:10]}" if head_commit else "working tree"
    per_file, changed_decls = file_totals(old, new)
    print(f"Proof-body lines vs {base[:10]} ({source})")
    if not per_file:
        print("No changed Lean files under CslibFrontier/.")
        return
    print("File\tProofs (before -> after)\tBody lines (before -> after)\tDelta")
    for row in per_file:
        print(f'{row["file"]}\t{row["before_proofs"]} -> {row["after_proofs"]}\t'
              f'{row["before_lines"]} -> {row["after_lines"]}\t{row["delta"]:+d}')
    tot_bp = sum(r["before_proofs"] for r in per_file)
    tot_ap = sum(r["after_proofs"] for r in per_file)
    tot_bl = sum(r["before_lines"] for r in per_file)
    tot_al = sum(r["after_lines"] for r in per_file)
    print(f"TOTAL\t{tot_bp} -> {tot_ap}\t{tot_bl} -> {tot_al}\t{tot_al - tot_bl:+d}")
    if changed_decls:
        print(f"\nChanged theorem bodies (top {min(top, len(changed_decls))} of "
              f"{len(changed_decls)} by |delta|)")
        for row in changed_decls[:top]:
            print(f'{row["delta"]:+5d} ({row["before_lines"]:4d} -> {row["after_lines"]:4d}) '
                  f'{row["full_name"]} ({row["file"]})')


def summarize(rows: list[dict]) -> dict:
    lengths = sorted(row["body_lines"] for row in rows)
    return {
        "proofs": len(rows), "body_lines": sum(lengths),
        "median": statistics.median(lengths) if lengths else 0,
        "p90": lengths[math.ceil(len(lengths) * .9) - 1] if lengths else 0,
        "max": max(lengths, default=0),
        "at_least_40": sum(n >= 40 for n in lengths),
    }


def self_check() -> None:
    sample = """
/- theorem bogus : True := by trivial /- nested -/ -/
@[simp] public theorem short (n : Nat := 1) : n = n := by
  -- := is not a second body
  rfl
private lemma term : True :=
  True.intro
def excluded : True := by trivial
theorem quoted : ("-- /- :=" = "-- /- :=") := by
  rfl
@[simp]
theorem separate_attribute : True := True.intro
theorem equations : ∀ n : Nat, n = n
  | 0 => rfl
  | n + 1 => rfl
theorem type_let (n : Nat) :
    let k := n + 1
    let j : Nat := k
    j = k := by
  rfl
theorem let_equations :
    let f : Nat → Nat
      | 0 => 0
      | k + 1 => k + 1
    f 0 = 0 := by
  rfl
@[expose] public def annotated : List Nat := []
@[simp] public lemma after_annotated : annotated = [] := rfl
@[expose] def multi_line : List Nat := [0]

lemma after_multi_line : multi_line = [0] := by
  rfl
theorem do_let : some 1 = do
    let n ← some 1
    let m := n
    return m := by
  rfl
theorem absolute (x : Int) :
    |x| ≤ |x| := by
  exact le_rfl
theorem absolute_argument (x : Int) : Eq
    |x| |x| := rfl
theorem or_patterns : ∀ n : Nat, n = n
  | 0 | 1 => rfl
  | _ => rfl
theorem match_statement (n : Nat) : ∀ o : Option Nat,
    o.getD n = match o with | some k => k | none => n
  | some _ => rfl
  | none => rfl
theorem match_lines : ∀ n : Nat, n = match n with
    | 0 => 0
    | k + 1 => k + 1 := by
  intro n; cases n <;> rfl
theorem nested_match (o p : Option Nat) :
    (o.bind fun _ => p).isSome =
      match o with
      | some _ =>
        match p with
        | some _ => true
        | none => false
      | none => false := by
  cases o <;> cases p <;> rfl
theorem bar_discriminant (a b : Bool) : (a || b) = match a || b with
    | true => true
    | false => false := by
  cases a <;> cases b <;> rfl
theorem match_discriminant (n : Nat) : 0 = match match n with | 0 => 0 | _ => 1 with
    | 0 => 0
    | _ => 0 := by
  cases n <;> rfl
theorem structure_body : Nonempty Nat where
  out := ⟨0⟩
theorem statement_have (i : Fin 3) :
    have := i.isLt
    (⟨i.val, by have := i.isLt; omega⟩ : Fin 3) = i := by
  rfl
set_option maxRecDepth 1000 in
theorem prefixed : True := by
  trivial
open Classical in private theorem inline_open_prefixed : True := by
  trivial
private meta def excluded_meta : Nat :=
  1 +
  2
public meta section
private meta partial def excluded_meta_partial : Nat :=
  3
end
theorem before_meta_section : True := True.intro
public meta section
meta def helper_meta : Nat := 0
end
universe u
end Sample
"""
    rows = scan(sample, "CslibFrontier/Sample.lean")
    assert [(r["name"], r["body_lines"]) for r in rows] == [
        ("short", 1), ("term", 1), ("quoted", 1), ("separate_attribute", 1), ("equations", 2),
        ("type_let", 1), ("let_equations", 1), ("after_annotated", 1), ("after_multi_line", 1),
        ("do_let", 1),
        ("absolute", 1), ("absolute_argument", 1), ("or_patterns", 2), ("match_statement", 2),
        ("match_lines", 1), ("nested_match", 1), ("bar_discriminant", 1),
        ("match_discriminant", 1), ("structure_body", 1), ("statement_have", 1), ("prefixed", 1),
        ("inline_open_prefixed", 1), ("before_meta_section", 1)
    ]
    for row in rows[-3:]:
        assert row["name"] in sample.splitlines()[row["line"] - 1]
    by_name = {r["name"]: r for r in rows}
    assert by_name["match_lines"]["packed_semicolons"] == 1
    assert by_name["match_lines"]["unpacked_lines"] == 2
    assert by_name["nested_match"]["packed_semicolons"] == 0
    assert by_name["statement_have"]["packed_semicolons"] == 0


def main(argv: list[str] | None = None) -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", help="measure a committed revision instead of the working tree")
    parser.add_argument("--path", action="append", default=[],
                        help="restrict scan to a file or directory under CslibFrontier/ (repeatable)")
    parser.add_argument("--json", type=Path, help="write full per-declaration data")
    parser.add_argument("--top", type=int, default=20)
    parser.add_argument("--base", help="list only long proofs added or lengthened since this revision")
    parser.add_argument("--file-totals", metavar="REF",
                        help="report per-file and per-declaration body-line deltas since this revision")
    parser.add_argument("--github", action="store_true",
                        help="with --base, write the job summary and ::warning/::notice annotations")
    parser.add_argument(
        "--warn-over", type=int, default=None, metavar="N",
        help="with --base, highlight proofs over N lines as compression-pass targets "
             f"(0 disables, otherwise >= {LONG_PROOF}; default {COMPRESSION_PASS_PROOF})",
    )
    parser.add_argument(
        "--limit", type=int, default=None, metavar="N",
        help="with --base --github, emit at most N ::warning/::notice annotations per section "
             f"(default {DEFAULT_WARNING_LIMIT})",
    )
    args = parser.parse_args(argv)
    self_check()
    if args.base and args.file_totals:
        parser.error("--base and --file-totals cannot be combined")
    if not args.base and (args.warn_over is not None or args.limit is not None):
        parser.error("--warn-over and --limit require --base")
    try:
        filters = normalize_path_filters(args.path)
    except ValueError as error:
        parser.error(str(error))
    if args.base:
        if filters:
            parser.error("--path cannot be combined with --base")
        warn_over = COMPRESSION_PASS_PROOF if args.warn_over is None else args.warn_over
        limit = DEFAULT_WARNING_LIMIT if args.limit is None else args.limit
        if warn_over != 0 and warn_over < LONG_PROOF:
            parser.error(f"--warn-over must be 0 or >= {LONG_PROOF}")
        if limit < 0:
            parser.error("--limit must be non-negative")
        report_changes(args.base, args.github, args.ref, warn_over=warn_over, limit=limit)
        return
    if args.file_totals:
        try:
            report_file_totals(args.file_totals, args.ref, args.top, filters)
        except ValueError as error:
            parser.error(str(error))
        return
    commit = subprocess.check_output(
        ["git", "rev-parse", "--verify", "--end-of-options", (args.ref or "HEAD") + "^{commit}"],
        cwd=ROOT, text=True,
    ).strip()
    if args.ref:
        archive = subprocess.check_output(
            ["git", "archive", commit, "--", *(filters or ["CslibFrontier"])], cwd=ROOT
        )
        with tarfile.open(fileobj=io.BytesIO(archive)) as source:
            files = [
                (member.name, source.extractfile(member).read().decode())
                for member in source.getmembers()
                if member.isfile() and member.name.endswith(".lean")
                and matches_paths(member.name, filters)
            ]
    elif filters:
        selected: set[Path] = set()
        for rel in filters:
            target = ROOT / rel
            if target.is_file():
                if target.suffix != ".lean":
                    parser.error(f"not a Lean file: {rel}")
                selected.add(target)
            elif target.is_dir():
                selected.update(target.rglob("*.lean"))
            else:
                parser.error(f"path not found: {rel}")
        files = [(str(path.relative_to(ROOT)), path.read_text()) for path in sorted(selected)]
    else:
        files = [
            (str(path.relative_to(ROOT)), path.read_text())
            for path in sorted((ROOT / "CslibFrontier").rglob("*.lean"))
        ]
    rows = []
    for path, text in files:
        try:
            rows.extend(scan(text, path))
        except ValueError as error:
            raise ValueError(f"{path}: {error}") from error
    groups, statuses = defaultdict(list), defaultdict(list)
    for row in rows:
        groups[row["group"]].append(row)
        statuses[row["status"]].append(row)
    report = {
        "head": commit, "source": "committed revision" if args.ref else "working tree",
        "files": len(files), "metric": __doc__,
        "total": summarize(rows),
        "groups": {k: summarize(v) for k, v in sorted(groups.items())},
        "statuses": {k: summarize(v) for k, v in sorted(statuses.items())},
        "declarations": rows,
    }
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(f'{report["source"]}, commit {commit}; {len(files)} source files')
    print("Development\tProofs\tBody lines\tMedian\tP90\tMax\t>=40")
    for name, data in sorted(report["groups"].items(), key=lambda item: -item[1]["body_lines"]):
        print(name, *data.values(), sep="\t")
    print("TOTAL", *report["total"].values(), sep="\t")
    print("\nUpstream status")
    for name, data in report["statuses"].items():
        print(name, *data.values(), sep="\t")
    print("\nLongest theorem bodies")
    for row in sorted(rows, key=lambda r: -r["body_lines"])[:args.top]:
        print(f'{row["body_lines"]:4} {row["file"]}:{row["line"]} {row["name"]}')


if __name__ == "__main__":
    main()
