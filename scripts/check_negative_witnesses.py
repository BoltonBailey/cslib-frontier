#!/usr/bin/env python3
"""Ratchet check ensuring newly added cryptographic security games carry a checked negative witness.

Usage: python3 scripts/check_negative_witnesses.py [--base REF | --all | --report]
           [--json [FILE]] [--root DIR]

A security game or experiment whose winning condition is accidentally unsatisfiable (or whose
security predicate holds vacuously for every candidate scheme) compiles cleanly and makes every
positive security theorem trivial. This check scans newly added public security game / experiment
definitions (`*Game`, `*Experiment`, `SecurityGame`, or public defs/abbrevs returning `Game` /
`Experiment`) under `CslibFrontier/Crypto/**/*.lean` (outside `Internal` namespaces/paths and the
abstract `CslibFrontier/Crypto/Game.lean` / `CslibFrontier/Crypto/Game/` combinators) and verifies
that each has a checked (no `sorry`/`admit`/`native_decide`) negative witness via one of:

1. Direct checked attack: a `theorem`, `lemma`, or `example` (including inline `private example`)
   in the defining module, or in a sibling subsystem module, changed PR file, or test under
   `CslibFrontierTests/Crypto/` that directly or transitively imports the defining module, whose
   stripped conclusion (after binders, leading `∀`/`∃` quantifiers, `let`/`have` bindings, and
   implication hypotheses) references the game (respecting explicit namespace qualifiers while
   supporting receiver dot-notation) and establishes a top-level nontrivial attack outcome (`= 1`,
   `> 0`, `0 <`, `≠ 0`, positive numeric lower bound `c ≤ ...` rejecting zero-valued or
   existentially bound denominators/inverses, `= PMF.pure true`, or top-level `¬` / `... → False`).
2. Linked security-predicate refutation: a checked `theorem`, `lemma`, or `example` establishing a
   top-level `¬` refutation or positive advantage bound on a security predicate or advantage
   wrapper in the same subsystem whose body references the game.
3. Verified annotation: a real Lean line comment immediately preceding the game (or on its
   signature lines):
       -- negative-witness: <path.lean> <theorem_name>
       -- negative-witness: <theorem_name>
   whose target is verified to be a sorry-free `theorem`/`lemma` distinct from the game that
   references the game or a linked predicate and states a negative/attack conclusion, or an
   explicit documented exemption:
       -- negative-witness: exempt (<non-empty reason>)
       -- negative-witness: exempt-file (<non-empty reason>)

In `--base REF` mode (default `origin/main`), only newly added game/experiment definitions in
added, modified, renamed, copied, or untracked `.lean` files under `CslibFrontier/Crypto/` are
enforced; pre-existing games on `REF` are grandfathered. `--report` audits the entire
`CslibFrontier/Crypto/` tree and exits 0.

Pure Python 3 standard library; sources only (no Lean build outputs required).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS_DIR = Path(__file__).resolve().parent
if str(_SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(_SCRIPTS_DIR))

from check_changed_files import comparison_base, git as _git  # noqa: E402
import check_encoding_readability as cer  # noqa: E402
from check_game_spelling import (  # noqa: E402
    IMPORT_LINE_RE as _IMPORT_LINE_RE,
    ImportGraph,
    extract_line_comments,
    qualify_name as _qualify,
)
from check_security_premises import write_json  # noqa: E402
from proof_lengths import masks, signature_end  # noqa: E402

CRYPTO_DIR = "CslibFrontier/Crypto"
CRYPTO_TESTS_DIR = "CslibFrontierTests/Crypto"

_TOP_LEVEL_CRYPTO_CATEGORIES = frozenset({
    CRYPTO_DIR,
    f"{CRYPTO_DIR}/Computational",
    f"{CRYPTO_DIR}/Primitives",
    f"{CRYPTO_DIR}/Protocols",
    f"{CRYPTO_DIR}/InformationTheoretic",
})

_FRAMEWORK_EXCLUDED_FILES = frozenset({
    "CslibFrontier/Crypto/Game.lean",
})
_FRAMEWORK_EXCLUDED_PREFIXES = (
    "CslibFrontier/Crypto/Game/",
)

_NON_GAME_ROLE_SUFFIXES = (
    "Distinguisher",
    "Dist",
    "Adversary",
    "Forger",
    "Breaker",
    "Attacker",
    "Reduction",
    "Simulator",
    "Extractor",
    "Oracle",
    "Challenger",
    "Handler",
    "Sampler",
    "KeyGen",
    "Scheme",
    "Protocol",
    "Encoder",
    "Decoder",
    "Inverter",
    "Solver",
    "Prover",
    "Verifier",
    "Stage",
    "Body",
)
_GAME_TYPE_RE = re.compile(
    r"(?<![\w'.!?])(?:(?:Cslib\.Crypto|Crypto)\.)?(?:Game|Experiment|SecurityGame)(?![\w'!?])"
)
_NON_GAME_RETURN_RE = re.compile(
    r"^\s*(?:Type\b|Sort\b|Prop\b|ℕ\b|Nat\b|ℤ\b|Int\b|ℝ≥0∞|ℝ≥0|ℝ\b|Real\b|"
    r"NNReal\b|ENNReal\b|Bool\b|String\b|List\s+Bool\b|Fin\b|Unit\b|PUnit\b)"
)
_IDENT_TOKEN_RE = re.compile(cer.IDENT)
_SORRY_OR_NATIVE_RE = re.compile(r"(?<![\w'.!?])(?:sorry|admit|native_decide)(?![\w'!?])")

_LEADING_QUANT_RE = re.compile(r"^(?:∀|∃|(?:forall|exists)(?![\w'!?]))")
_LEADING_LET_RE = re.compile(r"^(?:letI?|haveI?)(?![\w'!?])")
_PREFIX_BINDER_AT_RE = re.compile(r"(?:∀|∃|(?:forall|exists|letI?|haveI?)(?![\w'!?]))")
_TOP_NEG_START_RE = re.compile(r"^(?:¬|Not(?=\s|\())")
_FALSE_ONLY_RE = re.compile(r"^False(?![\w'!?])\Z")

_NON_PROB_HEAD_RE = re.compile(
    r"^(?:∑|∏|(?:Finset\.sum|tsum|List\.sum|Multiset\.sum|decide|Bool\.not)(?![\w'!?]))"
)
_PROB_OR_GAME_EXPR_RE = re.compile(
    r"(?<![\w'.!?])Pr\["
    r"|(?<![\w'.!?])(?:"
    r"(?:(?:Cslib\.Crypto|Crypto)\.)?(?:Game|Experiment)\.(?:advantage|succProbability|guessingAdvantage)"
    r"|distAdvantage"
    r"|ProbComp\.eval"
    r"|[^\W\d][\w'.!?]*(?:Advantage|Game|Experiment)[0-9₀-₉']*"
    r"|(?:advantage|succProbability|game|experiment)[0-9₀-₉']*"
    r")(?![\w'!?])"
)
_EXACT_ZERO_RE = re.compile(r"^(?:0|(?:_root_\.)?Nat\.zero)\Z")
_EXACT_ONE_RE = re.compile(r"^1\Z")
_PURE_TRUE_RE = re.compile(
    r"^(?:(?:Cslib\.)?Probability\.)?PMF\.pure\s+(?:\(?\s*(?:Bool\.)?true\s*\)?)\Z"
)
_POS_INT_ATOM = r"(?:[1-9][0-9]*|\(\s*[1-9][0-9]*\s*:\s*[^()+\-*/]+\s*\))"
_NONZERO_PAREN = r"\(\s*(?!0+(?![0-9])|-|\))[^()\n\-]+\)"
_SIMPLE_DENOM = rf"(?:[1-9][0-9]*|{_NONZERO_PAREN}|{cer.IDENT}(?:\s+(?:{cer.IDENT}|\d+))?)"
_EXPLICIT_POS_CONST_RE = re.compile(
    rf"^(?:(?P<int>{_POS_INT_ATOM})"
    rf"|{_POS_INT_ATOM}\s*/\s*(?P<div_denom>{_SIMPLE_DENOM})(?:\s*\^\s*\d+)?"
    rf"|(?P<inv_base>[1-9][0-9]*|{_NONZERO_PAREN})⁻¹(?:\s*\^\s*\d+)?)\Z"
)
_ZERO_ATOM_SRC = (
    r"(?:0+(?![0-9])|(?:_root_\.)?Nat\.zero(?![\w'!?])"
    r"|\(\s*(?:0+(?![0-9])|(?:_root_\.)?Nat\.zero(?![\w'!?]))(?:\s*:\s*[^()+\-*/]+)?\s*\))"
)
_ZERO_FACTOR_RE = re.compile(
    rf"(?:\*|•|·|/)\s*{_ZERO_ATOM_SRC}|(?<![0-9\w'.!?]){_ZERO_ATOM_SRC}\s*(?:\*|•|·|/)"
)
_LEADING_ZERO_DENOM_RE = re.compile(r"^(?:0+(?![0-9])|(?:_root_\.)?Nat\.zero(?![\w'!?]))")
_UNSAFE_DENOM_KW_RE = re.compile(r"(?<![\w'.!?])(?:if|match|fun|let|have)(?![\w'!?])")
_BINDER_REL_CHARS = frozenset("<>≤≥≠=∈")
_TRIVIAL_WITNESS_IDENTS = frozenset({
    "_", "fun", "by", "let", "have", "in", "do", "if", "then", "else", "match", "with",
    "True", "False", "Not", "And", "Or", "Iff", "Eq", "Ne", "HEq",
    "true", "false", "Bool", "Bool.true", "Bool.false", "Bool.not",
    "Nat", "ℕ", "Nat.zero", "Nat.succ", "Int", "ℤ", "Rat", "ℚ",
    "Real", "ℝ", "NNReal", "ℝ≥0", "ENNReal", "ℝ≥0∞",
    "Unit", "Unit.unit", "PUnit", "PUnit.unit", "Empty", "PEmpty",
    "Prop", "Type", "Sort", "Option", "Option.none", "Option.some", "none", "some",
    "List", "List.nil", "List.cons", "String", "Char", "BitVec", "Fin", "ZMod",
    "id", "Function.id", "rfl", "trivial", "absurd", "decide", "of_decide_eq_true",
})

_SECURITY_PRED_HINT_RE = re.compile(
    r"(?<![\w'.!?])(?:Prop|Game\.Indistinguishable|Game\.IndistinguishableWithin|"
    r"Negligible|Game\.advantage|Experiment\.advantage|Game\.succProbability|"
    r"Experiment\.succProbability)(?![\w'!?])"
)

_ANNOT_EXEMPT_FILE_RE = re.compile(
    r"--\s*negative-witness:\s*exempt-file\s*\((?P<reason>[^)\n]+)\)"
)
_ANNOT_EXEMPT_DECL_RE = re.compile(
    r"--\s*negative-witness:\s*exempt\s*\((?P<reason>[^)\n]+)\)"
)
_ANNOT_REF_RE = re.compile(r"--\s*negative-witness:\s*(?P<target>.+)$")
_MD_LINK_RE = re.compile(r"\[[^\]]*\]\(([^)\s]+)\)")
_BACKTICK_RE = re.compile(r"`([^`\n]+)`")


@dataclass(frozen=True)
class GameDef:
    """A public security game or experiment definition under `CslibFrontier/Crypto/`."""

    file: str
    line: int
    keyword: str
    full_name: str
    short_name: str
    signature: str
    annotation_kind: str = ""  # "", "exempt", "ref"
    annotation_value: str = ""


@dataclass(frozen=True)
class WitnessDecl:
    """A checked (sorry-free) theorem/lemma/example witnessing a nontrivial attack or refutation."""

    file: str
    line: int
    keyword: str
    full_name: str
    short_name: str
    private: bool
    has_negation: bool
    has_attack_bound: bool
    witness_idents: frozenset[str]
    sig_idents: frozenset[str]
    all_idents: frozenset[str]
    bound_vars: frozenset[str] = frozenset()

    @property
    def label(self) -> str:
        name = self.full_name or f"{self.keyword}@{self.line}"
        return f"{self.file}:{self.line} ({name})"


@dataclass(frozen=True)
class GameAudit:
    """Audit outcome for one canonical security game definition."""

    game: GameDef
    status: str  # "witnessed", "exempt", "missing", "invalid_ref"
    witness_kind: str = ""  # "direct", "via_predicate", "inline_example", "annotated", "exempt", ""
    witness_ref: str = ""
    message: str = ""


def changed_crypto_files(root: Path, cmp_base: str) -> tuple[list[tuple[str, str | None]], set[str]]:
    """Return `(changed_crypto_pairs, all_changed_lean_files)` since `cmp_base`."""
    diff = _git(root, "diff", "--no-ext-diff", "-M", "--name-status", "-z", cmp_base, "--")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    tokens = diff.stdout.split("\0")
    crypto_entries: dict[str, str | None] = {}
    all_changed: set[str] = set()
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i]
        if status.startswith(("R", "C")):
            old_path, new_path = tokens[i + 1], tokens[i + 2]
            i += 3
            if new_path.endswith(".lean"):
                all_changed.add(new_path)
                if new_path.startswith(CRYPTO_DIR + "/"):
                    is_in_crypto_rename = (
                        status.startswith("R") and old_path.startswith(CRYPTO_DIR + "/")
                    )
                    crypto_entries[new_path] = old_path if is_in_crypto_rename else None
        else:
            path = tokens[i + 1]
            i += 2
            if status == "D" or not path.endswith(".lean"):
                continue
            all_changed.add(path)
            if path.startswith(CRYPTO_DIR + "/"):
                crypto_entries[path] = None if status == "A" else path

    untracked = _git(root, "ls-files", "--others", "--exclude-standard", "-z")
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path.endswith(".lean"):
            all_changed.add(path)
            if path.startswith(CRYPTO_DIR + "/"):
                crypto_entries.setdefault(path, None)
    return sorted(crypto_entries.items()), all_changed


def _is_excluded_crypto_file(rel_path: str) -> bool:
    if "Internal" in Path(rel_path).with_suffix("").parts:
        return True
    return (
        rel_path in _FRAMEWORK_EXCLUDED_FILES
        or rel_path.startswith(_FRAMEWORK_EXCLUDED_PREFIXES)
    )


def _split_signature_header_and_prop(signature: str) -> tuple[str, str]:
    """Split a declaration signature on its top-level `:` into `(binders_part, prop_part)`.

    Preserves leading horizontal indentation of the first line of `prop_part` when it starts
    after a newline so multi-line `let` blocks follow Lean 4's off-side rule.
    """
    depth = 0
    i = 0
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            prev_ch = signature[i - 1] if i > 0 else ""
            next_ch = signature[i + 1] if i + 1 < n else ""
            if prev_ch != ":" and next_ch not in (":", "="):
                rest = signature[i + 1:]
                nl = rest.find("\n")
                if nl >= 0 and not rest[:nl].strip():
                    rest = rest[nl + 1:]
                    while "\n" in rest:
                        nl2 = rest.find("\n")
                        if not rest[:nl2].strip():
                            rest = rest[nl2 + 1:]
                        else:
                            break
                    return signature[:i], rest.rstrip()
                return signature[:i], rest.strip()
        i += 1
    return signature, ""


def _return_type_of_signature(signature: str) -> str:
    """Return the text after the top-level `:` introducing a declaration's return type, or ''."""
    return _split_signature_header_and_prop(signature)[1]


def _is_game_definition(short_name: str, signature: str) -> bool:
    """Whether a public `def`/`abbrev` represents a canonical security game or experiment."""
    stem = short_name.rstrip("0123456789₀₁₂₃₄₅₆₇₈₉'")
    if short_name.endswith(_NON_GAME_ROLE_SUFFIXES) or stem.endswith(_NON_GAME_ROLE_SUFFIXES):
        return False
    ret = _return_type_of_signature(signature)
    if ret and _NON_GAME_RETURN_RE.match(ret):
        return False
    name_matches = (
        stem in ("game", "experiment", "Game", "Experiment", "SecurityGame")
        or stem.endswith(("Game", "Experiment"))
    )
    if name_matches:
        return True
    if ret and _GAME_TYPE_RE.search(ret):
        return True
    return False


def _dot_suffixes(full_name: str) -> tuple[str, ...]:
    """Return all dot-separated suffixes of `full_name` from longest to shortest."""
    parts = full_name.split(".")
    return tuple(".".join(parts[i:]) for i in range(len(parts)))


def _is_receiver_segment(seg: str) -> bool:
    """Whether `seg` immediately preceding `.short` looks like a value/variable receiver for Lean
    dot-notation (`xorScheme.hidingGame`, `F.batchSchnorrSmallGame`, `P.G₀.coCdhGame`) rather than
    an explicit namespace or type qualifier (`Game.advantage`, `LWE.realGame`, `MACScheme.eufCmaGame`)."""
    if not seg or seg == "_root_":
        return False
    first = seg[0]
    if first.islower():
        return True
    if first.isupper():
        return all(ch in "0123456789₀₁₂₃₄₅₆₇₈₉'" for ch in seg[1:])
    return False


def _extract_idents(masked_text: str) -> frozenset[str]:
    """Return identifier tokens from masked Lean source without stripping explicit namespace/type
    qualifiers into colliding bare names.

    Keeps every token verbatim (plus `_root_.` stripped when present) and only emits the bare final
    segment when the immediately preceding segment is a value/variable receiver (`xorScheme.foo`,
    `F.foo`, `E.foo`, `P.G₀.foo`). Multi-letter capitalized qualifiers (`Game.advantage`,
    `LWE.realGame`, `MACScheme.eufCmaGame`, `PMF.pure`) stay qualified and only match targets whose
    full name ends with that exact qualified suffix.
    """
    found: set[str] = set()
    for tok in _IDENT_TOKEN_RE.findall(masked_text):
        found.add(tok)
        if tok.startswith("_root_."):
            found.add(tok[len("_root_."):])
            continue
        if "." in tok:
            prefix, short = tok.rsplit(".", 1)
            prev_seg = prefix.rsplit(".", 1)[-1]
            if _is_receiver_segment(prev_seg):
                found.add(short)
    return frozenset(found)


def _decl_annotation(
    comments: dict[int, str],
    file_exempt: str,
    prev_code_end_line: int,
    sig_end_line: int,
) -> tuple[str, str]:
    """Return `(kind, value)` from `-- negative-witness:` comments on a game declaration."""
    for line_no in range(prev_code_end_line + 1, sig_end_line + 1):
        comment = comments.get(line_no)
        if not comment:
            continue
        m_ex = _ANNOT_EXEMPT_DECL_RE.search(comment)
        if m_ex and m_ex.group("reason").strip():
            return "exempt", m_ex.group("reason").strip()
        m_ref = _ANNOT_REF_RE.search(comment)
        if m_ref:
            target = m_ref.group("target").strip()
            if target and not target.startswith(("exempt", "exempt-file")):
                return "ref", target
    if file_exempt:
        return "exempt", file_exempt
    return "", ""


def _unwrap_outer_parens(text: str) -> str:
    """Repeatedly strip balanced outer `(...)` that wrap the entire `text`."""
    s = text.strip()
    while len(s) >= 2 and s[0] == "(" and s[-1] == ")":
        depth = 0
        wraps_all = True
        for i, ch in enumerate(s):
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                depth -= 1
                if depth == 0 and i < len(s) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            s = s[1:-1].strip()
        else:
            break
    return s


def _find_top_level_type_colon(text: str) -> int:
    """Index of the first top-level single `:` (excluding `::` and `:=`), or -1."""
    depth = 0
    n = len(text)
    for i, ch in enumerate(text):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":":
            prev_ch = text[i - 1] if i > 0 else ""
            next_ch = text[i + 1] if i + 1 < n else ""
            if prev_ch != ":" and next_ch not in (":", "="):
                return i
    return -1


def _strip_type_ascription(expr: str) -> str:
    """Repeatedly unwrap outer `(...)` and strip any top-level `: T` type ascription."""
    s = _unwrap_outer_parens(expr)
    while True:
        colon = _find_top_level_type_colon(s)
        if colon < 0:
            break
        lhs = _unwrap_outer_parens(s[:colon])
        if not lhs or lhs == s:
            break
        s = lhs
    return s


def _find_top_level_char(text: str, target: str, start: int = 0) -> int:
    """Index of the first top-level `target` outside brackets in `text`, or -1."""
    depth = 0
    for i in range(start, len(text)):
        ch = text[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == target:
            return i
    return -1


def _is_prefix_binder_at(s: str, i: int) -> bool:
    """Whether position `i` starts a Lean prefix binder (`∀`/`∃`/`let`/`have`) at a token boundary."""
    ch = s[i]
    if ch in ("∀", "∃"):
        return True
    if ch not in ("f", "e", "l", "h"):
        return False
    if i > 0 and (s[i - 1].isalnum() or s[i - 1] in "_'.!?"):
        return False
    return _PREFIX_BINDER_AT_RE.match(s, i) is not None


def _extract_let_lhs_names(lhs: str) -> list[str]:
    """Return local identifier names bound on the left-hand side of a `let`/`have` `:=`."""
    colon = _find_top_level_char(lhs, ":")
    pat = lhs[:colon] if colon >= 0 else lhs
    return [
        tok for tok in _IDENT_TOKEN_RE.findall(pat)
        if tok not in ("_", "rec", "noncomputable") and "." not in tok
    ]


def _extract_binder_var_names(header: str) -> set[str]:
    """Extract variable names introduced by a Lean binder header (declaration binders or `∀`/`∃`)."""
    s = header.strip()
    if not s:
        return set()
    colon = _find_top_level_char(s, ":")
    if colon >= 0:
        return {
            tok for tok in _IDENT_TOKEN_RE.findall(s[:colon])
            if tok != "_" and "." not in tok
        }
    names: set[str] = set()
    depth = 0
    group_start = -1
    group_open = ""
    bare_buf: list[str] = []
    for i, ch in enumerate(s):
        if depth == 0 and ch in _BINDER_REL_CHARS:
            break
        if ch in "([{⟨⦃":
            if depth == 0:
                group_start = i
                group_open = ch
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
            if depth == 0 and group_start >= 0:
                inner = s[group_start + 1:i].strip()
                if group_open == "[":
                    c = _find_top_level_char(inner, ":")
                    if c >= 0:
                        names.update(
                            tok for tok in _IDENT_TOKEN_RE.findall(inner[:c])
                            if tok != "_" and "." not in tok
                        )
                elif group_open == "⟨":
                    names.update(
                        tok for tok in _IDENT_TOKEN_RE.findall(inner)
                        if tok != "_" and "." not in tok
                    )
                else:
                    c = _find_top_level_char(inner, ":")
                    pat = inner[:c] if c >= 0 else inner
                    names.update(
                        tok for tok in _IDENT_TOKEN_RE.findall(pat)
                        if tok != "_" and "." not in tok
                    )
                group_start = -1
                group_open = ""
        elif depth == 0:
            bare_buf.append(ch)
    if bare_buf:
        names.update(
            tok for tok in _IDENT_TOKEN_RE.findall("".join(bare_buf))
            if tok != "_" and "." not in tok
        )
    return names


def _extract_default_binder_bindings(
    binders_part: str,
) -> tuple[dict[str, frozenset[str]], frozenset[str]]:
    """Extract `({name: rhs_idents}, unsafe_denom_vars)` from `(name := rhs)` / `(name : T := rhs)`
    declaration binders."""
    bindings: dict[str, frozenset[str]] = {}
    unsafe_denom: set[str] = set()
    depth = 0
    start = -1
    for i, ch in enumerate(binders_part):
        if ch in "([{⟨⦃":
            if depth == 0 and ch == "(":
                start = i
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
            if depth == 0 and ch == ")" and start >= 0:
                inner = binders_part[start + 1:i]
                # Find top-level `:=` inside this binder group.
                sub_depth = 0
                for j in range(len(inner) - 1):
                    c = inner[j]
                    if c in "([{⟨⦃":
                        sub_depth += 1
                    elif c in ")]}⟩⦄":
                        sub_depth = max(0, sub_depth - 1)
                    elif sub_depth == 0 and c == ":" and inner[j + 1] == "=":
                        rhs_text = inner[j + 2:].strip()
                        rhs_idents = _extract_idents(rhs_text)
                        rhs_safe = _is_safe_pos_denom(
                            rhs_text,
                            unsafe_denom_vars=frozenset(unsafe_denom),
                            bindings=bindings,
                        )
                        for name in _extract_let_lhs_names(inner[:j]):
                            bindings[name] = rhs_idents
                            if rhs_safe:
                                unsafe_denom.discard(name)
                            else:
                                unsafe_denom.add(name)
                        break
                start = -1
    return bindings, frozenset(unsafe_denom)


_LET_CONT_TAIL_RE = re.compile(
    r"(?:[+\-*/•∘,|=←→]|:=|=>|->|\+\+|(?<![\w'.!?])(?:do|by|where|then|else|in|with|fun))\Z"
)


def _line_indent(s: str) -> int:
    indent = 0
    for ch in s:
        if ch == " ":
            indent += 1
        elif ch == "\t":
            indent += 2
        else:
            break
    return indent


def _strip_leading_let_with_binding(raw: str) -> tuple[list[str], str, frozenset[str], str] | None:
    """If `raw` starts with a top-level `let`/`letI`/`have`/`haveI` binding, return
    `(bound_names, rhs_text, rhs_idents, body)`, respecting multi-line indented `let` RHS bodies."""
    raw = raw.lstrip("\r\n")
    let_indent = _line_indent(raw)
    s = raw.lstrip(" \t")
    m = _LEADING_LET_RE.match(s)
    if not m:
        return None
    # Locate top-level `:=`, then end at the next top-level `;` or off-side top-level newline.
    depth = 0
    assign_start = -1
    assign_end = -1
    i = m.end()
    n = len(s)
    while i < n:
        ch = s[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if assign_start < 0 and ch == ":" and i + 1 < n and s[i + 1] == "=":
                assign_start = i
                assign_end = i + 2
                i += 2
                continue
            if assign_start >= 0 and ch == ";":
                names = _extract_let_lhs_names(s[m.end():assign_start])
                rhs_text = s[assign_end:i].strip()
                rhs_idents = _extract_idents(rhs_text)
                rest = s[i + 1:]
                nl = rest.find("\n")
                if nl >= 0 and not rest[:nl].strip():
                    body = rest[nl + 1:]
                else:
                    body = rest.lstrip(" \t")
                return names, rhs_text, rhs_idents, body
            if assign_start >= 0 and ch == "\n":
                rhs_so_far = s[assign_end:i].strip()
                if not rhs_so_far or _LET_CONT_TAIL_RE.search(rhs_so_far):
                    i += 1
                    continue
                k = i + 1
                while k < n:
                    nl_next = s.find("\n", k)
                    line_end = n if nl_next < 0 else nl_next
                    if s[k:line_end].strip():
                        break
                    k = n if nl_next < 0 else nl_next + 1
                if k >= n:
                    return None
                next_indent = _line_indent(s[k:])
                if let_indent > 0 and next_indent > let_indent:
                    i += 1
                    continue
                names = _extract_let_lhs_names(s[m.end():assign_start])
                rhs_text = s[assign_end:i].strip()
                rhs_idents = _extract_idents(rhs_text)
                return names, rhs_text, rhs_idents, s[k:]
        i += 1
    return None


def _find_top_level_arrow(
    s: str, start: int = 0, *, stop_at_binder: bool = True
) -> tuple[int, int] | None:
    """Return `(start, end)` of the first top-level `→` or ASCII `->` outside brackets, or `None`."""
    depth = 0
    n = len(s)
    i = start
    while i < n:
        ch = s[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if stop_at_binder and _is_prefix_binder_at(s, i):
                return None
            if ch == "→":
                return i, i + 1
            if ch == "-" and i + 1 < n and s[i + 1] == ">" and (i == 0 or s[i - 1] not in ("<", "-")):
                return i, i + 2
        i += 1
    return None


def _has_top_level_logic_connective(
    s: str,
    *,
    allow_arrow: bool = False,
    allow_or: bool = False,
    allow_and: bool = False,
    stop_at_binder: bool = True,
) -> bool:
    """Whether `s` contains a disallowed top-level logic connective outside brackets.

    Lean 4 precedence: `↔`/`<->` (20) < `→`/`->` (25) < `∨` (30) < `∧` (35).
    When `stop_at_binder=True`, scanning stops at a depth-0 prefix binder (`∀`/`∃`/`let`/`have`)
    whose scope extends all the way to the right.
    """
    depth = 0
    n = len(s)
    i = 0
    while i < n:
        ch = s[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if stop_at_binder and _is_prefix_binder_at(s, i):
                return False
            if ch == "↔" or (ch == "<" and s.startswith("<->", i)):
                return True
            if not allow_or and ch == "∨":
                return True
            if not allow_and and ch == "∧":
                return True
            if not allow_arrow:
                if ch == "→":
                    return True
                if ch == "-" and i + 1 < n and s[i + 1] == ">" and (i == 0 or s[i - 1] not in ("<", "-")):
                    return True
        i += 1
    return False


def _strip_leading_implication(s: str) -> str | None:
    """Strip one leading top-level `H → C` / `H -> C` unless `C` is `False`, `s` starts with
    `¬`/`Not`, `s` has a lower-precedence `↔`/`<->`, or `H` contains a top-level `∨`/`∧` or
    prefix binder (`∀`/`∃`/`let`/`have`)."""
    if _TOP_NEG_START_RE.match(s):
        return None
    if _has_top_level_logic_connective(s, allow_arrow=True, allow_or=True, allow_and=True):
        return None
    arrow = _find_top_level_arrow(s, stop_at_binder=True)
    if arrow is None:
        return None
    start, end = arrow
    lhs = s[:start]
    if _has_top_level_logic_connective(lhs, allow_arrow=False, allow_or=False, allow_and=False):
        return None
    tail = _unwrap_outer_parens(s[end:])
    if _FALSE_ONLY_RE.match(tail):
        return None
    return s[end:].strip()


def _strip_proposition_shell_with_bindings(
    prop: str,
    bindings: dict[str, frozenset[str]],
    unsafe_denom_vars: frozenset[str] = frozenset(),
    bound_vars: frozenset[str] = frozenset(),
) -> tuple[str, dict[str, frozenset[str]], frozenset[str], frozenset[str]]:
    """Strip outer parens, leading `∀`/`∃` quantifiers (tracking existentially bound and unsafe
    denominator variables plus all bound variables), `let`/`have` bindings (recording bound RHS
    identifiers in `bindings`), and `H →` / `H ->` implication hypotheses (preserving `P → False` /
    `P -> False`)."""
    s = prop.lstrip("\r\n").rstrip()
    local_bindings = dict(bindings)
    local_unsafe_denom = set(unsafe_denom_vars)
    local_bound = set(bound_vars)
    for _ in range(32):
        prev = s
        let_res = _strip_leading_let_with_binding(s)
        if let_res is not None:
            names, rhs_text, rhs_idents, body = let_res
            rhs_safe = _is_safe_pos_denom(
                rhs_text,
                unsafe_denom_vars=frozenset(local_unsafe_denom),
                bindings=local_bindings,
            )
            for name in names:
                local_bindings[name] = rhs_idents
                local_bound.add(name)
                if rhs_safe:
                    local_unsafe_denom.discard(name)
                else:
                    local_unsafe_denom.add(name)
            s = body.lstrip("\r\n").rstrip()
            continue
        stripped = _unwrap_outer_parens(s)
        if stripped != s.strip():
            s = stripped
            continue
        m_q = _LEADING_QUANT_RE.match(stripped)
        if m_q:
            comma = _find_top_level_char(stripped, ",")
            if comma >= 0:
                q_vars = _extract_binder_var_names(stripped[m_q.end():comma])
                local_bound.update(q_vars)
                if m_q.group(0) in ("∃", "exists"):
                    local_unsafe_denom.update(q_vars)
                else:
                    local_unsafe_denom.difference_update(q_vars)
                s = stripped[comma + 1:].lstrip("\r\n").rstrip()
                continue
        imp_tail = _strip_leading_implication(stripped)
        if imp_tail is not None:
            s = imp_tail
            continue
        s = stripped
        if s == prev:
            break
    return s.strip(), local_bindings, frozenset(local_unsafe_denom), frozenset(local_bound)


def _split_top_level_and_with_bindings(
    prop: str,
    base_bindings: dict[str, frozenset[str]] | None = None,
    base_unsafe_denom: frozenset[str] = frozenset(),
    base_bound: frozenset[str] = frozenset(),
) -> list[tuple[str, dict[str, frozenset[str]], frozenset[str], frozenset[str]]]:
    """Recursively strip proposition shells and split on top-level `∧` while respecting Lean 4
    connective precedence (`↔`/`<->` < `→`/`->` < `∨` < `∧`) and prefix binder scopes
    (`∀`/`∃`/`let`/`have`, including under leading `¬`/`Not`)."""
    work: list[tuple[str, dict[str, frozenset[str]], frozenset[str], frozenset[str]]] = [
        (prop, dict(base_bindings or {}), base_unsafe_denom, base_bound)
    ]
    out: list[tuple[str, dict[str, frozenset[str]], frozenset[str], frozenset[str]]] = []
    while work:
        raw, binds, unsafe_v, bound_v = work.pop()
        cur, cur_binds, cur_unsafe, cur_bound = _strip_proposition_shell_with_bindings(
            raw, binds, unsafe_v, bound_v
        )
        if not cur:
            continue
        if _has_top_level_logic_connective(cur, allow_and=True, stop_at_binder=True):
            out.append((cur, cur_binds, cur_unsafe, cur_bound))
            continue
        parts: list[str] = []
        depth = 0
        start = 0
        for i, ch in enumerate(cur):
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                depth = max(0, depth - 1)
            elif depth == 0:
                if _is_prefix_binder_at(cur, i):
                    break
                if ch == "∧":
                    parts.append(cur[start:i].strip())
                    start = i + 1
        if parts:
            parts.append(cur[start:].strip())
            for part in reversed(parts):
                if part:
                    work.append((part, cur_binds, cur_unsafe, cur_bound))
        else:
            out.append((cur, cur_binds, cur_unsafe, cur_bound))
    return out


def _split_top_level_or(prop: str) -> list[str]:
    """Split `prop` on top-level `∨` outside brackets and before any prefix binder."""
    parts: list[str] = []
    depth = 0
    start = 0
    for i, ch in enumerate(prop):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if _is_prefix_binder_at(prop, i):
                break
            if ch == "∨":
                parts.append(prop[start:i].strip())
                start = i + 1
    if not parts:
        return [prop]
    parts.append(prop[start:].strip())
    return [p for p in parts if p]


def _split_top_level_relation(expr: str) -> tuple[str, str, str] | None:
    """Split `expr` on its unique top-level binary relation (`=`, `≠`, `≤`, `≥`, `<`, `>`),
    returning `None` if `expr` starts with `¬`/`Not` or contains any top-level logic connective,
    prefix binder, or multiple top-level relations."""
    if _TOP_NEG_START_RE.match(expr):
        return None
    if _has_top_level_logic_connective(expr, allow_arrow=False, stop_at_binder=False):
        return None
    depth = 0
    n = len(expr)
    i = 0
    found: list[tuple[int, str, int]] = []
    while i < n:
        ch = expr[i]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if _is_prefix_binder_at(expr, i):
                return None
            prev_ch = expr[i - 1] if i > 0 else ""
            next_ch = expr[i + 1] if i + 1 < n else ""
            if ch in ("≠", "≤", "≥"):
                found.append((i, ch, i + 1))
            elif ch == "=":
                if prev_ch not in (":", "!", "<", ">", "=") and next_ch not in ("=", ">"):
                    found.append((i, "=", i + 1))
            elif ch == "<":
                if prev_ch not in ("<", "-") and next_ch not in ("=", "<", ";", "-"):
                    found.append((i, "<", i + 1))
            elif ch == ">":
                if prev_ch not in ("=", ">", "-", ";") and next_ch not in ("=", ">"):
                    found.append((i, ">", i + 1))
            if len(found) > 1:
                return None
        i += 1
    if len(found) != 1:
        return None
    start, op, end = found[0]
    return expr[:start].strip(), op, expr[end:].strip()


def _is_prob_or_game_expr(expr: str) -> bool:
    s = _unwrap_outer_parens(expr)
    if not s or _NON_PROB_HEAD_RE.match(s):
        return False
    return _PROB_OR_GAME_EXPR_RE.search(s) is not None


def _is_exact_zero(expr: str) -> bool:
    return _EXACT_ZERO_RE.match(_strip_type_ascription(expr)) is not None


def _is_exact_one(expr: str) -> bool:
    return _EXACT_ONE_RE.match(_strip_type_ascription(expr)) is not None


def _is_pure_true(expr: str) -> bool:
    return _PURE_TRUE_RE.match(_strip_type_ascription(expr)) is not None


def _is_safe_pos_denom(
    denom: str,
    unsafe_denom_vars: frozenset[str] = frozenset(),
    bindings: dict[str, frozenset[str]] | None = None,
) -> bool:
    """Reject denominators/inverse bases that may evaluate to 0 (subtraction, zero factors, modulo,
    `Nat.zero`, or existentially/zero-bound variables where Lean's totalized `x / 0 = 0` /
    `0⁻¹ = 0` makes lower bounds vacuous)."""
    s = _strip_type_ascription(denom)
    if not s or "-" in s or "%" in s:
        return False
    if _LEADING_ZERO_DENOM_RE.match(s):
        return False
    if _ZERO_FACTOR_RE.search(s):
        return False
    if _UNSAFE_DENOM_KW_RE.search(s):
        return False
    if unsafe_denom_vars:
        expanded = _expand_let_idents(_extract_idents(s), bindings or {})
        for tok in expanded:
            head = tok.split(".", 1)[0]
            if tok in unsafe_denom_vars or head in unsafe_denom_vars:
                return False
    return True


def _is_explicit_positive_const(
    expr: str,
    unsafe_denom_vars: frozenset[str] = frozenset(),
    bindings: dict[str, frozenset[str]] | None = None,
) -> bool:
    s = _strip_type_ascription(expr)
    if _EXACT_ONE_RE.match(s):
        return True
    m = _EXPLICIT_POS_CONST_RE.match(s)
    if m is None:
        return False
    if m.group("int") is not None:
        return True
    denom = m.group("div_denom") or m.group("inv_base")
    assert denom is not None
    return _is_safe_pos_denom(denom, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings)


def _is_negation_shape(c: str) -> bool:
    """Whether `c` has top-level `¬ ...` / `Not ...` or `... → False` / `... -> False` shape."""
    m = _TOP_NEG_START_RE.match(c)
    if m:
        return not _has_top_level_logic_connective(c, allow_arrow=False, stop_at_binder=True)
    if _has_top_level_logic_connective(c, allow_arrow=True, stop_at_binder=True):
        return False
    arrow = _find_top_level_arrow(c, stop_at_binder=True)
    if arrow is None:
        return False
    _, end = arrow
    if _find_top_level_arrow(c, end, stop_at_binder=True) is not None:
        return False
    return _FALSE_ONLY_RE.match(_unwrap_outer_parens(c[end:])) is not None


def _conjunct_is_negated_lower_or_pos_bound(c: str) -> bool:
    """Whether `c` states a lower or strict-positivity bound on a probability/game expression
    whose negation holds vacuously for `PMF.pure false` (`prob > X`, `X < prob`, or `prob ≥ X` /
    `X ≤ prob` where `X` is neither exact `0` nor itself a probability/game expression,
    preserving genuine two-sided separations like `¬ (probA ≤ c * probB)`)."""
    rel = _split_top_level_relation(c)
    if rel is None:
        return False
    lhs, op, rhs = rel
    lhs_pg = _is_prob_or_game_expr(lhs)
    rhs_pg = _is_prob_or_game_expr(rhs)
    if op == ">":
        return lhs_pg
    if op == "<":
        return rhs_pg
    if op == "≤":
        return rhs_pg and not lhs_pg and not _is_exact_zero(lhs)
    if op == "≥":
        return lhs_pg and not rhs_pg and not _is_exact_zero(rhs)
    return False


def _is_negated_attack_or_false(
    inner: str,
    _depth: int = 0,
    *,
    bindings: dict[str, frozenset[str]] | None = None,
    unsafe_denom_vars: frozenset[str] = frozenset(),
) -> bool:
    """Whether `inner` is `False`, a nested negation (`¬ ¬ ...`), or an attack/lower bound
    (so `¬ inner` / `inner → False` holds vacuously for an unwinnable game and is NOT a
    negative witness)."""
    s = _unwrap_outer_parens(inner)
    if not s or _FALSE_ONLY_RE.match(s) or _is_negation_shape(s):
        return True
    if _depth >= 4:
        return False
    subs = _split_top_level_and_with_bindings(s, bindings, unsafe_denom_vars)
    if not subs:
        return True
    for sub, sub_binds, sub_unsafe, _ in subs:
        if (
            _FALSE_ONLY_RE.match(sub)
            or _is_negation_shape(sub)
            or _conjunct_is_attack_bound(
                sub, unsafe_denom_vars=sub_unsafe, bindings=sub_binds
            )
            or _conjunct_is_negated_lower_or_pos_bound(sub)
        ):
            return True
    if len(subs) == 1:
        disjuncts = _split_top_level_or(subs[0][0])
        if len(disjuncts) > 1 and all(
            _is_negated_attack_or_false(
                d, _depth + 1, bindings=subs[0][1], unsafe_denom_vars=subs[0][2]
            )
            for d in disjuncts
        ):
            return True
    return False


def _conjunct_is_top_level_negation(
    c: str,
    *,
    bindings: dict[str, frozenset[str]] | None = None,
    unsafe_denom_vars: frozenset[str] = frozenset(),
) -> bool:
    m = _TOP_NEG_START_RE.match(c)
    if m:
        if _has_top_level_logic_connective(c, allow_arrow=False, stop_at_binder=True):
            return False
        inner = _unwrap_outer_parens(c[m.end():])
        if _is_negated_attack_or_false(
            inner, bindings=bindings, unsafe_denom_vars=unsafe_denom_vars
        ):
            return False
        return True
    # Check top-level `P → False` / `P -> False` (with no other top-level connectives).
    if _has_top_level_logic_connective(c, allow_arrow=True, stop_at_binder=True):
        return False
    arrow = _find_top_level_arrow(c, stop_at_binder=True)
    if arrow is None:
        return False
    start, end = arrow
    if _find_top_level_arrow(c, end, stop_at_binder=True) is not None:
        return False
    lhs = _unwrap_outer_parens(c[:start])
    rhs = _unwrap_outer_parens(c[end:])
    if _FALSE_ONLY_RE.match(rhs) is None:
        return False
    if _is_negated_attack_or_false(
        lhs, bindings=bindings, unsafe_denom_vars=unsafe_denom_vars
    ):
        return False
    return True


def _conjunct_is_attack_bound(
    c: str,
    unsafe_denom_vars: frozenset[str] = frozenset(),
    bindings: dict[str, frozenset[str]] | None = None,
) -> bool:
    rel = _split_top_level_relation(c)
    if rel is None:
        return False
    lhs, op, rhs = rel
    lhs_pg = _is_prob_or_game_expr(lhs)
    rhs_pg = _is_prob_or_game_expr(rhs)
    if op == "=":
        if lhs_pg and (
            _is_exact_one(rhs)
            or _is_pure_true(rhs)
            or _is_explicit_positive_const(
                rhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
            )
        ):
            return True
        if rhs_pg and (
            _is_exact_one(lhs)
            or _is_pure_true(lhs)
            or _is_explicit_positive_const(
                lhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
            )
        ):
            return True
        return False
    if op == ">":
        return lhs_pg and (
            _is_exact_zero(rhs)
            or _is_explicit_positive_const(
                rhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
            )
        )
    if op == "<":
        return (
            _is_exact_zero(lhs)
            or _is_explicit_positive_const(
                lhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
            )
        ) and rhs_pg
    if op == "≠":
        return (lhs_pg and _is_exact_zero(rhs)) or (_is_exact_zero(lhs) and rhs_pg)
    if op == "≤":
        # Strictly positive numeric lower bound on a prob/game expression; rejects upper bounds!
        return (
            _is_explicit_positive_const(
                lhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
            )
            and rhs_pg
        )
    if op == "≥":
        return lhs_pg and _is_explicit_positive_const(
            rhs, unsafe_denom_vars=unsafe_denom_vars, bindings=bindings
        )
    return False


def _expand_let_idents(
    idents: frozenset[str], bindings: dict[str, frozenset[str]]
) -> frozenset[str]:
    """Transitively expand identifiers referenced by a conjunct through local `let` bindings."""
    if not bindings:
        return idents
    expanded = set(idents)
    queue = list(idents)
    seen_vars: set[str] = set()
    while queue:
        tok = queue.pop()
        head = tok.split(".", 1)[0]
        for key in (tok, head):
            if key in seen_vars or key not in bindings:
                continue
            seen_vars.add(key)
            for dep in bindings[key]:
                if dep not in expanded:
                    expanded.add(dep)
                    queue.append(dep)
    return frozenset(expanded)


def analyze_conclusion(signature: str) -> tuple[bool, bool, frozenset[str], frozenset[str]]:
    """Return `(has_top_level_negation, has_top_level_attack_bound, witnessing_idents, bound_vars)`
    for a theorem/lemma/example signature."""
    binders_part, prop = _split_signature_header_and_prop(signature)
    if not prop:
        return False, False, frozenset(), frozenset()
    base_bindings, base_unsafe_denom = _extract_default_binder_bindings(binders_part)
    base_bound = frozenset(_extract_binder_var_names(binders_part))
    has_neg = False
    has_atk = False
    witness_idents: set[str] = set()
    witness_bound: set[str] = set(base_bound)
    for c, c_binds, c_unsafe, c_bound in _split_top_level_and_with_bindings(
        prop, base_bindings, base_unsafe_denom, base_bound
    ):
        is_neg = _conjunct_is_top_level_negation(
            c, bindings=c_binds, unsafe_denom_vars=c_unsafe
        )
        is_atk = _conjunct_is_attack_bound(
            c, unsafe_denom_vars=c_unsafe, bindings=c_binds
        )
        if is_neg or is_atk:
            has_neg |= is_neg
            has_atk |= is_atk
            witness_idents.update(_expand_let_idents(_extract_idents(c), c_binds))
            witness_bound.update(c_bound)
    return has_neg, has_atk, frozenset(witness_idents), frozenset(witness_bound)


def classify_conclusion(signature: str) -> tuple[bool, bool]:
    """Return `(has_top_level_negation, has_top_level_attack_bound)` for a theorem/example signature."""
    has_neg, has_atk, _, _ = analyze_conclusion(signature)
    return has_neg, has_atk


@dataclass
class ParsedModule:
    """Extracted games, linked predicates, witnesses, imports, and checked theorems for one file."""

    file: str
    imports: frozenset[str]
    games: list[GameDef]
    # Maps full predicate or advantage def name -> (short_name, idents in body).
    pred_bodies: dict[str, tuple[str, frozenset[str]]]
    witnesses: list[WitnessDecl]
    # Sorry-free `theorem`/`lemma` declarations indexed by full and short name for annotation lookup.
    checked_theorems: dict[str, list[WitnessDecl]]


def parse_module(rel_path: str, text: str, *, extract_games: bool = True) -> ParsedModule:
    """Parse one Lean file into security game definitions, predicates, and checked witnesses."""
    cmds = list(cer.commands(text))
    if not cmds:
        syntax = masks(text)[1]
        return ParsedModule(
            rel_path, frozenset(_IMPORT_LINE_RE.findall(syntax)), [], {}, [], {}
        )

    syntax = cmds[0].syntax
    imports = frozenset(_IMPORT_LINE_RE.findall(syntax))
    has_annot = "negative-witness:" in text
    comments = extract_line_comments(text) if has_annot else {}
    newlines = [m.start() for m in re.finditer("\n", syntax)] if has_annot else []

    def line_of(offset: int) -> int:
        return bisect.bisect_left(newlines, offset) + 1

    file_exempt = ""
    if comments:
        first_decl_line = next(
            (c.line for c in cmds if c.keyword in cer.DECLARATIONS),
            max(comments) + 1,
        )
        for line_no in sorted(comments):
            if line_no >= first_decl_line:
                break
            m = _ANNOT_EXEMPT_FILE_RE.search(comments[line_no])
            if m and m.group("reason").strip():
                file_exempt = m.group("reason").strip()

    games: list[GameDef] = []
    pred_bodies: dict[str, tuple[str, frozenset[str]]] = {}
    witnesses: list[WitnessDecl] = []
    checked_theorems: dict[str, list[WitnessDecl]] = defaultdict(list)
    excluded_for_games = not extract_games or _is_excluded_crypto_file(rel_path)

    for cmd in cmds:
        kw = cmd.keyword
        if kw not in cer.DECLARATIONS and kw != "example":
            continue

        if kw == "example":
            after_kw = cmd.text[cmd.pos:]
            try:
                sig_end_off, body_start = signature_end(after_kw)
                sig = after_kw[:sig_end_off]
                body = after_kw[body_start:]
            except ValueError:
                sig = after_kw
                body = ""
            if _SORRY_OR_NATIVE_RE.search(after_kw):
                continue
            has_neg, has_atk, witness_idents, bound_vars = analyze_conclusion(sig)
            if has_neg or has_atk:
                sig_idents = _extract_idents(sig)
                all_idents = sig_idents | _extract_idents(body)
                witnesses.append(
                    WitnessDecl(
                        file=rel_path,
                        line=cmd.line,
                        keyword="example",
                        full_name="",
                        short_name="",
                        private="private" in cmd.modifiers or not cmd.public,
                        has_negation=has_neg,
                        has_attack_bound=has_atk,
                        witness_idents=witness_idents,
                        sig_idents=sig_idents,
                        all_idents=all_idents,
                        bound_vars=bound_vars,
                    )
                )
            continue

        raw_name, pos, split = cmd.parts()
        if not raw_name:
            continue
        full_name = _qualify(cmd.scope.namespace, raw_name)
        short_name = full_name.rsplit(".", 1)[-1]
        after_name = cmd.text[pos:]
        signature = cmd.text[pos:split]
        body = cmd.text[split:]

        is_sorry_free = not bool(_SORRY_OR_NATIVE_RE.search(after_name))

        if kw in ("def", "abbrev"):
            is_internal = "Internal" in cmd.scope.namespace or "Internal" in raw_name.split(".")
            is_game = (
                not excluded_for_games
                and not is_internal
                and cmd.public
                and _is_game_definition(short_name, signature)
            )
            if is_game:
                annot_kind, annot_val = "", ""
                if comments or file_exempt:
                    k = cmd.start - 1
                    while k >= 0 and syntax[k].isspace():
                        k -= 1
                    prev_line = line_of(k) if k >= 0 else 0
                    sig_end_line = line_of(cmd.start + split)
                    annot_kind, annot_val = _decl_annotation(
                        comments, file_exempt, prev_line, sig_end_line
                    )
                games.append(
                    GameDef(
                        file=rel_path,
                        line=cmd.line,
                        keyword=kw,
                        full_name=full_name,
                        short_name=short_name,
                        signature=signature,
                        annotation_kind=annot_kind,
                        annotation_value=annot_val,
                    )
                )
            elif (
                not is_internal
                and ("private" not in cmd.modifiers)
                and (
                    short_name.endswith("Advantage")
                    or short_name == "advantage"
                    or _SECURITY_PRED_HINT_RE.search(signature)
                    or _SECURITY_PRED_HINT_RE.search(body)
                )
            ):
                pred_bodies[full_name] = (short_name, _extract_idents(body))
        elif kw in ("theorem", "lemma") and is_sorry_free:
            has_neg, has_atk, witness_idents, bound_vars = analyze_conclusion(signature)
            sig_idents = _extract_idents(signature)
            all_idents = sig_idents | _extract_idents(body)
            w = WitnessDecl(
                file=rel_path,
                line=cmd.line,
                keyword=kw,
                full_name=full_name,
                short_name=short_name,
                private="private" in cmd.modifiers,
                has_negation=has_neg,
                has_attack_bound=has_atk,
                witness_idents=witness_idents,
                sig_idents=sig_idents,
                all_idents=all_idents,
                bound_vars=bound_vars,
            )
            checked_theorems[full_name].append(w)
            if short_name != full_name:
                checked_theorems[short_name].append(w)
            if has_neg or has_atk:
                witnesses.append(w)

    return ParsedModule(rel_path, imports, games, pred_bodies, witnesses, dict(checked_theorems))


def _sibling_files(root: Path, rel_path: str) -> list[str]:
    """Return repository-relative `.lean` sibling files in the same Crypto subsystem.

    Top-level category directories (`CslibFrontier/Crypto/`, `.../Computational/`,
    `.../Primitives/`, `.../Protocols/`, `.../InformationTheoretic/`) are not swept as a single
    sibling subsystem; cross-file witnesses always require transitive import reachability.
    """
    resolved_root = root.resolve()
    p = resolved_root / rel_path
    parent = p.parent
    siblings: set[str] = set()
    try:
        parent_rel = parent.relative_to(resolved_root).as_posix()
    except ValueError:
        parent_rel = ""
    if parent.is_dir() and parent_rel and parent_rel not in _TOP_LEVEL_CRYPTO_CATEGORIES:
        for cand in parent.glob("*.lean"):
            if cand.is_file() and not cand.is_symlink():
                siblings.add(cand.relative_to(resolved_root).as_posix())
        companion = parent.with_suffix(".lean")
        if companion.is_file() and not companion.is_symlink():
            siblings.add(companion.relative_to(resolved_root).as_posix())
    subdir = p.with_suffix("")
    if subdir.is_dir():
        for cand in subdir.glob("*.lean"):
            if cand.is_file() and not cand.is_symlink():
                siblings.add(cand.relative_to(resolved_root).as_posix())
    return sorted(siblings)


def _parse_annotation_target(root: Path, game_file: str, raw: str) -> tuple[str | None, str | None]:
    """Parse `-- negative-witness: [file.lean] decl_name` into `(rel_file_or_None, decl_name)`."""
    resolved_root = root.resolve()
    game_dir = (resolved_root / game_file).parent
    rel_file: str | None = None
    decl_name: str | None = None

    m_link = _MD_LINK_RE.search(raw)
    if m_link:
        target = m_link.group(1).split("#", 1)[0]
        cand = (game_dir / target) if target.startswith(("./", "../")) else (resolved_root / target)
        try:
            rel_file = cand.resolve().relative_to(resolved_root).as_posix()
        except ValueError:
            rel_file = target
        rest = raw[:m_link.start()] + " " + raw[m_link.end():]
    else:
        rest = raw

    backticked = [t.strip() for t in _BACKTICK_RE.findall(rest) if t.strip()]
    tokens = backticked if backticked else rest.replace(",", " ").split()
    for tok in tokens:
        tok = tok.strip("`()[];,.")
        if not tok:
            continue
        if tok.endswith(".lean") and rel_file is None:
            cand = (game_dir / tok) if tok.startswith(("./", "../")) else (resolved_root / tok)
            try:
                rel_file = cand.resolve().relative_to(resolved_root).as_posix()
            except ValueError:
                rel_file = tok
        elif decl_name is None and _IDENT_TOKEN_RE.fullmatch(tok):
            decl_name = tok
    return rel_file, decl_name


_FRAMEWORK_GAME_NAMES = frozenset({"Game", "Experiment", "SecurityGame"})


def _has_substantive_body_fallback_conclusion(w: WitnessDecl) -> bool:
    """Whether a body-fallback witness (`example` or annotated theorem whose signature does not
    directly name the target game) states a positive attack bound or a domain-predicate refutation
    rather than a ground tautology like `¬ (1 = 2)` or `¬ (true = false)`."""
    if w.has_attack_bound:
        return True
    if not w.has_negation:
        return False
    for tok in w.witness_idents:
        if tok in _TRIVIAL_WITNESS_IDENTS:
            continue
        if tok in w.bound_vars or tok.split(".", 1)[0] in w.bound_vars:
            continue
        return True
    return False


def _witness_targets_only_unrelated_game(
    w: WitnessDecl,
    target_names: set[str],
    known_game_names: set[str],
) -> bool:
    """Whether `w`'s witnessing conjunct(s) reference another game/experiment outside `target_names`."""
    if w.witness_idents & target_names:
        return False
    for ident in w.witness_idents:
        if ident in target_names:
            continue
        short = ident.rsplit(".", 1)[-1]
        if short in _FRAMEWORK_GAME_NAMES:
            continue
        if ident in known_game_names:
            return True
        if short.endswith(_NON_GAME_ROLE_SUFFIXES):
            continue
        stem = short.rstrip("0123456789₀₁₂₃₄₅₆₇₈₉'")
        if stem in ("game", "experiment") or stem.endswith(("Game", "Experiment")):
            return True
    return False


class WitnessIndex:
    """Index of parsed modules, transitive imports, and checked negative witnesses."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self.modules: dict[str, ParsedModule] = {}
        self._import_graph = ImportGraph(self.root)
        self.witnesses_by_ident: dict[str, list[WitnessDecl]] = defaultdict(list)
        self.all_checked_theorems: dict[str, list[WitnessDecl]] = defaultdict(list)
        self.known_game_names: set[str] = set()
        self.parse_errors: list[str] = []
        self.all_tests_loaded: bool = False

    def imports_reach_module(self, start_file: str, target_file: str) -> bool:
        """Whether `start_file` directly or transitively imports `target_file`'s Lean module."""
        return self._import_graph.imports_reach_module(start_file, target_file)

    def _register_module(self, rel_path: str, mod: ParsedModule) -> None:
        self.modules[rel_path] = mod
        self._import_graph.record_imports(rel_path, mod.imports)
        for g in mod.games:
            self.known_game_names.update(_dot_suffixes(g.full_name))
        for w in mod.witnesses:
            idents = w.witness_idents | w.all_idents if w.keyword == "example" else w.witness_idents
            for ident in idents:
                self.witnesses_by_ident[ident].append(w)
        for name, thms in mod.checked_theorems.items():
            self.all_checked_theorems[name].extend(thms)

    def load(self, rel_path: str, *, extract_games: bool = True) -> ParsedModule | None:
        if rel_path in self.modules:
            return self.modules[rel_path]
        path = (self.root / rel_path).resolve()
        try:
            path.relative_to(self.root)
        except ValueError:
            return None
        if not path.is_file() or path.is_symlink():
            return None
        try:
            mod = parse_module(rel_path, path.read_text(encoding="utf-8"), extract_games=extract_games)
        except ValueError as err:
            self.parse_errors.append(f"{rel_path}: cannot parse Lean syntax ({err})")
            return None
        self._register_module(rel_path, mod)
        return mod

    def load_matching_test_files(self, needles: set[str]) -> None:
        """Load test files under `CslibFrontierTests/Crypto/` whose raw text mentions any needle."""
        if self.all_tests_loaded:
            return
        test_dir = self.root / CRYPTO_TESTS_DIR
        if not test_dir.is_dir() or not needles:
            return
        needle_tuple = tuple(sorted(needles))
        for path in sorted(test_dir.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(self.root).as_posix()
            if rel in self.modules:
                continue
            raw = path.read_text(encoding="utf-8")
            if any(n in raw for n in needle_tuple):
                try:
                    mod = parse_module(rel, raw, extract_games=False)
                except ValueError as err:
                    self.parse_errors.append(f"{rel}: cannot parse Lean syntax ({err})")
                    continue
                self._register_module(rel, mod)


def _witness_allowed_for_game(
    index: WitnessIndex,
    w: WitnessDecl,
    game: GameDef,
    local_scope: set[str],
    extra_scope_files: set[str],
) -> bool:
    """Whether witness `w` is in scope for `game`: same file, or in the defining subsystem,
    `CslibFrontierTests/Crypto/`, or changed PR files AND directly/transitively importing
    `game.file`."""
    if w.file == game.file:
        return True
    if not (
        w.file in local_scope
        or w.file.startswith(CRYPTO_TESTS_DIR + "/")
        or w.file in extra_scope_files
    ):
        return False
    return index.imports_reach_module(w.file, game.file)


def audit_game(
    root: Path,
    index: WitnessIndex,
    game: GameDef,
    *,
    extra_scope_files: set[str] | None = None,
) -> GameAudit:
    """Verify whether `game` has a checked negative witness or valid annotation."""
    if game.annotation_kind == "exempt":
        return GameAudit(
            game=game,
            status="exempt",
            witness_kind="exempt",
            witness_ref=game.annotation_value,
        )

    local_scope: set[str] = {game.file, *_sibling_files(root, game.file)}
    extra = extra_scope_files or set()
    for rel in sorted(local_scope | extra):
        index.load(rel, extract_games=False)

    game_suffixes = _dot_suffixes(game.full_name)
    game_names = set(game_suffixes)
    linked_preds: set[str] = set()
    for rel in sorted(local_scope | extra):
        if rel != game.file and not index.imports_reach_module(rel, game.file):
            continue
        mod = index.modules.get(rel)
        if mod is None:
            continue
        for pred_full, (_pred_short, body_idents) in mod.pred_bodies.items():
            if body_idents & game_names:
                linked_preds.update(_dot_suffixes(pred_full))
    target_names = game_names | linked_preds

    if game.annotation_kind == "ref":
        ref_file, ref_decl = _parse_annotation_target(root, game.file, game.annotation_value)
        if not ref_decl:
            return GameAudit(
                game=game,
                status="invalid_ref",
                message=(
                    f"security game `{game.full_name}`: `-- negative-witness: "
                    f"{game.annotation_value}` does not name a valid Lean declaration"
                ),
            )
        if ref_decl in game_names:
            return GameAudit(
                game=game,
                status="invalid_ref",
                message=(
                    f"security game `{game.full_name}`: `-- negative-witness:` cannot "
                    "self-reference the game definition itself"
                ),
            )
        candidates: list[WitnessDecl] = []
        if ref_file is not None:
            mod = index.load(ref_file, extract_games=False)
            if mod is None:
                return GameAudit(
                    game=game,
                    status="invalid_ref",
                    message=(
                        f"security game `{game.full_name}`: referenced negative-witness file "
                        f"`{ref_file}` does not exist"
                    ),
                )
            candidates = mod.checked_theorems.get(ref_decl, [])
        else:
            index.load_matching_test_files({ref_decl.rsplit(".", 1)[-1]})
            candidates = index.all_checked_theorems.get(ref_decl, [])

        valid_targets = [
            t for t in candidates
            if t.full_name != game.full_name
            and (t.file == game.file or index.imports_reach_module(t.file, game.file))
            and (t.has_negation or t.has_attack_bound)
            and (
                bool(t.witness_idents & target_names)
                or (
                    bool(t.all_idents & target_names)
                    and not (t.sig_idents & target_names)
                    and _has_substantive_body_fallback_conclusion(t)
                    and not _witness_targets_only_unrelated_game(
                        t, target_names, index.known_game_names
                    )
                )
            )
        ]
        if valid_targets:
            chosen = valid_targets[0]
            return GameAudit(
                game=game,
                status="witnessed",
                witness_kind="annotated",
                witness_ref=chosen.label,
            )
        if candidates:
            return GameAudit(
                game=game,
                status="invalid_ref",
                message=(
                    f"security game `{game.full_name}`: referenced theorem `{ref_decl}` does not "
                    "state a negative/attack conclusion referencing this game or its security predicate"
                ),
            )
        where = f" in `{ref_file}`" if ref_file else ""
        return GameAudit(
            game=game,
            status="invalid_ref",
            message=(
                f"security game `{game.full_name}`: referenced negative witness `{ref_decl}` "
                f"was not found as a sorry-free `theorem`/`lemma`{where}"
            ),
        )

    # Load test files mentioning either the game or any linked security predicate.
    index.load_matching_test_files({game.short_name} | {p.rsplit(".", 1)[-1] for p in linked_preds})

    # 1. Direct attack / inline example referencing the game in its witnessing conjunct(s)
    #    (or in proof body for an `example` whose witnessing conjunct states a substantive domain
    #    predicate or attack bound, does not solely target an unrelated game, and whose signature
    #    does not relegate this game to a non-witnessing part).
    seen_direct: set[tuple[str, int]] = set()
    for ident in game_suffixes:
        for w in index.witnesses_by_ident.get(ident, ()):
            w_key = (w.file, w.line)
            if w_key in seen_direct:
                continue
            seen_direct.add(w_key)
            if not _witness_allowed_for_game(index, w, game, local_scope, extra):
                continue
            in_witness = bool(w.witness_idents & game_names)
            example_body_fallback = (
                w.keyword == "example"
                and bool(w.all_idents & game_names)
                and not (w.sig_idents & game_names)
                and _has_substantive_body_fallback_conclusion(w)
                and not _witness_targets_only_unrelated_game(
                    w, target_names, index.known_game_names
                )
            )
            if not (in_witness or example_body_fallback):
                continue
            kind = "inline_example" if (w.keyword == "example" and w.file == game.file) else "direct"
            return GameAudit(game=game, status="witnessed", witness_kind=kind, witness_ref=w.label)

    # 2. Refutation / positive advantage witness on a linked security predicate or advantage def.
    seen_pred: set[tuple[str, int]] = set()
    for pred in sorted(linked_preds):
        for w in index.witnesses_by_ident.get(pred, ()):
            w_key = (w.file, w.line)
            if w_key in seen_pred:
                continue
            seen_pred.add(w_key)
            if not _witness_allowed_for_game(index, w, game, local_scope, extra):
                continue
            if w.witness_idents & linked_preds:
                kind = (
                    "inline_example"
                    if (w.keyword == "example" and w.file == game.file)
                    else "via_predicate"
                )
                return GameAudit(game=game, status="witnessed", witness_kind=kind, witness_ref=w.label)

    return GameAudit(
        game=game,
        status="missing",
        message=(
            f"security game `{game.full_name}` has no checked negative witness (add an attack "
            "proving advantage `= 1` / `> 0`, a `¬ Secure` refutation, an inline `private example`, "
            "or a `-- negative-witness: <target>` / `-- negative-witness: exempt (<reason>)` comment)"
        ),
    )


def check_ratchet(root: Path, base_ref: str) -> tuple[list[GameAudit], list[str], int]:
    """Audit newly added canonical security games since `base_ref`."""
    resolved_root = root.resolve()
    cmp_base = comparison_base(resolved_root, base_ref)
    changed_crypto, all_changed = changed_crypto_files(resolved_root, cmp_base)
    if not changed_crypto:
        return [], [], 0

    index = WitnessIndex(resolved_root)
    new_games: list[GameDef] = []
    scanned = 0

    for cur_rel, base_rel in changed_crypto:
        cur_path = resolved_root / cur_rel
        if not cur_path.is_file() or cur_path.is_symlink():
            continue
        scanned += 1
        mod = index.load(cur_rel, extract_games=True)
        if mod is None or not mod.games:
            continue
        base_game_names: set[str] = set()
        if base_rel is not None:
            shown = _git(resolved_root, "show", f"{cmp_base}:{base_rel}")
            if shown.returncode:
                sys.exit(f"git show {cmp_base}:{base_rel} failed: {shown.stderr.strip()}")
            try:
                base_mod = parse_module(base_rel, shown.stdout, extract_games=True)
                base_game_names = {g.full_name for g in base_mod.games}
            except ValueError:
                base_game_names = set()
        for game in mod.games:
            if game.full_name not in base_game_names:
                new_games.append(game)

    audits = [
        audit_game(resolved_root, index, game, extra_scope_files=all_changed)
        for game in new_games
    ]
    return audits, index.parse_errors, scanned


def scan_all(root: Path) -> tuple[list[GameAudit], list[str], int]:
    """Audit all canonical security games across `CslibFrontier/Crypto/`."""
    resolved_root = root.resolve()
    crypto_base = resolved_root / CRYPTO_DIR
    if not crypto_base.is_dir():
        return [], [], 0

    index = WitnessIndex(resolved_root)
    all_games: list[GameDef] = []
    scanned = 0

    for path in sorted(crypto_base.rglob("*.lean")):
        if path.is_symlink():
            continue
        scanned += 1
        rel = path.relative_to(resolved_root).as_posix()
        mod = index.load(rel, extract_games=True)
        if mod is not None:
            all_games.extend(mod.games)

    test_base = resolved_root / CRYPTO_TESTS_DIR
    if test_base.is_dir():
        for path in sorted(test_base.rglob("*.lean")):
            if path.is_symlink():
                continue
            rel = path.relative_to(resolved_root).as_posix()
            index.load(rel, extract_games=False)
    index.all_tests_loaded = True

    audits = [audit_game(resolved_root, index, game) for game in all_games]
    return audits, index.parse_errors, scanned


def build_json_payload(
    mode: str,
    audits: list[GameAudit],
    parse_errors: list[str],
    files_scanned: int,
) -> dict:
    by_status = Counter(a.status for a in audits)
    by_kind = Counter(a.witness_kind for a in audits if a.witness_kind)
    failing = [a for a in audits if a.status in ("missing", "invalid_ref")]
    return {
        "schema_version": 1,
        "tool": "check_negative_witnesses",
        "mode": mode,
        "summary": {
            "files_scanned": files_scanned,
            "games_checked": len(audits),
            "witnessed": by_status["witnessed"],
            "exempt": by_status["exempt"],
            "missing": by_status["missing"],
            "invalid_ref": by_status["invalid_ref"],
            "parse_errors": len(parse_errors),
            "by_witness_kind": dict(sorted(by_kind.items())),
            "ok": not failing and not parse_errors,
        },
        "parse_errors": parse_errors,
        "games": [
            {
                "file": a.game.file,
                "line": a.game.line,
                "declaration": a.game.full_name,
                "keyword": a.game.keyword,
                "status": a.status,
                "witness_kind": a.witness_kind,
                "witness_ref": a.witness_ref,
                "message": a.message,
            }
            for a in audits
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default=None,
        help="ratchet mode: require negative witnesses for games added since REF (default: origin/main)",
    )
    mode.add_argument(
        "--all",
        action="store_true",
        help="audit all security games under CslibFrontier/Crypto/ and fail if any lack witnesses",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="report negative-witness coverage across CslibFrontier/Crypto/ and exit 0",
    )
    parser.add_argument(
        "--json",
        nargs="?",
        const="-",
        metavar="FILE",
        help="write machine-readable JSON to FILE (or stdout when omitted or '-')",
    )
    parser.add_argument("--root", type=Path, default=ROOT, help="repository root (for tests)")
    args = parser.parse_args(argv)

    if args.report:
        mode_name = "report"
        audits, parse_errors, scanned = scan_all(args.root)
    elif args.all:
        mode_name = "all"
        audits, parse_errors, scanned = scan_all(args.root)
    else:
        mode_name = "base"
        base_ref = args.base if args.base is not None else "origin/main"
        audits, parse_errors, scanned = check_ratchet(args.root, base_ref)

    failing = [a for a in audits if a.status in ("missing", "invalid_ref")]

    if args.json is not None:
        write_json(args.json, build_json_payload(mode_name, audits, parse_errors, scanned))

    if args.json != "-":
        if args.report:
            by_status = Counter(a.status for a in audits)
            by_kind = Counter(a.witness_kind for a in audits if a.witness_kind)
            kind_str = ", ".join(f"{k}: {by_kind[k]}" for k in sorted(by_kind))
            summary = (
                f"Negative witness report: {len(audits)} game(s) across {scanned} file(s) "
                f"({by_status['witnessed']} witnessed, {by_status['exempt']} exempt, "
                f"{by_status['missing']} missing, {by_status['invalid_ref']} invalid ref)"
            )
            print(f"{summary} [{kind_str}]." if kind_str else f"{summary}.")
            for err in parse_errors:
                print(f"WARNING: {err}", file=sys.stderr)
        elif parse_errors or failing:
            for err in parse_errors:
                print(f"ERROR: {err}", file=sys.stderr)
            if failing:
                print(
                    f"Negative witness check ({mode_name}) failed: {len(failing)} game(s) "
                    "without a verified negative witness:",
                    file=sys.stderr,
                )
                for a in failing:
                    print(f"  {a.game.file}:{a.game.line} [{a.status}] {a.message}", file=sys.stderr)
        else:
            print(
                f"Negative witness check ({mode_name}): passed "
                f"({scanned} file(s) checked, {len(audits)} new game(s), all witnessed)."
            )

    if args.report:
        return 0
    return 1 if (failing or parse_errors) else 0


if __name__ == "__main__":
    sys.exit(main())
