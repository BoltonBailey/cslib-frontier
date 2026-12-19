#!/usr/bin/env python3
"""Ratchet check keeping public `CslibFrontier/Crypto/` signatures on canonical game spelling.

Usage: python3 scripts/check_game_spelling.py [--base REF | --all | --report]
           [--json [FILE]] [--root DIR]

Per `CslibFrontier/Crypto/AGENTS.md`, public cryptography APIs should state advantages in `ℝ≥0`
via `Game.advantage` / `Experiment.advantage`, standalone probabilities via `Pr[e]` or
`Game.succProbability`, and exact hops as `ProbComp.eval G₁ = ProbComp.eval G₂`, keeping `ℝ≥0∞`
masses and `StateT.lift` oracle-plumbing private.

This check scans public declarations (outside `Internal` namespaces/paths, respecting Lean 4
`module` / `public section` visibility and masking all comments and string/char literals) under
`CslibFrontier/Crypto/**/*.lean` and flags four kinds of leakage:

1. `ennreal-in-signature`: `ENNReal` or `ℝ≥0∞` in a public declaration signature outside the
   canonical `CslibFrontier/Crypto/Game/` bridge modules (`ALLOWED_ENNREAL_BRIDGE_FILES` /
   `ALLOWED_ENNREAL_BRIDGE_PREFIXES`).
2. `raw-eval-true`: raw `ProbComp.eval <prog> true` or `(ProbComp.eval <prog>) true` in a public
   declaration signature (use `Pr[...]` or `Game.succProbability` instead). Arguments inside
   `ProbComp.eval (exp arg true)` are not flagged.
3. `raw-statet-lift`: `StateT.lift` in a public declaration signature.
4. `bespoke-advantage-def`: a public `def` or `abbrev` named `advantage` or `*Advantage` outside
   the canonical `Crypto/Game.lean` and `Crypto/Game/Experiment.lean` modules (use `Game.advantage`
   or `Experiment.advantage` instead).

Legitimate bridge declarations may carry a documented line comment immediately preceding the
declaration (or on its header line):
    -- game-spelling: exempt (<non-empty reason>)
    -- game-spelling: exempt[ennreal-in-signature] (<non-empty reason>)
or a file-level comment before the first declaration:
    -- game-spelling: exempt-file (<non-empty reason>)

In `--base REF` mode (default `origin/main`), only net-new violations introduced in added,
modified, renamed, copied, or untracked `.lean` files under `CslibFrontier/Crypto/` fail the
check; pre-existing violations on the same declaration in `REF` are grandfathered, and fixing one
tightens the ratchet automatically. `--report` audits the entire `CslibFrontier/Crypto/` tree and
exits 0.

Pure Python 3 standard library; sources only (no Lean build outputs required).
"""

from __future__ import annotations

import argparse
import bisect
from collections import Counter, deque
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
from check_security_premises import write_json  # noqa: E402
from proof_lengths import (  # noqa: E402
    CHAR_LITERAL,
    COMMENT_SPECIAL,
    NORMAL_SPECIAL,
    STRING_SPECIAL,
    masks,
)

IMPORT_LINE_RE = re.compile(
    rf"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?({cer.IDENT})",
    re.M,
)


def qualify_name(namespace: tuple[str, ...], raw_name: str) -> str:
    """Qualify a Lean declaration name with its enclosing namespace, stripping `_root_.`."""
    if raw_name.startswith("_root_."):
        return raw_name[len("_root_."):]
    return ".".join((*namespace, raw_name)) if namespace else raw_name


def path_to_module(rel_path: str) -> str:
    """Convert a repository-relative `.lean` path to its dotted Lean module name."""
    return rel_path.removesuffix(".lean").replace("/", ".")


def module_to_path(module_name: str) -> str:
    """Convert a dotted Lean module name to its repository-relative `.lean` path."""
    return module_name.replace(".", "/") + ".lean"


class ImportGraph:
    """Cached direct and transitive Lean module import reachability under a repository root."""

    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self._direct: dict[str, set[str]] = {}
        self._reachable: dict[str, set[str]] = {}

    def record_imports(self, rel_path: str, imports: set[str] | frozenset[str]) -> None:
        """Seed cached direct imports for `rel_path` from an already-parsed module."""
        self._direct[rel_path] = set(imports)

    def direct_imports(self, rel_path: str) -> set[str]:
        """Return direct `import` targets for `rel_path` (cached, safe on syntax/IO errors)."""
        if rel_path in self._direct:
            return self._direct[rel_path]
        path = (self.root / rel_path).resolve()
        try:
            path.relative_to(self.root)
        except ValueError:
            self._direct[rel_path] = set()
            return self._direct[rel_path]
        if not path.is_file() or path.is_symlink():
            self._direct[rel_path] = set()
            return self._direct[rel_path]
        try:
            _, syntax = masks(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            self._direct[rel_path] = set()
            return self._direct[rel_path]
        imports = set(IMPORT_LINE_RE.findall(syntax))
        self._direct[rel_path] = imports
        return imports

    def reachable_modules(self, start_file: str) -> set[str]:
        """Return all Lean modules directly or transitively imported by `start_file` (cached)."""
        if start_file in self._reachable:
            return self._reachable[start_file]
        queue: deque[str] = deque(self.direct_imports(start_file))
        visited: set[str] = set()
        while queue:
            mod = queue.popleft()
            if mod in visited:
                continue
            visited.add(mod)
            if not mod.startswith(("CslibFrontier", "CslibFrontierTests")):
                continue
            mod_rel = module_to_path(mod)
            cached_sub = self._reachable.get(mod_rel)
            if cached_sub is not None:
                visited.update(cached_sub)
                continue
            for nxt in self.direct_imports(mod_rel):
                if nxt not in visited:
                    queue.append(nxt)
        self._reachable[start_file] = visited
        return visited

    def imports_reach_module(self, start_file: str, target_file: str) -> bool:
        """Whether `start_file` directly or transitively imports `target_file`'s Lean module."""
        if start_file == target_file:
            return True
        target_mod = path_to_module(target_file)
        reachable = self.reachable_modules(start_file)
        if target_mod in reachable:
            return True
        if (
            "CslibFrontier" in reachable
            and target_mod.startswith("CslibFrontier.")
            and not (self.root / "CslibFrontier.lean").is_file()
        ):
            # When no root `CslibFrontier.lean` aggregator exists (e.g. synthetic fixtures),
            # treat `import CslibFrontier` as reaching all library modules.
            return True
        return False

CRYPTO_DIR = "CslibFrontier/Crypto"

ALL_RULES = frozenset({
    "ennreal-in-signature",
    "raw-eval-true",
    "raw-statet-lift",
    "bespoke-advantage-def",
})

ALLOWED_ENNREAL_BRIDGE_FILES = frozenset({
    "CslibFrontier/Crypto/Game.lean",
    "CslibFrontier/Crypto/Game/CloseTo.lean",
    "CslibFrontier/Crypto/Game/Eval.lean",
    "CslibFrontier/Crypto/Game/Statistical.lean",
    "CslibFrontier/Crypto/Game/StatisticalIndistinguishability.lean",
})
ALLOWED_ENNREAL_BRIDGE_PREFIXES = (
    "CslibFrontier/Crypto/Game/CloseTo/",
)

CANONICAL_ADVANTAGE_FILES = frozenset({
    "CslibFrontier/Crypto/Game.lean",
    "CslibFrontier/Crypto/Game/Experiment.lean",
})

_ENNREAL_RE = re.compile(r"(?<![\w'.!?])(?:_root_\.)?ENNReal(?![\w'!?])|ℝ≥0∞")
_STATET_LIFT_RE = re.compile(r"(?<![\w'.!?])(?:[^\W\d][\w'.!?]*\.)?StateT\.lift(?![\w'!?])")
_EXEMPT_DECL_RE = re.compile(
    r"--\s*game-spelling:\s*exempt(?:\[(?P<rules>[a-z0-9_,\- ]+)\])?\s*\((?P<reason>[^)\n]+)\)"
)
_EXEMPT_FILE_RE = re.compile(
    r"--\s*game-spelling:\s*exempt-file(?:\[(?P<rules>[a-z0-9_,\- ]+)\])?\s*\((?P<reason>[^)\n]+)\)"
)

_FAST_NEEDLES = ("ENNReal", "ℝ≥0∞", "ProbComp.eval", "StateT.lift", "Advantage", "advantage")


@dataclass(frozen=True)
class Finding:
    """One game-spelling finding on a public Lean declaration."""

    file: str
    line: int
    declaration: str
    keyword: str
    rule: str
    message: str
    ratchet_key: tuple[str, str]
    exempt: bool = False
    exempt_reason: str = ""


def changed_crypto_files(root: Path, cmp_base: str) -> list[tuple[str, str | None]]:
    """Return sorted `(current_rel_path, base_rel_path_or_None)` pairs for changed or untracked
    `.lean` files under `CslibFrontier/Crypto/`."""
    diff = _git(
        root, "diff", "--no-ext-diff", "-M", "--name-status", "-z",
        cmp_base, "--", CRYPTO_DIR,
    )
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    tokens = diff.stdout.split("\0")
    entries: dict[str, str | None] = {}
    i = 0
    while i < len(tokens) and tokens[i]:
        status = tokens[i]
        if status.startswith(("R", "C")):
            old_path, new_path = tokens[i + 1], tokens[i + 2]
            i += 3
            if not new_path.endswith(".lean"):
                continue
            entries[new_path] = old_path if status.startswith("R") else None
        else:
            path = tokens[i + 1]
            i += 2
            if status == "D" or not path.endswith(".lean"):
                continue
            entries[path] = None if status == "A" else path

    untracked = _git(
        root, "ls-files", "--others", "--exclude-standard", "-z", "--", CRYPTO_DIR
    )
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path.endswith(".lean"):
            entries.setdefault(path, None)
    return sorted(entries.items())


def extract_line_comments(text: str) -> dict[int, str]:
    """Return `{1_based_line: comment_text}` for real `-- ...` Lean line comments only,
    skipping strings, raw strings, char literals, and `/- ... -/` block comments in O(n)."""
    comments: dict[int, str] = {}
    size = len(text)
    depth, quoted, i = 0, False, 0
    line_no = 1
    counted_to = 0

    def advance_lines(pos: int) -> int:
        nonlocal line_no, counted_to
        if pos > counted_to:
            line_no += text.count("\n", counted_to, pos)
            counted_to = pos
        return line_no

    while i < size:
        if depth:
            match = COMMENT_SPECIAL.search(text, i)
            if not match:
                break
            depth += 1 if match[0] == "/-" else -1
            i = match.end()
        elif quoted:
            match = STRING_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            if text[j] == "\\" and j + 1 < size:
                i = j + 2
            else:
                quoted = text[j] != '"'
                i = j + 1
        else:
            match = NORMAL_SPECIAL.search(text, i)
            if not match:
                break
            j = match.start()
            if match[0] == "--":
                end = text.find("\n", j)
                end = size if end < 0 else end
                comments[advance_lines(j)] = text[j:end]
                i = end
            elif match[0] == "/-":
                depth, i = 1, j + 2
            elif match[0] == "'":
                literal = CHAR_LITERAL.match(text, j)
                i = literal.end() if literal else j + 1
            elif match[0] != '"':
                close = '"' + match[0][1:-1]
                end = text.find(close, match.end())
                i = size if end < 0 else end + len(close)
            else:
                quoted, i = True, j + 1
    return comments


def _parse_exempt_rules(raw_rules: str | None) -> frozenset[str]:
    if not raw_rules:
        return ALL_RULES
    parsed = {r.strip() for r in raw_rules.split(",") if r.strip()}
    return frozenset(parsed & ALL_RULES)


def _file_exemptions(
    comments: dict[int, str], first_decl_line: int | None
) -> dict[str, str]:
    """Return `{rule: reason}` from file-level `-- game-spelling: exempt-file` comments."""
    limit = first_decl_line if first_decl_line is not None else (max(comments, default=0) + 1)
    exempt: dict[str, str] = {}
    for line_no in sorted(comments):
        if line_no >= limit:
            break
        m = _EXEMPT_FILE_RE.search(comments[line_no])
        if m and m.group("reason").strip():
            reason = m.group("reason").strip()
            for rule in _parse_exempt_rules(m.group("rules")):
                exempt[rule] = reason
    return exempt


def _decl_exemptions(
    comments: dict[int, str],
    prev_code_end_line: int,
    sig_end_line: int,
) -> dict[str, str]:
    """Return `{rule: reason}` from declaration-level `-- game-spelling: exempt (...)` comments
    in the declaration's preamble or signature lines (strictly after the previous command)."""
    exempt: dict[str, str] = {}
    for line_no in range(prev_code_end_line + 1, sig_end_line + 1):
        comment = comments.get(line_no)
        if not comment:
            continue
        m = _EXEMPT_DECL_RE.search(comment)
        if m and m.group("reason").strip():
            reason = m.group("reason").strip()
            for rule in _parse_exempt_rules(m.group("rules")):
                exempt[rule] = reason
    return exempt


def _is_probcomp_eval_token(tok: re.Match[str]) -> bool:
    if tok.lastgroup != "ident":
        return False
    val = tok[0]
    return val == "ProbComp.eval" or val.endswith(".ProbComp.eval")


_TRUE_TOKENS = frozenset({"true", "Bool.true", "_root_.Bool.true"})


def _is_true_arg(tokens: list[re.Match[str]], match: dict[int, int], pos: int) -> bool:
    """Whether the argument starting at `pos` is `true`, `Bool.true`, or parenthesized `(true)`."""
    if pos >= len(tokens):
        return False
    tok = tokens[pos]
    if tok.lastgroup == "ident":
        return tok[0] in _TRUE_TOKENS
    if tok.lastgroup == "open" and tok[0] == "(":
        lo, hi = pos, match[pos]
        if hi >= len(tokens):
            return False
        while lo < hi and tokens[lo].lastgroup == "open" and tokens[lo][0] == "(" and match[lo] == hi:
            lo += 1
            hi -= 1
        return lo == hi and tokens[lo].lastgroup == "ident" and tokens[lo][0] in _TRUE_TOKENS
    return False


def has_raw_probcomp_eval_true(signature: str) -> bool:
    """Return True if `signature` (masked Lean source) contains `ProbComp.eval <prog> true`
    (including `Bool.true`, `(true)`, field projections `(f x).game`, and named args `(α := Bool)`)
    or `(ProbComp.eval <prog>) true`, without false-firing on `ProbComp.eval (exp arg true)`."""
    if "ProbComp.eval" not in signature or "true" not in signature:
        return False
    tokens = cer._tokens(signature)
    if not tokens:
        return False
    match = cer._matching(tokens)
    parent_open: dict[int, int] = {}
    stack: list[int] = []
    for idx, tok in enumerate(tokens):
        if tok.lastgroup == "open":
            if stack:
                parent_open[idx] = stack[-1]
            stack.append(idx)
        elif tok.lastgroup == "close":
            if stack:
                stack.pop()
        elif stack:
            parent_open[idx] = stack[-1]

    def consume_arg(pos: int) -> int:
        if pos >= len(tokens):
            return pos
        if tokens[pos].lastgroup == "open":
            pos = match[pos] + 1
        else:
            pos += 1
        # Consume dot-chained field projections attached to the argument, e.g. `(f x).game`.
        while (
            pos + 1 < len(tokens)
            and tokens[pos][0] == "."
            and tokens[pos].start() == tokens[pos - 1].end()
            and tokens[pos + 1].start() == tokens[pos].end()
            and tokens[pos + 1].lastgroup in ("ident", "num")
        ):
            pos += 2
        return pos

    def skip_implicit_and_named_args(pos: int) -> int:
        while pos < len(tokens) and tokens[pos].lastgroup == "open":
            ch = tokens[pos][0]
            if ch in "{[⦃":
                pos = match[pos] + 1
                continue
            if ch == "(":
                close = match[pos]
                if (
                    pos + 3 < close
                    and tokens[pos + 1].lastgroup == "ident"
                    and tokens[pos + 2][0] == ":"
                    and tokens[pos + 3][0] == "="
                    and tokens[pos + 2].end() == tokens[pos + 3].start()
                ):
                    pos = close + 1
                    continue
            break
        return pos

    for k, tok in enumerate(tokens):
        if not _is_probcomp_eval_token(tok):
            continue
        is_explicit_at = k > 0 and tokens[k - 1][0] == "@"
        j = skip_implicit_and_named_args(k + 1)
        if is_explicit_at:
            j = consume_arg(j)
            j = skip_implicit_and_named_args(j)
        if j >= len(tokens) or tokens[j].lastgroup == "close":
            continue
        prog_end = consume_arg(j)
        if _is_true_arg(tokens, match, prog_end):
            return True

        # Check parenthesized application `(ProbComp.eval <prog>) true` (and nested parens).
        head_idx = k - 1 if is_explicit_at else k
        open_idx = parent_open.get(head_idx)
        while open_idx is not None and tokens[open_idx][0] == "(":
            if open_idx + 1 != head_idx:
                break
            close_idx = match[open_idx]
            if prog_end != close_idx:
                break
            if _is_true_arg(tokens, match, close_idx + 1):
                return True
            head_idx = open_idx
            prog_end = close_idx + 1
            open_idx = parent_open.get(head_idx)
    return False


def _is_allowed_ennreal_bridge(rel_path: str) -> bool:
    return (
        rel_path in ALLOWED_ENNREAL_BRIDGE_FILES
        or rel_path.startswith(ALLOWED_ENNREAL_BRIDGE_PREFIXES)
    )


def _is_internal_path(rel_path: str) -> bool:
    return "Internal" in Path(rel_path).with_suffix("").parts


def _signature_fingerprint(keyword: str, signature: str) -> str:
    norm = re.sub(r"\s+", " ", signature).strip()
    return f"{keyword}:{norm[:80]}"


def scan_text(rel_path: str, text: str) -> list[Finding]:
    """Scan one Lean source file under `CslibFrontier/Crypto/` for public game-spelling issues."""
    if _is_internal_path(rel_path):
        return []
    if not any(needle in text for needle in _FAST_NEEDLES):
        return []

    # `cer.commands(text)` masks comments/strings via `proof_lengths.masks` (raising `ValueError`
    # on unbalanced comments/strings). Only lex raw line comments when an exemption marker appears.
    cmds = list(cer.commands(text))
    if not cmds:
        return []
    comments = extract_line_comments(text) if "game-spelling:" in text else {}
    syntax = cmds[0].syntax
    newlines = [m.start() for m in re.finditer("\n", syntax)]

    def line_of(offset: int) -> int:
        return bisect.bisect_left(newlines, offset) + 1

    allow_ennreal = _is_allowed_ennreal_bridge(rel_path)
    allow_advantage_def = rel_path in CANONICAL_ADVANTAGE_FILES

    first_decl_line = next(
        (c.line for c in cmds if c.keyword in cer.DECLARATIONS),
        None,
    )
    file_exempt = _file_exemptions(comments, first_decl_line) if comments else {}

    findings: list[Finding] = []

    for cmd in cmds:
        scope, keyword = cmd.scope, cmd.keyword
        if keyword not in cer.DECLARATIONS or not cmd.public:
            continue
        raw_name, pos, split = cmd.parts()
        if "Internal" in scope.namespace or (raw_name and "Internal" in raw_name.split(".")):
            continue

        full_name = qualify_name(scope.namespace, raw_name) if raw_name else f"{keyword}@{cmd.line}"
        short_name = full_name.rsplit(".", 1)[-1] if raw_name else ""
        signature = cmd.text[pos:split]
        decl_key_id = full_name if raw_name else _signature_fingerprint(keyword, signature)

        if comments:
            k = cmd.start - 1
            while k >= 0 and syntax[k].isspace():
                k -= 1
            prev_code_end_line = line_of(k) if k >= 0 else 0
            sig_end_line = line_of(cmd.start + split)
            decl_exempt = dict(file_exempt)
            decl_exempt.update(_decl_exemptions(comments, prev_code_end_line, sig_end_line))
        else:
            decl_exempt = {}

        def record(
            decl_name: str,
            key_id: str,
            line_no: int,
            rule: str,
            msg: str,
            exempt_map: dict[str, str],
        ) -> None:
            reason = exempt_map.get(rule, "")
            findings.append(
                Finding(
                    file=rel_path,
                    line=line_no,
                    declaration=decl_name,
                    keyword=keyword,
                    rule=rule,
                    message=msg,
                    ratchet_key=(key_id, rule),
                    exempt=bool(reason),
                    exempt_reason=reason,
                )
            )

        def check_signature(
            decl_name: str,
            key_id: str,
            line_no: int,
            sig: str,
            exempt_map: dict[str, str],
        ) -> None:
            if not allow_ennreal and _ENNREAL_RE.search(sig):
                record(
                    decl_name,
                    key_id,
                    line_no,
                    "ennreal-in-signature",
                    f"`{decl_name}` leaks `ENNReal`/`ℝ≥0∞` in a public Crypto signature "
                    "(use `ℝ≥0`, `Pr[...]`, or `Game.advantage`/`Game.succProbability`)",
                    exempt_map,
                )
            if has_raw_probcomp_eval_true(sig):
                record(
                    decl_name,
                    key_id,
                    line_no,
                    "raw-eval-true",
                    f"`{decl_name}` uses raw `ProbComp.eval ... true` in a public signature "
                    "(use `Pr[...]` or `Game.succProbability`)",
                    exempt_map,
                )
            if _STATET_LIFT_RE.search(sig):
                record(
                    decl_name,
                    key_id,
                    line_no,
                    "raw-statet-lift",
                    f"`{decl_name}` leaks `StateT.lift` in a public Crypto signature",
                    exempt_map,
                )

        check_signature(full_name, decl_key_id, cmd.line, signature, decl_exempt)

        if (
            not allow_advantage_def
            and keyword in ("def", "abbrev")
            and raw_name
            and (short_name == "advantage" or short_name.endswith("Advantage"))
        ):
            record(
                full_name,
                decl_key_id,
                cmd.line,
                "bespoke-advantage-def",
                f"bespoke advantage definition `{full_name}`; prefer canonical "
                "`Game.advantage` or `Experiment.advantage`",
                decl_exempt,
            )

        if keyword in ("structure", "class") and re.match(r"where\b", cmd.text[split:]):
            for fld in cer._fields(
                cmd.syntax, cmd.start + split + 5, cmd.end, full_name, frozenset()
            ):
                if comments:
                    fld_line_start = newlines[fld.line - 2] + 1 if fld.line >= 2 else 0
                    fk = fld_line_start - 1
                    while fk >= 0 and syntax[fk].isspace():
                        fk -= 1
                    prev_fld_line = line_of(fk) if fk >= 0 else 0
                    fld_end_line = fld.line + fld.signature.rstrip().count("\n")
                    fld_exempt = dict(decl_exempt)
                    fld_exempt.update(_decl_exemptions(comments, prev_fld_line, fld_end_line))
                else:
                    fld_exempt = decl_exempt
                check_signature(fld.name, fld.name, fld.line, fld.signature, fld_exempt)

    return findings


def check_ratchet(root: Path, base_ref: str) -> tuple[list[Finding], list[str], int]:
    """Return `(new_unexempt_findings, parse_errors, files_scanned)` relative to `base_ref`."""
    resolved_root = root.resolve()
    cmp_base = comparison_base(resolved_root, base_ref)
    changed = changed_crypto_files(resolved_root, cmp_base)
    new_findings: list[Finding] = []
    parse_errors: list[str] = []
    scanned = 0

    for cur_rel, base_rel in changed:
        cur_path = resolved_root / cur_rel
        if not cur_path.is_file() or cur_path.is_symlink():
            continue
        scanned += 1
        cur_text = cur_path.read_text(encoding="utf-8")
        try:
            cur_findings = scan_text(cur_rel, cur_text)
        except ValueError as err:
            parse_errors.append(f"{cur_rel}: cannot parse Lean syntax ({err})")
            continue
        active = [f for f in cur_findings if not f.exempt]
        if not active:
            continue

        base_keys: set[tuple[str, str]] = set()
        if base_rel is not None:
            shown = _git(resolved_root, "show", f"{cmp_base}:{base_rel}")
            if shown.returncode:
                sys.exit(f"git show {cmp_base}:{base_rel} failed: {shown.stderr.strip()}")
            try:
                base_findings = scan_text(base_rel, shown.stdout)
                base_keys = {f.ratchet_key for f in base_findings if not f.exempt}
            except ValueError:
                base_keys = set()

        for finding in active:
            if finding.ratchet_key not in base_keys:
                new_findings.append(finding)

    return new_findings, parse_errors, scanned


def scan_all(root: Path) -> tuple[list[Finding], list[str], int]:
    """Scan all `.lean` files under `CslibFrontier/Crypto/`."""
    resolved_root = root.resolve()
    base = resolved_root / CRYPTO_DIR
    if not base.is_dir():
        return [], [], 0
    findings: list[Finding] = []
    parse_errors: list[str] = []
    scanned = 0
    for path in sorted(base.rglob("*.lean")):
        if path.is_symlink():
            continue
        scanned += 1
        rel = path.relative_to(resolved_root).as_posix()
        try:
            findings.extend(scan_text(rel, path.read_text(encoding="utf-8")))
        except ValueError as err:
            parse_errors.append(f"{rel}: cannot parse Lean syntax ({err})")
    return findings, parse_errors, scanned


def build_json_payload(
    mode: str,
    findings: list[Finding],
    parse_errors: list[str],
    files_scanned: int,
) -> dict:
    active = [f for f in findings if not f.exempt]
    exempt = [f for f in findings if f.exempt]
    by_rule = Counter(f.rule for f in active)
    return {
        "schema_version": 1,
        "tool": "check_game_spelling",
        "mode": mode,
        "summary": {
            "files_scanned": files_scanned,
            "active_findings": len(active),
            "exempt_findings": len(exempt),
            "files_with_findings": len({f.file for f in active}),
            "parse_errors": len(parse_errors),
            "by_rule": dict(sorted(by_rule.items())),
            "ok": not active and not parse_errors,
        },
        "parse_errors": parse_errors,
        "findings": [
            {
                "file": f.file,
                "line": f.line,
                "declaration": f.declaration,
                "keyword": f.keyword,
                "rule": f.rule,
                "message": f.message,
                "exempt": f.exempt,
                "exempt_reason": f.exempt_reason,
            }
            for f in findings
        ],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default=None,
        help="ratchet mode: block new game-spelling leaks relative to REF (default: origin/main)",
    )
    mode.add_argument(
        "--all",
        action="store_true",
        help="audit all files under CslibFrontier/Crypto/ and fail on unexempted findings",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="report all current game-spelling findings under CslibFrontier/Crypto/ and exit 0",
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
        findings, parse_errors, scanned = scan_all(args.root)
    elif args.all:
        mode_name = "all"
        findings, parse_errors, scanned = scan_all(args.root)
    else:
        mode_name = "base"
        base_ref = args.base if args.base is not None else "origin/main"
        findings, parse_errors, scanned = check_ratchet(args.root, base_ref)

    active = [f for f in findings if not f.exempt]
    exempt = [f for f in findings if f.exempt]

    if args.json is not None:
        write_json(args.json, build_json_payload(mode_name, findings, parse_errors, scanned))

    if args.json != "-":
        if args.report:
            by_rule = Counter(f.rule for f in active)
            files_hit = len({f.file for f in active})
            breakdown = ", ".join(f"{k}: {by_rule[k]}" for k in sorted(by_rule))
            summary = (
                f"Game spelling report: {len(active)} active finding(s) across {files_hit} file(s) "
                f"({len(exempt)} exempt, {scanned} file(s) scanned)"
            )
            print(f"{summary} ({breakdown})." if breakdown else f"{summary}.")
            for err in parse_errors:
                print(f"WARNING: {err}", file=sys.stderr)
        elif parse_errors or active:
            for err in parse_errors:
                print(f"ERROR: {err}", file=sys.stderr)
            if active:
                print(
                    f"Game spelling check ({mode_name}) failed: {len(active)} finding(s) "
                    f"in public `CslibFrontier/Crypto/` signatures:",
                    file=sys.stderr,
                )
                for f in active:
                    print(f"  {f.file}:{f.line} [{f.rule}] {f.message}", file=sys.stderr)
                print(
                    "Use `ℝ≥0` / `Pr[...]` / `Game.succProbability` / `Game.advantage` in public "
                    "signatures, or document a bridge exemption with "
                    "`-- game-spelling: exempt (<reason>)`.",
                    file=sys.stderr,
                )
        else:
            print(
                f"Game spelling check ({mode_name}): passed "
                f"({scanned} file(s) checked, 0 new findings)."
            )

    if args.report:
        return 0
    return 1 if (active or parse_errors) else 0


if __name__ == "__main__":
    sys.exit(main())
