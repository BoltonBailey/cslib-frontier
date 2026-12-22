#!/usr/bin/env python3
"""Three narrow lints for the Lean files a change adds or modifies.

Usage: python3 scripts/check_changed_files.py [--base REF] [--no-build-check | --source-only]

Only new or changed files are checked, so an existing file is brought in line when it is next
touched. Changes are taken against the merge base of REF (default `origin/main`) and the working
tree, untracked files included; when there is no merge base, as in CI's shallow checkout, against
REF itself.

1. Module-doc names. In a changed module under `CslibFrontier/`, each backquoted name that heads a
   bullet of a "Main …" section of the module docstring (the names before the bullet's first
   colon) must name a declaration: one that some library or test module defines or refers to,
   matched exactly or as a suffix on a component boundary. Names of tactics, attributes
   and other syntax that the library declares (`syntax`, `macro`, `elab`,
   `declare_aesop_rule_sets`, `register_simp_attr`) also count, as do the upstream names in
   `UPSTREAM_SYNTAX`. Backquoted text that is not an identifier, such as notation or a pattern
   like `foo_*`, is not checked. Declarations come from the `.ilean` files of
   `lake build CslibFrontier CslibFrontierTests` (`lake build` and `lake test`); stale outputs are
   refused unless `--no-build-check` is given.
   This is a post-build audit; the default freshness probe invokes Lake and may materialize
   dependencies.
2. Test files. A new file under `CslibFrontierTests/` (or another test library in
   `TEST_DIRS`) must start with a `module` header (or carry a standalone
   `-- module: exempt (<reason>)` line comment for intentional internal, metaprogramming or axiom
   tests per `CONTRIBUTING.md`), carry a standalone `-- upstream: local-only (<reason>)` marker
   (such as `-- upstream: local-only (tests)`), and must not have examples where every one of them
   only restates a declaration (`example … := name`, `:= by exact/apply name`, `:= name x y` /
   `:= name _` applied solely to binder variables/wildcards, or syntactic `x = x := rfl`
   tautologies) without any concrete test, `#guard`/`run_cmd` check, or non-restatement theorem
   (CONTRIBUTING, review criterion 8). Legitimate API-signature checks alongside a concrete test,
   definitional-equality `rfl` checks (`LHS ≠ RHS`), and typeclass-synthesis checks
   (`inferInstance`) are accepted. Modified test files apply the same restatement check strictly
   to newly added `example` blocks in diff hunks so pre-existing tests are never flagged.
3. Section-level `@[expose]`. A new or changed library or test file fails when an
   `@[expose] … section` header has nothing to expose: no public defining command (or command that
   may generate one, `DEFINING_COMMANDS`) appears inside that section's scope, so the attribute
   changes no declaration and only suggests that bodies are exported. Write `public section`
   instead. Abbreviations, instances and structures count as definitions here, to stay
   conservative; `private` declarations, `meta import`, and bare identifier occurrences do not.

`--source-only` runs lints 2 and 3, which read only the changed sources, and skips lint 1;
`scripts/check.sh --quick` uses it.
"""

from __future__ import annotations

import argparse
import bisect
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from collections.abc import Iterable
from functools import cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
# The test library's source directory (`lakefile.toml`).
TEST_DIRS = ("CslibFrontierTests/",)
sys.path.insert(0, str(ROOT / "scripts"))
import lean_outputs as lo  # noqa: E402
from check_hygiene import extract_docstrings  # noqa: E402
from lean_source import (  # noqa: E402
    CHAR_LITERAL, CODEC_COMMANDS, ID_FIRST, ID_REST, NAME, PREFIX_CMD,
    command_starts, comment_spans, find_top_level_in, masks, split_scope_name,
)
from proof_lengths import signature_end  # noqa: E402
from upstream import upstream_markers  # noqa: E402

try:
    from scripts.ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402
except ModuleNotFoundError:
    _CI_DIR = str(Path(__file__).resolve().parent / "ci")
    if _CI_DIR not in sys.path:
        sys.path.insert(0, _CI_DIR)
    from select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402

# Tactic and attribute names from Lean and Mathlib that module docs may list.
UPSTREAM_SYNTAX = {"aesop", "decide", "fun_prop", "gcongr", "grind", "norm_num", "omega",
                   "positivity", "simp"}
# A `syntax`, `macro` or `elab` command whose syntax begins with an atom, such as
# `syntax (name := foo) "fo_simp" … : tactic`, `public macro "ppt" : tactic`, or
# `scoped macro "ppt" : tactic`.
_SYNTAX_PREFIX = r"^(?:@\[[^\]\n]*\][ \t]*)*(?:(?:public|private|scoped|local|meta)[ \t]+)*"
SYNTAX_ATOM = re.compile(
    _SYNTAX_PREFIX + r"(?:syntax|macro|elab)\b(?:\s*\([^()\n]*\))*\s*\"([^\"\n]+)\"", re.M)
RULE_SETS = re.compile(_SYNTAX_PREFIX + r"declare_aesop_rule_sets[ \t]*\[([^\]\n]*)\]", re.M)
SIMP_ATTR = re.compile(_SYNTAX_PREFIX + r"register_simp_attr[ \t]+(\S+)", re.M)

# Bodies that check the statement by evaluation, typeclass synthesis, or trivial proof.
EVALUATION = {
    "rfl", "Eq.refl", "Iff.rfl", "Iff.refl", "HEq.rfl", "HEq.refl", "le_rfl", "le_refl",
    "trivial", "True.intro", "inferInstance", "inferInstanceAs",
}


# --- Changed files ------------------------------------------------------------------------------

def git(root: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args], cwd=root, capture_output=True, text=True, encoding="utf-8"
    )


def comparison_base(root: Path, ref: str) -> str:
    """The merge base of `ref` and `HEAD`, or `ref` itself when there is none."""
    resolved = git(root, "rev-parse", "--verify", "--end-of-options", f"{ref}^{{commit}}")
    if resolved.returncode:
        sys.exit(f"cannot resolve the comparison base {ref}: {resolved.stderr.strip()}")
    base = git(root, "merge-base", resolved.stdout.strip(), "HEAD").stdout.strip()
    return base or resolved.stdout.strip()


def changed_lean_files(
    root: Path,
    cmp_base: str,
    directory: str | None = None,
) -> list[tuple[str, str | None]]:
    """Return sorted `(current_rel_path, base_rel_path_or_None)` pairs for added, modified,
    renamed, copied, or untracked `.lean` files relative to `cmp_base` (optionally scoped to
    `directory`)."""
    tail = ("--", directory) if directory is not None else ("--",)
    diff = git(root, "diff", "--no-ext-diff", "-M", "--name-status", "-z", cmp_base, *tail)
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

    untracked_args = ("ls-files", "--others", "--exclude-standard", "-z")
    if directory is not None:
        untracked_args = (*untracked_args, "--", directory)
    untracked = git(root, *untracked_args)
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if path.endswith(".lean"):
            entries.setdefault(path, None)
    return sorted(entries.items())


def changed_files(root: Path, ref: str) -> tuple[list[str], list[str]]:
    """The added and the modified files (repository-relative paths) between the merge base of
    `ref` and `HEAD`, or `ref` itself when there is none, and the working tree."""
    base = comparison_base(root, ref)
    diff = git(root, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, "--")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    added, modified = [], []
    for status, path in zip(fields[0::2], fields[1::2]):
        if status == "A":
            added.append(path)
        elif status in ("M", "T"):
            modified.append(path)
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "-z")
    added += [path for path in untracked.stdout.split("\0") if path]
    return sorted(added), sorted(modified)


# --- Module-doc names ---------------------------------------------------------------------------

MAIN_SECTION = re.compile(r"^##\s+Main\b", re.M)
BULLET = re.compile(r"^(\s*)[*-]\s+")
DOC_NAME = re.compile(r"@?[^\s`()\[\]{},;:]*[A-Za-z][^\s`()\[\]{},;:]*")


def doc_blocks(text: str) -> list[tuple[int, str]]:
    """Module docstrings with their offsets, excluding literals and ordinary comments."""
    return [(i, body) for i, body in extract_docstrings(text) if text[i - 3:i] == "/-!"]


def _bullet_code_spans(item: str) -> list[str]:
    """Return CommonMark code spans in `item` before its first unquoted `:` in linear/O(n log n)
    time, handling multi-backtick spans such as `` ``foo_bar`` ``."""
    n = len(item)
    runs_by_len: dict[int, list[int]] = defaultdict(list)
    k = 0
    while k < n:
        if item[k] == "`":
            start = k
            while k < n and item[k] == "`":
                k += 1
            runs_by_len[k - start].append(start)
        else:
            k += 1
    spans: list[str] = []
    i = 0
    while i < n:
        if item[i] == ":":
            break
        if item[i] == "`":
            start = i
            while i < n and item[i] == "`":
                i += 1
            ticks = i - start
            positions = runs_by_len[ticks]
            idx = bisect.bisect_right(positions, start)
            if idx < len(positions):
                close_pos = positions[idx]
                span = item[i:close_pos]
                if len(span) >= 2 and span[0] == " " and span[-1] == " " and span.strip(" "):
                    span = span[1:-1]
                spans.append(span)
                i = close_pos + ticks
        else:
            i += 1
    return spans


def listed_names(doc: str) -> list[str]:
    """Names listed in the "Main …" sections of a module docstring: the backquoted names before
    the first colon (outside backquotes) of each bullet."""
    names = []
    for section in re.split(r"^(?=#)", doc, flags=re.M):
        if not MAIN_SECTION.match(section):
            continue
        items: list[str | None] = []
        for line in section.splitlines()[1:]:
            if BULLET.match(line):
                items.append(BULLET.sub("", line, count=1))
            elif items and items[-1] is not None and line.startswith(" ") and line.strip():
                items[-1] += " " + line.strip()
            else:
                items.append(None)
        for item in filter(None, items):
            names += [token.lstrip("@.") for token in _bullet_code_spans(item)
                      if DOC_NAME.fullmatch(token)]
    return names


def syntax_names(text: str) -> set[str]:
    """Names of the tactics, attributes, rule sets and simp sets a source file declares."""
    # `code` masks comments while keeping `"atom"` literals; `masked` also masks string/char
    # literals so declarations embedded inside raw strings are ignored.
    code, masked = masks(text)
    names = {m.group(1).strip() for m in SYNTAX_ATOM.finditer(code) if masked[m.start()] != " "}
    for block in RULE_SETS.findall(masked):
        names |= {name.strip() for name in block.split(",")}
    names |= set(SIMP_ATTR.findall(masked))
    return names - {""}


def known_names(ileans: dict[str, dict] | Iterable[dict]) -> dict[str, set[str]]:
    """Every constant some module defines or refers to, without a private prefix, by its last
    component."""
    names: set[str] = set()
    values = ileans.values() if isinstance(ileans, dict) else ileans
    for ilean in values:
        names.update(ilean.get("decls", ()))
        names.update(name for name, _, _ in lo.constant_references(ilean))
    by_last: dict[str, set[str]] = defaultdict(set)
    for name in names:
        plain = re.sub(r"^_private\..*?\.0\.", "", name)
        by_last[plain.rsplit(".", 1)[-1]].add(plain)
    return by_last


def resolves(token: str, by_last: dict[str, set[str]]) -> bool:
    return any(name == token or name.endswith("." + token)
               for name in by_last.get(token.rsplit(".", 1)[-1], ()))


def listed_identifiers(text: str) -> list[str]:
    """The identifiers listed in the "Main …" sections of a source file's module docstrings."""
    return [token for _, doc in doc_blocks(text) for token in listed_names(doc)
            if NAME.fullmatch(token)]


def unresolved_doc_names(rel: str, text: str, by_last: dict[str, set[str]],
                         load_syntax) -> list[str]:
    errors = []
    mod_docs = doc_blocks(text)
    for token in dict.fromkeys(listed_identifiers(text)):
        if token in UPSTREAM_SYNTAX or resolves(token, by_last) or token in load_syntax():
            continue
        pat = re.compile(rf"(?<!`)(`+)(?!`) ?[@.]*{re.escape(token)} ?\1(?!`)")
        offset = next((start + m.start() for start, body in [*mod_docs, (0, text)]
                       if (m := pat.search(body))), 0)
        errors.append(f"{rel}:{text.count(chr(10), 0, offset) + 1}: `{token}` is listed in a "
                      "\"Main …\" section of the module docstring but names no declaration")
    return errors


def check_doc_names(root: Path, modules: list[str], load_ileans) -> list[str]:
    """Check the listed names of the given library source files (repository-relative paths)."""
    texts = {rel: (root / rel).read_text(encoding="utf-8") for rel in modules}
    if not any(map(listed_identifiers, texts.values())):
        return []
    by_last = known_names(load_ileans())

    @cache
    def load_syntax() -> set[str]:
        return {name for path in (root / "CslibFrontier").rglob("*.lean")
                for name in syntax_names(path.read_text(encoding="utf-8"))}

    return [error for rel, text in texts.items()
            for error in unresolved_doc_names(rel, text, by_last, load_syntax)]


# --- New test files -----------------------------------------------------------------------------

LOCAL_ONLY_MARKER = re.compile(r"local-only\s+\([^)]*\S[^)]*\)")
MODULE_EXEMPT_MARKER = re.compile(r"^--\s*module:\s*exempt\s+\((?P<reason>[^)]+)\)\s*$")
MODULE_HEADER_FALLBACK = re.compile(r"\A\s*module(?![\w'!?])")


def has_module_header(text: str) -> bool:
    """Whether a Lean source file starts with the `module` header keyword."""
    try:
        has_module, _ = parse_header_details_text(text, resolve_module_paths=False)
        return has_module
    except AmbiguousHeader:
        return bool(MODULE_HEADER_FALLBACK.search(masks(text)[1]))


def has_module_exempt_marker(text: str) -> bool:
    """Whether `text` carries a standalone `-- module: exempt (<reason>)` line comment with a
    non-empty reason (outside block comments and string literals)."""
    for start, end in comment_spans(text):
        line_start = text.rfind("\n", 0, start) + 1
        if text[line_start:start].strip():
            continue
        match = MODULE_EXEMPT_MARKER.fullmatch(text[start:end])
        if match and match.group("reason").strip():
            return True
    return False


_CONCRETE_CHECK_RE = re.compile(
    r"^[ \t]*(?:#guard(?:_msgs)?|run_(?:cmd|elab|meta))(?![\w'!?])", re.M
)
_DECL_PREFIX_HEAD = re.compile(
    r"(?:open(?:[ \t]+scoped)?|set_option|unset_option|attribute|universe|variable|"
    r"include|omit|#[A-Za-z_]\w*)(?![\w'!?])"
)
_DECL_PREFIX_SCAN = re.compile(
    r"(?P<open>[(\[{⟨⦃])|(?P<close>[)\]}⟩⦄])"
    r"|(?<![\w'!?«.`])(?P<in>in)(?![\w'!?»])"
    r"|(?<![\w'!?«.`])(?P<stop>example|theorem|lemma|def|abbrev|structure|class|"
    r"inductive|coinductive|instance|opaque|axiom|namespace|section|end|mutual)(?![\w'!?»])"
)
_DECL_MOD_RE = re.compile(
    r"(?:public|private|protected|noncomputable|unsafe|partial|nonrec|"
    r"scoped(?:\s*\[[^\]]*\])?|local|meta)(?![\w'!?])\s+"
)
_IDENT_RE = re.compile(rf"[{ID_FIRST}][{ID_REST}]*")
_PLAIN_ARG_RE = re.compile(rf"^(?:_|[{ID_FIRST}][{ID_REST}]*|«[^»\n]*»)$")
_HUNK_HEADER_RE = re.compile(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", re.M)
_BINDER_STOP_WORDS = frozenset({
    "fun", "let", "have", "by", "match", "with", "if", "then", "else", "do",
    "Type", "Prop", "Sort", "where", "in", "at", "as", "forall", "exists", "return",
})
# `(rel_kind, plain_max_arg_count, at_max_arg_count)` for reflexive proof heads.
_REFL_SPEC: dict[str, tuple[str, int, int]] = {
    "rfl": ("eq", 0, 2),
    "Eq.refl": ("eq", 1, 2),
    "HEq.rfl": ("heq", 0, 2),
    "HEq.refl": ("heq", 1, 2),
    "Iff.rfl": ("iff", 0, 1),
    "Iff.refl": ("iff", 1, 1),
    "le_rfl": ("le", 0, 3),
    "le_refl": ("le", 1, 3),
}


def _skip_ws(s: str, pos: int) -> int:
    n = len(s)
    while pos < n and s[pos].isspace():
        pos += 1
    return pos


def _skip_bracket_group(s: str, pos: int) -> int:
    """Advance past a bracket group starting at `pos` in linear time (stopping at EOF if unclosed)."""
    n = len(s)
    depth = 0
    while pos < n:
        ch = s[pos]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth -= 1
            if depth <= 0:
                return pos + 1
        pos += 1
    return n


def _decl_kind_and_offset(cmd: str) -> tuple[str | None, int]:
    """Return `(kind, offset)` for `example`, `theorem`, or `lemma` commands in masked `cmd`,
    skipping leading `@[...]` attributes, `open/set_option/... in` prefixes, and modifiers in
    strictly linear time."""
    n = len(cmd)
    pos = _skip_ws(cmd, 0)
    while pos < n:
        if cmd.startswith("@[", pos):
            pos = _skip_ws(cmd, _skip_bracket_group(cmd, pos + 1))
            continue
        if _DECL_PREFIX_HEAD.match(cmd, pos):
            depth = 0
            in_end: int | None = None
            for tok in _DECL_PREFIX_SCAN.finditer(cmd, pos):
                grp = tok.lastgroup
                if grp == "open":
                    depth += 1
                elif grp == "close":
                    depth = max(0, depth - 1)
                elif depth:
                    continue
                elif grp == "in":
                    in_end = tok.end()
                    break
                elif grp == "stop":
                    break
            if in_end is not None:
                pos = _skip_ws(cmd, in_end)
                continue
        break
    while m_mod := _DECL_MOD_RE.match(cmd, pos):
        pos = m_mod.end()
    m_kw = _IDENT_RE.match(cmd, pos)
    if m_kw and m_kw.group(0) in ("example", "theorem", "lemma"):
        return m_kw.group(0), pos
    return None, pos


def _collect_group_binders(s: str, start: int) -> tuple[set[str], int]:
    """Scan one bracketed binder group `(x y : T)`, `{x : T}`, `⦃x : T⦄`, or `[h : C]` starting
    at `start`, returning `(binder_names, end_pos)` in linear time."""
    n = len(s)
    opener = s[start]
    depth = 1
    j = start + 1
    colon = -1
    while j < n and depth > 0:
        ch = s[j]
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth -= 1
        elif ch == ":" and depth == 1 and colon == -1:
            colon = j
        j += 1
    end_inner = colon if colon != -1 else (j - 1 if depth == 0 else j)
    names: set[str] = set()
    if opener != "[" or colon != -1:
        for tok in _IDENT_RE.findall(s[start + 1 : end_inner]):
            if tok not in _BINDER_STOP_WORDS:
                names.add(tok)
    return names, j


def _sig_return_colon(sig: str) -> tuple[set[str], int]:
    """Parse header binder variable names before the top-level return-type `:` of `sig`,
    returning `(binder_vars, colon_pos)` (`colon_pos == -1` if none) in linear time."""
    n = len(sig)
    m_kw = _IDENT_RE.match(sig, 0)
    pos = m_kw.end() if m_kw else 0
    if m_kw and m_kw.group(0) in ("theorem", "lemma"):
        pos = _skip_ws(sig, pos)
        m_name = NAME.match(sig, pos)
        if m_name:
            pos = m_name.end()
    if sig.startswith(".{", pos):
        pos = _skip_bracket_group(sig, pos + 1)
    vars_: set[str] = set()
    while pos < n:
        ch = sig[pos]
        if ch.isspace():
            pos += 1
            continue
        if ch == ":":
            if pos + 1 < n and sig[pos + 1] == "=":
                return vars_, -1
            return vars_, pos
        if ch in "({[⦃":
            grp_vars, pos = _collect_group_binders(sig, pos)
            vars_ |= grp_vars
            continue
        m_id = _IDENT_RE.match(sig, pos)
        if m_id:
            tok = m_id.group(0)
            if tok not in _BINDER_STOP_WORDS:
                vars_.add(tok)
            pos = m_id.end()
        else:
            pos += 1
    return vars_, -1


def _extract_forall_binders(ret: str) -> tuple[set[str], int]:
    """Collect binder names from leading top-level `∀ ...,` / `forall ...,` quantifiers in `ret`
    and return `(vars, body_start_offset)` in strictly single-pass linear time."""
    n = len(ret)
    pos = 0
    vars_: set[str] = set()
    while pos < n:
        q_pos = _skip_ws(ret, pos)
        if q_pos >= n:
            break
        if ret[q_pos] == "∀":
            q_end = q_pos + 1
        elif ret.startswith("forall", q_pos) and (
            q_pos + 6 >= n or not _IDENT_RE.match(ret[q_pos + 6 : q_pos + 7])
        ):
            q_end = q_pos + 6
        else:
            break
        cur = _skip_ws(ret, q_end)
        q_vars: set[str] = set()
        found_comma = False
        while cur < n:
            ch = ret[cur]
            if ch.isspace():
                cur += 1
                continue
            if ch == ",":
                found_comma = True
                cur += 1
                break
            if ch in "({[⦃":
                grp_vars, cur = _collect_group_binders(ret, cur)
                q_vars |= grp_vars
                continue
            if ch == ":":
                # Typed bare quantifier `∀ x : T, ...`: skip type expression to depth-0 `,`.
                depth = 0
                cur += 1
                while cur < n:
                    c2 = ret[cur]
                    if c2 in "([{⟨⦃":
                        depth += 1
                    elif c2 in ")]}⟩⦄":
                        depth = max(0, depth - 1)
                    elif c2 == "," and depth == 0:
                        found_comma = True
                        cur += 1
                        break
                    cur += 1
                break
            m_id = _IDENT_RE.match(ret, cur)
            if m_id:
                tok = m_id.group(0)
                if tok not in _BINDER_STOP_WORDS:
                    q_vars.add(tok)
                cur = m_id.end()
                continue
            # Unexpected punctuation before `,`: stop scanning quantifiers linearly.
            return vars_, pos
        if not found_comma:
            return vars_, pos
        vars_ |= q_vars
        pos = cur
    return vars_, pos


def _split_top_rel_pos(expr: str, rel_kind: str) -> int | None:
    """Return the index of the first depth-0 relation (`=`, `≍`, `↔`, or `≤`) in `expr`."""
    n = len(expr)
    depth = 0
    for i, ch in enumerate(expr):
        if ch in "([{⟨⦃":
            depth += 1
        elif ch in ")]}⟩⦄":
            depth = max(0, depth - 1)
        elif depth == 0:
            if rel_kind == "eq" and ch == "=":
                if (i == 0 or expr[i - 1] not in ":!<>=≠≤≥") and (
                    i + 1 >= n or expr[i + 1] not in "=>"
                ):
                    return i
            elif rel_kind == "heq" and ch == "≍":
                return i
            elif rel_kind == "iff" and ch == "↔":
                return i
            elif rel_kind == "le" and ch == "≤":
                return i
    return None


def _normalize_code_outside_literals(syn: str, code: str) -> str:
    """Collapse runs of whitespace outside string/raw-string/char/guillemet literals (and strip
    outer whitespace) in O(n), using aligned `(syn, code)` from `masks` so literal contents stay
    exact."""
    n = len(code)
    out: list[str] = []
    pending_ws = False
    i = 0
    while i < n:
        ch = code[i]
        if syn[i] != ch:
            if pending_ws and out:
                out.append(" ")
            pending_ws = False
            if ch == '"':
                j = i + 1
                while j < n:
                    if code[j] == "\\" and j + 1 < n:
                        j += 2
                    elif code[j] == '"':
                        j += 1
                        break
                    else:
                        j += 1
            elif ch == "r":
                j = i + 1
                while j < n and code[j] == "#":
                    j += 1
                if j < n and code[j] == '"':
                    close = '"' + "#" * (j - i - 1)
                    end = code.find(close, j + 1)
                    j = n if end < 0 else end + len(close)
                else:
                    j = i + 1
            elif ch == "'":
                m_char = CHAR_LITERAL.match(code, i)
                j = m_char.end() if m_char else i + 1
            else:
                j = i + 1
            out.append(code[i:j])
            i = j
        elif ch == "«":
            if pending_ws and out:
                out.append(" ")
            pending_ws = False
            close = code.find("»", i + 1)
            j = n if close < 0 else close + 1
            out.append(code[i:j])
            i = j
        elif ch.isspace():
            pending_ws = True
            i += 1
        else:
            if pending_ws and out:
                out.append(" ")
            pending_ws = False
            j = i + 1
            while j < n and syn[j] == code[j] and code[j] != "«" and not code[j].isspace():
                j += 1
            out.append(code[i:j])
            i = j
    return "".join(out)


def _is_reflexive_tautology(sig_syn: str, sig_code: str, rel_kind: str) -> bool:
    """Whether `sig`'s return type has syntactically identical LHS and RHS (e.g. `x = x`),
    splitting on `sig_syn` (literals masked) and comparing `sig_code` with literal contents
    preserved verbatim."""
    _, colon = _sig_return_colon(sig_syn)
    if colon < 0:
        return False
    ret_syn = sig_syn[colon + 1 :]
    ret_code = sig_code[colon + 1 :]
    _, body_start = _extract_forall_binders(ret_syn)
    body_syn = ret_syn[body_start:]
    rel_pos = _split_top_rel_pos(body_syn, rel_kind)
    if rel_pos is None:
        return False
    body_code = ret_code[body_start:]
    lhs = _normalize_code_outside_literals(body_syn[:rel_pos], body_code[:rel_pos])
    rhs = _normalize_code_outside_literals(body_syn[rel_pos + 1 :], body_code[rel_pos + 1 :])
    return bool(lhs) and lhs == rhs


def _strip_fun_or_by_prefix(body: str) -> tuple[str, set[str], bool] | None:
    """Strip optional `fun ... =>` or `by [intro(s) ... ;/nl] (exact|apply|rfl)` prefix from
    `body` in linear time. Returns `(rest, intro_vars, is_by_rfl)` or `None` if `body` is a
    non-restatement tactic proof."""
    n = len(body)
    pos = _skip_ws(body, 0)
    intro_vars: set[str] = set()
    # 1. Term-mode `fun <binders> => ...` (possibly chained).
    while True:
        m = _IDENT_RE.match(body, pos)
        if not (m and m.group(0) == "fun"):
            break
        cur = _skip_ws(body, m.end())
        depth = 0
        arrow = -1
        while cur < n:
            ch = body[cur]
            if ch in "([{⟨⦃":
                depth += 1
            elif ch in ")]}⟩⦄":
                depth = max(0, depth - 1)
            elif depth == 0 and body.startswith("=>", cur):
                arrow = cur
                break
            cur += 1
        if arrow < 0:
            return None
        # Collect binder vars between `fun` and `=>`.
        p = _skip_ws(body, m.end())
        while p < arrow:
            if body[p] in "({[⦃":
                gv, p = _collect_group_binders(body, p)
                intro_vars |= gv
            elif body[p].isspace():
                p += 1
            else:
                mi = _IDENT_RE.match(body, p)
                if mi:
                    if mi.group(0) not in _BINDER_STOP_WORDS:
                        intro_vars.add(mi.group(0))
                    p = mi.end()
                else:
                    p += 1
        pos = _skip_ws(body, arrow + 2)
    # 2. Tactic-mode `by ...`.
    m = _IDENT_RE.match(body, pos)
    if m and m.group(0) == "by":
        cur = _skip_ws(body, m.end())
        m2 = _IDENT_RE.match(body, cur)
        if not m2:
            return None
        # Zero or more `intro`/`intros` steps separated by `;` or newline.
        while m2.group(0) in ("intro", "intros"):
            p = m2.end()
            sep = -1
            while p < n:
                if body[p] in ";\n":
                    sep = p
                    break
                p += 1
            if sep < 0:
                return None
            for tok in _IDENT_RE.findall(body[m2.end() : sep]):
                if tok not in _BINDER_STOP_WORDS:
                    intro_vars.add(tok)
            cur = _skip_ws(body, sep + 1)
            m2 = _IDENT_RE.match(body, cur)
            if not m2:
                return None
        tac = m2.group(0)
        if tac == "rfl":
            return ("rfl", intro_vars, True) if not body[m2.end() :].strip() else None
        if tac in ("exact", "apply"):
            return body[_skip_ws(body, m2.end()) :].strip(), intro_vars, False
        return None
    return body[pos:].strip(), intro_vars, False


def _is_restatement_parts(sig_syn: str, sig_code: str, body_code: str | None) -> bool:
    """Whether an `example`/`theorem`/`lemma` `(sig, body)` only restates a declaration or states
    a syntactic reflexive tautology (`x = x := rfl`), in linear time."""
    if body_code is None:
        return False
    parsed = _strip_fun_or_by_prefix(body_code)
    if parsed is None:
        return False
    rest, intro_vars, is_by_rfl = parsed
    if is_by_rfl:
        return any(
            _is_reflexive_tautology(sig_syn, sig_code, k) for k in ("eq", "heq", "iff", "le")
        )
    if not rest:
        return False
    head_start = 1 if rest.startswith("@") else 0
    m_head = NAME.match(rest, head_start)
    if not m_head:
        return False
    head = m_head.group(0)
    tail = rest[m_head.end() :].strip()
    args = tail.split() if tail else []
    if any(not _PLAIN_ARG_RE.fullmatch(arg) for arg in args):
        return False
    refl_spec = _REFL_SPEC.get(head)
    if refl_spec is not None:
        rel_kind, plain_max_arity, at_max_arity = refl_spec
        if len(args) <= (at_max_arity if head_start else plain_max_arity):
            return _is_reflexive_tautology(sig_syn, sig_code, rel_kind)
        return False
    if head in EVALUATION:
        return False
    if not args:
        return True
    sig_vars, colon = _sig_return_colon(sig_syn)
    forall_vars = _extract_forall_binders(sig_syn[colon + 1 :])[0] if colon >= 0 else set()
    binder_vars = sig_vars | forall_vars | intro_vars
    if not binder_vars:
        return False
    return all(arg == "_" or arg in binder_vars for arg in args)


def _iter_decl_commands(
    code: str, syntax: str
) -> list[tuple[str, int, int, str, str, str | None, str | None]]:
    """Return `(kind, decl_line, end_line, sig_syn, sig_code, body_syn, body_code)` for every
    `example`, `theorem`, and `lemma` command in comment/literal-masked `(code, syntax)`."""
    starts = command_starts(syntax)
    out: list[tuple[str, int, int, str, str, str | None, str | None]] = []
    # Compute line numbers monotonically in O(n) total instead of rescanning from 0.
    line_cursor = 0
    line_no = 1
    for start, end in zip(starts, starts[1:] + [len(syntax)]):
        cmd_syn = syntax[start:end]
        kind, decl_off = _decl_kind_and_offset(cmd_syn)
        if kind is None:
            continue
        cmd_code = code[start:end]
        abs_decl = start + decl_off
        line_no += syntax.count("\n", line_cursor, abs_decl)
        line_cursor = abs_decl
        decl_line = line_no
        cmd_rstrip = cmd_code.rstrip()
        end_line = decl_line + cmd_rstrip.count("\n", decl_off)
        sub_syn = cmd_syn[decl_off:]
        sub_code = cmd_code[decl_off:]
        try:
            stop, body_off = signature_end(sub_syn)
        except ValueError:
            out.append((kind, decl_line, end_line, sub_syn, sub_code, None, None))
            continue
        sig_syn = sub_syn[:stop]
        sig_code = sub_code[:stop]
        if sub_syn[stop:body_off] == ":=":
            body_syn: str | None = sub_syn[body_off:].strip()
            body_code: str | None = sub_code[body_off:].strip()
        else:
            body_syn = None
            body_code = None
        out.append((kind, decl_line, end_line, sig_syn, sig_code, body_syn, body_code))
    return out


def example_bodies(text: str) -> list[str | None]:
    """The body of each `example` in a source file, after its top-level `:=`, with comments
    and literals masked; `None` for an example written with `where` or equation clauses."""
    code, syntax = masks(text)
    return [body_syn for kind, _, _, _, _, body_syn, _ in _iter_decl_commands(code, syntax)
            if kind == "example"]


def restatement_only(text: str) -> bool:
    """Whether a test file has examples and every example only restates a declaration or states
    a reflexive tautology, with no `#guard`/`run_cmd` check or concrete theorem alongside."""
    code, syntax = masks(text)
    if _CONCRETE_CHECK_RE.search(syntax):
        return False
    examples: list[tuple[str, str, str | None]] = []
    for kind, _, _, sig_syn, sig_code, _, body_code in _iter_decl_commands(code, syntax):
        if kind == "example":
            examples.append((sig_syn, sig_code, body_code))
        elif not _is_restatement_parts(sig_syn, sig_code, body_code):
            return False
    return bool(examples) and all(
        _is_restatement_parts(sig_syn, sig_code, body_code)
        for sig_syn, sig_code, body_code in examples
    )


def _parse_git_hunks(diff_text: str) -> list[tuple[int, int, int, int]]:
    """Parse `(old_start, old_count, new_start, new_count)` 1-based hunks from `git diff -U0`."""
    hunks: list[tuple[int, int, int, int]] = []
    for m in _HUNK_HEADER_RE.finditer(diff_text):
        old_start = int(m.group(1))
        old_count = 1 if m.group(2) is None else int(m.group(2))
        new_start = int(m.group(3))
        new_count = 1 if m.group(4) is None else int(m.group(4))
        hunks.append((old_start, old_count, new_start, new_count))
    return hunks


def _example_key(sig_code: str, body_code: str | None) -> tuple[str, str | None]:
    return (" ".join(sig_code.split()), None if body_code is None else " ".join(body_code.split()))


def check_modified_tests(root: Path, modified: list[str], base: str) -> list[str]:
    """Check genuinely newly added `example` blocks in modified test files for restatement-only
    additions, without flagging in-place refactors/renames of pre-existing examples."""
    mod_tests = [rel for rel in modified if rel.startswith(TEST_DIRS) and rel.endswith(".lean")]
    if not mod_tests:
        return []
    errors: list[str] = []
    for rel in mod_tests:
        diff = git(root, "diff", "--no-ext-diff", "-U0", base, "--", rel)
        if diff.returncode != 0:
            continue
        all_hunks = _parse_git_hunks(diff.stdout)
        hunks = [h for h in all_hunks if h[3] > 0]
        if not hunks:
            continue
        old_hunks = [(old_start, old_count) for old_start, old_count, _, _ in all_hunks if old_count > 0]
        added_lines: set[int] = set()
        for _, _, new_start, new_count in hunks:
            added_lines.update(range(new_start, new_start + new_count))
        text = (root / rel).read_text(encoding="utf-8")
        try:
            code, syntax = masks(text)
        except ValueError:
            continue
        # If the diff added any `#guard` / `#guard_msgs` / `run_cmd` / `run_elab` / `run_meta`
        # check, the diff tests concrete behavior.
        added_concrete_cmd = False
        line_cursor, line_no = 0, 1
        for m in _CONCRETE_CHECK_RE.finditer(syntax):
            line_no += syntax.count("\n", line_cursor, m.start())
            line_cursor = m.start()
            if line_no in added_lines:
                added_concrete_cmd = True
                break
        if added_concrete_cmd:
            continue
        base_show = git(root, "show", f"{base}:{rel}")
        # Only credit base examples whose lines were ALL deleted/replaced by a single old hunk
        # (symmetric with head full-containment), so untouched or partially edited multiline
        # examples never enter `remaining_base_keys` or `base_restatement_spans`.
        remaining_base_keys: Counter[tuple[str, str | None]] = Counter()
        base_restatement_spans: list[tuple[int, int, tuple[str, str | None]]] = []
        if base_show.returncode == 0:
            try:
                base_code, base_syntax = masks(base_show.stdout)
            except ValueError:
                base_code, base_syntax = "", ""
            oi = 0
            for kind, b_decl, b_end, bsig_syn, bsig_code, _, bbody_code in _iter_decl_commands(
                base_code, base_syntax
            ):
                if kind != "example":
                    continue
                while oi < len(old_hunks) and old_hunks[oi][0] + old_hunks[oi][1] <= b_decl:
                    oi += 1
                if (
                    oi < len(old_hunks)
                    and old_hunks[oi][0] <= b_decl
                    and b_end < old_hunks[oi][0] + old_hunks[oi][1]
                ):
                    b_key = _example_key(bsig_code, bbody_code)
                    remaining_base_keys[b_key] += 1
                    if _is_restatement_parts(bsig_syn, bsig_code, bbody_code):
                        base_restatement_spans.append((b_decl, b_end, b_key))

        head_decls = _iter_decl_commands(code, syntax)
        # First pass (O(decls + hunks)): collect working-tree examples fully contained in a single
        # added hunk (skipping untouched and partially-edited examples symmetrically with base).
        hunk_examples: list[list[tuple[int, str, str, str | None]]] = [[] for _ in hunks]
        added_concrete_decl = False
        hi = 0
        for kind, decl_line, end_line, sig_syn, sig_code, _, body_code in head_decls:
            while hi < len(hunks) and hunks[hi][2] + hunks[hi][3] <= decl_line:
                hi += 1
            hunk_idx = (
                hi
                if hi < len(hunks)
                and hunks[hi][2] <= decl_line
                and end_line < hunks[hi][2] + hunks[hi][3]
                else -1
            )
            if kind == "example":
                if hunk_idx >= 0:
                    hunk_examples[hunk_idx].append((decl_line, sig_syn, sig_code, body_code))
            elif hunk_idx >= 0 and not _is_restatement_parts(sig_syn, sig_code, body_code):
                added_concrete_decl = True
        if added_concrete_decl:
            continue

        # Second pass (O(hunks + base_spans)): per hunk, conserve `remaining_base_keys` so each
        # fully-replaced base restatement can exempt at most one head restatement (via in-hunk
        # match, verbatim move, or in-place rename/refactor, never double-counted).
        net_new_restatement_lines: list[int] = []
        bi = 0
        for (old_start, old_count, _, _), exs in zip(hunks, hunk_examples):
            if not exs:
                continue
            local_replaced: Counter[tuple[str, str | None]] = Counter()
            if old_count > 0:
                old_end = old_start + old_count - 1
                while (
                    bi < len(base_restatement_spans) and base_restatement_spans[bi][1] < old_start
                ):
                    bi += 1
                bj = bi
                while (
                    bj < len(base_restatement_spans) and base_restatement_spans[bj][0] <= old_end
                ):
                    b_decl, b_end, b_key = base_restatement_spans[bj]
                    if (
                        old_start <= b_decl
                        and b_end <= old_end
                        and local_replaced[b_key] < remaining_base_keys[b_key]
                    ):
                        local_replaced[b_key] += 1
                    bj += 1
            local_budget = sum(local_replaced.values())
            unmatched_restatements: list[tuple[int, tuple[str, str | None]]] = []
            for decl_line, sig_syn, sig_code, body_code in exs:
                key = _example_key(sig_code, body_code)
                if not _is_restatement_parts(sig_syn, sig_code, body_code):
                    if remaining_base_keys[key] > 0:
                        remaining_base_keys[key] -= 1
                        continue
                    added_concrete_decl = True
                    break
                if local_replaced[key] > 0:
                    local_replaced[key] -= 1
                    local_budget -= 1
                    remaining_base_keys[key] -= 1
                else:
                    unmatched_restatements.append((decl_line, key))
            if added_concrete_decl:
                break
            fresh_restatements: list[int] = []
            for decl_line, key in unmatched_restatements:
                if remaining_base_keys[key] > 0:
                    remaining_base_keys[key] -= 1
                else:
                    fresh_restatements.append(decl_line)
            if len(fresh_restatements) > local_budget:
                net_new_restatement_lines.append(fresh_restatements[0])
            to_consume = min(len(fresh_restatements), local_budget)
            for b_key, cnt in local_replaced.items():
                if to_consume == 0:
                    break
                take = min(cnt, to_consume)
                remaining_base_keys[b_key] -= take
                to_consume -= take
        if added_concrete_decl or not net_new_restatement_lines:
            continue
        first_line = min(net_new_restatement_lines)
        errors.append(
            f"{rel}:{first_line}: newly added example(s) only restate a declaration or "
            "tautology; test a concrete instance instead: a small input, a run or a "
            "counterexample"
        )
    return errors


def check_new_tests(root: Path, added: list[str]) -> list[str]:
    errors: list[str] = []
    for rel in added:
        if not (rel.startswith(TEST_DIRS) and rel.endswith(".lean")):
            continue
        text = (root / rel).read_text(encoding="utf-8")
        if not has_module_header(text) and not has_module_exempt_marker(text):
            errors.append(
                f"{rel}: new test file must start with a `module` header "
                "(or carry a standalone `-- module: exempt (<reason>)` marker for intentional "
                "internal, metaprogramming or axiom tests; policy/build-and-files.md, File rules)"
            )
        markers = upstream_markers(text)
        if not markers:
            errors.append(
                f"{rel}: new test file is missing a standalone `-- upstream: local-only (<reason>)` "
                "marker; add `-- upstream: local-only (tests)` "
                "(policy/build-and-files.md, File rules)"
            )
        else:
            for status in markers:
                if not LOCAL_ONLY_MARKER.fullmatch(status):
                    errors.append(
                        f"{rel}: new test file has invalid `-- upstream: {status}` marker; "
                        "add `-- upstream: local-only (tests)` (or another `local-only (<reason>)`)"
                    )
        if restatement_only(text):
            errors.append(
                f"{rel}: every example only restates a declaration (`example … := name`); test a "
                "concrete instance instead: a small input, a run or a counterexample"
            )
    return errors


# --- Section-level `@[expose]` ------------------------------------------------------------------

_SCOPE_NAME = r"(?:[^ \t«\n]|«[^»\n]*»)+"
_EXPOSE_ATTR = re.compile(r"(?<![\w'!?])expose(?![\w'!?])")
_NAMESPACE_CMD = re.compile(rf"^namespace(?![\w'!?])[ \t]+({_SCOPE_NAME})")
_SECTION_CMD = re.compile(rf"^section(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_MUTUAL_CMD = re.compile(r"^mutual(?![\w'!?])")
_END_CMD = re.compile(rf"^end(?![\w'!?])(?:[ \t]+({_SCOPE_NAME}))?")
_RESERVED_PREFIX_CMD = re.compile(
    r"^(?:open(?:[ \t]+scoped)?|set_option|attribute|universe|variable)(?![\w'!?])")
_LEADING_IN = re.compile(r"^in(?![\w'!?»])")
_MODIFIER_HEAD = re.compile(
    r"^(public|private|protected|noncomputable|partial|unsafe|nonrec|scoped|local|meta)\b[ \t]*")
_CMD_HEAD = re.compile(r"^([#A-Za-z_][\w']*)")
_DERIVING_INSTANCE = re.compile(r"^deriving[ \t]+instance\b")

# Top-level (or `mutual`-level) non-private commands that declare, or may generate, a public
# definition (or derived instance) that could read an enclosing `@[expose]` section attribute.
DEFINING_COMMANDS = frozenset({
    "def", "abbrev", "instance", "opaque", "structure", "class", "inductive", "coinductive",
    "irreducible_def", "alias", "deriving",
    "notation", "local_notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "macro", "macro_rules", "syntax", "elab", "elab_rules",
    "initialize", "builtin_initialize", "simproc", "dsimproc",
    "register_option", "register_simp_attr", "register_label_attr",
    "initialize_simps_projections", "unif_hint", "seal", "unseal",
    "run_cmd", "run_elab", "run_meta", "#eval", "recall",
    *CODEC_COMMANDS,
    "mk_iff_of_inductive_prop",
})

# Reserved/command-only heads that cannot start a proof or term continuation line; used to break
# out of `decl_base_indent` when an indented command follows a `theorem`/`lemma`/etc.
_UNAMBIGUOUS_COMMAND_HEADS = frozenset({
    "namespace", "section", "mutual", "end",
    "theorem", "lemma", "example", "axiom",
    "def", "abbrev", "instance", "opaque", "structure", "class", "inductive", "coinductive",
    "irreducible_def", "notation", "local_notation", "infix", "infixl", "infixr",
    "macro", "macro_rules", "syntax", "elab", "elab_rules",
    "initialize", "builtin_initialize", "simproc", "dsimproc",
    "register_option", "register_simp_attr", "register_label_attr",
    "initialize_simps_projections", "unif_hint",
    "run_cmd", "run_elab", "run_meta", "#eval",
    *CODEC_COMMANDS,
    "mk_iff_of_inductive_prop",
})


def _consume_attr_block(s: str, pos: int, depth: int) -> tuple[int, int, bool]:
    """Advance from `pos` through a `@[...]` attribute block starting at bracket `depth >= 1`.
    Returns `(new_pos, new_depth, saw_expose)` where `saw_expose` is True if `expose` appeared
    at top-level attribute depth 1."""
    top_chunks: list[str] = []
    n = len(s)
    while pos < n and depth > 0:
        ch = s[pos]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                pos += 1
                break
        elif depth == 1:
            top_chunks.append(ch)
        pos += 1
    return pos, depth, bool(_EXPOSE_ATTR.search("".join(top_chunks)))


def _strip_command_header(
    line: str,
) -> tuple[set[str], str, bool, int, bool]:
    """Strip leading `@[...]` attributes (handling nested brackets), same-line
    `open/set_option/... in` prefixes, and declaration modifiers from a masked command line.
    Returns `(modifiers, remaining, saw_expose, unclosed_attr_depth, started_unclosed_prefix)`."""
    rest = line
    saw_expose = False
    while True:
        prev = rest
        while rest.startswith("@["):
            pos, depth, exp = _consume_attr_block(rest, 2, 1)
            saw_expose = saw_expose or exp
            if depth > 0:
                return set(), "", saw_expose, depth, False
            rest = rest[pos:].lstrip()
        while PREFIX_CMD.match(rest):
            in_span = find_top_level_in(rest)
            if in_span is None:
                return set(), "", saw_expose, 0, True
            rest = rest[in_span[1]:].lstrip()
        if rest == prev:
            break
    mods: set[str] = set()
    while m_mod := _MODIFIER_HEAD.match(rest):
        mods.add(m_mod.group(1))
        rest = rest[m_mod.end():]
    return mods, rest, saw_expose, 0, False


def _starts_unambiguous_command(stripped: str) -> bool:
    """Whether an indented masked line begins an unmistakable Lean command (never a proof or term
    continuation), so it should break out of an enclosing declaration's `decl_base_indent`."""
    if stripped.startswith("@["):
        return True
    _, rest, _, unclosed_attr, unclosed_prefix = _strip_command_header(stripped)
    if unclosed_attr:
        return True
    if unclosed_prefix:
        return bool(_RESERVED_PREFIX_CMD.match(stripped))
    if not rest:
        return False
    head_m = _CMD_HEAD.match(rest)
    if not head_m:
        return False
    head = head_m.group(1)
    return (
        head in _UNAMBIGUOUS_COMMAND_HEADS
        or head.startswith("declare_")
        or bool(_DERIVING_INSTANCE.match(rest))
    )


def noop_expose_sections(text: str) -> list[int]:
    """Line numbers of `@[expose] … section` headers whose own scope contains no public defining
    declaration for the attribute to expose. In Lean v4.36+ only public `def`-kind declarations
    (and commands/deriving handlers that generate one) read `@[expose]`: it never changes a
    `theorem`, `lemma`, `example`, `private` declaration, `meta import`, or declarations outside
    the section. Comments and string literals are ignored."""
    syntax = masks(text)[1]
    if "expose" not in syntax or "section" not in syntax:
        return []
    # Each stack item is `[is_expose, start_line, has_defining]`.
    stack: list[list[int | bool]] = []
    noop_lines: list[int] = []
    decl_base_indent: int | None = None
    attr_depth = 0
    pending_expose = False
    pending_expose_line = 0
    pending_in_indent: int | None = None

    for lineno, raw in enumerate(syntax.splitlines(), 1):
        stripped = raw.strip()
        if not stripped:
            continue
        indent = len(raw) - len(raw.lstrip())
        rest = stripped

        # 1. Continue a multiline `@[...` attribute block.
        if attr_depth > 0:
            pos, attr_depth, exp = _consume_attr_block(rest, 0, attr_depth)
            if exp:
                pending_expose = True
                pending_expose_line = lineno
            if attr_depth > 0:
                continue
            rest = rest[pos:].lstrip()
            if not rest:
                continue
        # 2. Continue a multiline `open`/`set_option`/`attribute`/`universe`/`variable`/`include`/
        #    `omit` prefix awaiting `in`, unless a new command starts or indentation drops back.
        elif pending_in_indent is not None:
            if indent <= pending_in_indent and not _LEADING_IN.match(rest):
                pending_in_indent = None
            else:
                in_span = find_top_level_in(rest)
                if in_span is not None:
                    pending_in_indent = None
                    rest = rest[in_span[1]:].lstrip()
                    if not rest:
                        continue
                elif _starts_unambiguous_command(rest):
                    pending_in_indent = None
                else:
                    continue

        # 3. Skip proof/term continuation lines indented deeper than their declaration, except
        #    when the line itself starts an unmistakable nested/indented Lean command.
        if decl_base_indent is not None:
            if indent > decl_base_indent and not _starts_unambiguous_command(rest):
                continue
            decl_base_indent = None

        mods, rest, saw_expose, unclosed_attr, started_prefix = _strip_command_header(rest)
        if saw_expose:
            pending_expose = True
            pending_expose_line = lineno
        if unclosed_attr:
            attr_depth = unclosed_attr
            continue
        if started_prefix:
            pending_expose = False
            pending_in_indent = indent
            continue
        if not rest:
            continue

        # 4. Dispatch scope commands after header stripping so `open ... in mutual`,
        #    `open ... in @[expose] public section`, and multiline `@[...]` headers work.
        if m := _SECTION_CMD.match(rest):
            is_expose = pending_expose
            start_line = pending_expose_line if is_expose else lineno
            pending_expose = False
            parts = split_scope_name(m.group(1)) if m.group(1) else [""]
            for idx, _ in enumerate(parts):
                stack.append([is_expose and idx == 0, start_line, False])
            continue
        if m := _NAMESPACE_CMD.match(rest):
            pending_expose = False
            for _ in split_scope_name(m.group(1)):
                stack.append([False, lineno, False])
            continue
        if _MUTUAL_CMD.match(rest):
            pending_expose = False
            stack.append([False, lineno, False])
            continue
        if m := _END_CMD.match(rest):
            pending_expose = False
            count = len(split_scope_name(m.group(1))) if m.group(1) else 1
            for _ in range(count):
                if stack:
                    is_expose, start_line, has_def = stack.pop()
                    if is_expose and not has_def:
                        noop_lines.append(int(start_line))
            continue

        pending_expose = False
        head_m = _CMD_HEAD.match(rest)
        if not head_m:
            continue
        head = head_m.group(1)
        is_defining = head in DEFINING_COMMANDS or head.startswith("declare_")
        if is_defining and "private" not in mods:
            for entry in stack:
                if entry[0]:
                    entry[2] = True
        if is_defining or head in ("theorem", "lemma", "example", "axiom", "where"):
            decl_base_indent = indent

    while stack:
        is_expose, start_line, has_def = stack.pop()
        if is_expose and not has_def:
            noop_lines.append(int(start_line))
    return sorted(noop_lines)


def check_expose_sections(root: Path, changed: list[str]) -> list[str]:
    return [f"{rel}:{line}: this `@[expose]` section has no definition to expose; write `public "
            "section` (CONTRIBUTING.md, Public surface under the module system)"
            for rel in changed if rel.endswith(".lean")
            and rel.startswith(("CslibFrontier/", *TEST_DIRS))
            for line in noop_expose_sections((root / rel).read_text(encoding="utf-8"))]


# --- Driver -------------------------------------------------------------------------------------

def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="origin/main",
                        help="comparison ref; changes are taken from its merge base with HEAD")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--no-build-check", action="store_true",
                         help="do not check that the build outputs are current")
    outputs.add_argument("--source-only", action="store_true",
                         help="skip the module-doc name lint, which reads build outputs")
    args = parser.parse_args(argv)
    added, modified = changed_files(root, args.base)
    modules = [rel for rel in added + modified
               if rel.startswith("CslibFrontier/") and rel.endswith(".lean")]

    def load_ileans() -> Iterable[dict]:
        lo.check_outputs(lo.DEFAULT_BUILD_DIR, args.no_build_check)
        return (ilean for _, ilean in lo.iter_ileans(lo.DEFAULT_BUILD_DIR))

    base = comparison_base(root, args.base)
    errors = (
        check_new_tests(root, added)
        + check_modified_tests(root, modified, base)
        + check_expose_sections(root, added + modified)
    )
    if args.source_only:
        print("Skipped the module-doc name lint (--source-only); the full check and CI run it.")
    else:
        errors += check_doc_names(root, sorted(modules), load_ileans)
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    if errors:
        return 1
    scope = "source " if args.source_only else ""
    print(f"Changed-file {scope}lints passed ({len(modules)} changed library module(s), "
          f"{sum(rel.startswith(TEST_DIRS) and rel.endswith('.lean') for rel in added)} "
          "new test file(s)).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
