#!/usr/bin/env python3
"""Diff-based ratchet keeping new exported declarations under `Cslib.*` or `Turing.*` (#14813).

Usage:
    python3 -B scripts/check_root_namespaces.py [--base REF | --report] [--root DIR]

Per `policy/build-and-files.md` (File rules, rule 1), exported named declarations under
`CslibFrontier/**/*.lean` belong in `Cslib.*` (including `Cslib.ForMathlib.*` for
Mathlib-candidate declarations) or `Turing.*` (for multi-tape machine modules). Files whose
header `-- upstream:` marker starts with `submitted`, `vendored`, or `merged` are exempt so
copies of in-flight upstream PRs preserve their original declaration names (rule 5).

In `--base REF` mode (default `origin/main`), the script computes the merge base of `REF` and
`HEAD` (falling back to `REF` in shallow checkouts without a merge base), collects the union of
outside-`{Cslib, Turing}` exported named FQNs across the base versions of all modified, deleted,
and renamed-from `CslibFrontier/**/*.lean` files, and fails (exit 1) for any outside FQN in the
current versions of added, modified, or renamed-to non-exempt files that was not in that union.
Comparing against the union across the changed set lets file renames and module splits move
existing declarations without false positives and avoids a large checked-in baseline file.

In `--report` mode, the script scans all non-exempt `CslibFrontier/**/*.lean` files, prints the
total number of exported declarations outside `Cslib.*`/`Turing.*`, the affected file count, and
the top root namespaces, and exits 0.

Sources only: no Lean installation or build outputs are required.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
import multiprocessing
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
_SCRIPTS = str(ROOT / "scripts")
if _SCRIPTS not in sys.path:
    sys.path.insert(0, _SCRIPTS)

from check_changed_files import comparison_base, git  # noqa: E402
from lean_source import (  # noqa: E402
    CODEC_COMMANDS, CODEC_HEAD, NAME, codec_names, comment_spans, masks, split_scope_name, strip_in_prefixes,
)
from upstream import consume_marker_span  # noqa: E402

LIB_PREFIX = "CslibFrontier/"
ALLOWED_PREFIXES = ("Cslib.", "Turing.")
EXEMPT_MARKER_RE = re.compile(r"^(?:submitted|vendored|merged)(?![\w-])")
MODULE_HEADER_RE = re.compile(r"\A\s*module(?![\w'!?])")

_MODIFIER_RE = re.compile(
    r"(?:(scoped)(?:[ \t]*\[[^\]]*\])?|"
    r"(private|protected|public|noncomputable|partial|unsafe|nonrec|local|meta))"
    r"(?![\w'!?])(?:[ \t]+|$)"
)
_SCOPE_NAME_RE = re.compile(r"(?:[^ \t«\n]|«[^»\n]*»)+")
_SCOPE_KW_RE = re.compile(r"^(namespace|section|mutual|end)(?![\w'!?])(?:[ \t]+(.*))?$")
_DECL_KW_RE = re.compile(
    r"^(class[ \t]+inductive|theorem|lemma|def|abbrev|instance|axiom|opaque|"
    rf"irreducible_def|structure|class|inductive|coinductive|alias|{CODEC_HEAD})(?![\w'!?])"
    r"(?:[ \t]+(.*))?$"
)
_BODY_KW_RE = re.compile(
    r"^(?:example|syntax|macro_rules|macro|elab_rules|elab|run_cmd|run_elab|run_meta|"
    r"builtin_initialize|initialize|notation|infixl|infixr|infix|prefix|postfix)(?![\w'!?])"
)
_ALIAS_SEP_RE = re.compile(r":=|←|<-")
_PRIORITY_HEAD_RE = re.compile(r"^\([ \t]*priority(?![\w'!?])")
_TO_ADDITIVE_RE = re.compile(r"(?:^|,)\s*to_additive\??(?![\w'!?])")
_EXISTING_RE = re.compile(r"existing(?![\w'!?])")
_REPORT_TOP = 20


@dataclass(frozen=True, slots=True)
class _Scope:
    label: str
    is_ns: bool
    public: bool


def is_allowed_fqn(fqn: str) -> bool:
    """Return whether `fqn` lies under an allowed root namespace (`Cslib.*` or `Turing.*`)."""
    return fqn.startswith(ALLOWED_PREFIXES)


def is_exempt_source(text: str, code: str | None = None) -> bool:
    """Return whether the file's header `-- upstream:` marker exempts it from the ratchet."""
    if "upstream:" not in text:
        return False
    spans = comment_spans(text, code)
    for idx in range(len(spans)):
        consumed = consume_marker_span(text, spans, idx)
        if consumed is not None:
            return bool(EXEMPT_MARKER_RE.match(consumed[0]))
    return False


def _skip_parens(text: str, pos: int) -> int:
    """Advance past a balanced `(...)` group starting at `pos` (or to `len(text)` if unclosed)."""
    depth = 0
    for i in range(pos, len(text)):
        ch = text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth == 0:
                return i + 1
    return len(text)


def _scan_brackets(text: str, pos: int, depth: int) -> tuple[int, int]:
    """Scan `text[pos:]` tracking `[` / `]` depth; return `(index_of_close_or_len, new_depth)`."""
    for i in range(pos, len(text)):
        ch = text[i]
        if ch == "[":
            depth += 1
        elif ch == "]":
            depth -= 1
            if depth == 0:
                return i, 0
    return len(text), depth


def _extract_to_additive_names(attr_body: str) -> list[str]:
    """Return explicit new declaration names from `to_additive` inside a masked `@[...]` body."""
    if "to_additive" not in attr_body:
        return []
    names: list[str] = []
    n = len(attr_body)
    for match in _TO_ADDITIVE_RE.finditer(attr_body):
        pos = match.end()
        while pos < n and attr_body[pos].isspace():
            pos += 1
        while pos < n and attr_body[pos] == "(":
            pos = _skip_parens(attr_body, pos)
            while pos < n and attr_body[pos].isspace():
                pos += 1
        if _EXISTING_RE.match(attr_body, pos):
            continue
        ident = NAME.match(attr_body, pos)
        if ident and ident.group(0) != "_":
            names.append(ident.group(0))
    return names


def _parse_modifiers(text: str) -> tuple[set[str], str]:
    """Strip leading Lean command modifiers, returning `(modifier_names, remainder)`."""
    mods: set[str] = set()
    pos = 0
    while match := _MODIFIER_RE.match(text, pos):
        mods.add(match.group(1) or match.group(2))
        pos = match.end()
    return mods, text[pos:]


def _qualify(ns_prefix: str, name: str) -> str:
    """Resolve a declared name against the active namespace, honoring `_root_.`."""
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{ns_prefix}.{name}" if ns_prefix else name


def _decl_names(kind: str, rest: str) -> list[str]:
    """Extract the explicit declaration name(s) following `kind`."""
    rest = rest.lstrip()
    if not rest:
        return []
    if kind == "alias":
        lhs = _ALIAS_SEP_RE.split(rest, 1)[0]
        return [m.group(0) for m in NAME.finditer(lhs) if m.group(0) != "_"]
    if kind == "instance" and _PRIORITY_HEAD_RE.match(rest):
        rest = rest[_skip_parens(rest, 0):].lstrip()
    match = NAME.match(rest)
    if not match:
        return []
    name = match.group(0)
    return [] if name in ("_", "where") else [name]


def _scope_public(outer: bool, modifiers: set[str]) -> bool:
    if "private" in modifiers:
        return False
    return outer or "public" in modifiers


def exported_declarations(text: str, *, _syntax: str | None = None) -> list[tuple[str, int]]:
    """Return `(fqn, line)` for every exported named declaration in Lean source `text`."""
    syntax = masks(text)[1] if _syntax is None else _syntax
    is_module = bool(MODULE_HEADER_RE.match(syntax))
    scopes: list[_Scope] = [_Scope("", False, not is_module)]
    found: list[tuple[str, int]] = []

    body_indent: int | None = None
    pending_attrs: list[tuple[int, str]] = []
    pending_mods: set[str] = set()
    pending_decl: tuple[str, bool, str, int, list[tuple[int, str]]] | None = None

    attr_depth = 0
    attr_buf: list[str] = []
    attr_line = 0
    attr_indent = 0

    def emit_decl(
        kind: str,
        rest: str,
        exported: bool,
        ns_prefix: str,
        line_no: int,
        add_attrs: list[tuple[int, str]],
    ) -> None:
        if not exported:
            return
        for a_line, add_name in add_attrs:
            found.append((_qualify(ns_prefix, add_name), a_line))
        names = (codec_names(kind, rest, lines, line_no) if kind in CODEC_COMMANDS
                 else _decl_names(kind, rest))
        for raw_name in names:
            found.append((_qualify(ns_prefix, raw_name), line_no))

    lines = syntax.splitlines()
    for lineno, raw_line in enumerate(lines, 1):
        if attr_depth > 0:
            close_idx, attr_depth = _scan_brackets(raw_line, 0, attr_depth)
            attr_buf.append(raw_line[:close_idx])
            if attr_depth > 0:
                attr_buf.append("\n")
                continue
            for add_name in _extract_to_additive_names("".join(attr_buf)):
                pending_attrs.append((attr_line, add_name))
            attr_buf.clear()
            rest = raw_line[close_idx + 1:].strip()
            if not rest:
                continue
            indent = attr_indent
        else:
            stripped = raw_line.strip()
            if not stripped:
                continue
            indent = len(raw_line) - len(raw_line.lstrip())
            if pending_decl is not None:
                kind, exported, ns_prefix, d_line, add_attrs = pending_decl
                pending_decl = None
                emit_decl(kind, stripped, exported, ns_prefix, d_line, add_attrs)
                continue
            if body_indent is not None:
                if indent > body_indent:
                    continue
                if indent == body_indent and (
                    stripped.startswith("|") or stripped == "where" or stripped.startswith("where ")
                ):
                    continue
                body_indent = None
            rest = stripped

        # Strip chained same-line `... in` command prefixes and `@[...]` attribute blocks.
        while rest:
            after_in = strip_in_prefixes(rest)
            if after_in != rest:
                rest = after_in
                continue
            if rest.startswith("@["):
                close_idx, depth = _scan_brackets(rest, 2, 1)
                if depth > 0:
                    attr_depth = depth
                    attr_buf = [rest[2:], "\n"]
                    attr_line = lineno
                    attr_indent = indent
                    rest = ""
                    break
                for add_name in _extract_to_additive_names(rest[2:close_idx]):
                    pending_attrs.append((lineno, add_name))
                rest = rest[close_idx + 1:].lstrip()
                continue
            break

        if not rest:
            continue

        mods, tail = _parse_modifiers(rest)
        if mods and not tail:
            pending_mods |= mods
            continue
        modifiers = pending_mods | mods
        pending_mods.clear()

        if scope_match := _SCOPE_KW_RE.match(tail):
            pending_attrs.clear()
            kw = scope_match.group(1)
            arg = (scope_match.group(2) or "").strip()
            name_match = _SCOPE_NAME_RE.match(arg) if arg else None
            label = name_match.group(0) if name_match else ""
            if kw == "namespace" and label:
                pub = _scope_public(scopes[-1].public, modifiers)
                for part in split_scope_name(label):
                    scopes.append(_Scope(part, True, pub))
            elif kw == "section":
                pub = _scope_public(scopes[-1].public, modifiers)
                parts = split_scope_name(label) if label else [""]
                for part in parts:
                    scopes.append(_Scope(part, False, pub))
            elif kw == "mutual":
                scopes.append(_Scope("", False, _scope_public(scopes[-1].public, modifiers)))
            elif kw == "end":
                if not label:
                    if len(scopes) > 1:
                        scopes.pop()
                else:
                    parts = split_scope_name(label)
                    count = len(parts)
                    if count and len(scopes) - 1 >= count and [
                        s.label for s in scopes[-count:]
                    ] == parts:
                        del scopes[-count:]
                    elif len(scopes) > 1:
                        scopes.pop()
            continue

        if decl_match := _DECL_KW_RE.match(tail):
            kind = " ".join(decl_match.group(1).split())
            after = (decl_match.group(2) or "").strip()
            # Encoders and decoders generate public names by default, even in a
            # module's private scope. `port_equiv` passes modifiers to a regular def.
            public = scopes[-1].public or (kind in CODEC_COMMANDS and kind != "port_equiv")
            exported = _scope_public(public, modifiers)
            ns_prefix = ".".join(s.label for s in scopes if s.is_ns)
            add_attrs = pending_attrs.copy()
            pending_attrs.clear()
            body_indent = indent
            if not after and kind not in CODEC_COMMANDS:
                pending_decl = (kind, exported, ns_prefix, lineno, add_attrs)
            else:
                emit_decl(kind, after, exported, ns_prefix, lineno, add_attrs)
            continue

        if _BODY_KW_RE.match(tail):
            body_indent = indent
        pending_attrs.clear()

    return found


def outside_declarations(text: str, *, respect_exempt: bool = True) -> list[tuple[str, int]]:
    """Return `(fqn, line)` for exported declarations outside `Cslib.*` and `Turing.*`."""
    code, syntax = masks(text)
    if respect_exempt and is_exempt_source(text, code):
        return []
    return [
        (fqn, line)
        for fqn, line in exported_declarations(text, _syntax=syntax)
        if not is_allowed_fqn(fqn)
    ]


def _is_library_lean(path: str) -> bool:
    return path.startswith(LIB_PREFIX) and path.endswith(".lean")


def changed_library_files(root: Path, base: str) -> tuple[list[str], list[str]]:
    """Return `(base_paths, current_paths)` of changed `CslibFrontier/**/*.lean` files vs `base`.

    With `--no-renames`, a rename appears as a deletion of the old path (in `base_paths`) and an
    addition of the new path (in `current_paths`), and a module split puts the modified/deleted
    source in `base_paths` and every new/modified destination in `current_paths`.
    """
    diff = git(root, "diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, "--",
               "CslibFrontier")
    if diff.returncode:
        sys.exit(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    base_paths: set[str] = set()
    current_paths: set[str] = set()
    for status, path in zip(fields[0::2], fields[1::2]):
        if not _is_library_lean(path):
            continue
        if status == "U":
            sys.exit(f"unresolved merge conflict in {path}")
        if status in ("M", "D", "T"):
            base_paths.add(path)
        if status in ("A", "M", "T"):
            current_paths.add(path)
    untracked = git(root, "ls-files", "--others", "--exclude-standard", "-z", "--", "CslibFrontier")
    if untracked.returncode:
        sys.exit(f"git ls-files failed: {untracked.stderr.strip()}")
    for path in untracked.stdout.split("\0"):
        if _is_library_lean(path):
            current_paths.add(path)
    return sorted(base_paths), sorted(current_paths)


def _git_show(root: Path, rev: str, rel: str) -> str:
    result = subprocess.run(
        ["git", "show", f"{rev}:{rel}"],
        cwd=root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if result.returncode:
        sys.exit(f"git show {rev}:{rel} failed: {result.stderr.strip()}")
    return result.stdout


def check_against_base(root: Path, ref: str) -> tuple[list[tuple[str, int, str]], int]:
    """Return `(violations, checked_file_count)` for newly introduced outside-root FQNs."""
    base = comparison_base(root, ref)
    base_paths, current_paths = changed_library_files(root, base)
    if not current_paths:
        return [], 0

    base_fqns: set[str] = set()
    for rel in base_paths:
        try:
            decls = outside_declarations(_git_show(root, base, rel), respect_exempt=False)
        except ValueError as error:
            sys.exit(f"{rel} (at {base[:12]}): {error}")
        base_fqns.update(fqn for fqn, _ in decls)

    violations: list[tuple[str, int, str]] = []
    for rel in current_paths:
        path = root / rel
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        try:
            decls = outside_declarations(text, respect_exempt=True)
        except ValueError as error:
            sys.exit(f"{rel}: {error}")
        for fqn, line in decls:
            if fqn not in base_fqns:
                violations.append((rel, line, fqn))
    return violations, len(current_paths)


def _scan_report_file(path_str: str) -> tuple[bool, list[str]]:
    """Return `(is_exempt, outside_fqns)` for one file path."""
    text = Path(path_str).read_text(encoding="utf-8", errors="replace")
    try:
        code, syntax = masks(text)
    except ValueError as error:
        raise ValueError(f"{path_str}: {error}") from error
    if is_exempt_source(text, code):
        return True, []
    return False, [
        fqn for fqn, _ in exported_declarations(text, _syntax=syntax) if not is_allowed_fqn(fqn)
    ]


def report_all(root: Path) -> str:
    """Scan `CslibFrontier/**/*.lean` and format a summary of outside-root declarations."""
    lib_dir = root / "CslibFrontier"
    files = sorted(str(p) for p in lib_dir.rglob("*.lean") if p.is_file()) if lib_dir.is_dir() else []
    results: list[tuple[bool, list[str]]] | None = None
    workers = min(8, max(1, os.cpu_count() or 1))
    if workers > 1 and len(files) >= 256 and sys.platform.startswith("linux"):
        try:
            ctx = multiprocessing.get_context("fork")
            with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
                results = list(pool.map(_scan_report_file, files, chunksize=64))
        except (OSError, PermissionError, RuntimeError):
            results = None
    if results is None:
        results = [_scan_report_file(p) for p in files]

    roots: Counter[str] = Counter()
    total = 0
    affected_files = 0
    exempt_files = 0
    for exempt, fqns in results:
        if exempt:
            exempt_files += 1
            continue
        if fqns:
            affected_files += 1
            total += len(fqns)
            for fqn in fqns:
                parts = split_scope_name(fqn)
                roots[parts[0] if len(parts) > 1 else "<root>"] += 1

    lines = [
        f"check_root_namespaces: {total} exported declaration(s) outside Cslib.*/Turing.* "
        f"in {affected_files} of {len(files) - exempt_files} non-exempt file(s) "
        f"({exempt_files} exempt upstream-copy file(s) skipped)."
    ]
    if roots:
        lines.append(f"Top root namespaces ({min(_REPORT_TOP, len(roots))} of {len(roots)}):")
        for ns, count in sorted(roots.items(), key=lambda item: (-item[1], item[0]))[:_REPORT_TOP]:
            lines.append(f"  {count:6d}  {ns}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--base",
        default="origin/main",
        metavar="REF",
        help="reject new outside-root declarations vs the merge base of REF (default: origin/main)",
    )
    mode.add_argument(
        "--report",
        action="store_true",
        help="scan all CslibFrontier/**/*.lean files, print summary counts, and exit 0",
    )
    parser.add_argument(
        "--root",
        type=Path,
        default=ROOT,
        metavar="DIR",
        help="repository root directory (default: this checkout)",
    )
    args = parser.parse_args(argv)
    root = args.root.resolve()

    if args.report:
        try:
            print(report_all(root))
        except ValueError as error:
            sys.exit(str(error))
        return 0

    violations, checked = check_against_base(root, args.base)
    if violations:
        for rel, line, fqn in violations:
            print(
                f"{rel}:{line}: {fqn} is exported outside Cslib.*/Turing.*; "
                f"place Mathlib-candidate declarations under Cslib.ForMathlib.{fqn} "
                "(not Cslib.<Ns>, to avoid linter.ambiguousOpen) or make file-local helpers private",
                file=sys.stderr,
            )
        return 1
    print(
        f"check_root_namespaces: 0 new exported declarations outside Cslib.*/Turing.* "
        f"({checked} changed library module(s) checked)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
