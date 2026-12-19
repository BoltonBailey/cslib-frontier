#!/usr/bin/env python3
"""Thin CLI wrapper around compiled Lean-native `.lake/build/bin/frontier_lint`.

Usage:
  python3 scripts/frontier_lint.py tactics [--base REF] [--github] [--all | --report]
      [--limit N] [--summary-file PATH] [--lib-dir PATH] [--root PATH]
  python3 scripts/frontier_lint.py dead-code [--base REF] [--pure-imports] [--github]
      [--all | --report] [--whole-file] [--limit N] [--baseline PATH]
      [--summary-file PATH] [--lib-dir PATH] [--root PATH]
  python3 scripts/frontier_lint.py projections [--base REF | --all | --report | --list [PREFIX]]
      [--update-baseline [--allow-increase]] [--baseline PATH] [--lib-dir PATH] [--root PATH]

Computes changed files / line spans via `git diff`, invokes the compiled `frontier_lint` binary
(falling back to `lake exe frontier_lint`), applies ratchet baselines / base-diff filtering, and
renders summaries and GitHub annotations.
Advisory modes (`tactics`, `dead-code --pure-imports`, `projections --report`) always exit 0;
`projections --list` fails closed (exits 1) on missing/corrupt build outputs, and blocking
`dead-code` and `projections` exit 1 on missing/corrupt outputs or newly introduced/regressing debt.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_changed_files as ccf  # noqa: E402
from parallel_defs import module_of  # noqa: E402
import proof_lengths as pl  # noqa: E402
from github_actions import escape_github  # noqa: E402
try:
    from ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402
except ModuleNotFoundError:
    from scripts.ci.select_guide import AmbiguousHeader, parse_header_details_text  # noqa: E402

TACTICS_TITLE = "Tactic adoption and hygiene notice"
PURE_IMPORTS_TITLE = "Unused private and pure-lemma imports"
DEFAULT_LIMIT = 20
CHECKED_ROOTS = ("CslibFrontier/", "CslibFrontierTests/")
IMPORT_ALL_SCAN_ROOTS = (
    "CslibFrontier",
    "CslibFrontierTests",
    "CslibFrontierResults",
    "guide",
    "scripts",
    "tools",
)
DEFAULT_DEAD_CODE_BASELINE = ROOT / "scripts/dead_code_baseline.json"
DEFAULT_PROJECTIONS_BASELINE = ROOT / "scripts/projection_chains_baseline.json"
PROJECTION_RULE = "CONTRIBUTING.md, Named components instead of positional projections"
PROJECTION_UPDATE_CMD = "python3 scripts/frontier_lint.py projections --update-baseline"
_HUNK_RE = re.compile(r"^@@ -\d+(?:,\d+)? \+(\d+)(?:,(\d+))? @@")
_LET_CHAIN_RE = re.compile(r"^([^\s.]+)\.(1|2) \(via let [^\s]+ := …\.(1|2)\)$")
_DOTTED_CHAIN_RE = re.compile(r"^(?:\.[12]){2,}$")
_OPEN_B, _CLOSE_B = "([{⟨⦃", ")]}⟩⦄"
_TACTIC_KW_RE = re.compile(r"(?<![\w'.!?])(by|decreasing_by|termination_by)(?![\w'!?])")
_PROJ_TOK_RE = re.compile(
    r"(?P<PFX>(?<![\w'.])(?:_root_\.)?(?:Prod|PProd|Sigma|PSigma)\.(?:fst|snd)(?![\w'!?]))"
    r"|(?P<PIPE>\|\>|<\|)"
    r"|(?P<DOT>\.(?:1|2|fst|snd)(?![\w'!?]))"
    r"|(?P<FIELD>\.[\w'\u2070-\u209f]+)"
    r"|(?P<OPEN>[(\[{⟨⦃])"
    r"|(?P<CLOSE>[)\]}⟩⦄])"
    r"|(?P<WORD>[\w'\u2070-\u209f]+)"
    r"|(?P<DOTARG>·)"
    r"|(?P<OP>:=|[^\s\w'\u2070-\u209f()\[\]{}⟨⟩⦃⦄.·])"
)
_EXPR_KWS = frozenset({
    "if", "then", "else", "match", "with", "where", "do", "let", "have",
    "fun", "in", "by", "forall", "exists", "show", "from", "return",
})
_CLAUSE_BREAKS = frozenset({",", ";", "=", "∧", "∨", "↔", "→", ":="})
_DECL_BOUND_RE = re.compile(
    r"^(\s*)(?:@\[|end\b|section\b|namespace\b|private\b|public\b|protected\b|noncomputable\b|"
    r"unsafe\b|partial\b|meta\b|local\b|scoped\b|theorem\b|lemma\b|def\b|abbrev\b|opaque\b|"
    r"axiom\b|structure\b|class\b|inductive\b|coinductive\b|instance\b|example\b|variable\b|"
    r"attribute\b|set_option\b|open\b|#)"
)
_DECL_HEAD_MODS = (
    r"^(\s*)(?:(?:@\[[^\]]*\]|public|protected|private|noncomputable|unsafe|partial|meta|local|scoped)\s+)*"
)
_GIT_C_ESCAPES = {
    "a": 7, "b": 8, "t": 9, "n": 10, "v": 11, "f": 12, "r": 13, '"': 34, "\\": 92,
}
_IMPORT_ALL_GIT_GREP_RE = r"(^|[^[:alnum:]_'!?])import([[:space:]]+all([[:space:]]|«|$|--|/-)|[[:space:]]*($|--|/-))"


@dataclass(frozen=True)
class Finding:
    rule: str
    path: str
    line: int
    message: str
    name: str = ""

    @property
    def key(self) -> str:
        return f"{self.rule}:{self.name}"

    def format_line(self) -> str:
        return f"{self.path}:{self.line}: {self.message}"


def _parse_diff_dst_path(raw: str) -> str | None:
    """Parse the destination path after `+++ ` in a `--dst-prefix=b/` diff header."""
    raw = raw.removesuffix("\r")
    if raw.startswith('"'):
        buf = bytearray()
        i, n = 1, len(raw)
        while i < n:
            ch = raw[i]
            if ch == '"':
                break
            if ch == "\\" and i + 1 < n:
                nxt = raw[i + 1]
                if nxt in _GIT_C_ESCAPES:
                    buf.append(_GIT_C_ESCAPES[nxt])
                    i += 2
                    continue
                if i + 3 < n and all(c in "01234567" for c in raw[i + 1 : i + 4]):
                    buf.append(int(raw[i + 1 : i + 4], 8))
                    i += 4
                    continue
            buf.extend(ch.encode("utf-8"))
            i += 1
        path = buf.decode("utf-8", errors="surrogateescape")
    else:
        path = raw.split("\t", 1)[0]
    if path == "/dev/null":
        return None
    return path[2:] if path.startswith("b/") else path


def parse_added_diff(diff: str) -> dict[str, list[tuple[int, int]]]:
    """Parse `git diff -U0 --src-prefix=a/ --dst-prefix=b/` into added/modified 1-based spans."""
    by_file: dict[str, list[tuple[int, int]]] = {}
    current: str | None = None
    in_header = False
    for line in diff.split("\n"):
        if line.startswith("diff --git "):
            current = None
            in_header = True
            continue
        if in_header:
            if line.startswith("+++ "):
                raw_dst = line[4:].removesuffix("\r")
                current = _parse_diff_dst_path(raw_dst)
                in_header = False
            elif line.startswith("@@ "):
                in_header = False
            continue
        if current is not None and line.startswith("@@ "):
            m = _HUNK_RE.match(line)
            if m:
                start = int(m.group(1))
                count = 1 if m.group(2) is None else int(m.group(2))
                if count > 0:
                    by_file.setdefault(current, []).append((start, start + count - 1))
    return by_file


def changed_tactic_ranges(root: Path, base_ref: str) -> tuple[dict[str, list[tuple[int, int]] | None], bool]:
    """Return `({rel_path: spans_or_None}, had_changed_files)` for `CslibFrontier/**/*.lean`."""
    added, modified = ccf.changed_files(root, base_ref)
    added_lean = {p for p in added if p.startswith("CslibFrontier/") and p.endswith(".lean")}
    mod_lean = [
        p for p in modified
        if p.startswith("CslibFrontier/") and p.endswith(".lean") and p not in added_lean
    ]
    had_changed = bool(added_lean or mod_lean)
    out: dict[str, list[tuple[int, int]] | None] = {p: None for p in sorted(added_lean)}
    if mod_lean:
        base = ccf.comparison_base(root, base_ref)
        diff = ccf.git(
            root, "-c", "core.quotePath=false", "diff",
            "--no-ext-diff", "--no-renames", "--no-color",
            "--src-prefix=a/", "--dst-prefix=b/", "--diff-filter=MT", "-U0",
            base, "--", *mod_lean,
        )
        if diff.returncode:
            raise RuntimeError(f"git diff failed: {diff.stderr.strip()}")
        parsed = parse_added_diff(diff.stdout)
        for p in sorted(mod_lean):
            spans = parsed.get(p)
            if spans:
                out[p] = spans
    return out, had_changed


def format_stdin(ranges: dict[str, list[tuple[int, int]] | None]) -> str:
    lines: list[str] = []
    for rel, spans in sorted(ranges.items()):
        mod = module_of(rel)
        if spans is None:
            lines.append(f"{mod}\t*")
        else:
            spec = ",".join(f"{a}-{b}" for a, b in spans)
            lines.append(f"{mod}\t{spec}")
    return "\n".join(lines) + ("\n" if lines else "")


def format_markdown(
    findings: list[Finding],
    files_scanned: int,
    limit: int,
    *,
    report_mode: bool = False,
    incomplete: list[str] = (),
) -> str:
    head = f"### {TACTICS_TITLE} (advisory)\n\n"
    lines: list[str] = []
    if not findings:
        if files_scanned == 0 and incomplete:
            lines.append(head + "No `CslibFrontier/` files were completely scanned.\n")
        else:
            lines.append(
                head + f"No tactic-adoption or hygiene findings across {files_scanned} file(s) scanned.\n"
            )
    else:
        counts = Counter(f.rule for f in findings)
        summary_parts = [f"`{r}`: {n}" for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
        shown = findings[:limit] if limit > 0 else []
        more = f" Showing first {limit}." if 0 < limit < len(findings) else ""
        lines.append(
            head + f"{len(findings)} advisory finding(s) across {files_scanned} file(s) scanned "
            + f"({', '.join(summary_parts)}).{more}\n"
        )
        if report_mode:
            lines += ["| Rule | Count |", "|---|---|"]
            for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0])):
                lines.append(f"| `{r}` | {n} |")
            lines.append("")
        for f in shown:
            lines.append(f"- `{f.rule}` ({f.path}:{f.line}): {f.message}")
    if incomplete:
        lines += ["", f"**Incomplete coverage ({len(incomplete)} file(s) not fully scanned):**"]
        for msg in (incomplete[:limit] if limit > 0 else incomplete):
            lines.append(f"- {msg}")
    return "\n".join(lines).rstrip("\n") + "\n"


def format_annotations(findings: list[Finding], limit: int, *, incomplete: list[str] = ()) -> list[str]:
    if limit <= 0:
        return []
    out = [
        f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
        f"title={escape_github(f'Tactic adoption ({f.rule})', prop=True)}::"
        f"{escape_github(f.message)}"
        for f in findings[:limit]
    ]
    for msg in incomplete[:limit]:
        out.append(
            f"::warning title={escape_github('Tactic adoption (incomplete coverage)', prop=True)}::"
            f"{escape_github(msg)}"
        )
    return out


def publish(report: str, *, github: bool, summary_paths: list[Path]) -> None:
    print(report, end="")
    seen: set[Path] = set()
    targets = list(summary_paths)
    if github and os.environ.get("GITHUB_STEP_SUMMARY"):
        targets.append(Path(os.environ["GITHUB_STEP_SUMMARY"]))
    for path in targets:
        resolved = path.resolve()
        if resolved in seen:
            continue
        seen.add(resolved)
        prefix = "\n" if path.is_file() and path.stat().st_size > 0 else ""
        with path.open("a", encoding="utf-8") as fh:
            fh.write(prefix + report)


def resolve_binary(root: Path) -> list[str]:
    bases = (root,) if root.resolve() == ROOT.resolve() else (root, ROOT)
    for base in bases:
        binary = base / ".lake/build/bin/frontier_lint"
        if binary.is_file() and os.access(binary, os.X_OK):
            src = base / "scripts/FrontierLint.lean"
            if src.is_file() and binary.stat().st_mtime < src.stat().st_mtime:
                return ["lake", "exe", "frontier_lint"]
            return [str(binary)]
    return ["lake", "exe", "frontier_lint"]


def run_binary(
    root: Path, subcmd: str, lib_dir: Path, *, scan_all: bool, stdin_text: str, extra_args: list[str] = ()
) -> list[dict]:
    args = [subcmd, "--lib-dir", str(lib_dir), "--src-dir", str(root)]
    if scan_all:
        args.append("--all")
    args.extend(extra_args)
    cmd = [*resolve_binary(root), *args]
    run_cwd = root if (root / "lean-toolchain").is_file() else ROOT
    proc = subprocess.run(cmd, cwd=run_cwd, input=stdin_text, capture_output=True, text=True)
    if proc.returncode == 2 and cmd[0] != "lake":
        cmd = ["lake", "exe", "frontier_lint", *args]
        proc = subprocess.run(cmd, cwd=run_cwd, input=stdin_text, capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"frontier_lint {subcmd} failed (exit {proc.returncode}): {proc.stderr.strip()[-1000:]}")
    return [json.loads(line) for line in proc.stdout.splitlines() if line.startswith("{")]


def run_tactics(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir or (root / ".lake/build/lib/lean")).resolve()
    summary_paths = [args.summary_file] if args.summary_file is not None else []
    scan_all = args.all or args.report
    if not scan_all:
        ranges, had_changed = changed_tactic_ranges(root, args.base)
        if not ranges:
            msg = (
                f"### {TACTICS_TITLE} (advisory)\n\n"
                + ("No added or modified lines in `CslibFrontier/` to scan.\n"
                   if had_changed else "No `CslibFrontier/` file added or modified.\n")
            )
            publish(msg, github=args.github, summary_paths=summary_paths)
            return 0
        stdin_text = format_stdin(ranges)
    else:
        stdin_text = ""

    if not lib_dir.is_dir():
        msg = f"### {TACTICS_TITLE} (advisory)\n\n{TACTICS_TITLE} skipped: no build outputs in `{lib_dir}`; run `lake build` first.\n"
        publish(msg, github=args.github, summary_paths=summary_paths)
        return 0

    rows = run_binary(root, "tactics", lib_dir, scan_all=scan_all, stdin_text=stdin_text)
    stats = next((r for r in rows if r.get("summary")), None)
    if stats is None:
        raise RuntimeError("frontier_lint returned no summary row")
    findings = [
        Finding(r["rule"], r["path"], int(r["line"]), r["message"])
        for r in rows if "rule" in r
    ]
    findings.sort(key=lambda f: (f.path, f.line, f.rule))
    incomplete = [f"{m}: missing `.olean` output" for m in stats.get("missing", [])] + list(
        stats.get("incomplete", [])
    )
    report = format_markdown(
        findings, int(stats.get("scanned", 0)), args.limit,
        report_mode=args.report, incomplete=incomplete,
    )
    publish(report, github=args.github, summary_paths=summary_paths)
    if args.github:
        for ann in format_annotations(findings, args.limit, incomplete=incomplete):
            print(ann)
    return 0


def find_import_all_targets(root: Path, *, git_ref: str | None = None) -> set[str]:
    """Return module names imported via uncommented `import all` anywhere in `root` (or at `git_ref`)."""
    targets: set[str] = set()

    def _scan_text(text: str) -> None:
        if "import" not in text or "all" not in text:
            return
        for cand in (text, text.replace("\t", " ")) if "\t" in text else (text,):
            try:
                _, imps = parse_header_details_text(cand, resolve_module_paths=False)
                targets.update(imp.module for imp in imps if imp.is_all)
                return
            except AmbiguousHeader:
                continue

    if git_ref is not None:
        rels: set[str] = set()
        ls = ccf.git(root, "ls-tree", "-z", git_ref)
        if ls.returncode == 0:
            for entry in ls.stdout.split("\0"):
                if "\t" in entry:
                    meta, name = entry.split("\t", 1)
                    if meta.split(" ", 1)[0] in ("100644", "100755") and name.endswith(".lean"):
                        rels.add(name)
        grep = ccf.git(
            root, "grep", "-l", "-I", "-z", "-E", _IMPORT_ALL_GIT_GREP_RE, git_ref, "--",
            *[f"{top}/*.lean" for top in IMPORT_ALL_SCAN_ROOTS],
        )
        if grep.returncode in (0, 1):
            prefix = f"{git_ref}:"
            rels.update(item.removeprefix(prefix) for item in grep.stdout.split("\0") if item)
        for rel in sorted(rels):
            show = ccf.git(root, "show", f"{git_ref}:{rel}")
            if show.returncode == 0:
                _scan_text(show.stdout)
        return targets

    paths: set[Path] = {
        p for p in root.iterdir() if p.is_file() and not p.is_symlink() and p.suffix == ".lean"
    }
    existing_roots = [top for top in IMPORT_ALL_SCAN_ROOTS if (root / top).is_dir()]
    used_git = False
    if existing_roots and (root / ".git").exists():
        grep = ccf.git(
            root, "grep", "-l", "-I", "-z", "-E", _IMPORT_ALL_GIT_GREP_RE, "--",
            *[f"{top}/*.lean" for top in existing_roots],
        )
        if grep.returncode in (0, 1):
            used_git = True
            paths.update(root / rel for rel in grep.stdout.split("\0") if rel)
            untracked = ccf.git(root, "ls-files", "--others", "--exclude-standard", "-z", "--", *existing_roots)
            if untracked.returncode == 0:
                paths.update(root / rel for rel in untracked.stdout.split("\0") if rel.endswith(".lean"))
    if existing_roots and not used_git:
        for top in existing_roots:
            for dp, dns, fns in os.walk(root / top):
                dns[:] = [d for d in dns if d != ".lake"]
                paths.update(Path(dp) / fn for fn in fns if fn.endswith(".lean"))
    for p in paths:
        if p.is_file():
            _scan_text(p.read_text(encoding="utf-8", errors="replace"))
    return targets


def _git_name_status(root: Path, base_ref: str) -> tuple[str, list[str], dict[str, str], list[str]]:
    """Return `(base_sha, added, modified_or_renamed_map, deleted)` including untracked files."""
    base = ccf.comparison_base(root, base_ref)
    diff = ccf.git(root, "diff", "--no-ext-diff", "-M", "--name-status", "-z", base, "--")
    if diff.returncode:
        raise RuntimeError(f"git diff failed: {diff.stderr.strip()}")
    fields = diff.stdout.split("\0")
    added: list[str] = []
    modified: dict[str, str] = {}
    deleted: list[str] = []
    i, n = 0, len(fields)
    while i < n and fields[i]:
        status = fields[i]
        if status.startswith(("R", "C")):
            if i + 2 >= n:
                break
            old_p, new_p = fields[i + 1], fields[i + 2]
            i += 3
            if status.startswith("R"):
                modified[new_p] = old_p
                deleted.append(old_p)
            else:
                added.append(new_p)
        else:
            if i + 1 >= n:
                break
            p = fields[i + 1]
            i += 2
            if status == "A":
                added.append(p)
            elif status in ("M", "T"):
                modified[p] = p
            elif status == "D":
                deleted.append(p)
    for p in ccf.git(root, "ls-files", "--others", "--exclude-standard", "-z").stdout.split("\0"):
        if p and p not in modified:
            added.append(p)
    return base, added, modified, deleted


def changed_dead_code_files(root: Path, base_ref: str) -> tuple[str, list[str], dict[str, str]]:
    """Return `(base_sha, added_lean, modified_map)` under `CHECKED_ROOTS` with rename detection."""
    base, added, modified, _ = _git_name_status(root, base_ref)
    added_lean = sorted(
        p for p in (set(added) - set(modified)) if p.endswith(".lean") and p.startswith(CHECKED_ROOTS)
    )
    mod_lean = {
        new_p: old_p for new_p, old_p in modified.items()
        if new_p.endswith(".lean") and new_p.startswith(CHECKED_ROOTS)
    }
    return base, added_lean, mod_lean


def load_dead_code_baseline(path: Path | None) -> dict[str, list[str]]:
    if path is None or not path.is_file():
        return {}
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict):
        raise ValueError(f"malformed dead-code baseline {path}: expected JSON object")
    out: dict[str, list[str]] = {}
    for k, v in raw.items():
        if not isinstance(k, str) or not isinstance(v, list) or not all(isinstance(x, str) for x in v):
            raise ValueError(f"malformed dead-code baseline entry for {k!r}")
        out[k] = list(v)
    return out


def check_baseline_ratchet(
    root: Path, base_sha: str, rel_baseline: str, current: dict[str, list[str]]
) -> list[str]:
    """Fail if `rel_baseline` increased any `(path, key)` count relative to `base_sha`."""
    res = ccf.git(root, "show", f"{base_sha}:{rel_baseline}")
    if res.returncode != 0:
        return []
    raw = json.loads(res.stdout)
    if not isinstance(raw, dict):
        return []
    base_map = {str(p): Counter(str(k) for k in ks) for p, ks in raw.items() if isinstance(ks, list)}
    errors: list[str] = []
    for p, ks in sorted(current.items()):
        cur_c = Counter(ks)
        old_c = base_map.get(p, Counter())
        for k, n in sorted(cur_c.items()):
            if n > old_c[k]:
                errors.append(
                    f"{rel_baseline}: ratchet violation for `{p}` `{k}` ({old_c[k]} -> {n}; baseline may only shrink)"
                )
    return errors


def _parse_single_file_diff(diff: str) -> tuple[set[int], list[tuple[int, list[str]]], list[str]]:
    """Extract `(added_lines, hunks_with_deleted, all_deleted_lines)` from `git diff -U0` of one file."""
    added: set[int] = set()
    hunks: list[tuple[int, list[str]]] = []
    deleted: list[str] = []
    cur_anchor: int | None = None
    cur_del: list[str] = []
    for line in diff.splitlines():
        if line.startswith("@@ "):
            if cur_anchor is not None:
                hunks.append((cur_anchor, cur_del))
            m = _HUNK_RE.match(line)
            if m:
                start = int(m.group(1))
                count = 1 if m.group(2) is None else int(m.group(2))
                cur_anchor = start
                cur_del = []
                for ln in range(start, start + count):
                    added.add(ln)
            else:
                cur_anchor = None
                cur_del = []
        elif line.startswith("-") and not line.startswith("--- "):
            body = line[1:]
            deleted.append(body)
            if cur_anchor is not None:
                cur_del.append(body)
    if cur_anchor is not None:
        hunks.append((cur_anchor, cur_del))
    return added, hunks, deleted


def _header_imports_and_dups(text: str) -> tuple[bool, list[tuple[bool, bool, bool, str]], Counter[str]]:
    """Parse header imports via `select_guide` and return `(is_mod, imports, duplicate_keys)`."""
    for cand in (text, text.replace("\t", " ")) if "\t" in text else (text,):
        try:
            is_mod, imps = parse_header_details_text(cand, resolve_module_paths=False)
            tuples = [(imp.is_public if is_mod else False, imp.is_meta, imp.is_all, imp.module) for imp in imps]
            by_pm: dict[tuple[str, bool], list[tuple[int, bool, bool]]] = defaultdict(list)
            for idx, (ep, em, ea, mod) in enumerate(tuples):
                by_pm[(mod, em)].append((idx, ep, ea))
            dups: Counter[str] = Counter()
            for (mod, _), entries in by_pm.items():
                if len(entries) < 2:
                    continue
                subsumed: set[int] = set()
                for idx, ep, ea in entries:
                    if any(
                        oidx != idx and oep >= ep and oea >= ea and (oep, oea) != (ep, ea)
                        for oidx, oep, oea in entries
                    ):
                        subsumed.add(idx)
                        dups[mod] += 1
                seen: set[tuple[bool, bool]] = set()
                for idx, ep, ea in entries:
                    if idx in subsumed:
                        continue
                    if (ep, ea) in seen:
                        dups[mod] += 1
                    else:
                        seen.add((ep, ea))
            return is_mod, tuples, dups
        except AmbiguousHeader:
            continue
    return False, [], Counter()


def classify_dead_code_findings(
    root: Path,
    base: str,
    findings: list[Finding],
    added_set: set[str],
    modified_map: dict[str, str],
    baseline: dict[str, list[str]],
    *,
    pure_imports: bool,
    whole_file: bool,
) -> tuple[list[Finding], list[Finding]]:
    """Split dead-code findings into `(new_findings, preexisting_findings)`."""
    if whole_file or not findings:
        return list(findings), []
    by_path: dict[str, list[Finding]] = defaultdict(list)
    for f in findings:
        by_path[f.path].append(f)

    # Check if any modified file with an orphaned private lost `import all` exemption since `base`.
    base_ia: set[str] | None = None
    if not pure_imports and any(
        f.rule == "private" and f.path in modified_map and f.path not in added_set for f in findings
    ):
        base_ia = find_import_all_targets(root, git_ref=base)

    new_fs: list[Finding] = []
    pre_fs: list[Finding] = []
    for rel, path_fs in sorted(by_path.items()):
        if rel in added_set or rel not in modified_map:
            new_fs.extend(path_fs)
            continue
        old_rel = modified_map[rel]
        base_show = ccf.git(root, "show", f"{base}:{old_rel}")
        if base_show.returncode != 0:
            new_fs.extend(path_fs)
            continue
        base_text = base_show.stdout
        if old_rel == rel:
            diff_res = ccf.git(root, "diff", "--no-ext-diff", "--no-renames", "-U0", base, "--", rel)
        else:
            diff_res = ccf.git(root, "diff", "--no-ext-diff", "-M", "-U0", base, "--", old_rel, rel)
        added_lines, hunks, deleted_lines = _parse_single_file_diff(diff_res.stdout if diff_res.returncode == 0 else "")
        deleted_blob = "\n".join(deleted_lines)
        deleted_body = [
            ln for ln in deleted_lines
            if ln.strip() and not ln.lstrip().startswith(("--", "import ", "public import ", "meta import ", "public meta import "))
        ]
        _, base_imps, base_dups = _header_imports_and_dups(base_text)
        base_priv_mods = {mod for ep, em, ea, mod in base_imps if not ep and not em and not ea}
        base_pub_mods = {mod for ep, em, ea, mod in base_imps if ep and not em and not ea}
        rem_baseline = Counter(baseline.get(old_rel, ()))
        lost_import_all = base_ia is not None and module_of(old_rel) in base_ia

        for f in path_fs:
            if f.rule == "duplicate_import":
                if base_dups[f.name] > 0:
                    base_dups[f.name] -= 1
                    pre_fs.append(f)
                else:
                    new_fs.append(f)
            elif f.rule == "private":
                leaf = f.name.rsplit(".", 1)[-1]
                leaf_pat = rf"(?<![\w']){re.escape(leaf)}(?![\w'])"
                if not pure_imports and rem_baseline[f.key] > 0:
                    if leaf and re.search(leaf_pat, base_text):
                        rem_baseline[f.key] -= 1
                        pre_fs.append(f)
                    else:
                        new_fs.append(f)
                else:
                    attr_removed = any(
                        max(1, f.line - 2) <= anchor <= f.line and any("@[" in dl for dl in hdel)
                        for anchor, hdel in hunks
                    )
                    ref_deleted = bool(leaf and re.search(leaf_pat, deleted_blob))
                    if f.line in added_lines or attr_removed or ref_deleted or lost_import_all:
                        new_fs.append(f)
                    else:
                        pre_fs.append(f)
            elif f.rule == "import":
                if f.name not in base_priv_mods:
                    new_fs.append(f)
                elif not pure_imports and rem_baseline[f.key] > 0:
                    rem_baseline[f.key] -= 1
                    pre_fs.append(f)
                elif deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            elif f.rule == "pure_import":
                if f.name not in base_priv_mods or deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            elif f.rule == "public_pure_import":
                if f.name not in base_pub_mods or deleted_body:
                    new_fs.append(f)
                else:
                    pre_fs.append(f)
            else:
                new_fs.append(f)
    return new_fs, pre_fs


def format_dead_code_summary(findings: list[Finding], scanned: int, *, pure_imports: bool) -> str:
    counts = Counter(f.rule for f in findings)
    if pure_imports:
        pub = counts["public_pure_import"]
        pub_s = f", {pub} public pure-lemma import(s)" if pub else ""
        head = f"Scanned {scanned} file(s): {counts['pure_import']} unused private import(s){pub_s}."
    else:
        dup = counts["duplicate_import"]
        dup_s = f", {dup} duplicate/subsumed import(s)" if dup else ""
        head = (
            f"Scanned {scanned} file(s): {counts['private']} orphaned private declaration(s), "
            f"{counts['import']} unused tactic import(s){dup_s}."
        )
    lines = [head]
    if findings:
        lines.append("")
        lines.extend(f"  {f.format_line()}" for f in findings)
    return "\n".join(lines) + "\n"


def format_pure_imports_markdown(
    reported: list[Finding],
    preexisting_count: int,
    scanned: int,
    limit: int,
    *,
    incomplete: list[str] = (),
) -> str:
    head = f"### {PURE_IMPORTS_TITLE} (advisory)\n\n"
    if not reported:
        lines = [head + f"No newly unused private or pure-lemma imports across {scanned} file(s) scanned.\n"]
    else:
        counts = Counter(f.rule for f in reported)
        parts = [f"`{r}`: {n}" for r, n in sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))]
        shown = reported[:limit] if limit > 0 else reported
        more = f" Showing first {limit}." if 0 < limit < len(reported) else ""
        lines = [
            head + f"{len(reported)} advisory finding(s) across {scanned} file(s) scanned ({', '.join(parts)}).{more}\n",
            "| File | Line | Kind | Import |",
            "| --- | ---: | --- | --- |",
        ]
        for f in shown:
            kind_lbl = "`public import`" if f.rule == "public_pure_import" else "`import`"
            lines.append(f"| `{f.path}` | {f.line} | {kind_lbl} | `{f.name}` |")
        lines.append("")
        lines.append(
            "Remove genuinely unused private imports (or demote proof-only `public import`s to plain `import`), "
            "or add `-- shake: keep` on the import line."
        )
    if preexisting_count:
        lines += ["", f"*Also noted {preexisting_count} pre-existing unused import(s) in modified file(s).*"]
    if incomplete:
        lines += ["", f"**Incomplete coverage ({len(incomplete)} file(s) not fully scanned):**"]
        lines.extend(f"- {msg}" for msg in (incomplete[:limit] if limit > 0 else incomplete))
    return "\n".join(lines).rstrip("\n") + "\n"


_MISSING_ILEAN_SUFFIX = ": missing `.ilean` output"


def _report_build_output_errors(missing: list[str], raw_incomplete: list[str]) -> bool:
    """Print blocking `.olean`/`.ilean` build-output errors to stderr; return True if any occurred."""
    if not missing and not raw_incomplete:
        return False
    for m in missing:
        print(f"ERROR: missing compiled `.olean` output for `{m}` (run `lake build` first).", file=sys.stderr)
    for msg in raw_incomplete:
        if msg.endswith(_MISSING_ILEAN_SUFFIX):
            print(f"ERROR: {msg} (run `lake build` first).", file=sys.stderr)
        else:
            print(f"ERROR: failed to load `.olean` output: {msg}", file=sys.stderr)
    return True


def run_dead_code(args: argparse.Namespace) -> int:
    root = args.root.resolve()
    lib_dir = (args.lib_dir or (root / ".lake/build/lib/lean")).resolve()
    summary_paths = [args.summary_file] if args.summary_file is not None else []
    scan_all = args.all or args.report
    baseline_path = args.baseline if args.baseline is not None else (
        root / "scripts/dead_code_baseline.json"
        if (root / "scripts/dead_code_baseline.json").is_file() else None
    )
    baseline = load_dead_code_baseline(baseline_path) if not args.pure_imports else {}

    added_lean: list[str] = []
    modified_map: dict[str, str] = {}
    base_sha = ""
    if not scan_all:
        base_sha, added_lean, modified_map = changed_dead_code_files(root, args.base)
        if not args.pure_imports and baseline_path is not None and baseline_path.is_file():
            try:
                rel_bl = baseline_path.resolve().relative_to(root).as_posix()
            except ValueError:
                rel_bl = None
            if rel_bl is not None:
                ratchet_errs = check_baseline_ratchet(root, base_sha, rel_bl, baseline)
                if ratchet_errs:
                    for err in ratchet_errs:
                        print(f"ERROR: {err}", file=sys.stderr)
                    return 1
        all_changed = sorted(set(added_lean) | set(modified_map))
        if not all_changed:
            if args.pure_imports:
                msg = f"### {PURE_IMPORTS_TITLE} (advisory)\n\nNo checked Lean file added or modified.\n"
                publish(msg, github=args.github, summary_paths=summary_paths)
            else:
                print("Dead-code check passed (0 changed Lean file(s)).")
            return 0
        stdin_text = "\n".join(module_of(p) for p in all_changed) + "\n"
    else:
        stdin_text = ""

    if not lib_dir.is_dir():
        if args.pure_imports:
            msg = (
                f"### {PURE_IMPORTS_TITLE} (advisory)\n\n"
                f"{PURE_IMPORTS_TITLE} skipped: no build outputs in `{lib_dir}`; run `lake build` first.\n"
            )
            publish(msg, github=args.github, summary_paths=summary_paths)
            return 0
        print(f"ERROR: dead-code check requires compiled `.olean` outputs in `{lib_dir}`; run `lake build` first.", file=sys.stderr)
        return 1

    ia_targets = find_import_all_targets(root)
    extra_args: list[str] = []
    if args.pure_imports:
        extra_args.append("--pure-imports")
    with tempfile.NamedTemporaryFile("w", prefix="fl-import-all-", suffix=".txt", encoding="utf-8", delete=False) as tf:
        tf.write("\n".join(sorted(ia_targets)) + ("\n" if ia_targets else ""))
        ia_path = Path(tf.name)
    try:
        extra_args.extend(["--import-all-file", str(ia_path)])
        rows = run_binary(root, "dead-code", lib_dir, scan_all=scan_all, stdin_text=stdin_text, extra_args=extra_args)
    finally:
        ia_path.unlink(missing_ok=True)

    stats = next((r for r in rows if r.get("summary")), None)
    if stats is None:
        raise RuntimeError("frontier_lint dead-code returned no summary row")
    scanned = int(stats.get("scanned", 0))
    missing = list(stats.get("missing", []))
    raw_incomplete = list(stats.get("incomplete", []))
    incomplete = [f"{m}: missing `.olean` output" for m in missing] + raw_incomplete
    findings = [
        Finding(r["rule"], r["path"], int(r["line"]), r["message"], r.get("name", ""))
        for r in rows if "rule" in r
    ]
    findings.sort(key=lambda f: (f.path, f.line, f.rule, f.name))

    if scan_all:
        print(format_dead_code_summary(findings, scanned, pure_imports=args.pure_imports), end="")
        if args.all and not args.pure_imports:
            if _report_build_output_errors(missing, raw_incomplete):
                return 1
            if not baseline:
                return 1 if findings else 0
            rem = {p: Counter(ks) for p, ks in baseline.items()}
            extra = []
            for f in findings:
                c = rem.get(f.path)
                if c and c[f.key] > 0:
                    c[f.key] -= 1
                else:
                    extra.append(f)
            if extra:
                for f in extra:
                    print(f"ERROR: {f.format_line()}", file=sys.stderr)
                return 1
        return 0

    if not args.pure_imports and _report_build_output_errors(missing, raw_incomplete):
        return 1

    new_fs, pre_fs = classify_dead_code_findings(
        root, base_sha, findings, set(added_lean), modified_map, baseline,
        pure_imports=args.pure_imports, whole_file=args.whole_file,
    )
    reported = new_fs + pre_fs if args.whole_file else new_fs

    if args.pure_imports:
        report = format_pure_imports_markdown(
            reported, len(pre_fs) if not args.whole_file else 0, scanned, args.limit, incomplete=incomplete,
        )
        publish(report, github=args.github, summary_paths=summary_paths)
        if args.github and args.limit > 0:
            for f in reported[: args.limit]:
                title = (
                    "Public pure-lemma import (advisory)"
                    if f.rule == "public_pure_import" else "Unused private import (advisory)"
                )
                print(
                    f"::notice file={escape_github(f.path, prop=True)},line={f.line},"
                    f"title={escape_github(title, prop=True)}::{escape_github(f.message)}"
                )
            for msg in incomplete[: args.limit]:
                print(
                    f"::warning title={escape_github('Unused imports (incomplete coverage)', prop=True)}::"
                    f"{escape_github(msg)}"
                )
        return 0

    if pre_fs and not args.whole_file:
        print(f"Note: {len(pre_fs)} pre-existing dead-code finding(s) in modified file(s) (not blocking):")
        for f in pre_fs:
            print(f"  {f.format_line()}")
    if reported:
        for f in reported:
            print(f"ERROR: {f.format_line()}", file=sys.stderr)
        return 1
    print(f"Dead-code check passed ({scanned} changed Lean file(s)).")
    return 0


@dataclass(frozen=True)
class ProjChain:
    declaration: str
    line: int
    chain: str
    start_line: int = 0
    end_line: int = 0

    @property
    def key(self) -> str:
        return f"{self.declaration}:{self.chain}"


def _validate_projection_baseline(
    raw: object, label: object, *, allow_legacy_int: bool = False
) -> dict[str, list[str] | int]:
    if not isinstance(raw, dict):
        raise ValueError(f"{label}: expected a JSON object from source paths to non-empty lists of finding keys")
    out: dict[str, list[str] | int] = {}
    for k, v in raw.items():
        if not isinstance(k, str):
            raise ValueError(f"{label}: non-string path key {k!r}")
        if allow_legacy_int and type(v) is int and v > 0:
            out[k] = v
        elif isinstance(v, list) and v and all(isinstance(x, str) and x for x in v):
            out[k] = list(v)
        else:
            raise ValueError(f"{label}: expected non-empty list of finding keys for {k!r}")
    return out


def load_projection_baseline(path: Path | None) -> dict[str, list[str]]:
    if path is None or not path.is_file():
        return {}
    return _validate_projection_baseline(json.loads(path.read_text(encoding="utf-8")), path)  # type: ignore[return-value]


def projection_baseline_text(entries: dict[str, list[str]]) -> str:
    items = [(k, sorted(v)) for k, v in sorted(entries.items()) if v]
    if not items:
        return "{}\n"
    lines = [f"  {json.dumps(k)}: {json.dumps(v)}" for k, v in items]
    return "{\n" + ",\n".join(lines) + "\n}\n"


def changed_projection_files(root: Path, base_ref: str) -> tuple[str, list[str], dict[str, str]]:
    """Return `(base_sha, touched_paths, renamed_map)` for `CslibFrontier/**/*.lean`."""
    base, added, modified, deleted = _git_name_status(root, base_ref)
    is_lib = lambda p: p.startswith("CslibFrontier/") and p.endswith(".lean")
    touched = {p for p in [*added, *modified, *deleted] if is_lib(p)}
    renamed = {new_p: old_p for new_p, old_p in modified.items() if new_p != old_p and is_lib(new_p)}
    return base, sorted(touched), renamed


def load_base_projection_baseline(
    root: Path, base_sha: str, rel_baseline: str | None
) -> dict[str, list[str] | int] | None:
    if rel_baseline is None:
        return None
    res = ccf.git(root, "show", f"{base_sha}:{rel_baseline}")
    if res.returncode != 0:
        return None
    return _validate_projection_baseline(
        json.loads(res.stdout), f"{base_sha}:{rel_baseline}", allow_legacy_int=True
    )


def _is_legacy_int_baseline(base_baseline: dict[str, list[str] | int] | None) -> bool:
    """True only during the one-time migration from legacy `{path: int}` to `{path: [key, ...]}`."""
    return bool(base_baseline) and all(isinstance(v, int) for v in base_baseline.values())


def check_projection_baseline_ratchet(
    rel_baseline: str,
    current: dict[str, list[str]],
    base_baseline: dict[str, list[str] | int] | None,
    renamed: dict[str, str],
) -> list[str]:
    """Fail if `rel_baseline` added or raised any entry relative to `base_baseline` (honoring renames)."""
    if base_baseline is None or _is_legacy_int_baseline(base_baseline):
        return []
    errors: list[str] = []
    for path, keys in sorted(current.items()):
        old_path = renamed.get(path, path)
        old_val = base_baseline.get(old_path)
        cur_c = Counter(keys)
        old_c = Counter(old_val if isinstance(old_val, list) else ())
        for k, n in sorted(cur_c.items()):
            if n > old_c[k]:
                errors.append(
                    f"{rel_baseline}: ratchet violation for `{path}` `{k}` ({old_c[k]} -> {n}; baseline may only shrink)"
                )
        if path in renamed and old_path in current:
            split_c = cur_c + Counter(current[old_path])
            for k, n in sorted(split_c.items()):
                if n > old_c[k]:
                    errors.append(
                        f"{rel_baseline}: ratchet violation across rename `{old_path}` -> `{path}` "
                        f"`{k}` ({old_c[k]} -> {n}; baseline may only shrink)"
                    )
    return errors


def _map_head_range_to_base(
    hunks: list[tuple[int, int, int, int]], lo: int, hi: int
) -> tuple[bool, int, int]:
    """Map 1-based HEAD line range `[lo, hi]` to `(overlaps_diff, base_lo, base_hi)`."""
    touched = any(
        (ns <= hi and ns + nc - 1 >= lo) if nc > 0 else (lo <= ns < hi)
        for _, _, ns, nc in hunks
    )

    def map_point(p: int, *, is_end: bool) -> int:
        delta = 0
        for os_, oc, ns, nc in hunks:
            if nc > 0 and ns <= p <= ns + nc - 1:
                return (os_ + oc - 1 if oc > 0 else os_) if is_end else (os_ if oc > 0 else os_ + 1)
            if (ns + nc - 1 < p) if nc > 0 else (ns < p):
                delta += nc - oc
            else:
                return p - delta
        return p - delta

    return touched, map_point(lo, is_end=False), map_point(hi, is_end=True)


def _mask_tactics(text: str) -> str:
    """Blank `by` blocks (respecting enclosing brackets & layout indent) and `termination_by`/`decreasing_by` tails."""
    out, pos, n = list(text), 0, len(text)
    while m := _TACTIC_KW_RE.search(text, pos):
        if m.group(1) != "by":
            end = n
        else:
            ls = text.rfind("\n", 0, m.start()) + 1
            prefix = text[ls : m.start()]
            base_indent, solo = len(prefix) - len(prefix.lstrip(" \t")), not prefix.strip()
            depth, i = 0, m.end()
            while i < n:
                ch = text[i]
                if ch in _OPEN_B:
                    depth += 1
                elif ch in _CLOSE_B:
                    if depth == 0:
                        break
                    depth -= 1
                elif ch == "," and depth == 0 and "\n" not in text[m.end() : i]:
                    break
                elif ch == "\n" and depth == 0:
                    k, stop = i + 1, False
                    while k < n:
                        nl = text.find("\n", k)
                        ln_end = n if nl < 0 else nl
                        if text[k:ln_end].strip():
                            ni = len(text[k:ln_end]) - len(text[k:ln_end].lstrip(" \t"))
                            stop = (ni < base_indent) if solo else (ni <= base_indent)
                            break
                        k = ln_end + 1
                    else:
                        i = n
                        break
                    if stop:
                        break
                i += 1
            end = i
        for j in range(m.start(), end):
            if out[j] != "\n":
                out[j] = " "
        pos = max(end, m.end())
    return "".join(out)


def _extract_decl_slice(code_text: str, leaf: str, *, is_anon_inst: bool) -> str:
    """Extract only the masked declaration block(s) for `leaf` from `code_text`."""
    lines = code_text.splitlines()

    def collect(head_re: re.Pattern[str]) -> list[str]:
        blocks: list[str] = []
        i, n = 0, len(lines)
        while i < n:
            m = head_re.match(lines[i])
            if not m:
                i += 1
                continue
            indent, kw = len(m.group(1)), m.group(2)
            j = i + 1
            while j < n:
                ln = lines[j]
                if ln.strip() and len(ln) - len(ln.lstrip()) <= indent and _DECL_BOUND_RE.match(ln):
                    break
                j += 1
            block = "\n".join(lines[i:j])
            if kw in ("theorem", "lemma", "axiom"):
                block = block[: pl.signature_end(block)[0]]
            blocks.append(_mask_tactics(block))
            i = j
        return blocks

    named_re = re.compile(
        _DECL_HEAD_MODS
        + r"(theorem|lemma|def|abbrev|instance|opaque|axiom|structure|class|inductive|coinductive)\s+"
        + r"(?:\(priority\s*:=[^)]*\)\s+)?"
        + rf"(?:[^\s:({{[\u27e8]*\.)?{re.escape(leaf)}(?![\w'])"
    )
    blocks = collect(named_re)
    if not blocks and is_anon_inst:
        blocks = collect(re.compile(_DECL_HEAD_MODS + r"(instance)(?:\s*(?:[:({[\u2983]|where\b)|$)"))
    return "\n".join(blocks)


def _extract_chains(code: str) -> list[list[str]]:
    """Extract all maximal depth-≥2 positional projection chains (innermost-to-outermost steps)."""
    toks = [(m.lastgroup or "", m.group(0), m.start(), m.end()) for m in _PROJ_TOK_RE.finditer(code)]
    n, chains = len(toks), []

    def step_of(txt: str) -> str:
        return "1" if txt.rsplit(".", 1)[-1] in ("1", "fst") else "2"

    def emit(steps: list[str]) -> None:
        if len(steps) >= 2:
            chains.append(steps)

    def can_atom(k: str, t: str) -> bool:
        return k in ("OPEN", "DOTARG", "PFX") or (k == "WORD" and t not in _EXPR_KWS)

    def parse_atom(i: int, *, is_head: bool) -> tuple[list[str], int]:
        k, t, _, prev_end = toks[i]
        is_num = k == "WORD" and t.isdigit()
        steps: list[str] = []
        if k == "OPEN":
            inner, j = parse_seq(i + 1, stop_close=True, stop_clause=False)
            if j < n and toks[j][0] == "CLOSE":
                prev_end = toks[j][3]
                j += 1
            if t == "(":
                steps = inner
            else:
                emit(inner)
        elif k == "PFX":
            j = i + 1
            if is_head and j < n:
                if toks[j][0] == "PIPE" and toks[j][1] == "<|":
                    arg, j = parse_seq(j + 1, stop_close=False, stop_clause=True)
                    steps = arg + [step_of(t)]
                elif can_atom(toks[j][0], toks[j][1]):
                    arg, j = parse_atom(j, is_head=False)
                    steps = arg + [step_of(t)]
                if j > i + 1:
                    prev_end = toks[j - 1][3]
        else:
            j = i + 1
        while j < n and toks[j][2] == prev_end:
            nk, nt, _, ne = toks[j]
            if nk == "DOT" and not is_num:
                steps.append(step_of(nt))
                prev_end, j = ne, j + 1
            elif nk == "DOT" and is_num:
                prev_end, j = ne, j + 1
            elif nk == "FIELD":
                emit(steps)
                steps, is_num, prev_end, j = [], False, ne, j + 1
            elif nk == "OPEN" and nt == "[":
                emit(steps)
                inner, j = parse_seq(j + 1, stop_close=True, stop_clause=False)
                emit(inner)
                if j < n and toks[j][0] == "CLOSE":
                    prev_end, j = toks[j][3], j + 1
                steps, is_num = [], False
            else:
                break
        return steps, j

    def parse_seq(i: int, *, stop_close: bool, stop_clause: bool) -> tuple[list[str], int]:
        items: list[list[str] | None] = []
        head = True
        while i < n:
            k, t, _, _ = toks[i]
            if k == "CLOSE":
                if stop_close or stop_clause:
                    break
                items.append(None)
                head, i = True, i + 1
                continue
            if stop_clause and ((k == "OP" and t in _CLAUSE_BREAKS) or (k == "WORD" and t in _EXPR_KWS)):
                break
            if k == "PIPE" and t == "|>" and i + 1 < n and toks[i + 1][0] == "PFX":
                step = step_of(toks[i + 1][1])
                if len(items) == 1 and items[0] is not None:
                    items[0].append(step)
                else:
                    for st in items:
                        if st:
                            emit(st)
                    items = [[step]]
                head, i = False, i + 2
            elif can_atom(k, t):
                st, i = parse_atom(i, is_head=head)
                items.append(st)
                head = False
            else:
                items.append(None)
                head = not (k == "PIPE" and t == "|>")
                i += 1
        if len(items) == 1 and items[0] is not None:
            return items[0], i
        for st in items:
            if st:
                emit(st)
        return [], i

    top, _ = parse_seq(0, stop_close=False, stop_clause=False)
    emit(top)
    return chains


def _base_chain_capacity(base_code: str, chain: str) -> int:
    """Upper bound on how many occurrences of `chain` in a modified decl existed in `base_code`."""
    m_let = _LET_CHAIN_RE.match(chain)
    if m_let:
        var, step2, step1 = m_let.group(1), m_let.group(2), m_let.group(3)
        s1_name, s2_name = ("fst" if step1 == "1" else "snd"), ("fst" if step2 == "1" else "snd")
        vpat = rf"(?<![\w']){re.escape(var)}(?![\w'])"
        if not re.search(rf"\blet\b[^\n:=]*{vpat}", base_code) or not re.search(rf"\.(?:{step1}|{s1_name})\b", base_code):
            return 0
        direct = len(re.findall(
            rf"{vpat}\s*(?:\.\s*(?:{step2}|{s2_name})\b|\|\>\s*(?:_root_\.)?(?:Prod|PProd|Sigma|PSigma)\.{s2_name}\b)",
            base_code,
        ))
        prefix = len(re.findall(rf"\b(?:Prod|PProd|Sigma|PSigma)\.{s2_name}\b[^\n]*{vpat}", base_code))
        return direct + prefix

    if _DOTTED_CHAIN_RE.match(chain):
        steps = [s for s in chain.split(".") if s]
        return sum(1 for ch in _extract_chains(base_code) if ch == steps)

    return 0


def _effective_projection_keys(
    path: str,
    baseline: dict[str, list[str]],
    base_baseline: dict[str, list[str] | int] | None,
    renamed: dict[str, str],
    *,
    allow_increase: bool = False,
) -> Counter[str]:
    """Per-key waiver budget for `path`, capped by `base_baseline` unless `allow_increase`."""
    cur_c = Counter(baseline.get(path, ()))
    if base_baseline is None or allow_increase or _is_legacy_int_baseline(base_baseline):
        return cur_c
    old_val = base_baseline.get(renamed.get(path, path))
    if not isinstance(old_val, list):
        return Counter()
    old_c = Counter(old_val)
    return Counter({k: min(n, old_c[k]) for k, n in cur_c.items() if min(n, old_c[k]) > 0})


def classify_projection_findings(
    root: Path,
    base_sha: str,
    found: dict[str, list[ProjChain]],
    baseline: dict[str, list[str]],
    base_baseline: dict[str, list[str] | int] | None,
    paths: list[str],
    renamed: dict[str, str],
    *,
    allow_increase: bool = False,
) -> tuple[dict[str, list[ProjChain]], dict[str, list[ProjChain]], list[tuple[str, int, int]]]:
    """Split changed-file projection findings into `(blocked, waived, stale_summary)`.

    Only genuinely baselined entries can be waived, and every modified declaration is guarded
    against `$BASE` so stale entries can never mask newly introduced projection chains.
    """
    blocked: dict[str, list[ProjChain]] = {}
    waived: dict[str, list[ProjChain]] = {}
    stale: list[tuple[str, int, int]] = []

    for path in sorted(paths):
        rows = found.get(path, [])
        entry_n = len(baseline.get(path, ()))
        if not rows:
            if entry_n > 0:
                stale.append((path, 0, entry_n))
            continue

        rem = _effective_projection_keys(
            path, baseline, base_baseline, renamed, allow_increase=allow_increase
        )
        if not rem:
            blocked[path] = list(rows)
            continue
        old_path = renamed.get(path, path)
        base_show = ccf.git(root, "show", f"{base_sha}:{old_path}")
        if base_show.returncode != 0:
            blocked[path] = list(rows)
            continue

        base_text = base_show.stdout
        diff_args = (
            ("--no-renames", "-U0", base_sha, "--", path)
            if old_path == path else ("-M", "-U0", base_sha, "--", old_path, path)
        )
        diff_res = ccf.git(root, "diff", "--no-ext-diff", *diff_args)
        hunks = ccf._parse_git_hunks(diff_res.stdout if diff_res.returncode == 0 else "")
        base_code_lines = pl.masks(base_text)[1].splitlines()
        head_text = (root / path).read_text(encoding="utf-8", errors="replace") if (root / path).is_file() else ""
        head_code_lines = pl.masks(head_text)[1].splitlines()

        groups: dict[tuple[str, int, int, str], list[ProjChain]] = defaultdict(list)
        for row in rows:
            groups[(row.declaration, row.start_line, row.end_line, row.chain)].append(row)

        path_blocked: list[ProjChain] = []
        path_waived: list[ProjChain] = []
        for (decl, start_ln, end_ln, chain), group_rows in groups.items():
            key = f"{decl}:{chain}"
            avail = rem[key]
            if avail <= 0:
                path_blocked.extend(group_rows)
                continue
            has_span = start_ln > 0 and end_ln >= start_ln
            leaf = decl.rsplit(".", 1)[-1]
            if has_span:
                touched, base_lo, base_hi = _map_head_range_to_base(hunks, start_ln, end_ln)
                if not touched:
                    cap = len(group_rows)
                    base_slice = head_slice = ""
                elif base_lo > base_hi:
                    cap = 0
                    base_slice = head_slice = ""
                else:
                    base_slice = "\n".join(base_code_lines[max(0, base_lo - 1) : max(0, base_hi)])
                    head_slice = "\n".join(head_code_lines[max(0, start_ln - 1) : end_ln])
                    cap = -1
            else:
                base_slice, head_slice, cap = "\n".join(base_code_lines), "\n".join(head_code_lines), -1
            if cap < 0:
                is_anon_inst = leaf.startswith("inst") and bool(re.search(r"\binstance\b", head_slice))
                base_decl = _extract_decl_slice(base_slice, leaf, is_anon_inst=is_anon_inst)
                cap = _base_chain_capacity(base_decl, chain) if base_decl else 0

            waive_n = min(avail, cap, len(group_rows))
            rem[key] -= waive_n
            path_waived.extend(group_rows[:waive_n])
            path_blocked.extend(group_rows[waive_n:])

        if path_blocked:
            blocked[path] = path_blocked
        if path_waived:
            waived[path] = path_waived
        if not path_blocked and len(path_waived) < entry_n:
            stale.append((path, len(path_waived), entry_n))

    return blocked, waived, stale


def compare_projection_entries(
    found: dict[str, list[ProjChain]],
    baseline: dict[str, list[str]],
    paths: list[str],
) -> tuple[dict[str, list[ProjChain]], list[tuple[str, int, int]]]:
    """Compare whole-tree findings against exact baseline key multisets."""
    blocked: dict[str, list[ProjChain]] = {}
    under: list[tuple[str, int, int]] = []
    for path in sorted(paths):
        rows = found.get(path, [])
        rem = Counter(baseline.get(path, ()))
        entry_n = sum(rem.values())
        extra: list[ProjChain] = []
        for row in rows:
            if rem[row.key] > 0:
                rem[row.key] -= 1
            else:
                extra.append(row)
        if extra:
            blocked[path] = extra
        elif len(rows) < entry_n:
            under.append((path, len(rows), entry_n))
    return blocked, under


def format_projection_over(
    blocked: dict[str, list[ProjChain]],
    found: dict[str, list[ProjChain]],
    baseline: dict[str, list[str]] | None = None,
) -> str:
    out = [
        "Public statements and the bodies of public definitions bind tuple components by name "
        f"instead of chaining positional projections such as `c.1.2` (#1764; {PROJECTION_RULE}). "
        "These modules have newly introduced or unbaselined projection chains:",
        "",
    ]
    for path in sorted(blocked):
        extra = blocked[path]
        total = len(found.get(path, extra))
        entry = 0 if baseline is None else len(baseline.get(path, ()))
        out.append(f"{path}: {len(extra)} unbaselined chain(s) ({total} total, baseline {entry}):")
        out.extend(f"  {path}:{row.line}: {row.declaration}: `{row.chain}`" for row in extra)
    return "\n".join(out)


def format_projection_under(under: list[tuple[str, int, int]]) -> str:
    return "\n".join(f"  {path}: {count} (baseline {entry})" for path, count, entry in under)


def format_projection_listing(found: dict[str, list[ProjChain]]) -> str:
    total = sum(len(rows) for rows in found.values())
    out = [f"{total} counted projection chain(s) in {len(found)} module(s)."]
    for path, rows in sorted(found.items(), key=lambda item: (-len(item[1]), item[0])):
        out.extend(["", f"{path}: {len(rows)}"])
        by_loc: dict[tuple[str, int], list[ProjChain]] = defaultdict(list)
        for row in rows:
            by_loc[(row.declaration, row.line)].append(row)
        for (name, line), chain_rows in by_loc.items():
            out.append(f"  {path}:{line}: {name}: " + " ".join(f"`{r.chain}`" for r in chain_rows))
    return "\n".join(out)


def _parse_projection_rows(rows: list[dict]) -> tuple[dict[str, list[ProjChain]], dict]:
    stats = next((r for r in rows if r.get("summary")), None)
    if stats is None:
        raise RuntimeError("frontier_lint projections returned no summary row")
    found: dict[str, list[ProjChain]] = defaultdict(list)
    for r in rows:
        if r.get("rule") == "projection-chain":
            found[r["path"]].append(
                ProjChain(
                    r["decl"],
                    int(r["line"]),
                    r["chain"],
                    int(r.get("startLine", 0)),
                    int(r.get("endLine", 0)),
                )
            )
    return dict(found), stats


def _all_projection_modules(root: Path, lib_dir: Path) -> list[str]:
    """Union of source `CslibFrontier/**/*.lean` and built `CslibFrontier/**/*.olean` modules."""
    mods: set[str] = set()
    src_lib = root / "CslibFrontier"
    if src_lib.is_dir():
        for p in src_lib.rglob("*.lean"):
            mods.add(module_of(p.relative_to(root).as_posix()))
    built_lib = lib_dir / "CslibFrontier"
    if built_lib.is_dir():
        for p in built_lib.rglob("*.olean"):
            mods.add(module_of(p.relative_to(lib_dir).with_suffix(".lean").as_posix()))
    return sorted(mods)


def _run_proj_mods(root: Path, lib_dir: Path, mods: list[str] | None) -> tuple[dict[str, list[ProjChain]], dict]:
    if mods is None:
        rows = run_binary(root, "projections", lib_dir, scan_all=True, stdin_text="")
    elif mods:
        rows = run_binary(root, "projections", lib_dir, scan_all=False, stdin_text="\n".join(mods) + "\n")
    else:
        rows = [{"summary": True, "scanned": 0, "missing": [], "incomplete": []}]
    return _parse_projection_rows(rows)


def run_projections(args: argparse.Namespace) -> int:
    if args.allow_increase and not args.update_baseline:
        raise ValueError("--allow-increase needs --update-baseline")
    if (args.report or args.list is not None) and args.update_baseline:
        raise ValueError("--report and --list do not combine with --update-baseline")

    root = args.root.resolve()
    lib_dir = (args.lib_dir or (root / ".lake/build/lib/lean")).resolve()
    no_lib_err = f"ERROR: projection check requires compiled `.olean` outputs in `{lib_dir}`; run `lake build` first."

    if args.list is not None:
        if not lib_dir.is_dir():
            print(no_lib_err, file=sys.stderr)
            return 1
        prefix = args.list.strip("/")
        if prefix.endswith(".lean") and (root / prefix).is_file():
            mods: list[str] | None = [module_of(prefix)]
        elif prefix and prefix != "CslibFrontier" and (lib_dir / prefix).is_dir():
            mods = sorted(
                module_of(p.relative_to(lib_dir).with_suffix(".lean").as_posix())
                for p in (lib_dir / prefix).rglob("*.olean")
            )
        else:
            mods = None
        found, stats = _run_proj_mods(root, lib_dir, mods)
        if _report_build_output_errors(list(stats.get("missing", [])), list(stats.get("incomplete", []))):
            return 1
        if prefix:
            parts = Path(prefix).parts
            found = {p: rs for p, rs in found.items() if Path(p).parts[: len(parts)] == parts}
        print(format_projection_listing(found))
        return 0

    baseline_path = args.baseline or (root / DEFAULT_PROJECTIONS_BASELINE.relative_to(ROOT))
    baseline = load_projection_baseline(baseline_path) if baseline_path.is_file() else {}
    whole = args.all or args.report

    base_sha, base_baseline, renamed, paths, existing = "", None, {}, [], []
    if not whole:
        base_sha, paths, renamed = changed_projection_files(root, args.base)
        try:
            rel_bl = baseline_path.resolve().relative_to(root).as_posix()
        except ValueError:
            rel_bl = None
        base_baseline = load_base_projection_baseline(root, base_sha, rel_bl)
        if rel_bl is not None and not (args.update_baseline and args.allow_increase):
            ratchet_errs = check_projection_baseline_ratchet(rel_bl, baseline, base_baseline, renamed)
            if ratchet_errs:
                for err in ratchet_errs:
                    print(f"ERROR: {err}", file=sys.stderr)
                return 1
        if not paths:
            print("0 counted projection chain(s) in 0 module(s), checking 0 changed module(s); none exceeds its limit.")
            return 0
        existing = [p for p in paths if (root / p).is_file()]

    missing: list[str] = []
    raw_incomplete: list[str] = []
    if whole or existing:
        if not lib_dir.is_dir():
            if args.report:
                print(f"Projection report skipped: no build outputs in `{lib_dir}`; run `lake build` first.")
                return 0
            print(no_lib_err, file=sys.stderr)
            return 1
        target_mods = _all_projection_modules(root, lib_dir) if whole else [module_of(p) for p in existing]
        found, stats = _run_proj_mods(root, lib_dir, target_mods)
        missing, raw_incomplete = list(stats.get("missing", [])), list(stats.get("incomplete", []))
        if not args.report and _report_build_output_errors(missing, raw_incomplete):
            return 1
    else:
        found = {}

    if whole:
        skipped = {m.replace(".", "/") + ".lean" for m in missing} | {
            s.split(":", 1)[0] for s in raw_incomplete
        }
        all_paths = sorted(set(found) | set(baseline))
        blocked, under = compare_projection_entries(found, baseline, all_paths)
        if skipped:
            under = [u for u in under if u[0] not in skipped]
    else:
        all_paths = paths
        blocked, _, under = classify_projection_findings(
            root, base_sha, found, baseline, base_baseline, all_paths, renamed,
            allow_increase=bool(args.update_baseline and args.allow_increase),
        )

    total_chains = sum(len(rs) for rs in found.values())
    scope_text = "every module" if whole else f"{len(all_paths)} changed module(s)"
    status = f"{total_chains} counted projection chain(s) in {len(found)} module(s), checking {scope_text}"

    if args.report:
        if blocked:
            print(format_projection_over(blocked, found, baseline))
        if under:
            print(("\n" if blocked else "") + "Entries above the current count:\n" + format_projection_under(under))
        if missing or raw_incomplete:
            notes = [f"{m}: missing `.olean` output" for m in missing] + raw_incomplete
            print(("\n" if blocked or under else "") + "Incomplete coverage:\n" + "\n".join(f"  {n}" for n in notes))
        print(("\n" if blocked or under or missing or raw_incomplete else "") + f"{status}; report only, nothing is enforced.")
        return 0

    if args.update_baseline:
        if blocked and not args.allow_increase:
            print(format_projection_over(blocked, found, baseline), file=sys.stderr)
            print(
                "\nThe baseline only goes down; pass --allow-increase to raise it on purpose, "
                "for instance for a moved module.",
                file=sys.stderr,
            )
            return 1
        updated = dict(baseline)
        for p in all_paths:
            keys = sorted(r.key for r in found.get(p, []))
            if keys:
                updated[p] = keys
            else:
                updated.pop(p, None)
        baseline_path.parent.mkdir(parents=True, exist_ok=True)
        baseline_path.write_text(projection_baseline_text(updated), encoding="utf-8")
        print(f"Wrote {baseline_path} for {scope_text}: {status}.")
        return 0

    if under:
        print(
            "Projection chains were removed. No baseline edit is needed; stale entries are pruned "
            f"periodically with `{PROJECTION_UPDATE_CMD} --all`:\n" + format_projection_under(under)
        )
    if blocked:
        print(("\n" if under else "") + format_projection_over(blocked, found, baseline), file=sys.stderr)
        return 1
    print(f"{status}; none exceeds its limit.")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest="subcommand", required=True)
    tac = sub.add_parser("tactics", help="run Lean-native tactic-adoption and proof-hygiene checks")
    tac.add_argument("--base", default="origin/main", help="comparison ref (default origin/main)")
    tac.add_argument("--all", action="store_true", help="scan every built module under CslibFrontier/")
    tac.add_argument("--report", action="store_true", help="scan all modules with per-rule summary table")
    tac.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help=f"max listed findings (default {DEFAULT_LIMIT})")
    tac.add_argument("--github", action="store_true", help="write $GITHUB_STEP_SUMMARY and ::notice annotations")
    tac.add_argument("--summary-file", type=Path, default=None, help="append Markdown report to PATH")
    tac.add_argument("--lib-dir", type=Path, default=None, help="compiled .olean/.ilean directory")
    tac.add_argument("--root", type=Path, default=ROOT, help="repository checkout root")

    dc = sub.add_parser("dead-code", help="run Lean-native orphaned-private and unused/duplicate-import checks")
    dc.add_argument("--base", default="origin/main", help="comparison ref (default origin/main)")
    dc.add_argument("--pure-imports", action="store_true", help="advisory scan for unused private and proof-only public imports (exits 0)")
    dc.add_argument("--all", action="store_true", help="scan every built module under checked roots")
    dc.add_argument("--report", action="store_true", help="report all findings across built modules and exit 0")
    dc.add_argument("--whole-file", action="store_true", help="with --base, include pre-existing findings in modified files")
    dc.add_argument("--baseline", type=Path, default=None, help="optional ratchet baseline JSON path")
    dc.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help=f"max listed findings/annotations (default {DEFAULT_LIMIT})")
    dc.add_argument("--github", action="store_true", help="with --pure-imports, write $GITHUB_STEP_SUMMARY and ::notice annotations")
    dc.add_argument("--summary-file", type=Path, default=None, help="append Markdown report to PATH")
    dc.add_argument("--lib-dir", type=Path, default=None, help="compiled .olean/.ilean directory")
    dc.add_argument("--root", type=Path, default=ROOT, help="repository checkout root")

    proj = sub.add_parser("projections", help="run Lean-native positional projection-chain ratchet (#1764)")
    proj_scope = proj.add_mutually_exclusive_group()
    proj_scope.add_argument("--base", default="origin/main", help="comparison ref (default origin/main)")
    proj_scope.add_argument("--all", action="store_true", help="enforce across every CslibFrontier module")
    proj_scope.add_argument("--report", action="store_true", help="report all differences from baseline and exit 0")
    proj_scope.add_argument(
        "--list", nargs="?", const="", metavar="PREFIX",
        help="ignore baseline and list every counted chain under PREFIX (or all built modules)",
    )
    proj.add_argument("--update-baseline", action="store_true", help="update baseline entries for enforced modules")
    proj.add_argument("--allow-increase", action="store_true", help="with --update-baseline, allow adding/raising entries")
    proj.add_argument("--baseline", type=Path, default=None, help="default: <root>/scripts/projection_chains_baseline.json")
    proj.add_argument("--lib-dir", type=Path, default=None, help="compiled .olean directory")
    proj.add_argument("--root", type=Path, default=ROOT, help="repository checkout root")
    return parser


def main(argv: list[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    summary_file = getattr(args, "summary_file", None)
    summary_paths = [summary_file] if summary_file is not None else []
    advisory = args.subcommand == "tactics" or (args.subcommand == "dead-code" and args.pure_imports)
    title = TACTICS_TITLE if args.subcommand == "tactics" else PURE_IMPORTS_TITLE
    try:
        if args.subcommand == "tactics":
            return run_tactics(args)
        if args.subcommand == "dead-code":
            return run_dead_code(args)
        if args.subcommand == "projections":
            return run_projections(args)
    except (Exception, SystemExit) as error:
        if isinstance(error, SystemExit) and error.code == 0:
            return 0
        if not advisory:
            print(f"ERROR: frontier_lint {args.subcommand} failed: {error}", file=sys.stderr)
            return 1
        msg = f"### {title} (advisory)\n\n{title} skipped: the tool failed ({error}).\n"
        publish(msg, github=getattr(args, "github", False), summary_paths=summary_paths)
        return 0
    return 0


if __name__ == "__main__":
    sys.exit(main())
