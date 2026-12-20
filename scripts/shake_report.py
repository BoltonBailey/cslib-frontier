#!/usr/bin/env python3
"""Report-only `lake shake` summary of missing direct `Cslib.*`/`Mathlib.*` imports.

Usage: python3 -B scripts/shake_report.py [--target MODULE] [--timeout SECONDS] [--github]

Runs `lake shake --force --keep-implied <target>` (default `CslibFrontier`, because `lake shake`
currently requires Lean 4 `module`-system files and rejects non-module targets such as
`CslibFrontierResults`) against an already-built `.lake/build` tree. Reports missing direct
`Cslib.*` or `Mathlib.*` imports exposed when an unused or `CslibFrontier`-internal intermediate
import is shaken, subtracting visibility-only downgrades where the same module appears in both
`remove #[...]` and `add #[...]`, and prints a concise Markdown summary (appending to
`$GITHUB_STEP_SUMMARY` with `--github`).

Always exits 0: this report is informational only and never blocks CI or opens issues.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
import os
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import barrel_gen  # noqa: E402
from lean_source import masks  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_TARGET = "CslibFrontier"
DEFAULT_TIMEOUT = 900  # 15 minutes
UPSTREAM_PREFIXES = ("Cslib.", "Mathlib.")
UPSTREAM_EXACT = frozenset({"Cslib", "Mathlib"})
TOKEN_VARIABLES = (
    "GH_TOKEN", "GITHUB_TOKEN", "PUSH_TOKEN",
    "ACTIONS_RUNTIME_TOKEN", "ACTIONS_ID_TOKEN_REQUEST_TOKEN",
)
FILE_HEADER_RE = re.compile(r"^(.+\.lean):\s*$")
REMOVE_LINE_RE = re.compile(r"^\s*remove\s+#\[(.*)\]\s*$")
ADD_LINE_RE = re.compile(r"^\s*add\s+#\[(.*)\]\s*$")
IMPORT_MOD_RE = re.compile(
    r"^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.'«»]+)$"
)
TOP_MODULES_LIMIT = 20
TOP_FILES_LIMIT = 25


@dataclass(frozen=True)
class ShakeSummary:
    """Aggregated missing direct upstream imports from `lake shake`."""

    target: str
    missing_by_file: dict[str, tuple[str, ...]]
    warning: str = ""

    @property
    def files_affected(self) -> int:
        return len(self.missing_by_file)

    @property
    def total_missing(self) -> int:
        return sum(len(mods) for mods in self.missing_by_file.values())

    def counts_by_root(self) -> dict[str, int]:
        counts: Counter[str] = Counter()
        for mods in self.missing_by_file.values():
            for mod in mods:
                counts[mod.split(".", 1)[0]] += 1
        return dict(sorted(counts.items()))

    def top_modules(self, limit: int = TOP_MODULES_LIMIT) -> list[tuple[str, int]]:
        counts: Counter[str] = Counter()
        for mods in self.missing_by_file.values():
            for mod in mods:
                counts[mod] += 1
        return sorted(counts.items(), key=lambda item: (-item[1], item[0]))[:limit]

    def top_files(self, limit: int = TOP_FILES_LIMIT) -> list[tuple[str, tuple[str, ...]]]:
        return sorted(
            self.missing_by_file.items(),
            key=lambda item: (-len(item[1]), item[0]),
        )[:limit]

    def format_markdown(self) -> str:
        lines = [f"### Missing direct upstream imports (`lake shake {self.target}`)", ""]
        if self.warning:
            lines.append(f"Report incomplete: {self.warning}")
            lines.append("")
            return "\n".join(lines)
        if not self.missing_by_file:
            lines.append("No missing direct `Cslib.*` or `Mathlib.*` imports reported.")
            lines.append("")
            return "\n".join(lines)
        roots = self.counts_by_root()
        breakdown = ", ".join(f"`{name}.*`: {count}" for name, count in roots.items())
        lines.append(
            f"**{self.files_affected}** file(s) need **{self.total_missing}** direct upstream "
            f"import(s) ({breakdown})."
        )
        lines.append("")
        lines.append("Top missing upstream modules (by number of affected files):")
        lines.append("")
        lines.append("| Upstream module | Affected files |")
        lines.append("|---|---:|")
        for mod, count in self.top_modules():
            lines.append(f"| `{mod}` | {count} |")
        lines.append("")
        lines.append(f"Sample affected files (top {min(self.files_affected, TOP_FILES_LIMIT)}):")
        lines.append("")
        for path, mods in self.top_files():
            shown = ", ".join(f"`{m}`" for m in mods[:5])
            extra = f" (+{len(mods) - 5} more)" if len(mods) > 5 else ""
            lines.append(f"- `{path}`: {shown}{extra}")
        if self.files_affected > TOP_FILES_LIMIT:
            lines.append(f"- … and {self.files_affected - TOP_FILES_LIMIT} more file(s).")
        lines.append("")
        return "\n".join(lines)


def _is_upstream_module(module: str) -> bool:
    return module in UPSTREAM_EXACT or module.startswith(UPSTREAM_PREFIXES)


def _normalize_path(raw_path: str, root: Path) -> str:
    candidate = Path(raw_path.strip())
    try:
        return candidate.resolve().relative_to(root.resolve()).as_posix()
    except (OSError, ValueError):
        root_prefix = root.as_posix().rstrip("/") + "/"
        raw = candidate.as_posix()
        return raw[len(root_prefix):] if raw.startswith(root_prefix) else raw


def parse_shake_output(stdout: str, *, root: Path = ROOT) -> dict[str, tuple[str, ...]]:
    """Parse `lake shake` stdout into `{rel_path: (missing_upstream_modules...)}`.

    Subtracts any module listed under `remove #[...]` for the same file so visibility-only
    downgrades (`remove #[public import M]` paired with `add #[import M]`) are not counted as
    missing direct imports.
    """
    added: dict[str, list[str]] = {}
    removed: dict[str, set[str]] = {}
    current_file: str | None = None
    for line in stdout.splitlines():
        if header := FILE_HEADER_RE.match(line):
            current_file = _normalize_path(header.group(1), root)
            continue
        if current_file is None:
            continue
        if rem := REMOVE_LINE_RE.match(line):
            bucket = removed.setdefault(current_file, set())
            for entry in rem.group(1).split(","):
                if match := IMPORT_MOD_RE.match(entry.strip()):
                    bucket.add(match.group(1))
            continue
        if add := ADD_LINE_RE.match(line):
            for entry in add.group(1).split(","):
                if match := IMPORT_MOD_RE.match(entry.strip()):
                    mod = match.group(1)
                    if _is_upstream_module(mod):
                        bucket = added.setdefault(current_file, [])
                        if mod not in bucket:
                            bucket.append(mod)
    out: dict[str, tuple[str, ...]] = {}
    for path, mods in sorted(added.items()):
        rem_mods = removed.get(path, set())
        truly_missing = tuple(m for m in mods if m not in rem_mods)
        if truly_missing:
            out[path] = truly_missing
    return out


def scrubbed_env() -> dict[str, str]:
    """Return process environment without GitHub Actions / CLI token variables."""
    return {k: v for k, v in os.environ.items() if k not in TOKEN_VARIABLES}


def _read_import_header_lines(path: Path) -> list[str]:
    """Read only the leading Lean module/import header of `path`, stopping at the first code body line."""
    header_lines: list[str] = []
    block_depth = 0
    with path.open("r", encoding="utf-8", errors="replace") as fh:
        for raw_line in fh:
            header_lines.append(raw_line)
            i, n = 0, len(raw_line)
            code_chars: list[str] = []
            while i < n:
                if block_depth > 0:
                    if raw_line.startswith("/-", i):
                        block_depth += 1
                        i += 2
                    elif raw_line.startswith("-/", i):
                        block_depth -= 1
                        i += 2
                    else:
                        i += 1
                elif raw_line.startswith("--", i):
                    break
                elif raw_line.startswith("/-", i):
                    block_depth = 1
                    i += 2
                else:
                    code_chars.append(raw_line[i])
                    i += 1
            if block_depth > 0:
                continue
            stripped = "".join(code_chars).strip()
            if not stripped or stripped in ("module", "prelude") or IMPORT_MOD_RE.match(stripped):
                continue
            # Lean requires all imports before the first non-header command.
            header_lines.pop()
            break
    return header_lines


def discover_sink_modules(root: Path, target: str = DEFAULT_TARGET) -> list[str]:
    """Return unimported (sink) leaf modules of glob-built library `target` under `root`.

    `lake shake` checks all transitive imports of every passed module, so passing only the sinks
    (modules not imported by any sibling in `target`) covers 100% of `target` while keeping argv
    well within OS `ARG_MAX` limits (~200 KB for ~3,300 sinks vs. >1.2 MB for all 20,000+ modules).
    """
    submodules = barrel_gen.discover_submodules(root, target)
    sub_set = set(submodules)
    imported_internal: set[str] = set()
    prefix = target + "."
    for mod in submodules:
        path = root / (mod.replace(".", "/") + ".lean")
        header_text = "".join(_read_import_header_lines(path))
        if not header_text:
            continue
        masked, _ = masks(header_text)
        for line in masked.splitlines():
            match = IMPORT_MOD_RE.match(line.strip())
            if match:
                imp = match.group(1)
                if imp.startswith(prefix) and imp in sub_set and imp != mod:
                    imported_internal.add(imp)
    sinks = sorted(sub_set - imported_internal)
    return sinks or submodules


def resolve_shake_targets(target: str = DEFAULT_TARGET, *, root: Path = ROOT) -> list[str]:
    """Resolve `target` to explicit module argument(s) for `lake shake`.

    When `<root>/<target>.lean` exists, passes `[target]` directly. When `target` is a glob-built
    library (`<root>/<target>.lean` absent, `<root>/<target>/` present), expands it to its sink
    (unimported leaf) modules.
    """
    parts = target.split(".")
    if all(barrel_gen.IDENT_PART.fullmatch(p) for p in parts):
        source_file = root.joinpath(*parts).with_suffix(".lean")
        source_dir = root.joinpath(*parts)
        if not source_file.is_file() and source_dir.is_dir():
            return discover_sink_modules(root, target)
    return [target]


def run_shake(target: str = DEFAULT_TARGET, *, root: Path = ROOT,
              timeout: int = DEFAULT_TIMEOUT) -> ShakeSummary:
    """Run `lake shake --force --keep-implied <targets...>` and summarize missing upstream imports."""
    try:
        targets = resolve_shake_targets(target, root=root)
    except ValueError as error:
        return ShakeSummary(
            target=target, missing_by_file={},
            warning=f"could not discover shake targets for `{target}`: {error}",
        )
    cmd = ["lake", "shake", "--force", "--keep-implied", *targets]
    display_cmd = (
        f"lake shake --force --keep-implied <{len(targets)} sink modules of {target}>"
        if len(targets) > 1
        else " ".join(cmd)
    )
    try:
        result = subprocess.run(
            cmd, cwd=root, env=scrubbed_env(), capture_output=True, text=True, timeout=timeout,
        )
    except subprocess.TimeoutExpired:
        return ShakeSummary(
            target=target, missing_by_file={},
            warning=f"`{display_cmd}` timed out after {timeout}s.",
        )
    except OSError as error:
        return ShakeSummary(
            target=target, missing_by_file={},
            warning=f"`{display_cmd}` could not run: {error.strerror or type(error).__name__}.",
        )
    missing = parse_shake_output(result.stdout, root=root)
    # `lake shake` exits 1 when it emits suggestions on stdout; treat any non-zero exit with empty
    # stdout (including silent signal/OOM kills such as SIGKILL/-9 or exit 137) as a tool error
    # rather than a clean 0-finding run.
    if result.returncode != 0 and not result.stdout.strip():
        stderr_lines = result.stderr.strip().splitlines()
        if stderr_lines:
            err_line = " ".join(stderr_lines[-1].replace("`", "'").split())[:200]
            warning = f"`{display_cmd}` exited {result.returncode}: `{err_line}`"
        elif result.returncode < 0:
            warning = (
                f"`{display_cmd}` was terminated by signal {-result.returncode} "
                "(possible OOM/kill; report incomplete)."
            )
        else:
            warning = (
                f"`{display_cmd}` exited {result.returncode} with no output "
                "(possible OOM/crash; report incomplete)."
            )
        return ShakeSummary(target=target, missing_by_file={}, warning=warning)
    return ShakeSummary(target=target, missing_by_file=missing)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--target", default=DEFAULT_TARGET,
                        help=f"Lean module target to shake (default {DEFAULT_TARGET})")
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT,
                        help=f"seconds before timing out (default {DEFAULT_TIMEOUT})")
    parser.add_argument("--github", action="store_true",
                        help="append Markdown report to $GITHUB_STEP_SUMMARY")
    args = parser.parse_args(argv)
    if args.timeout < 1:
        parser.error("--timeout must be positive")
    summary = run_shake(args.target, root=ROOT, timeout=args.timeout)
    markdown = summary.format_markdown()
    print(markdown, end="")
    if args.github and (summary_path := os.environ.get("GITHUB_STEP_SUMMARY")):
        with Path(summary_path).open("a", encoding="utf-8") as handle:
            handle.write("\n" + markdown)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
