#!/usr/bin/env python3
"""Point a reviewer at security theorems that assume something about an object they construct
(#5293).

Usage: python3 scripts/check_security_premises.py [--base REF | --all | --report | --list [PREFIX]]
           [--advisory] [--update-baseline] [--json FILE] [--summary-json]
           [--no-build-check] [--scan-output FILE] [--baseline FILE]

This is an advisory search for the rule "Security theorems" in AGENTS.md: on a pull request it
prints what it finds in the changed modules and does not fail. A security theorem may assume named
hardness assumptions, stated relative to the setup sampler or component they concern, that the
adversary is in the admitted class, and properties of components that the cited result takes as
given. It must not assume anything about an object that its proof constructs, whether from the
adversary or not (a reduction, distinguisher, simulator, extractor or hybrid): its advantage or
success, its membership in an adversary class, or its efficiency.

`scripts/SecurityPremises.lean` reads the built `.olean` files of the library, so it sees
elaborated statements. A *flagged premise* of a public theorem under `CslibFrontier/Crypto` or in
the namespace `Cslib.Crypto` is a hypothesis whose claim is `Negligible …`, an advantage or
success-probability inequality, a membership `… ∈ 𝒟` or abstract admissibility `Admissible …`,
an `IsPPT…`/`IsOraclePPT…` predicate or an `…Indistinguishable…` predicate, directly or after
unfolding a predicate of the library applied to it, and whose subject mentions a *constructed
object*: a definition of the Crypto tree that is a reduction, distinguisher, adversary, simulator,
extractor, key generator, scheme or similar program, or a distribution or game applied to an
adversary or scheme structure, as opposed to a game, experiment, advantage, ideal law, predicate
or encoding. Bound variables (the input adversary, generic components) never count. The checker
also flags a conclusion `∃ x, … Adv ≤ … Adv(B … x …)` whose bound holds only for some
existentially chosen parameters `x` of a constructed reduction `B`, since the reduction then is
not uniform. And it flags a *realization*: an equation saying that a variable that another premise
makes efficient or admissible (`hD : IsOraclePPT encBool D`) computes a constructed object applied
to another variable (`hreal : eval (prfRealGame family D n) = … nonceFnDistinguisher … (forger
n)`, from the Carter–Wegman theorems that #5347 deleted), so that the theorem takes the reduction
from the caller. The Lean file's docstring gives the exact rules and the known gaps.

`scripts/security_premises_baseline.json` records the flagged theorems that are known, one per
line, as `{theorem: {"module": source path, "premises": [binder names], "why": note}}`.
The conclusion counts as the premise `⊢`, and a premise without an accessible name, such as one
written with an arrow, as `#i` for the theorem's `i`-th binder. An entry is a deliberately
conditional lemma, named and documented as such (an *algebraic helper*, such as a concrete bound
in terms of `Adv(B_A)` that an asymptotic theorem consumes together with `B_A`'s efficiency proof),
a premise that the rule allows but the checker cannot tell apart (a named assumption about a
component the scheme uses, such as circular security or collision resistance of its hash, or the
hypothesis of a cited generic theorem), or a misformalization tracked under #5293. Its `why` says
which. An entry is a note that the item is known, so that the report does not repeat it. It is not
a clearance, and the number of entries does not measure progress.

The modules that a change touches are those it adds, modifies or deletes, against the merge base
of `--base` (default `origin/main`) and the working tree, as `scripts/check_changed_files.py`
computes them. A change that adds or modifies the checker or the baseline covers every module.

Pull requests run `--base REF --advisory`. It prints the differences from the baseline in the
touched modules (a flagged premise without an entry, an entry that no longer matches a flagged
premise, an entry without a `why`), emits a GitHub `::notice` when running in Actions, and
succeeds. A flagged premise is a prompt for the reviewer to open the statement, not a failure. The
scan still fails when it cannot run or the baseline is malformed, because that is a broken tool
and not a finding. `--report` prints every difference in every module and always succeeds; pushes
to `main` run it.

Without `--advisory`, `--base` and `--all` enforce, which CI no longer does and which remains for
local use: a difference in a touched module (`--all`: in any module) fails, and differences in
other modules are printed but do not fail, since a change can cause them without touching those
modules, for example by changing a definition that a flagged premise unfolds.

`--list [PREFIX]` ignores the baseline and prints every flagged theorem in the modules under the
path PREFIX. `--update-baseline` adds entries with an empty `why` for the unrecorded flagged
premises of the touched modules and removes their stale entries; fill in each `why`, which the
checker's unit tests require of the committed baseline.

This is a post-build check: it needs the outputs of `lake build CslibFrontier`, and refuses stale
ones unless `--no-build-check` is given.

The scan supplements review: a clean run is not evidence that a security theorem is right. It
does not judge vacuous or misdefined notions, games and assumptions; a wrong or nonstandard
assumption (such as an MLWE variant without the short secrets that ML-KEM's security needs);
anything outside `Cslib.Crypto`; or names and docstrings that overclaim. Its rules are syntactic
over elaborated terms, so some premises escape them: one that hides the constructed object in its
own definition body, a distribution applied only to numbers or functions, a bound without an
advantage-named constant, a caller-supplied object whose existence is what the theorem should
prove, and a realization stated other than as an equation.
"""

from __future__ import annotations

import argparse
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import sys
from typing import TypeVar

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_encoding_readability as cer  # noqa: E402
import lean_outputs as lo  # noqa: E402

BASELINE = ROOT / "scripts/security_premises_baseline.json"
TOOL = "scripts/SecurityPremises.lean"
BINARY_REL = ".lake/build/bin/security_premises"
# A change to the checker or its baseline covers every module, so that its own CI run shows
# whether the whole library still matches.
CHECKER_FILES = frozenset({TOOL, "scripts/check_security_premises.py",
                           "scripts/security_premises_baseline.json"})
UPDATE = "python3 scripts/check_security_premises.py --update-baseline"
RULE = "AGENTS.md, Security theorems"
CONCLUSION = "⊢"
_T = TypeVar("_T")


@dataclass(frozen=True)
class Hit:
    """A flagged theorem: its name, module path and line, and its flagged premises as
    `binder -> (kinds, constructed constants)`."""
    name: str
    path: str
    line: int
    premises: dict[str, tuple[tuple[str, ...], tuple[str, ...]]]


def module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def library_modules(root: Path) -> list[str]:
    """Every module of the library, from its sources."""
    return sorted(".".join(p.relative_to(root).with_suffix("").parts)
                  for p in (root / "CslibFrontier").rglob("*.lean"))


def parse(output: str) -> tuple[dict[str, Hit], dict]:
    """The hits and the summary line of `scripts/SecurityPremises.lean`'s output."""
    hits, summary = {}, {}
    for line in output.splitlines():
        row = json.loads(line)
        if not isinstance(row, dict):
            raise TypeError(f"expected JSON object row, got {type(row).__name__}")
        if "n" not in row:
            if not ({"theorems", "modules", "missing"} <= row.keys()):
                raise ValueError(f"unexpected security-premises scan row keys: {sorted(row)}")
            summary = row
            continue
        premises = {}
        for h in row["h"]:
            kinds, consts = premises.get(h["b"], ((), ()))
            premises[h["b"]] = (tuple(dict.fromkeys(kinds + tuple(h["k"]))),
                                tuple(dict.fromkeys(consts + tuple(h["c"]))))
        hits[row["n"]] = Hit(row["n"], module_path(row["m"]), row["l"], premises)
    return hits, summary


def validate_scan_summary(summary: dict, source: str = TOOL) -> None:
    """Fail closed when `scripts/SecurityPremises.lean` output lacks a summary or reports missing
    build outputs."""
    if not summary or "missing" not in summary:
        sys.exit(f"{source} produced incomplete output (missing summary row)")
    if summary.get("missing"):
        sys.exit(f"build outputs are missing for {len(summary['missing'])} module(s), e.g. "
                 f"{summary['missing'][0]}; run `lake build CslibFrontier` first")


def load_scan_file(path: Path, parse_fn: Callable[[str, str], _T], label: str = "") -> _T:
    """Read precomputed `scripts/SecurityPremises.lean` stdout from `path` and parse it."""
    try:
        output = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        sys.exit(f"cannot read scan output {path}: {exc}")
    try:
        return parse_fn(output, str(path))
    except (ValueError, KeyError, TypeError) as exc:
        suffix = f" {label}" if label else ""
        sys.exit(f"{path}: invalid SecurityPremises{suffix} scan output: {exc}")


def resolve_security_premises(root: Path = ROOT) -> list[str]:
    """Return the compiled `security_premises` command for `root` when present, executable, and
    at least as new as `scripts/SecurityPremises.lean`; otherwise fall back to
    `lake env lean --run scripts/SecurityPremises.lean`."""
    candidates = (
        (root / f"{BINARY_REL}.exe", root / BINARY_REL)
        if os.name == "nt"
        else (root / BINARY_REL,)
    )
    source = root / TOOL
    if not source.is_file():
        source = ROOT / TOOL
    for binary in candidates:
        if binary.is_file() and os.access(binary, os.X_OK):
            try:
                if not source.is_file() or binary.stat().st_mtime_ns >= source.stat().st_mtime_ns:
                    return [str(binary)]
            except OSError:
                pass
    return ["lake", "env", "lean", "--run", TOOL]


def security_premises_command(root: Path, *args: str) -> list[str]:
    """Build the command argv for `SecurityPremises` (native binary when fresh, else fallback)."""
    return [*resolve_security_premises(root), *args]


def run_lean_scan(root: Path, build_dir: Path, lines: list[str], *extra_args: str) -> str:
    """Run `scripts/SecurityPremises.lean` (via compiled `security_premises` when fresh, else
    `lake env lean --run`) with `lines` on stdin and return its stdout."""
    cmd = security_premises_command(root, str(build_dir), *extra_args)
    out = subprocess.run(cmd, cwd=root, input="\n".join(lines) + "\n",
                         capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"{TOOL} failed:\n{out.stderr or out.stdout}")
    return out.stdout


def _hits_from_output(output: str, source: str = TOOL) -> dict[str, Hit]:
    """Parse `scripts/SecurityPremises.lean` output and fail closed on missing build outputs."""
    hits, summary = parse(output)
    validate_scan_summary(summary, source)
    return hits


def load_scan_output(path: Path) -> dict[str, Hit]:
    """Read precomputed `scripts/SecurityPremises.lean` stdout from `path`."""
    return load_scan_file(path, _hits_from_output)


def scan(root: Path, build_dir: Path) -> dict[str, Hit]:
    """Run the Lean reader over every library module."""
    return _hits_from_output(run_lean_scan(root, build_dir, library_modules(root)))


def load_baseline(path: Path) -> dict[str, dict]:
    data = json.loads(path.read_text(encoding="utf-8"))
    ok = isinstance(data, dict) and all(
        isinstance(v, dict) and set(v) == {"module", "premises", "why"}
        and isinstance(v["module"], str) and isinstance(v["why"], str)
        and isinstance(v["premises"], list) and bool(v["premises"])
        and all(isinstance(p, str) and bool(p.strip()) for p in v["premises"])
        for v in data.values())
    if not ok:
        sys.exit(f"{path}: expected a JSON object from theorem names to "
                 '{"module": path, "premises": [nonempty binders], "why": justification}')
    return data


def baseline_text(entries: dict[str, dict]) -> str:
    """One entry per line, grouped by module, so concurrent edits rarely touch the same lines."""
    order = sorted(entries, key=lambda n: (entries[n]["module"], n))
    lines = [f" {json.dumps(n, ensure_ascii=False)}: "
             + json.dumps({"module": entries[n]["module"],
                           "premises": sorted(entries[n]["premises"]),
                           "why": entries[n]["why"]}, ensure_ascii=False)
             for n in order]
    return "{\n" + ",\n".join(lines) + ("\n" if lines else "") + "}\n"


@dataclass(frozen=True)
class Problems:
    """Differences from the baseline: unrecorded flagged premises as `(hit, binders)`, entries
    that no longer match as `(theorem, entry, stale binders)`, and entries without a
    justification."""
    new: list[tuple[Hit, list[str]]]
    stale: list[tuple[str, dict, list[str]]]
    unjustified: list[str]

    def __len__(self) -> int:
        return len(self.new) + len(self.stale) + len(self.unjustified)


def compare(hits: dict[str, Hit], baseline: dict[str, dict], paths: set[str] | None) -> Problems:
    """The differences in the modules `paths` (every module when `None`)."""
    def scoped(path: str) -> bool:
        return paths is None or path in paths
    new, stale, unjustified = [], [], []
    for name, hit in sorted(hits.items(), key=lambda i: (i[1].path, i[1].line, i[0])):
        if not scoped(hit.path):
            continue
        recorded = set(baseline.get(name, {}).get("premises", ()))
        missing = [b for b in hit.premises if b not in recorded]
        if missing:
            new.append((hit, missing))
    for name, entry in sorted(baseline.items(), key=lambda i: (i[1]["module"], i[0])):
        hit = hits.get(name)
        if not (scoped(entry["module"]) or (hit and scoped(hit.path))):
            continue
        gone = [b for b in entry["premises"] if not hit or b not in hit.premises]
        if not hit or not entry["premises"] or gone or hit.path != entry["module"]:
            stale.append((name, entry, gone))
        if not entry["why"].strip():
            unjustified.append(name)
    return Problems(new, stale, unjustified)


def outside(everywhere: Problems, here: Problems) -> Problems:
    """The differences of `everywhere` that are not in `here`."""
    return Problems([p for p in everywhere.new if p not in here.new],
                    [p for p in everywhere.stale if p not in here.stale],
                    [p for p in everywhere.unjustified if p not in here.unjustified])


def checker_changed(root: Path, ref: str, files: frozenset[str] = CHECKER_FILES) -> bool:
    """Whether the change adds or modifies the checker or its baseline."""
    added, modified = cer.ccf.changed_files(root, ref)
    return bool(files.intersection(added + modified))


def describe(hit: Hit, binders: list[str]) -> list[str]:
    out = [f"  {hit.path}:{hit.line}: {hit.name}"]
    for b in binders:
        kinds, consts = hit.premises[b]
        what = "conclusion" if b == CONCLUSION else f"premise {b}"
        out.append(f"    {what}: {', '.join(kinds)} about {', '.join(f'`{c}`' for c in consts)}")
    return out


def report(problems: Problems, advisory: bool = False) -> str:
    """The differences as text: as failures to fix, or with `advisory` as prompts for a reviewer."""
    out = []
    if problems.new:
        out += ["Premises about an object that the theorem's proof constructs, which the baseline "
                f"does not record ({RULE}). Each is a prompt to open the statement, not a "
                "failure. A theorem presented as a cited result must not assume its reduction's "
                "advantage, class membership or efficiency; a deliberately conditional lemma (an "
                "algebraic helper, such as a bound in terms of `Adv(B_A)`) says so in its name "
                f"and docstring. `{UPDATE}` records an item as known." if advisory else
                "Security theorems may not assume anything about an object that their proof "
                f"constructs, from the adversary or not ({RULE}). Prove the premise instead: "
                "certify the "
                "reduction with an efficiency witness (`isPPT_…`, `isOraclePPT_…` or a "
                "circuit-size bound) and apply the named hardness assumption to it. "
                "A deliberately conditional lemma (an algebraic helper, such as a bound in terms "
                "of `Adv(B_A)`) must say so in its name and docstring and needs a baseline entry "
                f"with a justification (`{UPDATE}`, then fill in `why`).", ""]
        for hit, binders in problems.new:
            out += describe(hit, binders)
    if problems.stale:
        out += ([""] if out else []) + [
            f"Baseline entries that no longer match a flagged premise (`{UPDATE}` drops them):"
            if advisory else
            "Baseline entries that no longer match a flagged premise; remove or update them in "
            f"the same change (`{UPDATE}`):"]
        for name, entry, gone in problems.stale:
            if gone:
                detail = f" (no longer flagged: {', '.join(gone)})"
            elif not entry["premises"]:
                detail = " (no recorded premises)"
            else:
                detail = " (module moved)"
            out.append(f"  {entry['module']}: {name}{detail}")
    if problems.unjustified:
        out += ([""] if out else []) + ["Baseline entries without a justification (`why`):"]
        out += [f"  {name}" for name in problems.unjustified]
    return "\n".join(out)


def is_compiler_aux(hit: Hit) -> bool:
    """Whether `hit` is a compiler-generated matcher or congruence theorem (line 0)."""
    return hit.line == 0 and (".match_" in hit.name or ".congr_eq" in hit.name)


def write_json(path: str, payload: dict) -> None:
    """Write formatted JSON to `path`, or stdout when `path == '-'`."""
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if path == "-":
        sys.stdout.write(rendered)
    else:
        target = Path(path)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(rendered, encoding="utf-8")


def summary_data(hits: dict[str, Hit], baseline: dict[str, dict] | None = None,
                 problems: Problems | None = None, elsewhere: Problems | None = None,
                 scope_text: str | None = None) -> dict:
    """Machine-readable counts of flagged premises, baseline entries, and stale/new drift."""
    aux_count = sum(1 for h in hits.values() if is_compiler_aux(h))
    kind_counts = Counter(
        kind for h in hits.values() for kinds, _ in h.premises.values() for kind in kinds
    )
    data: dict = {
        "flagged_theorems": len(hits),
        "user_flagged_theorems": len(hits) - aux_count,
        "compiler_aux_flagged_theorems": aux_count,
        "flagged_premises": sum(len(h.premises) for h in hits.values()),
        "premises_by_kind": dict(sorted(kind_counts.items())),
    }
    if scope_text is not None:
        data["scope"] = scope_text
    if baseline is not None:
        data["baseline_total"] = len(baseline)
    if problems is not None:
        new_aux = sum(1 for h, _ in problems.new if is_compiler_aux(h))
        stale_list = [
            {
                "name": name,
                "module": entry["module"],
                "stale_premises": gone,
                "reason": (
                    f"no longer flagged: {', '.join(gone)}"
                    if gone
                    else ("no recorded premises" if not entry["premises"] else "module moved")
                ),
            }
            for name, entry, gone in problems.stale
        ]
        elsewhere_count = len(elsewhere) if elsewhere else 0
        data.update({
            "new_count": len(problems.new),
            "new_user_count": len(problems.new) - new_aux,
            "new_compiler_aux_count": new_aux,
            "stale_baseline_count": len(problems.stale),
            "stale_baseline": stale_list,
            "unjustified_baseline_count": len(problems.unjustified),
            "elsewhere_count": elsewhere_count,
            "ok": not bool(problems),
        })
    return data


def json_report(mode: str, hits: dict[str, Hit], baseline: dict[str, dict] | None = None,
                problems: Problems | None = None, elsewhere: Problems | None = None,
                scope_text: str | None = None) -> dict:
    """Full structured export of flagged security premises and baseline differences."""
    base = baseline or {}
    items = []
    for _, hit in sorted(hits.items(), key=lambda i: (i[1].path, i[1].line, i[0])):
        entry = base.get(hit.name)
        recorded = set(entry["premises"]) if entry else set()
        items.append({
            "name": hit.name,
            "module": hit.path,
            "line": hit.line,
            "compiler_aux": is_compiler_aux(hit),
            "baselined": entry is not None,
            "baseline_why": entry["why"] if entry else None,
            "premises": [
                {
                    "binder": binder,
                    "kinds": list(kinds),
                    "constants": list(consts),
                    "baselined": binder in recorded,
                }
                for binder, (kinds, consts) in hit.premises.items()
            ],
        })
    payload: dict = {
        "schema_version": 1,
        "tool": "check_security_premises",
        "mode": mode,
        "summary": summary_data(hits, baseline, problems, elsewhere, scope_text),
        "hits": items,
    }
    if problems is not None:
        payload["differences"] = {
            "new": [
                {
                    "name": hit.name,
                    "module": hit.path,
                    "line": hit.line,
                    "compiler_aux": is_compiler_aux(hit),
                    "premises": [
                        {
                            "binder": b,
                            "kinds": list(hit.premises[b][0]),
                            "constants": list(hit.premises[b][1]),
                        }
                        for b in binders
                    ],
                }
                for hit, binders in problems.new
            ],
            "stale_baseline": payload["summary"]["stale_baseline"],
            "unjustified_baseline": list(problems.unjustified),
        }
    return payload


def listing(hits: dict[str, Hit], prefix: str) -> str:
    chosen = sorted((h for h in hits.values() if h.path.startswith(prefix)),
                    key=lambda h: (h.path, h.line, h.name))
    out = [line for hit in chosen for line in describe(hit, list(hit.premises))]
    return "\n".join(out + [f"{len(chosen)} flagged theorem(s)"])


def update(hits: dict[str, Hit], baseline: dict[str, dict], paths: set[str] | None
           ) -> dict[str, dict]:
    """The baseline with the entries of the modules `paths` (all when `None`) matching `hits`:
    existing justifications are kept, new entries get an empty one."""
    def scoped(path: str) -> bool:
        return paths is None or path in paths
    updated = {name: entry for name, entry in baseline.items()
               if not (scoped(entry["module"]) or (name in hits and scoped(hits[name].path)))}
    for name, hit in hits.items():
        if scoped(hit.path):
            old = baseline.get(name, {})
            updated[name] = {"module": hit.path, "premises": sorted(hit.premises),
                             "why": old.get("why", "")}
    return updated


def resolve_repo_path(root: Path, override: Path | None, default_rel: str) -> Path:
    if override is None:
        return root / default_rel
    return override if override.is_absolute() else root / override


def add_common_audit_args(parser: argparse.ArgumentParser, update_help: str, json_subject: str,
                          scan_flag: str, default_baseline: Path | None) -> None:
    scan_cmd = f"{TOOL} {scan_flag}" if scan_flag else TOOL
    parser.add_argument("--update-baseline", action="store_true", help=update_help)
    parser.add_argument("--json", metavar="FILE",
                        help=f"write structured {json_subject} JSON to FILE (or `-` for stdout)")
    parser.add_argument("--summary-json", action="store_true",
                        help="print compact JSON metrics and stale-baseline entries to stdout")
    parser.add_argument("--no-build-check", action="store_true",
                        help="do not check that the build outputs are current")
    parser.add_argument("--scan-output", type=Path, default=None, metavar="FILE",
                        help=f"read precomputed `{scan_cmd}` output from FILE instead of spawning "
                             "Lean")
    parser.add_argument("--baseline", type=Path, default=default_baseline)


def add_scoped_audit_args(parser: argparse.ArgumentParser, list_subject: str, advisory_note: str,
                          update_help: str, json_subject: str, scan_flag: str,
                          default_baseline: Path | None) -> None:
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--base", default="origin/main",
                       help="check the modules changed since the merge base with this revision "
                            "(default origin/main)")
    scope.add_argument("--all", action="store_true", help="check every module")
    scope.add_argument("--report", action="store_true",
                       help="report every difference from the baseline and succeed")
    scope.add_argument("--list", nargs="?", const="", metavar="PREFIX",
                       help=f"ignore the baseline and list every {list_subject}; always succeeds")
    parser.add_argument("--advisory", action="store_true",
                        help="print the differences in the checked modules as prompts for a "
                             f"reviewer and succeed, instead of failing on them{advisory_note}")
    add_common_audit_args(parser, update_help, json_subject, scan_flag, default_baseline)


def validate_scoped_args(parser: argparse.ArgumentParser, args: argparse.Namespace) -> None:
    if (args.report or args.advisory or args.list is not None
            or args.json or args.summary_json) and args.update_baseline:
        parser.error("--report, --advisory, --list, --json and --summary-json do not combine "
                     "with --update-baseline")
    if args.json == "-" and args.summary_json:
        parser.error("--json - and --summary-json both write JSON to stdout")


def require_build_outputs(no_build_check: bool,
                          targets: tuple[str, ...] = ("CslibFrontier",)) -> None:
    if not no_build_check and not lo.lake_outputs_current(targets):
        sys.exit(f"build outputs are missing or stale; run `lake build {' '.join(targets)}` "
                 "(or pass --no-build-check)")


def emit_json_outputs(args: argparse.Namespace, json_fn: Callable[[], dict],
                      summary_fn: Callable[[], dict]) -> bool:
    if args.json:
        write_json(args.json, json_fn())
    if args.summary_json:
        write_json("-", summary_fn())
    return args.json == "-" or args.summary_json


def resolve_scoped_paths(args: argparse.Namespace, root: Path,
                         is_checker_changed: Callable[[Path, str], bool],
                         label: str, stdout_json: bool) -> tuple[set[str] | None, str]:
    whole = args.all or args.report
    if not whole and is_checker_changed(root, args.base):
        whole = True
        if not stdout_json:
            print(f"This change edits the {label} checker or its baseline, so every "
                  f"module is {'reported' if args.advisory else 'enforced'}.")
    paths = None if whole else cer.touched_modules(root, args.base)
    return paths, ("every module" if whole else f"{len(paths)} changed module(s)")


def report_ratchet_result(errors: list[str], fail_header: str, pass_msg: str) -> int:
    if errors:
        print(fail_header, file=sys.stderr)
        for err in errors:
            print(f"  {err}", file=sys.stderr)
        return 1
    print(pass_msg)
    return 0


def finish_scoped_audit(args: argparse.Namespace, stdout_json: bool, problems, elsewhere,
                        report_fn, summary: str, title: str, elsewhere_why: str,
                        clean_suffix: str, github_actions: bool, report_extra: str = "") -> int:
    if args.report:
        if not stdout_json:
            if problems:
                print(report_fn(problems, advisory=True) + "\n")
            if report_extra:
                print(report_extra + "\n")
            print(f"{summary}; report only, nothing is enforced.")
        return 0
    if args.advisory:
        if not stdout_json:
            if problems:
                print(report_fn(problems, advisory=True) + "\n")
                if github_actions:
                    print(f"::notice title={title} (advisory)::{len(problems)} difference(s) from "
                          "the baseline in the modules this change touches, for the reviewer to "
                          "open; see the step log. Nothing is enforced.")
            more = len(elsewhere) if elsewhere else 0
            print(f"{summary}; advisory, nothing is enforced."
                  + (f" {more} more difference(s) in modules this change does not touch; "
                     "`--report` lists them." if more else ""))
        return 0
    if elsewhere and not stdout_json:
        print("Not enforced: differences from the baseline in modules this change does not touch. "
              "They fail the next change to those modules. A change can cause them without "
              f"touching those modules, {elsewhere_why}; if this one did, fix them here.\n\n"
              + report_fn(elsewhere) + "\n")
        if github_actions:
            print(f"::notice title={title}::{len(elsewhere)} difference(s) from the baseline in "
                  "modules this change does not touch; see the step log.")
    if problems:
        print(report_fn(problems), file=sys.stderr)
        return 1
    if not stdout_json:
        print(f"{summary}; {clean_suffix}.")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    add_scoped_audit_args(
        parser, "flagged theorem in the modules under the path PREFIX",
        "; pull requests run `--base REF --advisory`",
        "record the flagged premises of the checked modules",
        "flagged-premise and baseline", "", BASELINE,
    )
    args = parser.parse_args(argv)
    validate_scoped_args(parser, args)
    require_build_outputs(args.no_build_check)
    hits = (load_scan_output(args.scan_output)
            if args.scan_output is not None else scan(ROOT, lo.DEFAULT_BUILD_DIR))
    stdout_json = args.json == "-" or args.summary_json
    if args.list is not None:
        chosen = {n: h for n, h in hits.items() if h.path.startswith(args.list)}
        if not emit_json_outputs(args,
                                 lambda: json_report("list", chosen, scope_text=args.list or "all"),
                                 lambda: summary_data(chosen, scope_text=args.list or "all")):
            print(listing(hits, args.list))
        return 0
    baseline = load_baseline(args.baseline) if args.baseline.exists() else {}
    paths, scope_text = resolve_scoped_paths(args, ROOT, checker_changed, "security-premise",
                                             stdout_json)
    if args.update_baseline:
        updated = update(hits, baseline, paths)
        args.baseline.write_text(baseline_text(updated), encoding="utf-8")
        empty = sorted(n for n, e in updated.items() if not e["why"].strip())
        print(f"Wrote {args.baseline} for {scope_text}."
              + (f" Fill in `why` for: {', '.join(empty)}." if empty else ""))
        return 0
    problems = compare(hits, baseline, paths)
    elsewhere = (outside(compare(hits, baseline, None), problems)
                 if not args.report and paths is not None else None)
    mode_name = "report" if args.report else ("advisory" if args.advisory else "enforce")
    emit_json_outputs(args,
                      lambda: json_report(mode_name, hits, baseline, problems, elsewhere,
                                          scope_text),
                      lambda: summary_data(hits, baseline, problems, elsewhere, scope_text))
    status = (f"{len(hits)} flagged theorem(s), {len(baseline)} baseline entries, "
              f"checking {scope_text}")
    return finish_scoped_audit(
        args, stdout_json, problems, elsewhere, report, status, "Security premises",
        "for example by changing a definition that a flagged premise unfolds",
        "every flagged premise is recorded", os.environ.get("GITHUB_ACTIONS") == "true")


if __name__ == "__main__":
    sys.exit(main())
