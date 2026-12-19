# Building, validation and file rules

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## Lean development: use the Lean MCP server first

Bootstrap a cold checkout with `scripts/cache/ensure.sh` before Lean elaboration or building.
Retry when needed artifacts are missing or toolchain/dependency changes require new ones;
a new commit or branch switch alone does not require a manual bootstrap if outputs are warm.
MCP's `lean_build(fetch_cache=true)` fetches Mathlib's cache, not cslib-frontier's. Cache misses
or download failures leave Lean to compile missing outputs. The helper's actual retry behavior
and opt-out for warm local builds are documented in [the cache guide](../scripts/cache/README.md).

Use MCP goal inspection, diagnostics and theorem search while iterating. When a build is needed,
use `scripts/build.sh <affected modules and representative clients> --wfail --iofail`;
reserve `scripts/check.sh --quick --no-full-fallback` for local validation checkpoints.
`scripts/build.sh [Lake build arguments]`, `scripts/check.sh` and `scripts/worktree.sh create`
run the same bootstrap automatically. Bare `lake` and MCP commands do
not invoke it. If MCP tools are unavailable, say so and use the smallest shell check.

Use `scripts/worktree.sh` for isolated worktrees; follow its
[cache and isolation guidance](../scripts/cache/README.md). Exported API changes can rebuild
dependents; proof edits can too when axiom dependencies change or a client uses `import all`.
See [the module-system guidance](../CONTRIBUTING.md#public-surface-under-the-module-system).

## Validation sequence

```bash
lake build --wfail --iofail @cslib-frontier CslibFrontierResults
lake exe mk_all --check
lake test --wfail --iofail
lake lint && lake lint -- CslibFrontierResults.Registry
python3 -B scripts/lint_style.py
lake exe checkInitImports
```

`scripts/check.sh` runs every locally reproducible step of CI's `source-checks` and `lean-checks`
jobs, whose results feed the required `ci-checks` aggregator (`lean-checks` and `full_check.py`
pass `CslibFrontierResults` and `CslibFrontierTests`, `lake test`'s library driver, directly to
`lake build --wfail --iofail` alongside `@cslib-frontier` so ready registry and test modules
overlap with library compilation). `scripts/full_check.py` lists the
steps and records why the remaining ones stay CI-only. The manual checks catch source and link
drift in the maintained manual pages.
For Lean, dependency or build changes, all of these must pass on the final source revision before
integration. A successful hosted run covering that revision supplies full validation; do not
repeat it locally merely to satisfy a second reporting requirement. Run local full validation
(`scripts/check.sh`) only when explicitly requested or hosted coverage is unavailable; changes
to validation machinery also need direct checks of the changed behavior. The required `ci-checks` always
checks source validation. A PR confined to allowlisted prose
can skip the Lean job. Merge groups still run it. The HTTP origin suite runs on main and on
PR or queue changes outside the known Lean, bibliography and prose paths, and `lean-checks` skips
its Lean-fixture Python tooling unit tests on PR and merge-group diffs confined to library, test and
result-entry Lean modules (excluding `CslibFrontierResults/Registry.lean`), `references.bib`,
`prose_path` and `manual/` Markdown (`main` pushes and manual runs always run them, and
`source-checks` always runs the non-Lean Python unit tests). Set the repository
variable `FORCE_FULL_CI=1` to schedule full selection on every event. On `pull_request` runs,
`source-checks` (and local `scripts/check.sh`) runs these source-only ratchets against the base
(in addition to `scripts/check_encoding_readability.py --base REF`):
`scripts/check_root_namespaces.py --base REF` (also run by `--quick` on changed `CslibFrontier/`
modules; pushes and merge groups run `--report`) to block newly introduced exported named
declarations outside `Cslib.*` and `Turing.*`;
`scripts/check_hardness_assumptions.py --check-locator-ratchet --base REF` to block net-new
`locator not verified` entries in `scripts/hardness_assumptions_baseline.json` and
`manual/programs-crypto-and-probability/assumptions.md`;
`scripts/check_reduction_witnesses.py --check-gap-ratchet --base REF` to block net-new or
downgraded `gap` entries (by exact declaration name) in `scripts/reduction_witnesses_baseline.json`
(new reductions ship with a direct efficiency witness, a verified `via_certified_program` entry,
or a justified `exempt` entry; multi-headline generic reductions beyond the single-headline
`scope: "instance"` schema should be certified directly or extend that schema rather than adding a
new `gap`);
`scripts/check_foundations_layering.py --base REF` to block new imports from
`CslibFrontier/Foundations/` into any `CslibFrontier.*` top-level prefix outside `Foundations`,
`Init`, and `Tactic` (preserving pre-existing edges, renames within `Foundations/`, and renames of
downstream modules already imported by that file; when splitting or narrowing a downstream module
used by `Foundations/`, hoist the shared dependency into `Foundations/`—or import upstream `Cslib.*`
directly—or move the consumer into the downstream domain, since submodule prefixes are not
assumed narrower); and
`scripts/check_hygiene.py --added-only --base REF --max-lines 2000 --lines-only` to cap newly added
`.lean` files under `CslibFrontier/` and `CslibFrontierTests/` at 2,000 lines, excluding renames
(split larger new modules into focused submodules; `Source hygiene` also rejects top-level `opaque`
declarations in `CslibFrontier/`, while `CslibFrontierTests/` may still use `opaque` for
stuck-reduction tactic tests). Also on `pull_request` runs,
`lean-checks` (and local `scripts/check.sh` / `--quick` after building) runs
`scripts/frontier_lint.py dead-code --base REF` against compiled `.olean`/`.ilean` outputs to catch
newly introduced or refactor-orphaned unattributed `private` declarations under `CslibFrontier/`
(exempting `import all` targets and `## Main ...` module-docstring entries) and orphaned
`private def`/`abbrev` helpers under `CslibFrontierTests/` (never
`private theorem`/`lemma`; additionally exempting `: Unit` / `: PUnit` tactic-check `def`s,
documented parameterless `where` structure witnesses, and `-- shake: keep`), unused plain private
imports of tracked single-tactic `Mathlib.Tactic.*` and leaf pure-tactic `CslibFrontier.Tactic.*`
modules (excluding `public`, `meta`, `import all` and unlisted modules; honoring `-- shake: keep`
and `-- shake: keep-all`), and exact or same-phase subsumed duplicate imports (preserving valid
`public import` + `import all` and cross-phase `import` + `meta import` pairs; pre-existing
findings in modified or renamed files and `scripts/dead_code_baseline.json`, which may only
shrink, are noted without blocking; `--report` audits built modules), and
`scripts/frontier_lint.py projections --base REF` against compiled `.olean` outputs to block
newly introduced or unbaselined depth-≥2 `Prod`/`PProd`/`Sigma`/`PSigma` positional projection
chains (including `let`-bound projection aliases) against `scripts/projection_chains_baseline.json`
(per-finding multiset baseline ratcheting strictly downward relative to `$BASE`, honoring renames,
with stale baseline entries guarded against `$BASE`; pushes and merge groups run `--report`). On
`pull_request` runs,
`lean-checks` also runs declaration linting scoped to affected library modules (`scripts/quick_check.py
--lint-only`, falling back to whole-library `lake lint` when changes are unsupported or exceed
thresholds; `#5163`) and uploads `lean-advisory-notices` (including `scripts/parallel_defs.py`,
Lean-native `scripts/frontier_lint.py tactics`, and `scripts/frontier_lint.py dead-code
--pure-imports --base REF` for unused plain private imports and unused or proof-only `public
import`s of pure-lemma `CslibFrontier.*` modules in library `module` files) right after linting,
`pr-notices` posts
early source and PR-description advisory notices (`scripts/proof_copies.py`,
`scripts/proof_lengths.py` — also flagging long unnamed `example` proofs (`> 60` lines) and
`;`-packing (crossing review thresholds, including newly added proofs with `>= 1` packed semicolon
and modified proofs that newly cross or grow in raw and unpacked lines, or any modified proof adding
net-new packed semicolons without reducing unpacked lines),
`scripts/check_hub_impact.py` — reporting modified modules with
`>= 500` transitive importers and newly added cross-topic `public import`s of low-fan-in heavy-leaf
modules (`>= 100` incremental transitive public library dependencies),
`scripts/check_pr_names.py`, and `scripts/check_quality_pass.py` — checking post-`#10911` library PR
descriptions for the template's standalone `Quality pass:` header (or colonless `Quality pass`
immediately followed by a `Q1`–`Q5` list line), `-`/`*` `Q1`–`Q5` list lines,
and wrapped answers, with a non-blocking format advisory for other layouts; `policy/review.md`'s
author-review requirement still applies to every accepted format), and the `Guide` workflow
(`scripts/ci/select_guide.py`) skips `.lake` restoration and compilation when a PR touches nothing
in `CslibFrontierGuide`'s transitive import closure. Merge groups and pushes to `main` run no
declaration linting; the `Daily lint` workflow (`.github/workflows/daily-lint.yml`) runs
whole-library `lake lint` plus `lake lint -- CslibFrontierResults.Registry` on `main` once a day,
so non-local linters check the combined library environment and `CslibFrontierResults.Registry`
(declaration-free `CslibFrontierResults/Entries*` modules are excluded from `batteries/runLinter`
and instead checked by `lake build CslibFrontierResults`, `scripts/results_registry.py --compiled`,
and `scripts/lint_style.py`), and opens an issue when it fails. Manual runs of `Lean Action CI`
still run both `lake lint` commands, and PR `scripts/quick_check.py --lint-only` includes
`CslibFrontierResults.Registry` whenever it is affected or scoped linting falls back. The whole-library advisory security-premise, reduction-witness and
named-assumption reports run once a day in `Daily lint`, after its lint and without affecting its
result (PRs check changed modules). Merge groups build the same targets with Lake's
`--fail-fast`, so the first failed module ends the build and a breaking entry is ejected sooner;
pull requests, pushes and manual runs build every target and report every error.

During development, check affected modules and representative clients before requesting review;
a PR may use CI for the full run. For documentation-only changes, check consistency, links and
any Lean examples introduced; a local whole-library rebuild is unnecessary.

At local validation checkpoints, `scripts/check.sh --quick --no-full-fallback [--base REF]`
builds changed Lean modules and their transitive importing clients, checks import aggregates and
runs the source-only lints. It compares with the merge base of local `origin/main` and does not
fetch. It is not full validation. Exit status 3 means the change is outside what quick mode
supports: run focused checks for the changed files and representative clients, and leave the full
run to hosted CI. `scripts/check.sh --focused` applies the same guard and can defer the unchanged
global axiom test leaf (`CslibFrontierTests.Axioms`) to full CI. It lists deferred targets. Both
modes can plan a library edit alongside ordinary prose or additions to the bibliography. Documentation-only
checks need not invoke quick mode.

`lake exe mk_all` regenerates `CslibFrontier.lean` after adding a library file. Lake builds
`CslibFrontierResults/` and `CslibFrontierTests/` from `.submodules` globs (`roots = []`), so
neither has an aggregator to update; see
[What belongs in CslibFrontierTests](#what-belongs-in-cslibfrontiertests) for which tests belong
there.
Newly added test files under `CslibFrontierTests/` must use
`module` (unless opting out with `-- module: exempt (<reason>)` for intentional internal,
metaprogramming or axiom tests per `CONTRIBUTING.md`) and `-- upstream: local-only (<reason>)`
(such as `-- upstream: local-only (tests)`), checked by `scripts/check_changed_files.py`.
Any test that reads a committed file with `include_str` records the committed file's SHA-256
hash in the test module (as in `CslibFrontierTests/KiCad/NetlistSubckt.lean`), rather than adding
library-wide `needs` on `CslibFrontierTests` in `lakefile.toml` (which invalidates every test
module's cache trace), so regenerating a fixture updates and rebuilds the test module.

### What belongs in CslibFrontierTests

Keep `CslibFrontierTests/` for tests that add independent value beyond library compilation:

- **Permanent regression and CI-linked tests (keep in `CslibFrontierTests/`):**
  - *Metaprogramming and automation:* tactics, macros, elaborators, custom commands
    (`enc_structure`/`dec_structure`), and linters (`#guard_msgs`).
  - *Executable semantics, encodings, and axioms:* concrete `decide` evaluations of executable
    models (machines, circuits, netlists/KiCad), encoding-layout preservation equalities ("encoded
    words unchanged"), [`CslibFrontierTests/Axioms.lean`](../CslibFrontierTests/Axioms.lean), and
    reduced-axiom `#print axioms` guards.
  - *Assumptions, manual examples, and temporary API clients:* assumption nonvacuity and
    falsifiability tests linked from
    [`manual/programs-crypto-and-probability/assumptions.md`](../manual/programs-crypto-and-probability/assumptions.md)
    (`scripts/check_hardness_assumptions.py`), complete checked example clients referenced by the
    Operator's Manual (`scripts/check_operator_manual.py`), and temporary `module` usability clients
    where no library client exists yet
    ([public surface](../CONTRIBUTING.md#public-surface-under-the-module-system)).
- **Boundary and non-vacuity witnesses (not one file per PR):** Do not create a new per-module
  `CslibFrontierTests/<Module>.lean` for ordinary mathematics or CS formalizations. Discharge
  non-vacuity through downstream library theorems or constructions, an inline `private example` in
  the defining library module (avoid `private instance`, which fails on non-classes and stays
  local under `module`, and avoid unreferenced `private def`/`theorem`, which
  `scripts/frontier_lint.py dead-code` rejects), or—when a standalone test is genuinely needed for
  a leaf definition's subtle boundary—an entry in an existing subsystem test file.
- **Retiring subsumed witnesses:** A standalone witness-only example may be deleted only when
  downstream library theorems (such as constructions/upper bounds, separations/lower bounds, or
  clients exhibiting concrete qualifying members) establish the *specific property* it checks: a
  positive construction or upper bound does not subsume a negative/failing instance, boundary-guard
  check (#11154, #12128, #12136), or assumption falsification test, and files linked by
  `assumptions.md` or the Operator's Manual must not be deleted without updating those references.
  Keep tactic/macro tests, bit-level encoding checks, and executable `decide` evaluations.
- **Never add:** `#check`-only tests, bare `rfl` restatements, or 1-to-1 theorem-mirror test files.

## File rules

1. **Path and namespace mirror cslib.** `CslibFrontier/Foundations/Data/Encoding.lean` is destined
   for `Cslib/Foundations/Data/Encoding.lean`; multi-tape machine files use the upstream root
   namespace `Turing`, everything else `Cslib.*` as upstream does. Place Mathlib-candidate
   declarations under `Cslib.ForMathlib.<OriginalFQN>` rather than directly in shared Mathlib or
   root namespaces, and keep file-local helpers `private`. Do not use `Cslib.<MathlibNs>` directly,
   because shadowing a Mathlib namespace under `Cslib` triggers `linter.ambiguousOpen` when both
   are open. `scripts/check_root_namespaces.py` enforces this on pull requests as a diff-based
   ratchet, exempting `submitted`, `vendored`, and `merged` upstream copies (rule 5).
2. **File template:** use the Apache header below, `module`, an `-- upstream:` marker,
   `public import` for API dependencies and plain `import` for proof-only dependencies (newly added
   test files under `CslibFrontierTests/` likewise use `module` —
   unless opting out with `-- module: exempt (<reason>)` for intentional internal, metaprogramming
   or axiom tests per `CONTRIBUTING.md` — and `-- upstream: local-only (<reason>)`, checked by
   `scripts/check_changed_files.py`). After edits,
   prune unused imports and demote proof-only `public import`s to plain `import` (for imports,
   `scripts/check_hygiene.py` unconditionally rejects bare `import Mathlib` and bare
   `import Mathlib.Tactic` umbrella imports across all maintained Lean source sets, and
   `scripts/frontier_lint.py dead-code` gates only its tracked table of plain private tactic modules
   (while `--pure-imports` posts advisory notices for other unused private and pure-lemma imports),
   so over-broad imports still need manual review; add `-- shake: keep` only when an
   implicitly used import would otherwise be flagged by a dead-import check). Add a
   module docstring
   describing the actual API, with applicable `## Main definitions`, `## Main results` and
   `## References` sections; omit empty sections. Use `public section` with `private` helpers, or
   per-declaration `public`. Add `@[expose]` only to definitions whose bodies downstream clients
   need to unfold; do not default to blanket exposure. For each of the module's new or changed
   non-exposed `public` `def`s (including inside `public section`) appearing in public statements
   (theorem types, or definition/instance types, exposed bodies or fields), provide the public
   interface external `module` clients need without `import all`: equation or `_iff` lemmas,
   behavioral specifications or bounds (for opaque programs, constructions or values), provided
   operations (for abstract handle types), or—for a predicate—intro lemmas where callers must
   discharge it and eliminator lemmas where callers consume or refute it (`¬ P`).
   Because `scripts/build.sh` (`lake build`) does not run Batteries' post-build declaration
   linters, add a `/-- ... -/` docstring when removing `private` to promote a public definition
   (Batteries' `docBlame` checks non-private non-theorem declarations, exempting registered
   instances and their auxiliaries, auto-generated declarations and proof-valued projections,
   among others) and run lint via `scripts/check.sh --quick --no-full-fallback` or
   `python3 -B scripts/quick_check.py --lint-only --no-full-fallback`. If `--no-full-fallback`
   exits `3` without running lint because quick mode cannot plan the change, run `lake lint` or
   rely on hosted Lean CI.
   ```lean
   /-
   Copyright (c) <year> <authors>. All rights reserved.
   Released under Apache 2.0 license as described in the file LICENSE.
   Authors: <authors>
   -/

   module
   -- upstream: candidate

   public import CslibFrontier.Init

   /-!
   # <Module topic>

   <Purpose, public API and mathematical sources.>
   -/

   public section
   ```
   In a new file, `<authors>` names (a) the originator(s) of the issue or proposal the file
   implements: the person named in the issue's "Originated by" field when someone wrote the issue
   on their behalf, and otherwise the issue's author; and (b) the person whose agents did the
   implementation (the human, not a fleet or bot account). The rule applies going forward, not
   retroactively: existing headers stay unless someone asks for a correction. A port still keeps
   the original authors (rule 3).
3. **Upstream marker** values: `candidate`, `submitted #N @SHA` (a copy of an open cslib pull
   request at its head `SHA`), `vendored <owner>:<branch> @SHA (unsubmitted)` (a copy of a branch
   of a contributor's cslib fork that has no pull request yet), `merged @SHA` (a deprecated shim
   for a module that cslib provides from its commit `SHA`; see below), `local-only (reason)`.
   Nothing is `local-only` without a reason; valid reasons are project scaffolding and test files
   (including tests of local-only files).
   When the pin adopts a module, whether it was upstreamed from here or copied from upstream
   work, the commit that bumps the pin replaces the file with a deprecated shim instead of
   deleting it, so that downstream `import CslibFrontier.X` keeps working with a warning. The shim
   keeps the file's copyright header and otherwise contains only the following, where `Cslib.X`
   is the upstream module and the date is that of the pin bump:
   ```lean
   module -- shake: keep-all
   -- upstream: merged @SHA

   public import Cslib.X

   deprecated_module "upstreamed to cslib" (since := "YYYY-MM-DD")
   ```
   `deprecated_module` is Lean's core command, and Mathlib writes its stubs the same way:
   importing the shim warns and names `Cslib.X` as the replacement. Because `--wfail` builds fail
   on that warning, the same commit points every in-repository import at `Cslib.X`; only the
   generated `CslibFrontier.lean` imports the shim, under its `-- deprecated_module: ignore`
   pragma. Shims are the one exception to the rule against compatibility wrappers under
   [Proof hygiene](../AGENTS.md#proof-hygiene). Delete a shim once its `since` date is six months old,
   Mathlib's window for removing deprecations; a pin bump that moves or removes `Cslib.X`
   repoints or deletes the shim itself.
   A port keeps the authors of the files it is ported from: v1's PCP internals, Sipser–Lautemann
   and containment internals are by Bolton Bailey, so their ports carry
   `Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger` and `Authors: Bolton Bailey, Samuel
   Schlesinger`; ports of Christian Reitwiessner's work carry his name likewise. Check the v1
   file's `Authors:` line before porting.
4. **Every module publicly imports `Cslib.Init`** (through `CslibFrontier.Init`); the test driver
   runs `checkInitImports`.
5. **Reuse upstream first.** Before defining anything, search cslib (`.lake/packages/cslib/Cslib`,
   or the local `../cslib/Cslib` checkout) and the in-flight PRs recorded in source markers, and
   consult the coordination threads in `CONTRIBUTING.md` (Upstreaming). A thin local copy of an
   unmerged upstream PR (or an unsubmitted branch of an upstream contributor) is allowed at the
   mirrored path, keeping the
   original authors and declaration names, marked `-- upstream: submitted #N @SHA` (or
   `vendored …`). A copy holds only what the pinned cslib lacks: when a PR modifies an existing
   cslib file, the copy contains just its additions. When the pin adopts the merged work, the
   copy becomes a deprecated shim (rule 3).
6. **Bit strings.** Declarations about bit strings and the cube `ι → Bool` (operations, sampling,
   Fourier analysis, sensitivity, influence, codes) live in `Cslib.BitString`; only the named
   Boolean functions `parityOn`, `parity`, `threshold`, `majority`, `strictMajority` sit in `Cslib`
   beside cslib's `BooleanFunction`. Bit strings add with `+` (Mathlib's `BooleanRing Bool`),
   single bits with `^^`.
7. **Citations.** Cite textbook sources in docstrings via `references.bib` keys
   (`[AroraBarak09]`, `[Papadimitriou94]`, `[Sipser2013]`, `[Jukna2012]`, …). Add new entries in cslib's
   format at their place in key order (`scripts/check_hygiene.py` checks the order and that every
   cited key has an entry), keeping bibliography and project-documentation changes in focused
   commits.
8. **Subtree `AGENTS.md` guides.** Area-specific `AGENTS.md` files under
   `CslibFrontier/<Area>/.../AGENTS.md` are local-only repository scaffolding (ignored by Lake and
   `mk_all`, and omitted when upstreaming modules to `cslib`). They are **author-side operational
   aids only and are never trusted review criteria** (`scripts/review_pr.py` enforces only root
   `AGENTS.md` and `policy/` from the trusted base and disregards candidate-tree subtree guides).
   Each file is capped at 4 KB LF-normalized (`scripts/check_hygiene.py`) so nested agent contexts
   stay lean; keep rules operational and link to `policy/` and `manual/` rather than duplicating
   prose.

## Staying current with upstream

Keep the cslib pin on an upstream `main` SHA. Coordinate updates in focused dependency PRs,
fixing breakage in the same change; update it within another task when that task needs new
upstream code or turns a merged module into its shim. Merely inspecting upstream does not
require a pin bump.

Run `scripts/upstream_sync.py` during synchronization work. Inspect changed, merged or closed
upstream PRs against source markers, `-- vendored:` comments and module docstrings; preserve
documented local adaptations and contributor work rather than blindly replacing copies. When
adopting merged work, advance the pin past it and, in the same commit, replace the superseded
local file with its deprecated shim ([file rule 3](#file-rules)). Record unresolved decisions in
the module's marker or docstring, the coordination threads in `CONTRIBUTING.md`, or a linked issue
instead of expanding an unrelated PR.

### The bump/next branch

`bump/next` is `main` with the pins advanced to the head of upstream cslib `main`, plus the
repairs that needs. A daily job (`.github/workflows/bump-next.yml`, logic in
`scripts/bump_next.py`) merges `main` into it, advances the pins in a commit of their own and
starts Lean CI on the branch, so upstream breakage shows up within a day and the next bump stays
small. What needs a person (a merge conflict, a failing build, a missing or rejected push
credential, pins that could not be regenerated, or pending documentation-generator tags) is in the
open issue titled "ci: bump/next needs attention"; the job closes it when the branch is current
and green. On a failed Lean CI run, `scripts/bump_next.py` fetches the failed job's log (bounded
and secret-redacted), extracts the failing module count and up to 20 failing modules with their
first error lines, and embeds a fingerprint of the failing module set in its issue marker so
changes in breakage always update the issue while identical failures stay quiet.

- **Only the job moves the pins**, and only to an upstream `main` commit: `scripts/check_pin.py`
  checks, on every pull request that changes a pin file, that cslib comes from its canonical
  repository at a commit on upstream `main`, that every other package is the one cslib's own
  lockfile names, and that the toolchain is cslib's. Run the job by hand
  (`gh workflow run bump-next.yml`) instead of bumping the branch yourself.
- **Release-day documentation tag lag (`docs-tag-pending`).** On the day a new Lean toolchain is
  released, `doc-gen4` or `verso` may not yet have published the matching tag. When updating
  `docbuild/` or `guide/` fails because the new toolchain tag is missing, `scripts/bump_next.py`
  resets only `docbuild/` and `guide/` to `HEAD`, still commits the root `lakefile.toml`,
  `lake-manifest.json`, and `lean-toolchain` advance (verified by `scripts/check_pin.py`), starts
  Lean CI, and reports `docs-tag-pending` in the tracking issue. On `bump/next` dispatches and
  repair pull requests, `source-checks` runs `scripts/check_docs.py --config-only
  --allow-toolchain-lag`, which emits a warning instead of failing when only the documentation
  toolchains lag so `lean-checks` and `publish-bump-cache` run immediately; `main`,
  `merge_group`, and all pull requests into `main` keep `scripts/check_docs.py --config-only`
  strictly required. Once the missing tags appear, the next `bump/next` run syncs `docbuild/` and
  `guide/` automatically.
- **Weekly drain cadence and tender visibility.** Drain `bump/next` into `main` on a weekly
  cadence (and promptly after each Lean toolchain release once `docs-tag-pending` clears and CI is
  green) so bump PRs stay small and the bump cache stays warm. `python3 scripts/tender_report.py`
  prints a `bump/next health` summary at the top of every full report (tracking issue age, latest
  `lean_action_ci.yml` status, and failing module count).
- **Maintainers repair the branch by pushing to it.** A ruleset on `bump/*` lets only accounts
  with the admin or maintain role update the branch, which includes agents working under those
  accounts. A repair needs no pull request and no review there: push the fix, and the review
  happens once, on the bump pull request into `main`. Whoever takes the tracking issue says so
  on it, so that two fleets do not repair the same break. Forward-compatible fixes are better
  made on `main`, where the job's next merge picks them up. Nobody force-pushes or deletes the
  branch. The daily job pushes with the secret `BUMP_NEXT_TOKEN`, a token of an account with
  one of those roles; the workflow's own token cannot update the branch, and without the secret
  the job fails and says so in the tracking issue.
- **Anyone else sends a pull request into `bump/next`**, and a maintainer merges it after
  reading it. Such a pull request may change only Lean sources of the library, tests, results
  and Guide chapters; CI refuses pins, workflows, scripts and anything else.
- **The branch is not the review.** Reaching `main` still takes the bump pull request, its
  adaptation list (next section) and non-author review of the whole change, and the landing
  procedure for a pin bump.

**What reaches `bump/next` is trusted by `main`.** The daily run on the branch publishes its
build outputs to a bucket of its own, and pin-changing same-repo PRs into `main`, their
merge-queue builds, and the first build of `main` after a bump lands read them, so that they are
not cold builds (`scripts/cache/README.md`, "The bump/next bucket"). Lean
does not re-check an imported `.olean` file. An output is reused only for a module whose input
hash matches, so source that was never reviewed cannot enter `main` this way; but Lean code runs
at build time, so a change on `bump/next` can make its CI publish outputs that do not come from
their sources, and `main` would import them. The branch is therefore a maintainers' branch: a
change reaches it only from the daily job (the pins and merges of `main`) or from an account
with the admin or maintain role, by its own push or by merging a pull request it has read. The
`bump/*` ruleset enforces this. Read a contributor's pull request before merging it there, since
merging is what lets its code run in the build that `main` will trust.

### Mathlib tip canary and direct-import hygiene

A separate daily read-only canary (`.github/workflows/mathlib-canary.yml`, logic in
`scripts/mathlib_canary.py`) tests `bump/next` (falling back to `main`) against upstream
`leanprover-community/mathlib4` `master` on the standard unbilled `ubuntu-24.04` runner (isolated
from the `main` and merge-group runner pool). It runs in a temporary detached worktree with
GitHub tokens scrubbed from Lake's environment, restores Mathlib's build cache, builds
`@cslib-frontier` and `CslibFrontierResults`, and never commits or pushes. Results are tracked in one issue titled
"ci: mathlib tip canary" (reporting the failing module count and top failing modules with first
errors, deduplicated by failure fingerprint and closed automatically when green), giving advance
notice of Mathlib breaking changes before they reach `cslib`.

Separately, `.github/workflows/daily-lint.yml` runs a report-only `lake shake` pass
(`scripts/shake_report.py --github` targeting `CslibFrontier`) after the daily build and prints
missing direct `Cslib.*` and `Mathlib.*` imports to the job summary without blocking or opening
issues, so transitive-import fragility stays visible ahead of upstream import shakes.

### Upstream changes labelled for adaptation

cslib maintainers put the label
[`cslib-frontier-adaptation`](https://github.com/leanprover/cslib/pulls?q=label%3Acslib-frontier-adaptation)
on a pull request whose change this library has to adapt to, such as a new or more general
definition, a reworked API or a changed convention. Repairing the proofs that the bump breaks
does not discharge such a change: code here can keep compiling against a local parallel notion or
the older, narrower form.

Every PR that moves the pin checks the range it crosses for labelled PRs. With `OLD` the pin on
current `main` and `NEW` the proposed one:

```bash
gh api repos/leanprover/cslib/labels/cslib-frontier-adaptation --jq .name &&
range=$(gh api "repos/leanprover/cslib/compare/OLD...NEW" --paginate --jq '.commits[].sha') &&
echo "$(grep -c . <<<"$range") commits in range" &&
gh pr list -R leanprover/cslib --label cslib-frontier-adaptation --state merged --limit 200 \
  --json number,title,baseRefName,mergeCommit \
  --jq '.[] | "\(.mergeCommit.oid) #\(.number) [\(.baseRefName)] \(.title)"' \
  | grep -F "${range:-none}"
```

A run counts only when it prints the label's name and a nonzero commit count; a missing label or
a failed range lookup prints an error and stops. After those two lines, no further output means
that no labelled PR merged into upstream `main` in the range.

The filter misses two cases, so also read the listing without the final `grep`:

- **A PR merged into another branch.** The listing shows each PR's base in brackets. A PR whose
  base is not `main` reaches `main` inside a later PR, and its own merge commit is never in the
  range. Find the PR that carried it to `main`, and count the labelled PR as in the range when
  that one is.
- **A label added after the merge.** A labelled PR that `OLD` already contains
  (`gh api repos/leanprover/cslib/compare/<merge commit>...OLD --jq .status` prints `ahead` or
  `identical`) is in scope for this bump, unless a bump PR's description or an issue in this
  repository already accounts for it; search both for `leanprover/cslib#N`. For the same reason,
  rerun the query before queueing.

For each PR in scope, read its description and diff, then search this library for what it
affects: uses of the changed declarations, local definitions that it generalizes or supersedes,
and `submitted`, `vendored` and `candidate` modules destined for the files it changes. Adapt in
the bump PR by moving to the new definition, deleting the local parallel and restating results at
the new generality. Leaving any of this for later is deferred cleanup under
[Improving library ergonomics](workflow.md#improving-library-ergonomics): the reviewing
coordinator accepts the reason, and the linked issue that rule requires also names the upstream
PR.

The bump PR's description lists each labelled PR with what was done or the issue that tracks it,
or says that the query found none. Its reviewers rerun the query and check that list against the
diff.

### Landing a pin bump

A pin bump invalidates `main`'s build caches, so each catch-up push restarts its PR check and
`main` keeps moving under it. Reuse the bump bucket and freeze the queue *before* the final
catch-up merge so the bump lands cleanly in one sitting:

1. **Use a same-repo branch into `main` so CI restores the bump bucket.** Pin-changing same-repo
   PRs into `main` (as well as their merge-queue builds and the first `main` push) automatically
   restore build outputs published by `bump/next` from `BUMP_CACHE_BUCKET` when normal caches miss
   (`scripts/cache/README.md`, "The bump/next bucket"). All pull requests stay on the ordinary PR
   runner (`PR_BUILD_RUNNER` / `ubuntu-24.04`) rather than routing to `BUMP_BUILD_RUNNER`, because
   GitHub Actions compares strings case-insensitively (whereas GitHub refs distinguish case and the
   `bump/*` ruleset does not restrict branch creation) and no server-side runner restriction
   enforces exact `bump/next` branch identity on `pull_request` jobs.
2. **Check it locally while it waits.** `python3 scripts/validate_bump.py <PR> <head>` merges the
   head into current `main` in a worktree of its own, runs `scripts/check.sh` there and reports
   the commit of `main`, the head and the tree it checked. It changes nothing on GitHub. Use it
   to learn whether the head still builds after `main` moved, and which fix it needs first,
   without a catch-up push; quote its report in the PR when it is the evidence for a decision.
   It is a local candidate tree, not the merge the queue builds.
3. **Freeze the queue *before* the final catch-up merge** once repairs and review feedback are
   settled:
   `python3 scripts/queue_freeze.py start <PR> --owner <id> --until <time> --reason "<text>"`
   ([Queue freeze](review.md#queue-freeze)). Freezing before the final catch-up merge stops `main`
   from moving underneath the final merge, local validation (`validate_bump.py`), hosted CI, and
   non-author review (`**APPROVE**` at the final head; [review cycle](review.md#review-cycle) —
   nothing here replaces review).
4. **Queue it at the front:** once the final head is approved and its hosted check has passed,
   run `python3 scripts/queue_pr.py <PR> <head> --jump`. Every merge to `main` goes through the
   queue, a pin bump included; do not call a merge endpoint.
5. **Other PRs repair afterwards.** A PR that breaks under the new pins is fixed by its author
   after the bump lands, by merging `main`. During the freeze, admit only a fix that the bump's
   own build needs on `main` first (`queue_freeze.py admit`), preferably one that builds under
   both pins.
6. **After landing,** the freeze ends with the merged PR. `main` builds the first cache on the new
   pins and CI holds other Lean builds until it is saved; a tender queues held heads with
   [`queue_status.py cache-ready`](../manual/workflows/agent-operations.md#queue-approved-work-and-keep-its-approval).
7. **Tag Lean toolchain releases (`release.yml`).** After a Lean toolchain bump lands on `main`
   and its `main` build passes, a maintainer tags the commit with the Lean version (`v4.X.0` or
   `v4.X.0-rcN`). `.github/workflows/release.yml` checks that the tag matches `lean-toolchain` and
   that the latest Lean Action CI push run on `main` succeeded for this commit. It rechecks that
   the live tag still points to that commit before publishing the GitHub Release, marking `-rc`
   tags as prereleases and stable tags as latest. If the build was still running when the tag
   was pushed, rerun Release after it succeeds.
