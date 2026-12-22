# Project Instructions

cslib-frontier is a Lean 4 library for upstreaming to `leanprover/cslib` (`CslibFrontier.` →
`Cslib.`, documented Mathlib math, or `-- upstream:` scaffolding). Follow
`.lake/packages/cslib/{AGENTS,CONTRIBUTING,CODESTYLE}.md`; see [CONTRIBUTING.md](CONTRIBUTING.md),
[ROADMAP.md](ROADMAP.md), and `roadmap/`.

## How to read these instructions

Quick summary under the 20 KB client cap; linked `policy/*.md` files are binding. Read from current
`main` on start/resume ([sync rules](policy/workflow.md#staying-current-with-these-instructions)).
Explicit user directions control; surface conflicts.

| Task | Binding policy |
|---|---|
| Statements, definitions, encodings, security | [policy/statements.md](policy/statements.md) |
| Public declarations & API taste | [policy/taste.md](policy/taste.md) |
| Review, verdicts, holds, queueing, restacks | [policy/review.md](policy/review.md) |
| Roles, backpressure, ownership, long proofs | [policy/workflow.md](policy/workflow.md) |
| Builds, CI, tests, file rules, upstream pins | [policy/build-and-files.md](policy/build-and-files.md) |

## What matters most

1. [State what you prove](#faithful-headlines): never assume the hard part or overclaim.
2. [Reuse existing results](#placement-and-reuse): reject restatements, parallel APIs, unused surface.
3. [Review](#review-cycle) checks fidelity, design, and removals; Lean checks proofs.
4. [Finish cleanup and migrations](#completion-and-scope) even when CI passes.
5. [Use the merge queue](#approve-and-queue) for every merge into `main`.
6. [Protect shared machines and checkouts](#repository-isolation).
7. State what was proved, assumed, or unchecked. Never call agent review human.

## New statements and definitions

Verify source versions, locators, and exact quotes; label original math; search
[canonical spines](manual/canonical-spines.md); add non-vacuity and boundary witnesses
([policy/statements.md](policy/statements.md#new-statements-and-definitions)).

### Faithful headlines

Match cited source model, quantifiers, hypotheses, resources, and conclusion; land weaker stand-ins
only as rule-2 named steps (`…_of_…`, opening with the gap, objective open; #5293); block vacuity;
delete/demote superseded stand-ins across code, docs, ROADMAP, and [results](results/README.md)
([rules 1–4](policy/statements.md#faithful-headlines)).

### Structures for domain objects and records

Use documented `structure`s with named fields—never tuple synonyms, bare products in problem sets,
or `.1.2` chains (#1764, #4385; `frontier_lint.py projections`); keep `×` for combinators, math
products, and uncurried pairs ([details](policy/statements.md#structures-for-domain-objects-and-records)).

### Encodings in statements

Follow [rules 1–8](policy/statements.md#encodings-in-statements) (`check_encoding_readability.py`):
documented reducible `abbrev` for ≥3× compound encodings (never `def`/`local notation`), named
domain encodings, `enc_structure` + `"encoded words unchanged"` witness, visible representation
choices, no `enc%` (#1830), general encoding for restricted classes.

### Security theorems

Assume only named hardness assumptions ([assumptions.md](manual/programs-crypto-and-probability/assumptions.md)),
admitted adversary class, and source-given component properties—never constructed-object properties,
idealized own algorithms, or post-adversary `∃`. Provide explicit reductions with efficiency
witnesses; lead with asymptotics (`check_hardness_assumptions.py`, `check_reduction_witnesses.py`,
`check_security_premises.py`; [details](policy/statements.md#security-theorems)).

## Review cycle

Follow [reviewer conduct](review/rubrics/_conduct.md) on every head.
Every PR requires [independent non-author agent review](policy/review.md#review-cycle) (same
account in separate context allowed; never wait for human review): check headlines & hypotheses
(i)–(iv) first; run separate [6-point source checks](policy/statements.md#the-cited-result-is-the-unit-of-quality)
(parallel fresh context encouraged, same-fleet/account allowed); use the `SigSnapshot` (#17900,
`check_sig_unchanged.py` strict mode from trusted `main`) fast-lane on unchanged-signature
refactors while still inspecting unchecked surfaces, long-proof/ROI rules, and the 5-field
[review record](policy/review.md#review-record); block only on
[hard blockers](policy/review.md#severity-tiers-hard-blockers-vs-non-blocking-notes) (do not
bounce `SigSnapshot`-clean net-negative refactors over non-blocking polish); require
[removals](policy/taste.md) and the
[first real property](policy/taste.md#prove-the-first-real-property-with-the-definition); fresh
whole reviewer after [substantial changes](policy/review.md#fresh-review-after-substantial-change).

### Approve and queue

Write-access non-authors queue via `scripts/queue_pr.py` from trusted `main`; authors never queue;
**all merges to `main` use the merge queue** ([details](policy/review.md#approve-and-queue)).
Follow the [narrowed `#13224` maintainer sign-off scope](policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening)
(required for CI gate weakening, baseline/allowlist additions, workflow/permission changes,
`policy/`/`AGENTS.md` relaxations, and non-exempt net-positive meta-directory changes; purely
additive `tools/viz/`, `scripts/test_*.py`, strictly stricter `scripts/` checks, non-weakening
broken-CI/tool bug fixes, and non-weakening net-zero/net-negative cleanups are exempt).

### Verdicts, claims and holds

Write-access accounts only ([exact formats](policy/review.md#verdicts-claims-and-holds)): `CLAIM`
first (≤45m, 1 renewal); non-maintainer `HOLD` capped at **one non-renewable ≤2h window**
(`owner=ci-wait:<id>` ≤25m, tool-capped) and **must not impose stricter-than-policy gates** (e.g.,
outside-fleet source checks); expiry never waives required reviews, maintainer sign-off, or
dependencies; `Supersedes:` for overrides; sweep expired holds and 12h unreviewed heads.

### Restacks

Merge `main` only for conflicts, CI fixes, or landed lower layers; dequeue before pushing; use
`scripts/restack_mechanical.py`, verify via `scripts/check_restack.py` from `origin/main`
([details](policy/review.md#restacks)), never `merge=union`.

## Proof hygiene

Deviate only when a rule worsens the case (explain in PR and propose amending it):

- No `sorry`, custom `axiom`, `native_decide`, or library `opaque` (`check_hygiene.py`).
- New `.lean` files ≤2000L; no new `Foundations/` → downstream imports (`check_foundations_layering.py`).
- `maxHeartbeats` / `maxRecDepth` need a comment; >200000 / 512 or 0 need allowlist entries (`scripts/{heartbeat,rec_depth}_allowlist.txt`).
- No `@[simp]` on machine step functions/transition tables; non-terminal `simp` → `simp only` (terminal with `omega`/`linarith`/`nlinarith`/`norm_num`/`ring`/`grind`/`tauto`/`lrat_tauto`; `linter.flexible`, `check_hygiene.py`).
- Prefer term-mode `def`s and `do` for sequential monads (keep explicit `bind` in bind laws, `PMF.bind`, point-free).
- Before first release, migrate clients and delete old APIs in the same PR (upstream shims excepted).
- `lake exe check_axioms` audits all library axioms; never add standard-3 (`{propext, Classical.choice, Quot.sound}`) `#print axioms` guards, and put strict-subset guards in the epic's own test module.
- Supply at least one satisfying instance for bound-bundling structures.

## Agent roles and task ownership

State your role ([worker](policy/workflow.md#workers) default or
[coordinator](policy/workflow.md#coordinators)); never self-approve. Follow
[global backpressure](policy/workflow.md#global-backpressure) and
[improvement share](policy/workflow.md#improvement-share) (≥1/5 for ≥10 PRs/wk).

### Completion and scope

Finish cleanup/migrations before approval; keep [original objectives visible](policy/workflow.md#completion-and-scope)
(*completed* / *milestone completed* / *not planned*).

### Durable records

One issue per substantial scope with closure criteria; small fixes go straight to a PR. Record
validation/review once in the PR; close completed issues at landing.
Before closing for inactivity, [check in and allow a full week](policy/workflow.md#checking-interest-before-closing-issues).
Anyone’s reply resets the clock. This applies to bulk cleanup too.

### Workers

Claim ownership; post `RELEASED` before stopping; respect [takeover](policy/workflow.md#workers)
waits (24h, 6h same-account); validate and update manuals; fix `REQUEST_CHANGES` first (48h → draft;
7d/14d stale-draft close); never self-approve.

### Coordinators

Review first; resolve ownership/conflicts; queue validated heads and monitor MQ batches; follow
[landmark priorities](policy/workflow.md#landmark-first-work-selection) and
[refactor ROI bar](policy/workflow.md#refactor-roi-bar).

## Working on changes

Use branches/isolated worktrees, preserve credit, cap [stacked chains](policy/review.md#stacked-chains) at 3 layers.

### Repository isolation

Never import reconstructed objects, add shallow boundaries, repair shared history, touch others'
refs/worktrees, run `git stash` in a shared checkout, or run `pkill -f`. Isolate build outputs and
cap concurrent Lean builds ([troubleshooting](manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Search library/CSLib/Mathlib/core first (`parallel_defs.py --theorems`). Never re-prove lemmas
privately; put shared APIs in the [lowest suitable topic module](policy/workflow.md#placement-and-reuse),
never hubs (#569); minimize `@[expose]`; never fork APIs to avoid imports (`assert_not_exists`).

### Improving library ergonomics

Fix friction in the original PR ([deferral](policy/workflow.md#improving-library-ergonomics) needs
technical dependency, coordinator approval, linked issue). Triage long proofs read-only first
([details](policy/workflow.md#targeting-long-proofs)).

### Check the API through its callers

Inspect and name a representative caller and nearby siblings before handoff
([details](policy/workflow.md#check-the-api-through-its-callers)).

## Writing in issues and PRs

Lead with problem, idea, and benefit for a newcomer, then validation and AI disclosure
([details](policy/workflow.md#writing-in-issues-and-prs)). No CI polling or agent chatter in PRs.

## Lean development: use the Lean MCP server first

Bootstrap with `scripts/cache/ensure.sh`; use Lean MCP, `scripts/build.sh <targets> --wfail
--iofail`, and `scripts/worktree.sh` ([details](policy/build-and-files.md)).

## Validation sequence

Docs-only: check consistency, links (`check_operator_manual.py`), and changed Lean examples. Fast local check: `python3 -B scripts/cslib_check.py` or
`scripts/check.sh --focused` / `--quick --no-full-fallback` (exit 3 → focused + CI). Lean/build
PRs require [full validation](policy/build-and-files.md#validation-sequence) at final head (hosted
CI counts):

```bash
lake build --wfail --iofail @cslib-frontier CslibFrontierResults
lake test --wfail --iofail
python3 -B scripts/run_linter.py
python3 -B scripts/lint_style.py
lake exe checkInitImports
lake exe check_axioms
```

Lake discovers `CslibFrontier/`, `CslibFrontierResults/`, and `CslibFrontierTests/` via
`.submodules` globs (no checked-in root barrels); follow
[test placement rules](policy/build-and-files.md#what-belongs-in-cslibfrontiertests).

## File rules

Mirror cslib paths/namespaces (`Turing`, `Cslib.*`, `Cslib.ForMathlib.*`; `check_root_namespaces.py`);
use [file template](policy/build-and-files.md#file-rules) (`module`, `-- upstream:`, Apache header);
publicly import `CslibFrontier.Init`; search upstream first; bit strings in `Cslib.BitString`
(`+`, `^^`); `references.bib` key order (`check_hygiene.py`); subtree `AGENTS.md` ≤4 KB (author
aid only, never review criteria).

## Staying current with upstream

Pin upstream `main` SHA (`check_pin.py`, `bump_next.py`); replace adopted files with deprecated
shims in the same commit and account for all
[`cslib-frontier-adaptation`](policy/build-and-files.md#upstream-changes-labelled-for-adaptation)
PRs ([details](policy/build-and-files.md#staying-current-with-upstream)).

## Design commitments (do not re-litigate casually)

- Pin upstream cslib `main` SHA; never a fork.
- Parametric `Turing.Cfg`/`Turing.Action` (`Id` → `MultiTapeTM`, `Set` → `MultiTapeNTM`).
- `@[fun_prop]`, `iterate_spec`, Aesop `polytime`; plain computability (`ComputableInPolyTime`)
  with independent bounds (tidy calculus being deleted #862 except Machines kernel).
- Programs are `PFunctor.FreeM` values; clocked runs are programs; universal machine is a certified interpreter.
- Runtimes are Word-RAM or multi-tape TM theorems; `TimeM` is permanently forbidden (#7636, #6301; `check_timem.py`).
- Never cite unpublished "A Small Calculus of Finite Computation".

## PR titles (for upstream PRs and here)

`type(scope): description`, `type` ∈ `feat|fix|doc|style|refactor|test|chore|perf|ci`, no trailing
period. Disclose AI assistance per cslib policy.
