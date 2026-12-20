# Project Instructions

cslib-frontier is a Lean 4 library for upstreaming to `leanprover/cslib`. Modules must transfer
unchanged except for `CslibFrontier.` → `Cslib.`, documented Mathlib math or `-- upstream:`
scaffolding. Follow the pinned `.lake/packages/cslib/{AGENTS,CONTRIBUTING,CODESTYLE}.md`.
See [CONTRIBUTING.md](CONTRIBUTING.md) for contributions and [ROADMAP.md](ROADMAP.md) and
`roadmap/` for open directions.

## How to read these instructions

This guide summarizes the rules within the 20 KB client limit. The linked policies are binding.
Start with the file for your task.

| Before you… | Read in full |
|---|---|
| state or change a theorem, definition or encoding | [policy/statements.md](policy/statements.md) |
| add a public declaration, or review one | [policy/taste.md](policy/taste.md) |
| review, approve, queue or restack a PR | [policy/review.md](policy/review.md) |
| claim, hand off, coordinate or open work | [policy/workflow.md](policy/workflow.md) |
| build, validate, add a file or bump the pin | [policy/build-and-files.md](policy/build-and-files.md) |

On start or resume, read this file and `policy/*.md` from current `main`. Coordinators
[pass on updates](policy/workflow.md#staying-current-with-these-instructions). Explicit user
directions control. Surface conflicts. Keep policy edits focused, update linked docs together
and prefer shortening rules over exceptions.

## What matters most

1. [State what you prove](#faithful-headlines). Never assume the hard part or overclaim.
2. [Reuse existing results](#placement-and-reuse). Reject restatements, parallel APIs and unused
   scaffolding. Every public name and file needs a purpose.
3. [Review](#review-cycle) checks fidelity, design and what should be removed. Lean checks proofs.
4. [Finish cleanup and migrations](#completion-and-scope) even when CI passes.
5. [Use the merge queue](#approve-and-queue) for every merge into `main`.
6. [Protect shared machines and checkouts](#repository-isolation).
7. State what was proved, assumed or unchecked. Never call agent review human.

## New statements and definitions

[Map cited results to Lean](policy/statements.md#new-statements-and-definitions) and verify the
exact source version, locator and quotes. Label original math. Search
[existing notions](manual/canonical-spines.md) before defining public ones and explain parallels.
Test subtle boundaries and supply holding and failing instances on request.

### Faithful headlines

A [headline](policy/statements.md#faithful-headlines) is a theorem advertised as a cited result
or property by its name, docs, PR title or [inventory entry](results/README.md).

1. Match the source's quantifiers, hypotheses, model, inputs/adversaries, encodings, resources
   and conclusion. Name deviations in the docstring and obtain review acceptance.
2. A weaker stand-in may land only as a named step. State the condition in its name, open its
   docstring by saying it falls short of the cited result and keep the objective open.
   A "Limitations" section alone never suffices. Existing stand-ins are defects (#5293).
3. Reject contradictory hypotheses or trivial conclusions. Check an instance.
4. When proving the result, delete or demote superseded stand-ins across code, docs,
   `ROADMAP.md` and inventory.

### Structures for domain objects and records

Use [documented structures](policy/statements.md#structures-for-domain-objects-and-records)
with named fields for domain objects, instances, certificates, configurations and records.
Never use tuple synonyms, bare products in problem sets or `.1.2` chains (#1764, #4385).
Keep `×` for combinators, math products and uncurried inputs.

### Encodings in statements

1. Name a [compound encoding](policy/statements.md#encodings-in-statements) used in ≥3 public
   declarations of a module and use that name throughout.
2. Document order, framing and tag bits in the docstring.
3. Use a reducible `abbrev`, never `def` or `local notation`.
4. Give domain encodings named, documented definitions.
5. Use `enc_structure` for field tuples. Test equality with the old encoding and state
   "encoded words unchanged" in migrations. Layout changes need coordinator approval.
6. Show representation, unary/binary and length-affecting framing in the name or first line.
7. Never delegate encoding choice to an elaborator or typeclass (`enc%`, #1830, parked).
8. Keep the general type and encoding for restricted classes. State the restriction in membership
   or as a precondition. Require a witness input only when the source does.

### Security theorems

Assume only [named hardness assumptions](policy/statements.md#security-theorems), adversary class
membership and properties of source-given components. Never assume properties of constructed
objects, caller witnesses whose existence or efficiency is at issue, ideal algorithms or
post-adversary `∃`-parameters.
Write explicit reductions with efficiency witnesses from the adversary certificate. State the
model, notion and deviations. Lead with asymptotics and keep `Adv(A) ≤ f(Adv(B_A))` as lemmas.

List named assumptions in [assumptions inventory](manual/programs-crypto-and-probability/assumptions.md)
as *standard*, *novel* (original results named for it only), or *vocabulary* (`"locator not verified"`
until source-verified); cited theorems use the source's or an equivalent/implied assumption.
`scripts/check_hardness_assumptions.py`, witness ratchets, and premise scans assist, never replace
review.

## Review cycle

Every PR requires [independent agent review](policy/review.md#review-cycle) of correctness and
API quality. One non-author suffices unless expertise is missing. Same-account reviewers use a
separate context and one verdict comment naming reviewer and revision. Never wait for human review.

1. Check [headlines](#faithful-headlines) first. Quote the abridged statement and compare its
   name, docs, title and inventory. Classify cited hypotheses as (i) verified source assumption,
   (ii) admitted class, (iii) source-given component property or (iv) other. Block vacuity, (iv),
   undisclosed deviations and stand-ins. Registration needs a separate
   [source check](policy/statements.md#the-cited-result-is-the-unit-of-quality), which may run in
   parallel with code review in a separate fresh non-author context (same-fleet/account allowed).
   For refactors verified signature-unchanged on compiled `.olean`s via `scripts/check_sig_unchanged.py`
   (#17900, strict mode from trusted `main`), skip redundant statement/faithfulness re-review while
   still checking unchecked surfaces, long-proof/ROI rules, and the 5-field review record.
2. [Identify removals](policy/taste.md) or say none. Check callers, planned uses, restatements
   and parallels. Zero references alone never justify dropping expected API. Automation must
   shrink the diff and serve multiple callers.
3. Require the [first real property](policy/taste.md#prove-the-first-real-property-with-the-definition)
   of each definition or construction, or definitions-only framing.
4. Read definitions, statements, proofs and a caller. Note claim, limits, model, resources,
   boundary case and ergonomics.
5. Check nearby code and record resolutions of CI notices on parallel definitions, duplicate
   statements and repeated proofs.
6. Check docstrings, the PR description, maintained manuals and registries.
7. Give a verdict at the reviewed SHA. For library changes, complete the
   [review record](policy/review.md#review-record).

[Substantial changes](policy/review.md#fresh-review-after-substantial-change) require a new
reviewer for the whole PR. Mechanical changes keep approval only after a coordinator verifies
semantics, exports, attributes, imports and automation.

### Approve and queue

The non-author reviewer [approves and queues](policy/review.md#approve-and-queue) the exact
head with `scripts/queue_pr.py` from trusted `main`. Authors never queue. **All merges to `main`
use the queue.** Never merge directly via API, connector or `gh pr merge --admin` unless a
maintainer explicitly requests it on that PR. Watch batches and requeue ejected PRs.

Approve without queueing only for an explicit hold and explain why. Respect maintainer holds,
pending source or notice review, outstanding dependencies and migrations. CI gate weakening,
baseline/allowlist additions, workflow/permission changes, `policy/` or `AGENTS.md` relaxations,
and other non-exempt net-positive meta-directory changes need maintainer
[sign-off](policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening) (purely
additive `tools/viz/` pages, `scripts/test_*.py` tests, and strictly stricter `scripts/` checks
are exempt). Ordinary human review requests do not block. Never run `queue_pr.py --wait` with
notices pending.

### Verdicts, claims and holds

Use the [exact record formats](policy/review.md#verdicts-claims-and-holds) from write-access
accounts only. Post `CLAIM` first (≤45 minutes, one renewal), yield to earlier claims and end
with a verdict or `CLAIM-RELEASED`. Non-maintainer `HOLD`s are capped at one non-renewable window
(≤2h; `owner=ci-wait:<id>` ≤25m, tool-capped) and **must not impose stricter-than-policy gates**
(such as demanding an outside-fleet primary-source check). Expiry never waives required reviews,
maintainer sign-off, or dependencies. A non-author with write access may release a CI hold early
after `ci-checks` passes and they inspect and record any pending advisory notices. Never queue
during holds, active claims, failed checks or uncleared `**REQUEST_CHANGES**`. Overrides require a
reason on a `Supersedes:` line.
Coordinators sweep expired holds and heads without a verdict after 12 hours.

### Restacks

Merge `main` into a PR only for conflicts, needed CI fixes or landed lower layers. Dequeue
before pushing. Follow the [restack procedure](policy/review.md#restacks) for
`scripts/restack_mechanical.py`. Approval carries with passing CI and `scripts/check_restack.py` from
`origin/main` (rerun by the queueing non-author). Regenerate aggregates with `lake exe mk_all`
or check the [optional driver](CONTRIBUTING.md#optional-git-merge-drivers) result. Never trust
`merge=union`.

## Proof hygiene

Deviate only when a rule worsens the case (explain in PR and propose amending it):

- No `sorry`, custom `axiom`, or `native_decide`; no `opaque` in `CslibFrontier/`.
- New `.lean` files ≤2000 lines; no new `Foundations/` → downstream imports.
- `set_option maxHeartbeats` / `maxRecDepth` need a comment; >200000 / 512 or 0 also need
  `scripts/heartbeat_allowlist.txt` / `scripts/rec_depth_allowlist.txt` (`check_hygiene.py`).
- No `[simp]` on machine step functions or transition tables.
- Non-terminal `simp` only as `simp only`; terminal with `omega`/`linarith`/`nlinarith`/
  `norm_num`/`ring`/`grind`/`tauto` (`linter.flexible`; `check_hygiene.py` allows `lrat_tauto`).
- Term-mode defs over `by` blocks where possible.
- Prefer `do` for sequential monadic code; keep explicit `bind` in bind laws, proof steps using
  them, `PMF.bind`, and point-free style.
- Before first release, no deprecated aliases/wrappers: update all clients and delete old API in
  the same PR (upstream shims excepted).
- `CslibFrontierTests/Axioms.lean` audits axioms; add `#print axioms` guards only when expecting
  fewer than `{propext, Classical.choice, Quot.sound}`.
- Supply at least one satisfying instance (library or test) for bound-bundling structures.

## Agent roles and task ownership

State your role, [worker](policy/workflow.md#workers) by default or
[coordinator](policy/workflow.md#coordinators). Switching never permits self-approval.
Give parallel agents separate tasks, branches and build outputs. Finish what you delegate.
When [review](policy/workflow.md#tending) or [CI](policy/workflow.md#global-backpressure)
backs up, prioritize fixes, reviews and landing. Fleets landing ≥10 PRs/week aim for
[≥1 in 5 improvements](policy/workflow.md#improvement-share).

### Completion and scope

Resolve duplication, plumbing, misplaced infrastructure and incomplete migrations across
affected clients before requesting approval. Put faithful, reusable results ahead of PR count.
[Keep the original objective visible](policy/workflow.md#completion-and-scope) when narrowing.
Distinguish completion, a milestone (link remaining work) and work dropped as not planned
(remove from `ROADMAP.md`).

### Durable records

Use one issue per substantial scope with closure criteria. For fixes as easy as filing an issue,
open only the repair PR. Record changes, validation, review and revisions once in the PR.
Link evidence in handoffs. At landing, close completed issues with the PR and link remaining work.

### Workers

1. Check ownership. Record session and branch in the repair PR or existing issue.
2. Report scope changes, blockers, handoffs and stops. Stay active or post `RELEASED` on open PRs.
3. Inspect the issue, PR and commits before [takeover](policy/workflow.md#workers). Notify the
   owner and wait 24h (6h for same-account agents) on inactive claims without a PR or stalled
   author action. Silence while awaiting review never releases ownership. Preserve work and credit.
4. Implement, self-review, validate, document mappings and update affected manuals.
5. Open a PR with validation and limitations. Request review.
6. Address fixes first (48h unanswered → draft). Never approve or merge your own PR.

### Coordinators

Review first. Give clear verdicts and next steps, resolve ownership and conflicts, and advance
stale tasks. Queue only validated, independently reviewed heads. Follow worker rules on your
own PRs, [landmark priorities](policy/workflow.md#landmark-first-work-selection) and the
[refactor ROI bar](policy/workflow.md#refactor-roi-bar).

## Working on changes

Use branches or isolated worktrees and preserve credit. Split work into reviewable milestones
with [at most three open, unlanded layers](policy/review.md#stacked-chains).

### Repository isolation

- Never import reconstructed objects, add shallow boundaries, or repair history in the shared DB.
- Never delete another session's objects, refs, worktree registrations, or metadata.
- Never use `git stash` in a shared checkout; keep WIP in branch commits or scratch patches.
- Stop only processes/tasks you started (PID/task ID), never `pkill -f`.
- Separate build outputs/scratch files per agent and cap concurrent Lean builds
  ([troubleshooting](manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Search the library, CSLib, Mathlib and core first (`scripts/parallel_defs.py --theorems` helps).
Never re-prove existing lemmas even privately or inline. Put shared APIs in the
[lowest suitable topic module](policy/workflow.md#placement-and-reuse), never a hub (#569).
Minimize `@[expose]` and migrate clients in the same PR. Never fork an API solely to avoid an
import (`assert_not_exists`). [Generalize or parameterize it](policy/taste.md#replace-do-not-accumulate).

### Improving library ergonomics

Fix friction across clients in the original PR. Show concrete benefit, such as a shorter checked
proof. [Deferral](policy/workflow.md#improving-library-ergonomics) needs an accepted technical
dependency or redesign and a linked issue. For proactive refactors,
[triage long proofs](policy/workflow.md#targeting-long-proofs) read-only
(`scripts/proof_lengths.py`, open PRs `--limit 300`). Fix only substantial incidental length
without hiding it in single-use helpers or `def` bodies.

### Check the API through its callers

Before handoff, [inspect a representative caller](policy/workflow.md#check-the-api-through-its-callers)
and nearby code. Name the caller. Reviewers repeat this check. Use named fields, semantic facts,
shared implementations and general bridges. Keep expected API public and one-proof wrappers private.

## Writing in issues and PRs

[Explain the problem](policy/workflow.md#writing-in-issues-and-prs), idea and benefit to a
newcomer before validation and AI disclosure. Link evidence. Keep CI polling and agent chatter
out of public threads.

## Lean development: use the Lean MCP server first

[Bootstrap](policy/build-and-files.md) cold checkouts with `scripts/cache/ensure.sh`. Use Lean
MCP for goals, diagnostics and search, `scripts/build.sh <targets> --wfail --iofail` for builds
and `scripts/worktree.sh` for isolation.

## Validation sequence

- For docs alone, check consistency, links and changed Lean examples.
- Iterate with `scripts/check.sh --focused` or `--quick --no-full-fallback` (exit 3 → focused + CI).
- Lean, dependency and build PRs require [full validation](policy/build-and-files.md#validation-sequence)
  at the final revision. Hosted CI counts. Run full `scripts/check.sh` only if asked or CI is
  unavailable.

```bash
lake build --wfail --iofail @cslib-frontier CslibFrontierResults
lake exe mk_all --check
lake test --wfail --iofail
lake lint && lake lint -- CslibFrontierResults.Registry
python3 -B scripts/lint_style.py
lake exe checkInitImports
```

Run `lake exe mk_all` for new `CslibFrontier/` files. Follow the
[test placement rules](policy/build-and-files.md#what-belongs-in-cslibfrontiertests).
Use downstream results, inline `private example`s or subsystem tests. Never add one-to-one
mirrors, `#check`-only tests or bare `rfl` restatements.

## File rules

1. Mirror cslib paths and namespaces (`Turing` for multi-tape machines, `Cslib.*` elsewhere).
2. Follow the [file template](policy/build-and-files.md#file-rules). Credit the originator and
   implementing human. Keep original authors on ports.
3. Use the prescribed `-- upstream:` marker for candidates, submitted or vendored copies,
   merged shims and justified local-only files.
4. Publicly import `Cslib.Init` via `CslibFrontier.Init`.
5. Search cslib and in-flight PRs first.
6. Put bit strings in `Cslib.BitString` (`+`, bits `^^`).
7. Cite `references.bib` keys and maintain key order.

## Staying current with upstream

Pin upstream `main` SHA in focused PRs; replace superseded files with deprecated shims in the same
commit ([details](policy/build-and-files.md#staying-current-with-upstream)). Every pin bump lists and
adapts to `cslib-frontier-adaptation` PRs
([query](policy/build-and-files.md#upstream-changes-labelled-for-adaptation)).

## Design commitments (do not re-litigate casually)

- Base pin is upstream cslib `main` at a SHA; never a fork.
- Parametric `Turing.Cfg`/`Turing.Action` with `Id` (`MultiTapeTM`) and `Set` (`MultiTapeNTM`).
- Computability predicates use `@[fun_prop]`, `iterate_spec`, and Aesop `polytime`.
- Plain computability (`ComputableInTimeAndSpace…`, `ComputableInPolyTime`) with independent bounds;
  tidy calculus is being deleted (#862) except as an internal Machines kernel.
- Programs are `PFunctor.FreeM` values; clocked runs are programs.
- Runtimes are Word-RAM or multi-tape TM theorems; `TimeM` is forbidden (#7636, #6301;
  `scripts/check_timem.py`).
- Universal machine is a certified interpreter program, not hand-built.
- Never cite unpublished "A Small Calculus of Finite Computation" in source or PR text.

## PR titles (for upstream PRs and here)

`type(scope): description`, type ∈ `feat|fix|doc|style|refactor|test|chore|perf|ci`, no trailing
period. Disclose AI assistance in the PR description per cslib policy.
