# Project Instructions

cslib-frontier is the frontier formalization library for **cslib** (`leanprover/cslib`) in Lean 4
(algorithms, data structures, complexity, cryptography, logic, models). Modules must upstream
unchanged apart from `CslibFrontier.` → `Cslib.`, except documented Mathlib math or
`-- upstream:` scaffolding. Follow pinned cslib conventions
(`.lake/packages/cslib/{AGENTS,CONTRIBUTING,CODESTYLE}.md`). Workflow, validation, and layout live
here, in `policy/`, and in `CONTRIBUTING.md`; `ROADMAP.md` and `roadmap/` track open directions.

## How to read these instructions

Kept under 20 KB for agent-client limits; states every rule briefly, most important first. Full
binding rules live in `policy/`: read the file for your task first.

| Before you… | Read in full |
|---|---|
| state or change a theorem, definition or encoding | [policy/statements.md](policy/statements.md) |
| add a public declaration, or review one | [policy/taste.md](policy/taste.md) |
| review, approve, queue or restack a PR | [policy/review.md](policy/review.md) |
| claim, hand off, coordinate or open work | [policy/workflow.md](policy/workflow.md) |
| build, validate, add a file or bump the pin | [policy/build-and-files.md](policy/build-and-files.md) |

Read this file and `policy/*.md` from current `main` on start/resume; coordinators pass updates on
([details](policy/workflow.md#staying-current-with-these-instructions)). Explicit user directions
control; surface conflicts. Keep policy edits focused, update linked docs together, and prefer
shortening rules over exceptions.

## What matters most

1. **Faithful statements first.** Lean checks proofs, not whether a statement matches its name,
   docstring, or title; never land a weaker result under a stronger name or assume the hard part
   ([Faithful headlines](#faithful-headlines)).
2. **Smaller is better.** Every public declaration, definition, and file must earn its place: no
   restatements, unused scaffolding, parallels, or existing lemmas
   ([Placement and reuse](#placement-and-reuse); [policy/taste.md](policy/taste.md)).
3. **Review judges what Lean cannot:** fidelity, design, and what should not exist
   ([Review cycle](#review-cycle)).
4. **Code quality is required.** Passing CI never excuses duplication, plumbing, or unfinished
   migration ([Completion and scope](#completion-and-scope)).
5. **Merge via the merge queue**, never direct merge calls ([Approve and queue](#approve-and-queue)).
6. **Protect shared machines/checkouts.** Never use shared stash, pattern kills, or shared-DB
   history repair ([Repository isolation](#repository-isolation)).
7. **Honest records.** State what was proved, assumed, or unchecked; never call agent review human.

## New statements and definitions

Full text: [policy/statements.md](policy/statements.md). Cited results require exact source
version/locator and Lean mapping (quantifiers, hypotheses, models, encodings, resources); verify
locators/quotes at the source. Label original math original. Search existing notions
([spines](manual/canonical-spines.md)) before defining public ones; explain parallels. Test subtle
boundaries and supply holding/failing instances on request.

### Faithful headlines

A *headline* is a theorem presented as a cited result or advertised property ("security",
"soundness", "hardness", "is PPT") via name, docstring, module doc, manual, PR title, or
[results inventory](results/README.md).

1. **Matches its name:** quantifiers, hypotheses, model, admitted inputs/adversaries, resources,
   and conclusion match the source apart from docstring-named deviations review accepts.
2. **Disclosure never licenses a weaker headline:** *stand-ins* (assuming proof steps, constructed
   objects, caller witnesses, idealized algorithms, finite instances, weaker models/classes, or
   unimplied assumptions) land only as named steps (`…_of_reduction_le`, `…_of_realization`) opening
   by saying they are not the cited result and leaving it open ("Limitations" sections never suffice).
3. **No vacuous headlines:** contradictory hypotheses or trivial conclusions fail; check an
   instance.
4. **Supersedes stand-ins:** proving the faithful theorem deletes or demotes prior stand-ins across
   code, docs, `ROADMAP.md`, and inventory.

Existing stand-ins on `main` are defects, not precedents (#5293).

### Structures for domain objects and records

Model domain objects, instances, certificates, configurations, and records as documented
`structure`s with named fields—never tuple synonyms, bare products in problem sets, or `.1.2`
chains (#1764, #4385). Keep `×` for combinators, math products, and uncurried inputs (`Instance × List Bool`).

### Encodings in statements

1. **Name repeated compound encodings:** nested `encProd`/`encList`/`encOption`/`encSum`/
   `encSigma`/`encDelimited`/`encPi`/`encDPi` in ≥ 3 public declarations of a module gets a named
   `abbrev`, used everywhere.
2. **Document layout** in the `abbrev` docstring (order, framing, tag bits).
3. **Keep reducible:** `abbrev`, never `def` or `local notation`.
4. **Name domain encodings** (formulas, graphs, circuits, instances) via documented definitions.
5. **Use `enc_structure`** for structures; migrations keep encoded words, test equality with the old
   tuple encoding, and state "encoded words unchanged" (layout changes need coordinator approval).
6. **Show meaning-bearing choices** (unary/binary, representation, length-affecting framing) in
   name or first line.
7. **No hidden defaults:** no elaborator/typeclass chooses encodings (`enc%`, #1830, parked).
8. **General encoding for restricted classes:** `{x | x ∈ Problem ∧ Restricted x}` or `Restricted x`
   on the general type unless the source takes a witness input.

### Security theorems

Assume only (a) named hardness assumptions, (b) adversary class membership, and (c) properties
of source-given components. Never assume properties of constructed objects (reductions,
distinguishers, simulators, extractors, hybrids), caller objects whose existence/efficiency is
proved, ideal scheme algorithms, or post-adversary `∃`-parameters. Write explicit reductions with
efficiency witnesses from the adversary certificate; state asymptotics first and
`Adv(A) ≤ f(Adv(B_A))` as lemmas. State model, notion, and deviations.

List named assumptions in [assumptions inventory](manual/programs-crypto-and-probability/assumptions.md)
as *standard*, *novel* (original results named for it only), or *vocabulary* (`"locator not verified"`
until source-verified); cited theorems use the source's or an equivalent/implied assumption.
`scripts/check_hardness_assumptions.py`, witness ratchets, and premise scans assist, never replace
review.

## Review cycle

Full text: [policy/review.md](policy/review.md). Independent non-author review covers correctness
and API quality (one reviewer suffices unless expertise is missing):

1. **Headlines first:** quote abridged statement; check name/docstring/title/inventory; classify
   cited hypotheses as (i) checked source assumption, (ii) admitted class, (iii) source-given
   component property, (iv) else. Vacuous/(iv)/undisclosed/stand-in headlines block approval; fix or
   rename as step and check stand-in removal/demotion.
2. **What should not exist** ([policy/taste.md](policy/taste.md)): check callers/next step/reader,
   restatements, free specializations, parallels; name removals or state none found (zero refs
   alone never drops expected math API). Automation must shrink diff and serve multiple callers.
3. **First real property** per new def/construction/algorithm (not unfoldings/`rfl`/restatements);
   request it or definitions-only framing.
4. **Read the mathematics:** defs, statements, proofs, client; note claim, limits, model/resources,
   instance/edge case, and ergonomics ([Improving library ergonomics](#improving-library-ergonomics)).
5. **Check reuse** against file, nearby modules, and CI Parallel-definition/Duplicate-statement/
   Repeated-proof-block notices; record resolutions.
6. **Check affected docs:** docstrings, PR description, manuals, registries.
7. **Verdict** at identified SHA; library approvals include the
   [review record](policy/review.md#review-record) (callers, nearest results, strength, proofs,
   removals). Lean cannot check fidelity.

Substantial post-review changes need fresh whole review by a new reviewer; mechanical deltas keep
approval only if a coordinator verifies semantics, exports, attributes, imports, and automation.
Independent agent review is required on every PR (never wait for/claim human review; qualifying
net-positive meta-dir PRs also need maintainer authorization before queueing under
[policy/workflow.md](policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening));
same-account non-authors may review in a separate context (one comment naming reviewer, revision,
verdict). Cited headlines enter [results inventory](results/README.md) only after source check.

### Approve and queue

Non-author reviewer approves head and queues via `scripts/queue_pr.py` from trusted `main`; authors
never queue. Approve without queueing (stating why) only for an explicit hold (lower PR, migration,
pending source/notice review, or unapproved net-positive meta-dir PR per `policy/workflow.md`;
ordinary human-review requests are not holds, maintainer holds are). Never run `queue_pr.py --wait`
while CI notices remain pending. **All `main` merges use the merge queue** (never direct merge APIs,
connector tools, or `gh pr merge --admin` unless a maintainer explicitly requests it on that PR).
Watch queued batches and requeue ejected PRs.

### Verdicts, claims and holds

Verdicts open with `**APPROVE** at <sha> by <id>` or `**REQUEST_CHANGES** at <sha> by <id>`. First
post `CLAIM review head=<sha> by=<id> until=<time>` (≤45m, renewable once, end with verdict or
`CLAIM-RELEASED`), yielding to earlier claims. Holds: `HOLD owner=<id> until=<time> reason=<text>`
(for CI waits use `owner=ci-wait:<id>`, ≤25m, releasable by any writer once checked).
Write-access accounts only. Never queue during holds, active claims, failed checks, or uncleared
`**REQUEST_CHANGES**` (`Supersedes: <id> — <reason>` to override). Coordinators sweep expired
holds and 12h unreviewed heads.

### Restacks

Merge `main` into a PR only for conflicts, main-needed CI fixes, or landed lower stacked PRs.
Dequeue before pushing. Approval carries if `python3 scripts/check_restack.py <approved> <new>`
passes from `origin/main` and CI passes (re-run by queueing non-author).
`scripts/restack_mechanical.py` handles aggregate, `references.bib`, `manual/sources.md`,
`assumptions.md` and `reduction_witnesses_baseline.json` conflicts; never trust `merge=union` on
aggregates (`lake exe mk_all`).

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

Full text: [policy/workflow.md](policy/workflow.md). State role (**coordinator** or default
**worker**). Role switches never allow self-approval. Give parallel agents distinct scope,
branches, and build outputs; delegators finish delegated work. Prioritize fixes/reviews/landing
when review bottlenecks ([tending](policy/workflow.md#tending),
[backpressure](policy/workflow.md#global-backpressure)). Fleets ≥10 PRs/week aim ≥1 in 5
improvement PRs ([improvement share](policy/workflow.md#improvement-share)). Use issues to
coordinate larger work. If a fix is as easy as filing an issue, open only the repair PR.

### Completion and scope

Resolve duplication, plumbing, misplaced infrastructure, and incomplete migration affecting your
changes/clients before requesting approval. Faithful, reusable results beat PR count. Keep original
objective visible when narrowing: **completed**, **milestone completed** (link remainder), or
**not planned** (remove from `ROADMAP.md`).

### Durable records

Use existing issues for scope, closure criteria, and remaining work (one issue per scope); record
the change, validation, and review in the PR. At landing, close completed issues with the merged
PR and link any remaining objective. Link evidence, record revisions once, and use durable handoffs.

### Workers

1. Check ownership. Record the agent/session and branch in the repair PR or larger task’s issue.
2. Update on scope/blockers/handoff/stop; stay running or post `RELEASED by=<id> reason=<text>` on
   open PRs.
3. Before takeover, inspect issue/PR/commits and notify owner; wait 24h (6h same-account agent) on
   no-PR claims or stalled author-action PRs (never release awaiting-review PRs by silence);
   preserve work and credit.
4. Implement, self-review, validate, document mappings, and update affected manuals.
5. Open PR with validation/limitations and request review.
6. Fix requested changes before new work (48h unanswered → draft); never approve/merge own PR.

### Coordinators

Review PRs first: clear verdicts/next steps, resolve ownership/conflicts, advance stale tasks, and
merge only via queue with validation and independent review of the current head. Follow worker
rules and get non-author review for own code. Follow
[landmark-first priority](policy/workflow.md#landmark-first-work-selection) and the
[refactor ROI bar](policy/workflow.md#refactor-roi-bar).

## Working on changes

Full text: [policy/workflow.md](policy/workflow.md). Use branches/isolated worktrees, split into
reviewable milestones (≤3 open unlanded stacked layers; [details](policy/review.md#stacked-chains)),
and preserve credit.

### Repository isolation

- Never import reconstructed objects, add shallow boundaries, or repair history in the shared DB.
- Never delete another session's objects, refs, worktree registrations, or metadata.
- Never use `git stash` in a shared checkout; keep WIP in branch commits or scratch patches.
- Stop only processes/tasks you started (PID/task ID), never `pkill -f`.
- Separate build outputs/scratch files per agent and cap concurrent Lean builds
  ([troubleshooting](manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Put reusable defs/lemmas in the lowest suitable small topic module (never append to hubs like
`Foundations/Data/List/Basic.lean` or `Probability/PMF.lean`, #569), extract general APIs and
update clients in the same PR, and `@[expose]` minimally. Do not fork an existing API solely to
avoid a transitive import (`assert_not_exists`); parameterize or generalize the shared definition
instead ([policy/taste.md](policy/taste.md#replace-do-not-accumulate)). Never re-prove existing
library/CSLib/Mathlib/core lemmas (even privately/inline); search first
(`scripts/parallel_defs.py --theorems` and CI notices assist).

### Improving library ergonomics

Fix exposed friction across clients in the original PR with concrete benefit (shorter checked proof
is a finding; no taste-only rewrites). Defer only for accepted technical dependencies/redesigns
with a linked issue. For proactive refactoring, triage read-only (`scripts/proof_lengths.py`, open
PRs `--limit 300`), fix only substantial incidental length, and never split into single-use helpers
or `def` bodies ([targeting long proofs](policy/workflow.md#targeting-long-proofs)).

### Check the API through its callers

Before handoff, inspect a representative caller and nearby code (reviewers repeat this).
Use named fields/semantic facts, one shared implementation, specializations from general
bridges, expected public API with private one-proof wrappers, and name the caller.

## Writing in issues and PRs

Full text: [policy/workflow.md](policy/workflow.md#writing-in-issues-and-prs). Write for humans new
to the task: open with problem/setting, central idea, and what it enables, then validation and AI
disclosure. Link evidence; keep CI polling and internal agent chatter out of public threads.

## Lean development: use the Lean MCP server first

Full text: [policy/build-and-files.md](policy/build-and-files.md). Bootstrap cold checkouts with
`scripts/cache/ensure.sh`. Use Lean MCP for goals/diagnostics/search; build via
`scripts/build.sh <targets> --wfail --iofail`; isolate worktrees via `scripts/worktree.sh`.

## Validation sequence

```bash
lake build --wfail --iofail
lake exe mk_all --check
lake test --wfail --iofail
lake lint
lake exe lint-style
lake exe checkInitImports
```

Must pass before Lean/dep/build integration (hosted CI counts; run `scripts/check.sh` locally
only when asked or CI unavailable). Iterate via `scripts/check.sh --focused` or
`--quick --no-full-fallback` (exit 3 → focused + CI). Doc-only PRs run link/consistency checks.
Run `lake exe mk_all` for new files
([details](policy/build-and-files.md#validation-sequence)). `CslibFrontierTests/` keeps permanent tactic/macro, `Axioms.lean`/axiom, `decide`, encoding,
assumption, and manual-example tests—do not add 1-to-1 module test files or `#check`/`rfl`
mirrors; prefer downstream theorems, inline `private example`s, or existing subsystem test files
([rules](policy/build-and-files.md#what-belongs-in-cslibfrontiertests)).

## File rules

Full text and template: [policy/build-and-files.md](policy/build-and-files.md#file-rules).

1. **Path/namespace mirror cslib:** `Turing` for multi-tape machines, `Cslib.*` elsewhere.
2. **File template:** Apache header, `module`, `-- upstream:`, `public import`/`import`, module
   docstring, minimal `@[expose]`, `Authors:` (originator + human).
3. **Upstream marker:** `candidate`, `submitted #N @SHA`, `vendored <owner>:<branch> @SHA
   (unsubmitted)`, `merged @SHA` (deprecated shim), or `local-only (reason)`. Ports keep authors.
4. **Publicly import `Cslib.Init`** (via `CslibFrontier.Init`).
5. **Reuse upstream first:** search cslib and in-flight PRs.
6. **Bit strings** in `Cslib.BitString` (`+`, bits `^^`).
7. **Citations** use `references.bib` keys in key order.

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
