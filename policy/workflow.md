# Roles, ownership and working on changes

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## Staying current with these instructions

At the start of work and when resuming, read the full applicable instructions. Coordinators
also check the instruction revisions on current `main` before assigning reviews, reviewing or
integrating work. Fetch in an authorized checkout and keep your own clean `main` current with
fast-forward updates; preserve occupied checkouts, other contributors' work and approved PR heads.
When local Git operations are restricted, read the files remotely at a pinned current-main commit.
A feature worktree or automatically supplied instruction snapshot can remain stale.

Compare with the revisions recorded in your private handoff. Read changed `AGENTS.md`,
`policy/*.md`, `CONTRIBUTING.md`, applicable upstream guidance and relevant manual sections, and
pass material changes to retained workers and reviewers before affected work continues. Record the
checked main commit and instruction revisions in that handoff; a fetched branch or an old
conversation summary alone does not establish that the guidance was read. Apply any additional
instructions for the files being changed. Explicit user directions still control; surface material
conflicts. Keep policy changes focused on recurring problems, and update linked guidance and
templates together instead of adding another exception for each incident.

## Agent roles and task ownership

Each agent works as either a **coordinator** or a **worker**. Follow the role assigned by the
human or coordinating agent; otherwise default to worker. State your role when starting work.
Changing roles does not make an author eligible to approve their own changes.

Use parallel agents where their work can proceed independently. Give each a role, clear scope
and distinct ownership, branches and mutable build outputs. The delegating agent tracks the
work and brings it to completion. When review or integration is the bottleneck, prioritize
requested fixes, reviews and landing existing work before starting more PRs.

### Tending

A person running several coordinators names one of them the fleet's **tender**. The tender works
the reactive loop in short turns, so that new requests reach it promptly: released pull requests
that no one has taken over; ready pull requests
with no reviewer, outside contributors' first; the fleet's pull requests with changes requested
and no fix; approved pull requests that are not queued; pull requests ejected from the
queue or conflicting with `main`; and the sweeps of expired holds and claims and of heads waiting
12 hours for a verdict ([Verdicts, claims and holds](review.md#verdicts-claims-and-holds)). It
skips anything another coordinator has claimed and does not take on long program work in the same
session.

#### Global backpressure

Because several independent contributors and fleets share one CI pool and merge queue, per-fleet
caps alone do not prevent backlog spikes. Before opening new feature or refactor PRs or spawning
new authoring workers, coordinators and automated fleets check repository-wide pressure:

- **Pause new PR creation and pivot to draining** when open non-draft PRs exceed `500`, queued
  `lean-checks` jobs (ignoring runs stuck `> 24h`) exceed `60` (or job wait exceeds `15m`), or the
  merge queue exceeds `24` entries. While any threshold is crossed, direct capacity to answering
  `REQUEST_CHANGES`, restacking conflicting approved PRs, reviewing ready PRs (outside contributors
  and PRs with green `lean-checks` first), and sweeping expired holds or stale drafts. Focused
  repairs for broken CI, cache outages, or an active queue freeze remain exempt.
- **Finish before starting.** Keep each worker to at most two unlanded PRs at once; resolve
  `REQUEST_CHANGES`, CI failures, and conflicts on open PRs (or post `RELEASED` before stopping)
  before opening another.
- **Pace high-fan-in hubs.** Avoid queueing multiple high-fan-in hub edits (`≥ 1,000` transitive
  importers in `scripts/check_hub_impact.py`) back to back; prefer queueing them during low
  merge-queue depth (`≤ 4`, or with `scripts/queue_pr.py --hold-hubs`).

### Improvement share

Every fleet maintains the library it grows. A fleet landing ten or more merged pull requests a
week aims for at least one in five of them to be substantive improvements to existing code
(`refactor`, `perf` or `style`); fleets and contributors landing fewer than ten pull requests a
week are exempt. When a coordinator sees its own fleet falling short of that target, it
prioritizes qualifying improvement work alongside or ahead of new feature work, judging by its
fleet's actual improvements and evidence below rather than by title prefixes alone.

`python3 scripts/tender_report.py --share` provides an advisory, title-based per-author proxy over
the last seven days of `origin/main`. Because squash merges record only the Git author display
name and the report classifies by commit title prefix (`refactor`, `perf`, `style`), it merges
fleets sharing an account and does not verify whether a titled PR met the evidence criteria below.
Treat it as a prompt for coordinators to inspect their own fleet's balance, not as a gate or as
proof that a specific fleet missed its target.

An improvement serves three goals: **less elaboration and checking time**, **less complexity**
and **more clarity**. Prefer changes that advance all three; a better statement, invariant,
decomposition or shared lemma usually does. A change may advance one goal without materially
worsening another, or it says what it traded. Two further goals count:

- **rebuild cost:** narrowing imports or moving declarations out of hub modules, which spares
  every later pull request a cold rebuild;
- **robustness:** proofs that survive Mathlib and CSLib bumps, with fewer brittle tactics and
  `maxHeartbeats` overrides.

Each improvement names its target: a long proof ranked by
`python3 scripts/proof_lengths.py --path <dir> --top N`
([Targeting long proofs](#targeting-long-proofs)); a Parallel-definition, Duplicate-statement or
Repeated-proof-block notice; a slow or hub module; an entry in a ratchet baseline or
`scripts/heartbeat_allowlist.txt`; or friction met in recent work. It states its evidence:
heartbeats before and after (`count_heartbeats in` on the target declaration — never left committed —
or `lake env lean -Dprofiler=true`; when reporting whole-file warm `lake env lean` checking time
instead, note shared-host noise and never report cold build time), before/after proof-body lines
(`python3 scripts/proof_lengths.py --file-totals origin/main`), or what a reader no longer has to
work out. Prefer code another fleet wrote, carry each change through to its clients, and preserve
statements and exports. A shorter proof of the same statement is an improvement if it is as clear
and robust; a personal preference does not justify rewriting
([Improving library ergonomics](#improving-library-ergonomics)).

There is no automated gate, and reviewers are not required to flag a fleet's share on feature pull
requests; coordinators track their own fleet's share and may raise a sustained shortfall as an
advisory note.

Search issues and PRs for ownership; use an issue with closure criteria for larger work needing
coordination, keeping delegated subtasks in the parent. If a fix is as easy as filing an issue,
open only the PR. Batch related repairs with shared validation; track unverified leads privately.

#### Refactor ROI bar

A standalone `refactor` PR must deliver at least one concrete benefit, stated in its description:

1. **Net-negative code reduction:** genuine deduplication, dead-code removal, or proof
   simplification (for proof rewrites, checked with `scripts/proof_lengths.py --file-totals`);
2. **Measurable rebuild-cone or import-graph reduction:** narrowing `public import`s, `@[expose]`
   scope, or dependencies on a shared hub (citing `scripts/check_hub_impact.py` or the
   transitive-importer delta); or
3. **Concrete defect fix or unblocking step:** fixing a soundness, API/encoding, or visibility
   defect, or directly unblocking a named `ROADMAP.md` direction or open feature PR.

Pure line-count splits of leaf files (few importers) that increase total lines (for example, more
than `+100` net lines of boilerplate with no deduplication or hub-cone reduction) are deferred
while the open PR queue is elevated; reviewers ask for ROI justification or deferral.

#### Closing the loop: post-mortems and front-door hardening

Cleaning up existing code only pays off permanently when recurring defect classes are also stopped
at the front door. Treat maintenance as a recurring **improvement → post-mortem → front-door
hardening** loop: after a batch of improvement or refactoring pull requests lands (such as a
[long-proof triage](#targeting-long-proofs) wave or cross-area cleanup), coordinators and
contributors review the recurring review findings, repeated `private` helpers and common authoring
mistakes across the batch (for example, patterns that motivated
[Authoring and compressing long proofs](#authoring-and-compressing-long-proofs)):

- **Upstream shared combinators.** Promote cross-cutting helpers and proof combinators that
  recurred across independent pull requests into their natural low-fan-out topic modules
  ([Placement and reuse](#placement-and-reuse),
  [Small facts are shared](taste.md#small-facts-are-shared)) and migrate sibling callers so later
  authors reuse them instead of re-proving local copies.
- **Harden the front door.** Fold recurring review findings into concrete gates—tightening
  [Review cycle](review.md#review-cycle), [Review record](review.md#review-record) or authoring
  guidance, and adding or extending deterministic checks in `scripts/` (with unit tests) where a
  defect class is mechanically detectable—so later pull requests catch those defects automatically
  or at first review instead of accumulating cleanup debt.

Keep each hardening change focused on recurring problems, updating linked guidance together and
preferring a sharper existing rule or check over adding an exception
([Staying current with these instructions](#staying-current-with-these-instructions)).

**Fencing autonomous hardening loops and meta-directory growth:**

- **No unbounded hardening loops.** Never run unbounded or multi-round autonomous script- or
  tooling-hardening loops (including repeated regex, parser, or static-check hardening waves over
  `scripts/` or `tools/`).
- **Maintainer sign-off scope (#13224, narrowed).** Recorded human maintainer authorization in the
  PR thread or its linked issue (a maintainer `APPROVED` review or explicit sign-off comment cited
  in the PR) is required before queueing for:
  - **Always required (takes precedence over net-zero/net-negative exemptions and reverts):**
    - weakening any CI gate or check;
    - adding entries to a ratchet baseline or allowlist (e.g., `scripts/*_baseline.json`,
      `*_allowlist.txt`, `scripts/nolints-style.txt`);
    - modifying `.github/workflows/` or repository permissions (except strictly scoped repairs for
      broken CI that do not weaken checks or alter permissions);
    - relaxing a rule in `policy/` or `AGENTS.md`.
  - **Non-exempt net-positive meta-directory changes:** Measure net diff (`insertions - deletions`)
    across `{scripts/, tools/, policy/, AGENTS.md, .agents/}` against the PR's base (`main`, or the
    lower head for a stacked layer), independent of edits elsewhere in the repository. When that
    subtotal is positive, recorded human maintainer authorization is required unless the change is
    confined to the exemptions below.
- **Exempt from prior maintainer sign-off** (unless a maintainer posts a `HOLD`, and never
  overriding the four always-required triggers above):
  - purely additive `tools/viz/` pages;
  - `scripts/test_*.py` (or `scripts/tests/`) test additions;
  - strictly stricter, non-weakening `scripts/` checks;
  - strictly scoped repairs for broken CI or tool bugs that do not weaken checks or alter workflow
    permissions;
  - net-zero and net-negative cleanups, simplifications, and reverts.
- **Required author and review gates remain.** Exempt and maintainer-signed changes still require
  full CI, zero unbounded hardening loops, author self-check/validation, and independent non-author
  cold review (`**APPROVE**` under [Review cycle](review.md#review-cycle)) before queueing.

### Completion and scope

Code quality is part of acceptance: before requesting approval, resolve avoidable duplication,
unnecessary proof plumbing, misplaced shared infrastructure, and incomplete migration cleanup in
your changes and clients. Passing CI or preserving statements does not discharge this; deferral is
exceptional under [Improving library ergonomics](#improving-library-ergonomics).

Optimize for trustworthy, reusable results, not closed-issue or merged-PR counts. Correct,
source-faithful statements take priority over forward progress: when they conflict, fix the
statement or name even if the milestone slips, and never land a weaker result under the stronger
name ([Faithful headlines](statements.md#faithful-headlines)). When narrowing a task, preserve the
original objective and state the bounded deliverable and remaining gap prominently; a restricted
model, conditional result, or partial theorem does not complete a broader objective, and never
silently retitle an ambitious issue into an easier completed task.

Distinguish these dispositions in the issue:

- **Completed:** the agreed acceptance criteria are satisfied.
- **Milestone completed:** a bounded deliverable is finished; link the remaining objective.
- **Not planned (dropped):** work is intentionally stopped; preserve its results, explain what
  remains unproved, and remove the direction from `ROADMAP.md`, which has no deferred tier.

At landing, close a completed milestone with its merged PR and link any broader objective.
Use a PR closing keyword only if it completes the issue's full scope. Close duplicates with a link
to the canonical issue after carrying over any distinct evidence or remaining work. Keep unresolved
objectives in one tracker. When authorized to drop a track, close it as not planned with the reason
and links to results and source notes. A released claim alone leaves the issue scope open.
PR descriptions distinguish mathematical results from infrastructure, refactoring and documentation.

### Workers

1. Before substantial implementation, check ownership and claim any existing task. Record the
   scope, agent/session and branch in the larger task’s issue or the repair PR.
2. Update the task when scope changes, a blocker needs help, work is handed off, or you stop.
   Give the state and next step, linking code or evidence. Keep unchanged polling and internal
   agent discussion out of public threads. Do not promise unattended updates after stopping.
   Before stopping with open PRs, either keep the session running as a worker, which is
   preferred, or post a `RELEASED` line ([format](review.md#verdicts-claims-and-holds)) on each,
   so that coordinators can finish them without waiting; never leave them silent.
3. Before taking over, inspect the issue, linked PR, recent commits and available activity
   evidence, and notify the owner in the task record, naming what you intend to take over.
   Released work (a `RELEASED` line or an explicit statement) is available immediately; a
   coordinator taking over a PR posts `TAKEOVER by=<id>`. A claim with no open PR and no activity by
   its owner (a commit, push or comment) for 24 hours after that notice is released without
   further action: record the takeover in the task and proceed. When the owner is an agent
   session on your own GitHub account, the wait is 6 hours; other contributors keep 24. Work that
   has an open PR is not released by silence, since awaiting review is not abandonment; when such a PR
   needs author action (changes requested, a conflict or failing CI), a coordinator may reassign
   it after the same notice and wait. Where a human has given a session a stricter standing direction on
   ownership, that direction controls for that session. Whoever takes over preserves the earlier work and its
   credit, builds on it where it is sound, and says what was carried over. A returning owner
   rebases onto the result and raises anything it lost.
4. Implement, self-review
   ([Authoring and compressing long proofs](#authoring-and-compressing-long-proofs)) and
   validate. Explain the change in the docstring's mapping from statement to source and in the PR
   description, not in the manual's reference chapters. Update a procedure page or registry when
   the change alters what it says
   ([Maintaining the manuals](../CONTRIBUTING.md#maintaining-the-manuals)).
5. Open a PR with validation and limitations; link its issue when there is one and request
   coordinator review. Record the handoff once. Awaiting review is not abandoned work. Keep
   linked issues open until integration or an explicit disposition.
6. Address requested changes on open PRs before starting more work. Request review of the delta
   after fixes; release work explicitly if unavailable. Do not approve or merge your own PR. When
   48 hours pass after a request for changes with no response from the author (a push, reply or
   comment on the PR), any coordinator converts the PR to draft with a comment linking the
   request. The draft keeps its history and leaves review queues; the author, or whoever takes it
   over under rule 3, marks it ready again with the fix. A released PR is taken over, not
   converted. For stale drafts, after 7 days with no author activity (no commits or substantive
   comments), a coordinator may post a single notice asking whether the draft is still active or
   available for takeover (see `scripts/stale_notices.py --draft-days 7`). After 14 days of
   inactivity with no response (and at least 7 days after that notice), a coordinator may close the
   draft while keeping its branch intact—unless it is tied to an active milestone issue with a
   recent update—so the author or another contributor can reopen or resume it later.

Plain comments such as `active`, `blocked`, `available`, `awaiting review` and `changes requested`
are sufficient; no custom labels or recurring heartbeat comments are required.

### Coordinators

Reviewing submitted PRs is the highest priority. Keep reviews moving alongside other work.

When choosing work, give simplification and usability real priority alongside new mathematics,
within the fleet's [improvement share](#improvement-share): replacing repeated proof plumbing with
a small lemma, [triaging and fixing long proofs](#targeting-long-proofs), finishing a migration and
removing what it superseded, removing unused scaffolding,
[closing the loop](#closing-the-loop-post-mortems-and-front-door-hardening) on recurring review
findings, fixing recurring build or search problems, and making results easy to find, import and
apply. Choose these from the friction met during ongoing
work and from `scripts/proof_lengths.py --path <dir> --top N`, and carry each improvement through to the clients
that benefit. In review, ask what the next person will no longer have to figure out; the answer
should be visible in the code, examples or tooling.

- Read the PR and existing reviews. Arrange review of uncovered questions under
  [Review cycle](review.md#review-cycle); do not commission a fresh review merely because a new coordinator arrived.
- Give a clear verdict and a useful next step. Link requested changes from the task issue when
  needed for handoff; resolve unavailable ownership using the worker rules above.
- Resolve ownership and dependency conflicts, and help stale tasks reach a useful next step.
- Check affected `ROADMAP.md`, the [results inventory](../results/README.md), upstream markers, the
  coordination threads in `CONTRIBUTING.md`, procedure pages, registries and other documentation.
  Preserve source credit and the distinction between a completed milestone and its open objective.
- Merge only with required validation and independent review of the current revision. Reviewers
  queue the heads they approve ([Approve and queue](review.md#approve-and-queue)); coordinators queue any
  approved head still waiting and keep the queue moving: do not treat a PR as done when it is
  merely queued. Monitor queued batches until they land on `main`, merge `main` into or re-queue
  PRs ejected by conflicts or transient failures, sequence broad tree-wide refactors so they do
  not stall smaller PRs behind cold cache rebuilds, and diagnose and fix merge-queue or CI
  bottlenecks when the queue jams. The queue squash-merges: a stacked PR that edits lines a lower
  PR introduces conflicts with that PR's squashed commit and is ejected, so queue it once the
  lower PRs land (GitHub then retargets it to `main`) and it has merged `main`, or land approved
  layers together as a rollup ([Stacked chains](review.md#stacked-chains)). Close completed
  issues and link any remaining work once the change lands.
- For your own implementation, follow the worker rules and obtain non-author review under
  [Review cycle](review.md#review-cycle).

If a shared GitHub account prevents formal approval, use one brief PR comment that opens with the
verdict line ([Verdicts, claims and holds](review.md#verdicts-claims-and-holds)), which names the
reviewer agent/session after `by`. This is agent review, not platform or human approval.

#### Landmark-first work selection

When choosing new work (once queue pressure allows opening new PRs), prefer in order:

1. reviewing, fixing, and finishing open PRs;
2. soundness, bug, and CI issues;
3. the priority landmark theorems in
   [`ROADMAP.md`](../ROADMAP.md#landmark-theorems-in-priority-order)
   (#1212, #8364, #891, #892, #1213) and their sub-issues;
4. other `roadmap/*.md` directions and high-ROI hub or deduplication refactors
   ([Refactor ROI bar](#refactor-roi-bar)),

ahead of standalone leaf-file splits or unlinked micro-lemmas.

## Working on changes

Use ordinary Git branches or isolated worktrees for substantial changes. Preserve other
contributors' work and keep mutable build outputs separate between worktrees. Agree substantial
scope through Issues or pull requests, and split large developments into independently useful,
reviewable milestones, stacked within the limits of [Stacked chains](review.md#stacked-chains).
Record unfinished work in `ROADMAP.md` without
claiming it complete.

### Repository isolation

Treat the user's checkout and shared Git object database as protected infrastructure. Ordinary
worktrees share their Git object database. Never import reconstructed Git objects, install shallow
boundaries, or experiment with history repair in that shared database. Use an independent
repository with its own Git object database for such operations.

Before Git recovery or nonstandard object manipulation, verify the actual Git common directory,
object alternates, and storage sharing. The experimental repository must not use the shared
database through a gitfile, alternate object directory, or hard-linked object files. Never delete
objects, refs, worktree registrations, or metadata belonging to another session. Worktrees also
share one stash stack, so `git stash pop` can apply and drop another session's entry: never push,
pop, apply or drop stash entries in a shared checkout or its worktrees. Keep work in progress as a
commit on your own branch or as a patch file in your scratch directory
([procedure and recovery](../manual/workflows/agent-operations.md#isolate-work-and-build-outputs)).

Keep mutable build outputs separate. Integration experiments must be contained so their failure
cannot damage the user's checkout or another worker's repository.

Machines are shared between agents. Stop only processes and tasks you started, by PID or task
ID; never use pattern-based kills such as `pkill -f`, which also hit other agents' builds. Keep
scratch files under a directory or name unique to your agent. Concurrent Lean builds can
exhaust the host's file handles before its processors; agree on a limit on concurrent builds
(see [the troubleshooting chapter](../manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Place reusable definitions and general lemmas in the lowest suitable mathematical module.
Specialized theorem modules should import their prerequisites. During review, look for general
APIs buried in a particular application or proof. Extract them to their natural shared home and
update the affected clients in the same PR, applying [the migration rule](../AGENTS.md#proof-hygiene). A second
application importing the first for general infrastructure is a concrete signal to do this.
Keep unrelated architectural redesign out of scope; use the exceptional deferral rule below when
a technical dependency prevents completing the extraction.

Do not prove a lemma that the library, CSLib, Mathlib or core already has, even privately or by
re-deriving it inline inside another proof: use it, or make a private original public. After a
build, `python3 scripts/parallel_defs.py --theorems` lists the theorems a change adds or modifies
whose statement already exists; CI posts the same notice. It cannot see a fact re-derived inside a
proof, so search for an existing lemma first. When a proof you add or change needs a substantial
argument that another proof makes, derive it once; the
[library quality standard](../CONTRIBUTING.md#library-quality-standard) says when a shared lemma pays.

"Lowest suitable" does not mean the most widely imported file. Adding a public declaration changes
a module's public interface and can invalidate downstream build artifacts, even for clients that do
not use the new declaration. Prefer a small topic module imported by its consumers over appending
to a hub such as `Foundations/Data/List/Basic.lean` or `Probability/PMF.lean`; #569 records the
measured fan-out. Exposed definition bodies (`@[expose]`) belong to the interface too, so expose
only what downstream proofs must unfold.

### Improving library ergonomics

When work exposes library friction, improve the relevant API, lemma, proof strategy, documentation
or automation in the original PR and carry the improvement through to its affected clients. Search
existing APIs in this repository, Mathlib and CSLib before adding or re-proving anything, including
private helpers. Making a duplicate private does not resolve duplication.

Reviewers must consider whether a different statement, representation, invariant, decomposition or
proof strategy would make the mathematics more natural to state, prove and apply. Look beyond
local tactic edits: applying an existing theorem, choosing a better induction argument or adding a
small shared lemma can remove whole blocks of encoding, case or state-update bookkeeping. Assess
the resulting client proofs and required imports as well as the new API. Preserve the mathematical
claim, models, encodings, quantifiers and independent resource bounds when simplifying.

Require a concrete benefit from a proposed alternative: representative checked usage or a focused
proof comparison explaining what becomes clearer or easier. Prefer the smallest generally useful
change that fits the mathematical API and upstream design. Challenge speculative abstractions and
arbitrary conventions; a personal preference does not justify rewriting a clear argument. Length is
a reason to look for a shorter proof, and a shorter checked proof is a finding
([review record](review.md#review-record), *Proofs*).

Defer cleanup only when a specific technical dependency or independently substantial redesign
prevents completing it with the PR. The reviewing coordinator must explicitly accept the reason,
and a linked issue must name the remaining declarations, affected clients, proposed approach and
responsible owner. A separate prerequisite PR may keep review focused, but the dependent PR waits
for it. Creating a follow-up issue or citing scheduling pressure does not discharge cleanup that
can be completed with the change.

Keep the evidence proportional. A small improvement needs a short explanation and a checked
client; broader API changes need representative affected clients and an in-repository migration
plan. Investigate elaboration time and other performance costs when material, without requiring
a benchmark campaign or separate design study for every small improvement.

### Authoring and compressing long proofs

Before writing a coordinate-heavy proof or multi-branch construction, check whether `wlog`, direct
induction or an existing Mathlib/CSLib API avoids explicit indexing or packing. Before requesting
review, inspect every added or lengthened proof over `60` lines
([Library quality standard](../CONTRIBUTING.md#library-quality-standard),
[Review record](review.md#review-record), which requires explicit route/facts/tactics answers
over `100` lines). When `python3 -B scripts/proof_lengths.py --base origin/main` flags a proof
over `200` lines, run a focused post-green cleanup pass—factoring mirrored branches, dropping dead
`have`s and unused hypotheses, and closing routine steps with Mathlib lemmas or `omega`, `ring`,
`positivity`, `gcongr` or `grind`—while leaving essential arguments intact and staging new `.lean`
files first (`--base` ignores untracked files).

### Targeting long proofs

Large proofs are a high-yield source of structural improvements, not a metric to game. When
choosing refactoring work (including for a fleet's [improvement share](#improvement-share)), rank
candidates in one area with `python3 scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30`
(or omit `--path` for a whole-library scan). Before inspecting targets, check active work so fleets
do not collide or re-triage the same files: list open pull requests with
`gh pr list --state open --limit 300 --json number,isDraft,title,files` (the default limit of 30
misses most open PRs), skipping proofs covered by open non-draft PRs or active drafts targeting the
same proof (a stale broad draft touching dozens of files need not block an unrelated target), and
check `git log -n 30 --grep='^refactor' --oneline -- <dir>` and recent PRs' "what remains long"
notes before re-examining a recently refactored file.

**Triage in a read-only batch before editing.** Separate classification from implementation: group
sibling declarations in the same file or directory so a batch covers distinct files and causes (and
count already-split single-use `_aux` chains with their caller), account for where the lines go,
and classify each candidate as *bad (incidental) length*, *essential length* or *blocked on an
out-of-scope API change*. Classify as *bad (incidental)* only when the root cause explains a
substantial share of the proof, not minor local polish (roughly 10–20% on an essential argument
with no siblings). Skipping essential and API-blocked proofs is an expected triage outcome, not a
failure; assign or start implementation only on proofs already diagnosed as long for bad reasons,
rather than sending a worker blindly at one proof where sunk-cost bias invites churn. Record `essential` and `API-blocked` diagnoses near the top of an area with their commit SHA and a
one-line reason in an area triage issue or comment (opening one if none exists, rather than a
checked-in allowlist) so later passes skip them.

Incidental causes worth fixing:

- **Wrong representation, coordinate system or route.** Reindexing onto `Fin` or offset coordinates
  instead of the natural type or subtype; proving continuity, bounds, bijections or equivalences by
  hand (`ε–δ`, explicit matrices, cyclic rotations, tracked per-term exponents) where compactness,
  a linear map, a direct transfer, a simulation or one common base gives the same result directly.
- **Bypassed library machinery or automation.** Manual resource, probability or game-hop proofs
  where `realize_ppt`, `ppt`, `polytime`, `option_match_to_elim`, `sum_match_to_elim`, `pmf_swap`,
  `peel_binds`, `game_trans` or `enc_len` apply (and manual UC port/decoder tuples where
  `PortCodec` commands `dec_structure`, `dec_inductive`, `port_equiv` apply; see
  [Certify strict PPT and UC oracle handlers](../manual/workflows/probabilistic-workflows.md#certify-strict-ppt-and-uc-oracle-handlers));
  manual
  `ExecWithin`, loop, `ValidHistory`, memory-frame or register-preservation plumbing where
  `FramedTriple`, `FramedLoop` ([Algorithms are programs](../CONTRIBUTING.md#algorithms-are-programs)),
  `wram_fold`, `wram_call … framed`, `Block.HoldsList` or `CostBoundedStep` apply; hand-rolled
  inductions, combinatorics, graph or algebra arguments that Mathlib, CSLib, this library's lemmas
  or its [tactics](../manual/design-and-assurance/automation.md#find-the-tactic-for-a-goal) already
  cover. In read-only triage, check the tactic's rule set or a working client and mark automation
  wins as source-checked; a worker assigned one may still stop and report the missing rule or API
  gap if Lean elaboration reveals a real blocker.
- **Unfactored symmetry, duplicated branches or unnamed local structure.** Mirrored cases
  (left/right, upper/lower, floor/ceiling, signs, two near-identical constructions) proved
  separately instead of parameterized once; an invariant, setup or step equation restated inline
  across fields or copied `_aux` helpers; an invariant that splits a special first or base case
  instead of unifying it (for example with `Option`) or carries derivable fields. If several
  conclusions depend on the same case split, prove them together in each case. If only a few
  fields of an invariant differ, share the uniform fields across the branches and prove the
  remaining fields case by case.
- **Tactic and arithmetic verbosity.** Hand monotonicity or order ladders, `Finset.sum_bij` without
  an explicit inverse (`sum_nbij'` or `card_equiv`), per-conjunct rewrites, or `erw` from
  unnormalized types where `simp`, `omega`, `linarith`, `nlinarith`, `gcongr`, `grind` or
  `fun_prop` close the step cleanly.

**Leave essentially long and API-blocked proofs alone.** Do not force-shorten a proof whose lines
come from a genuine multi-step mathematical argument with no cleaner route, a necessary record or
witness construction, or genuinely asymmetric cases. Additive helpers in the same area or a
low-fan-out topic module are in scope; changing another module's public representation or
signature, editing high-fan-in hub or tactic modules (`>= 500` importers), or adding missing
framework theorems in another layer is an out-of-scope API gap—leave the blocked portion alone and
record the gap as a follow-up note or issue rather than adding local glue (for mixed proofs,
refactor only if the local incidental share justifies a PR on its own). Never split a long proof
into single-use `_aux` helpers with no independent meaning—or move proof blocks into `def` or
`instance` bodies—just to lower one declaration's count, and never compress lines with `;` or
opaque `simpa` blocks at the cost of clarity, robustness or elaboration time.

**Fix the root cause and its siblings.** Replace the underlying representation, invariant or
missing lemma rather than applying surface edits, and apply the same fix to sibling proofs in the
file or directory that share the cause. Promote a private helper or extract a small shared lemma
when a second module uses it, delete helpers and imports left unused, and preserve public
statements, models, encodings, resource bounds and exports (apart from removing a verified
duplicate and updating its callers, or adding a genuinely reusable shared lemma).

**Report the diagnosis and whole-file effect.** In the PR description, state what made the proof
long, the structural change, before/after proof-body lines for both the target declaration and
every touched or added file (`python3 scripts/proof_lengths.py --file-totals origin/main`, so lines
moved into helpers are visible), elaboration cost (`count_heartbeats in` on the target declaration —
never left committed — or `lake env lean -Dprofiler=true` / warm checking time noting host noise),
and a brief rationale for every refactored proof remaining over 100 lines explaining why it was left
alone (essential argument or out-of-scope API gap).

### Check the API through its callers

Before handing off a changed API or reuse refactor, inspect a representative caller and the
nearby implementations of the same idea. Reviewers repeat this check against the final change:

- **Named access and semantic facts.** Use record fields or existing accessors in public
  statements. When callers decode a Boolean matcher, unfold an embedding's coordinate arithmetic,
  or rebuild field-projection certificates, provide the reusable characterization, range fact or
  generated certificate they need and use it in the caller. Preserve the encoding layout and
  resource bounds when migrating records; check a caller of the generated `enc_structure` rules.
- **One implementation of shared behavior.** A game or algorithm should call its named handler
  instead of repeating the same dispatch or transition code in its definition and proofs.
  Different representations may need distinct implementations; keep their differences explicit
  and connect them with the appropriate simulation or conversion lemma.
- **Shared mathematics across representations.** Before repeating an argument in a sibling
  module, look for a general statement and an existing bridge, such as PMF integration against
  its induced measure. Derive the specialization when the bridge preserves the hypotheses and
  intended dependencies. Put shared facts in a small topic module and migrate the existing
  consumers together; do not create an abstraction whose callers must reconstruct the proof.
- **Public API by purpose.** Keep expected properties of public objects available, including
  matcher characterizations and embedding range facts. Keep one-proof wrappers around casts,
  cache layouts or intermediate states private. Inspect references and automation before changing
  visibility, but do not use a zero reference count alone to remove useful mathematical API.

The handoff should identify the representative caller and the reasoning or representation work
it no longer repeats, or explain why separate implementations remain necessary. A concise
before/after example or source reference is enough; no separate audit report is required.

## Writing in issues and PRs

Write for human collaborators. Start with the point; use short paragraphs or a small flat list.
Use headings, tables and checklists only when they make the content easier to read. Give technical
detail where it explains a finding or decision; omit routine inspection narratives and boilerplate.

Small PRs usually need one or two paragraphs plus validation/review links and a brief AI
disclosure. State what changed, why, and important limitations. Keep evidence in one place;
link to it instead of copying full reports, hashes or logs across threads.

Write for a contributor who has not followed the task. Introduce the problem or mathematical
setting, explain the central idea, and say what the change enables. Introduce specialized terms
and notation before relying on them. For substantial developments, give a short roadmap
explaining how the main steps connect and why consequential choices are needed. Use an example,
equation, or before/after comparison when helpful. Scale the explanation to what the reader
needs to understand, and put validation and AI disclosure after it.

Comments should add a finding, answer, decision, blocker or useful handoff. Keep CI polling and
internal agent discussion out of public threads. Reply directly to questions and fixes; a short
"Fixed in <commit>" is enough when the change is clear. Be courteous, welcome disagreement, and
do not imply that an agent review is human review.
