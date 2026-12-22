# Roles, ownership and working on changes

Part of [AGENTS.md](../AGENTS.md). Governs instruction sync, roles, backpressure, improvement share,
hardening fences, ownership, long-proof triage, and PR writing.

## Staying current with these instructions

Read `AGENTS.md`, `policy/*.md`, `CONTRIBUTING.md`, and relevant manuals from current `main` on
start/resume (feature worktrees go stale). Coordinators compare against private handoffs, record
checked revisions, and pass material updates to active workers/reviewers. Explicit user directions
control; surface conflicts.

## Agent roles and task ownership

Work as **coordinator** or **worker** (default: worker); state your role on start. Switching roles
never allows self-approval. Give parallel agents disjoint scopes, branches, and build outputs;
finish delegated work. Prioritize fixes, reviews, and landing when review/CI backs up.

### Tending

Multi-coordinator fleets name one **tender** working short reactive turns: unowned `RELEASED` PRs,
unreviewed ready PRs (outside contributors first), `REQUEST_CHANGES` awaiting fixes, approved
unqueued PRs, queue ejections/conflicts, and sweeps of expired holds/claims and 12h unreviewed
heads ([review.md](review.md#verdicts-claims-and-holds)). Skip coordinator-claimed items and avoid
long program work in the same session.

#### Global backpressure

- **Pause new PRs & drain** when open non-draft PRs `>500`, queued `lean-checks` (excluding runs
  stuck `>24h`) `>60` or wait `>15m`, or merge queue `>24` (broken-CI/cache/freeze fixes exempt).
- **Finish before starting:** cap workers at `≤2` unlanded PRs; clear `REQUEST_CHANGES`, CI
  failures, and conflicts (or post `RELEASED`) before opening another.
- **Pace high-fan-in hubs:** avoid back-to-back `≥1,000`-importer hub edits (`check_hub_impact.py`);
  prefer merge-queue depth `≤4` or `queue_pr.py --hold-hubs`.

### Improvement share

Fleets landing `≥10` merged PRs/week aim for **≥1 in 5** substantive improvements (`refactor`,
`perf`, `style`; `<10`/wk exempt; `tender_report.py --share` is an advisory 7-day proxy).
Improvements advance **elaboration speed**, **lower complexity**, **clarity**, **rebuild cost**, or
**robustness**. Name the target (`proof_lengths.py`, CI notice, slow/hub module, ratchet/allowlist,
or friction) and cite before/after evidence (uncommitted `count_heartbeats in` or `lake env lean
-Dprofiler=true`—never cold builds—or `proof_lengths.py --file-totals origin/main`). Prefer another
fleet's code, finish client migrations, and preserve statements/exports.

#### Refactor ROI bar

Standalone `refactor` PRs must state concrete ROI: **(1)** net-negative reduction
(`proof_lengths.py --file-totals`), **(2)** rebuild-cone/import reduction (`check_hub_impact.py`),
or **(3)** defect fix or unblocking a named `ROADMAP.md` direction/open PR. Defer leaf splits
adding `>+100L` without deduplication/hub reduction under elevated queue pressure.

#### Closing the loop: post-mortems and front-door hardening

After maintenance waves, promote recurring cross-PR helpers into low-fan-out topic modules
([Placement and reuse](#placement-and-reuse), [Small facts are shared](taste.md#small-facts-are-shared))
and fold recurring findings into sharper rules or deterministic `scripts/` checks with tests.

**Fencing autonomous hardening loops and meta-directory growth:**

- **No unbounded hardening loops.** Never run unbounded or multi-round autonomous hardening loops
  over `scripts/` or `tools/`.
- **Maintainer sign-off scope (#13224, narrowed).** Recorded human maintainer authorization in the
  PR thread or linked issue (maintainer `APPROVED` review or explicit sign-off comment) is required
  before queueing for:
  - **Always required (takes precedence over net-zero/net-negative exemptions and reverts):**
    (a) weakening any CI gate/check; (b) adding ratchet baseline/allowlist entries (e.g.,
    `scripts/*_baseline.json`, `*_allowlist.txt`, `scripts/nolints-style.txt`); (c) modifying
    `.github/workflows/` or repository permissions (except strictly scoped broken-CI repairs that
    do not weaken checks or alter permissions); (d) relaxing a rule in `policy/` or `AGENTS.md`.
  - **Non-exempt net-positive meta-directory changes:** Measure `insertions - deletions` across
    `{scripts/, tools/, policy/, AGENTS.md, .agents/}` against the PR's base (`main` or lower
    stacked head), independent of edits elsewhere; positive subtotals require sign-off unless
    confined to an exemption below.
- **Exempt from prior maintainer sign-off** (unless a maintainer posts `HOLD`, never overriding the
  four always-required triggers): purely additive `tools/viz/` pages; `scripts/test_*.py` (or
  `scripts/tests/`) test additions; strictly stricter, non-weakening `scripts/` checks; strictly
  scoped CI/tool bug repairs that do not weaken checks or alter workflow permissions; net-zero and
  net-negative cleanups, simplifications, and reverts.
- **Required author and review gates remain.** Exempt and maintainer-signed changes still require
  full CI, zero unbounded hardening loops, author self-check/validation, and independent non-author
  cold review (`**APPROVE**` under [Review cycle](review.md#review-cycle)).

### Completion and scope

Finish duplication, plumbing, placement, and migrations before approval; optimize for faithful,
reusable results over PR/issue counts; never retitle ambitious objectives into easier tasks.
Keep repository Issues focused on concrete bugs, policy questions, and active roadmap or
human-filed gaps; avoid opening bulk automated batch-tracking issues in the main repository
(coordinate high-volume sweeps out-of-band or in PRs directly).
Dispositions: **Completed** (full acceptance met; closing keyword only here), **Milestone
completed** (link remaining objective), **Not planned** (preserve results/notes, remove from
`ROADMAP.md`). Close duplicates linking canonical issue; distinguish math vs infra/refactor/doc PRs.

#### Checking interest before closing issues

For manual triage, bulk cleanup and the daily [issue sweep](../scripts/ci/stale_hygiene.py),
ask whether anyone still wants the issue tracked. A contributor can care about an issue without
working on it every week. A linked PR may cover only one milestone. Close completed work and
duplicates on the evidence above.

- After 14 quiet days, ask the author and assignees in the thread. During manual triage, also
  include the original proposer if someone filed on their behalf. Check recent discussion,
  linked work and existing notices first. Leave protected issues and those with open PRs alone.
- Give everyone **at least seven full days from the check-in**. Any reply resets the clock.
  “Still interested” is enough. No progress report, claim or deadline is required.
- Only after 21 quiet days in total and a full week without a reply may you close for inactivity.
  Recheck the thread first. Use **Not planned**, explain the cleanup and invite a reply to reopen.
  Reopen on renewed interest. Keep the original discussion and credit intact.

### Workers

1. **Claim:** Check ownership; record scope, session, and branch in the issue or repair PR.
2. **Communicate:** Report blockers/handoffs/stops; post `RELEASED` ([format](review.md#verdicts-claims-and-holds))
   before stopping with open PRs.
3. **Takeover:** Inspect issue/PR/commits, then notify owner naming takeover scope. `RELEASED` PRs
   open immediately (`TAKEOVER by=<id>`). Inactive claims without a PR—or PRs needing author action
   (`REQUEST_CHANGES`, conflicts, failing CI)—release after **24h** (**6h** same-account agents;
   silence awaiting review never releases ownership). Preserve work and credit.
4. **Build & document:** Implement, self-review
   ([Authoring and compressing long proofs](#authoring-and-compressing-long-proofs)), validate,
   document mappings, and update affected manuals/registries ([CONTRIBUTING.md](../CONTRIBUTING.md#maintaining-the-manuals)).
5. **Open PR:** State validation/limitations, link the issue and mark ready for review. Keep the issue open until landing.
6. **Respond first:** Fix `REQUEST_CHANGES` first; never self-approve. **48h** unanswered
   `REQUEST_CHANGES` → draft (unless `RELEASED`). **7d** draft inactivity → one check-in
   (`stale_notices.py --draft-days 7`); **14d** total (≥7d post-notice, no active recent milestone
   issue) → close draft keeping branch.

Plain status comments (`active`, `blocked`, `available`, `awaiting review`, `changes requested`)
suffice—no heartbeat spam.

### Coordinators

Review open PRs first. Give clear verdicts/next steps, resolve ownership/conflicts, check
`ROADMAP.md`/inventory/markers/manuals, queue validated reviewed heads, and **monitor merge-queue
batches to landing** (requeue ejections, pace broad refactors, sequence stacked PRs after lower
squash-merges or land as a [rollup](review.md#stacked-chains)). Follow worker rules on own PRs; on
shared accounts, post one brief verdict comment (never call agent review human).

#### Landmark-first work selection

When queue pressure allows new PRs: (1) open PRs; (2) soundness/bug/CI issues; (3)
[`ROADMAP.md`](../ROADMAP.md#landmark-theorems-in-priority-order) landmarks (#1212, #8364, #891,
#892, #1213); (4) other `roadmap/*.md` directions and high-ROI hub/dedup refactors—ahead of leaf
splits or unlinked micro-lemmas.

## Working on changes

Use branches/isolated worktrees, preserve credit, stay within the
[3-layer stacked-chain cap](review.md#stacked-chains), and record unfinished work in `ROADMAP.md`.

### Repository isolation

Ordinary worktrees share one Git object DB and stash stack. Never import reconstructed objects,
install shallow boundaries, repair shared history (use an independent clone), touch another
session's refs/worktrees, run `git stash` in a shared checkout (keep WIP in branch commits or
scratch patches; [recovery](../manual/workflows/agent-operations.md#isolate-work-and-build-outputs)),
or run `pkill -f` (stop only your own PIDs/tasks). Isolate build outputs/scratch files and cap
concurrent Lean builds ([troubleshooting](../manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system)).

### Placement and reuse

Put shared definitions/lemmas in the **lowest suitable low-fan-out topic module**—never hubs
(`Foundations/Data/List/Basic.lean`, `Probability/PMF.lean`; #569). Extract general APIs buried in
leaves and migrate clients in the same PR. Never re-prove library/CSLib/Mathlib/core lemmas even
privately (`parallel_defs.py --theorems`). Minimize `@[expose]`.

### Improving library ergonomics

Fix friction across clients in the original PR (privatizing duplicates does not resolve them) with
checked client evidence preserving claims, models, encodings, and resource bounds. **Deferral**
requires a technical dependency or substantial redesign, coordinator approval, and a linked issue
naming declarations, clients, approach, and owner.

### Authoring and compressing long proofs

Check `wlog`, direct induction, or Mathlib/CSLib APIs before writing coordinate-heavy proofs.
Inspect added/lengthened proofs `>60L` (`>100L` needs Route/Facts/Tactics). When `proof_lengths.py
--base origin/main` flags `>200L`, run a post-green cleanup pass (stage new `.lean` files first).

### Targeting long proofs

Rank with `scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30`; check open PRs
(`gh pr list --state open --limit 300 --json number,isDraft,title,files`) and recent
`git log -n 30 --grep='^refactor' -- <dir>` first.

**Triage read-only before editing:** Group siblings (single-use `_aux` chains count with caller)
into *bad (incidental)*, *essential*, or *API-blocked* (record essential/API-blocked SHA + reason
in an area triage issue, not an allowlist). Fix substantial incidental causes:

- **Wrong representation/route:** manual `Fin`/offset reindexing, hand `ε–δ`/matrices/rotations where subtypes, compactness, linear maps, or transfers apply.
- **Bypassed machinery:** manual plumbing where `realize_ppt`, `ppt`, `polytime`, `option_match_to_elim`, `sum_match_to_elim`, `pmf_swap`, `peel_binds`, `game_trans`, `enc_len`, `dec_structure`/`dec_inductive`/`port_equiv`, `FramedTriple`/`FramedLoop`, `wram_fold`, `wram_call … framed`, `Block.HoldsList`, `CostBoundedStep`, or [library tactics](../manual/design-and-assurance/automation.md#find-the-tactic-for-a-goal) apply.
- **Unfactored symmetry/structure:** mirrored branches not parameterized once, restated invariants, unmerged base cases (`Option`).
- **Tactic verbosity:** hand order ladders, `Finset.sum_bij` where `sum_nbij'`/`card_equiv` fit, or `erw` chains where `simp`/`omega`/`linarith`/`nlinarith`/`gcongr`/`grind`/`fun_prop` close it.

**Leave essential and API-blocked proofs alone** (`≥500`-importer hubs/tactics and cross-layer
signatures are out of scope). Never split into single-use `_aux` helpers, shift proofs into
`def`/`instance` bodies, or `;`-pack. Fix siblings together, prune unused helpers/imports, preserve
public statements/exports, and report diagnosis, `proof_lengths.py --file-totals origin/main`,
elaboration cost, and rationales for any refactored proof still `>100L`.

### Check the API through its callers

Inspect and name a representative caller and nearby siblings before handoff and during review: use
record fields and semantic/range/generated `enc_structure` facts (preserving layout); keep one
shared implementation; share cross-representation bridges (e.g., PMF/measure) in a small topic
module; keep expected API public and one-proof plumbing private (never drop useful math API on zero
refs alone).

## Writing in issues and PRs

Write for a newcomer: problem, central idea, benefit; define notation; put validation and AI
disclosure after. Link evidence once; keep CI polling and internal agent chatter out of PRs.
