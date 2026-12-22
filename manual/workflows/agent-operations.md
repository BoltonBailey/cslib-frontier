# Coordinate implementation and review

This chapter is the codebase coordination reference for participants and reviewers, whether
human or agent. It covers task ownership, isolated work, validation evidence and review handoffs.
The human directing agents should start with the separate
[Agent Operator's Manual](../AGENT_OPERATORS.md) for assignment and intervention procedures.
A short Lean proof can certify an unintended statement; a merged milestone can leave the
original objective unresolved. The [development study](../history/development.md)
supplies historical evidence separately. [cslib-frontier][complexitylib]

## Specify a bounded task and a visible endpoint

Before implementation, record the intended theorem or API, model, encoding, allowed hypotheses,
resource bound, existing source, representative client and owned files. Record the active
contributor or agent/session and branch in the issue or PR; a shared GitHub account does not
distinguish agents. Resolve an unclear contract with the task owner before extending its scope.

A task brief might request a named problem's membership in `NP` under a specified encoding, with a verifier and certificate-length bound. Say whether a reduction or completeness theorem is also required. That keeps a membership proof from silently becoming a report that completeness is done.

Choose parallel tasks with separate mutable files and build outputs. Prioritize fixes and landing existing work when review or integration is the bottleneck. Before taking over work, inspect its issue, PR and activity and notify its owner in the task record. A claim with no open PR and no activity is released 24 hours after that notice, or 6 hours when its owner is an agent session on the same GitHub account; a PR awaiting review is never released by silence, and one whose author has not answered a request for changes for 48 hours is converted to draft. A stacked chain has at most three open unlanded layers ([Stacked chains](../../policy/review.md#stacked-chains)). Follow the [role and ownership rules](../../AGENTS.md#agent-roles-and-task-ownership).

## Isolate work and build outputs

For a new branch based on the primary checkout’s current commit:

```bash
scripts/worktree.sh create feat/manual-example manual-example HEAD
```

The helper creates the worktree under `.worktrees/` and prepares caches. It resolves the shared repository’s primary root before interpreting `HEAD`; pass an explicit commit SHA to branch from another worktree’s revision. Choose a fresh task-specific branch and directory. Existing local and remote branches have different handling; read the helper's usage before takeover. Do not use reset options just to obtain a clean start.

Package sources may be hard-linked by default, while mutable build outputs are copied independently. Do not edit shared package sources. Use `--copy-cslib` or `--copy-packages` when dependencies must change. `--source-only` avoids initial `.lake` seeding when existing pins or artifacts are unsuitable. The [cache/isolation guide](../../scripts/cache/README.md#automatic-restoration) explains these modes.

Coordinate a thread budget on shared machines. `LEAN_NUM_THREADS=2 scripts/check.sh` is an example setting, not a hard process or memory limit: during the cache-restore audit, `scripts/check.sh` launches up to 8 concurrent `lean` processes unless capped by `LEAN_NUM_THREADS` or `CSLIB_FRONTIER_CACHE_AUDIT_JOBS`. On a busy host, the kernel's file-handle table can be exhausted first, so also bound the number of concurrent Lean builds; see [Diagnose "Too many open files in system"](troubleshooting.md#diagnose-too-many-open-files-in-system). Stop only tasks you started, by recorded PID or task ID. Preserve completed artifacts when rescheduling. Ordinary worktrees share a Git object database; history-repair experiments require an independent repository.

Worktrees also share one stash stack, `refs/stash`, so `git stash pop` in your worktree can apply and drop an entry that another session pushed from its own. Do not push, pop, apply or drop stash entries in a shared checkout or its worktrees. To set work aside, stage it with `git add -A`, then either commit it on your own branch (`git reset --soft HEAD~` undoes the commit later) or save `git diff --cached --binary` to a file under your scratch directory, check that the file is non-empty, and clear the work with `git reset --hard`; `git apply --index` restores it. If a pop completed and applied another session's entry, its last line names the dropped commit. Put the entry back with `git stash store -m "$(git log -1 --format=%s <commit>)" <commit>`, restore the files it changed in your worktree, and tell the entry's owner. A pop that stops on a conflict keeps the entry on the stack; restore your files and leave the entry alone.

## Separate implementation and review

Inspect existing definitions before introducing abstractions. Require the exact Lean contract and source-to-statement mapping for a claimed textbook endpoint. During implementation use focused diagnostics and clients; at handoff use the [contribution validation rules](contributing.md).

Assign review by the unanswered question. One non-authoring reviewer may cover correctness and API quality; add another for specific uncovered expertise. Give reviewers the revision, intended endpoint and validation evidence, and require inspection of definitions. Restating the author's summary is not independent source review. A reviewer first checks the PR for another reviewer's unexpired `CLAIM` line, posts its own for the head (re-reading claims right after posting and stepping back if an earlier unexpired claim already exists), and ends with a `**APPROVE** at <sha> by <id>` or `**REQUEST_CHANGES** at <sha> by <id>` verdict line (re-reading comments and reviews right before posting `**APPROVE**`, and either waiting on another reviewer's `**REQUEST_CHANGES**` at that head or including an unfenced `Supersedes: <id> — <reason>` line); a hold is a `HOLD` line with an owner and an expiry. [Verdicts, claims and holds](../../policy/review.md#verdicts-claims-and-holds) gives the formats and the coordinators' sweeps.

The [semantic-withdrawal cases](../history/case-studies.md) explain why hypotheses, adversary power and realizability need attention after successful Lean checking. They are historical diagnoses, not asserted defects in the reviewed snapshot. The circuit-synthesis case illustrates a concrete API review question: does simplifying construction preserve wire sharing and charge the actual gates?

For experimental dry-run and `--shadow` evaluation across four policy-grounded review angles (emitting non-verdict pilot reports only, never posting or approving), see [Run multi-angle PR review](multi-angle-review.md).

## Queue approved work and keep its approval

A cited headline needs a `register_result` entry and a linked independent source-check comment
before starting `--wait` or queueing. Reviewers locate both in the diff and discussion. An intermediate result
can land as a named step with the cited endpoint tracked as open. See the
[headline policy](../../policy/statements.md#the-cited-result-is-the-unit-of-quality).

A reviewer with write access who approves a PR queues the approved head in the same step. Open a
PR ready for review instead of holding reviewed work in `--draft` while `lean-checks` finishes:
once source review and the advisory notices are read (`PR advisory notices` completes in about a
minute, and `lean-checks` uploads the `lean-advisory-notices` artifact right after building and
linting affected modules), approve the head and pass `--wait 30` so the helper waits up to 30
minutes for `ci-checks` at that exact SHA, stops on failure or a discussion edit, and enqueues
without polling. Use `scripts/queue_pr.py` from a trusted checkout of current `main`, or an
isolated copy obtained from a pinned revision of current `main`. Keep the approved PR head; do not refresh its branch to get the
tool or execute the PR branch's copy. From any working directory, substitute the trusted script's
path and the target PR/head below; pass the repository explicitly when working from private scratch:

```bash
python3 /path/to/trusted-main/scripts/queue_pr.py <PR> <approved-head> \
  --repo cslib-community/cslib-frontier
```

The script refuses any other head, a draft, a stacked PR still based on another branch, a conflict and failed checks: besides requiring `REQUIRED_CHECKS` from the configured GitHub App to succeed, it refuses if any non-required check run's latest completed attempt ended in `FAILURE`, `TIMED_OUT`, `STARTUP_FAILURE` or `ACTION_REQUIRED` (ignoring `SKIPPED`, `NEUTRAL`, `CANCELLED` and `STALE`, allowing a newer successful completed rerun of the same `(name, app)` pair to clear an older failure, and not waiting on running non-required checks). It reads every page of check results for that commit before choosing each `(name, app)` pair's latest attempt (latest completed attempt for non-required checks); a later page cannot hide a failed or running rerun behind an older success. The reviewer does not queue when the approval names a hold (including a change requiring recorded human maintainer authorization under the [maintainer sign-off rule](../../policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening) and [Approve and queue](../../policy/review.md#approve-and-queue)); a request for human review is not a hold, but a maintainer's hold is. Do not start `--wait` while completing CI will produce unread notices or manual pages; [Approve and queue](../../AGENTS.md#approve-and-queue) gives the rule. Updating `main` does not upgrade an already-running copy; its owner stops an old waiter before replacing it after holds clear.

When another PR is already queued, `queue_pr.py` replays the live queue prefix ahead of the
approved head just before enqueueing (using the trusted checkout, `GIT_DIR` including a full bare
repository, or the current full clone) and refuses on a textual conflict or when a non-empty queue
cannot be replayed locally; wait for an earlier conflicting entry to land (and restack) or leave the
queue, then rerun. If active queue entries are ahead and the PR modifies high-fan-in
`CslibFrontier/` hub modules (`>= 500` transitive importers), `queue_pr.py` compares the modules
the PR rebuilds with the union of those the entries ahead already rebuild; every later group build
rebuilds them until the PR lands. While more than six entries are ahead and the PR adds at least
500 modules to that union, it refuses: rerun when the queue is shorter, or pass `--allow-hub` to
queue it now. Otherwise it prints an advisory rebuild notice on enqueue. `--hold-hubs` refuses a
hub PR behind any entry, so broad hub refactors can wait for an empty queue. Every run first
prints the number of entries ahead and a rough time to land (entries ahead × 14 minutes / 8
concurrent group builds, plus the PR's own build). A reviewer can also run the prefix check
standalone before enqueueing:

```bash
python3 scripts/queue_status.py prefix <PR> <approved-head>
```

This replays the current queue ahead of that head as successive squash merges. It reports the
conflicting files and the first prefix where each overlaps. GitHub can reorder the queue after
the snapshot. The check fetches missing Git objects, leaves branches and the queue untouched,
and exits 0 for a clean textual merge, 1 for a conflict and 2 for an incomplete check.

`queue_pr.py` also reads the PR description for
[`Depends-on: #N` lines](../../policy/review.md#declared-dependencies) and does not enqueue until
every named PR has merged into `main`. To see what a PR is waiting for without queueing it:

```bash
python3 scripts/queue_depends.py <PR>
```

It exits 0 when the PR declares no dependency or all have merged, 1 when it must wait or a line is
not a list of `#N` numbers, and 2 when GitHub could not be read.

On every run, just before enqueueing, `queue_pr.py` also reads the PR's comments and submitted
reviews for review records: whole lines, outside fenced code blocks, with times written
`YYYY-MM-DDTHH:MMZ`. It refuses while a `HOLD owner=<id> until=<time> reason=<text>` line is in
force (`until` has not passed and its owner has posted no later `HOLD-RELEASED by=<id>
reason=<text>` line; `by=maintainer` or `by=SamuelSchlesinger`, posted from the maintainer's own
GitHub account, releases an `owner=maintainer` hold; shared CI-wait holds with `owner=ci-wait` or
`owner=ci-wait:<id>` are capped at 25 minutes after posting and may be released by any write-access
account's `HOLD-RELEASED` with a non-empty reason when it does not match another open hold's owner); while another reviewer's
`CLAIM review head=<approved-head> by=<id> until=<time>` is
unexpired (never more than 45 minutes after it was posted) and that reviewer has posted no
verdict at the head or `CLAIM-RELEASED head=<approved-head> by=<id> reason=<text>` since; and when a `**REQUEST_CHANGES** at <approved-head>` verdict is not
cleared by a later `**APPROVE**` at that head from the same reviewer or with an unfenced
`Supersedes: <reviewer-id> — <reason>` line (`-` and `:` separators also accepted, or
`Supersedes: <reason>` when the `**REQUEST_CHANGES**` is unlabelled). A verdict is a post whose first non-empty line
begins with one of those two prefixes. Pass `--reviewer <your-id>` so that your own claim does
not block. Free-text holds cannot be parsed, so comments since the newest approval at the head
that say "hold" or "holding" outside a record are listed as an advisory to read before relying
on the enqueue. A record or verdict counts only from a GitHub account with write access: the
script looks up the permission of each account in the discussion, prints the lines it ignored
from other accounts as an advisory, and refuses while the only `**APPROVE**` at the head is one of
them. These refusals are a backstop, not the reviewer's check of the discussion.

`queue_pr.py` also refuses while the merge queue is
[frozen](../../policy/review.md#queue-freeze) for another landing: an open PR or issue labelled
`queue-freeze` with a `FREEZE owner=<id> until=<time> reason=<text>` line in force, unless a
`FREEZE-ADMIT #<PR> by=<id> reason=<text>` line there admits this PR. Check before starting a
waiting helper:

```bash
python3 scripts/queue_freeze.py status
```

It exits 0 when nothing is frozen and 1 when a freeze is in force, naming the holder, its expiry
and the PRs that may still be queued. The PR that holds a freeze may be queued with `--jump`,
which puts it at the front of the queue.

For a PR that changes modules under `CslibFrontier/`, the approval must also lead to a
[review record](../../policy/review.md#review-record): an `**APPROVE**` at the head with
`Scope: whole` and all five answers, or with `Scope: delta from <sha>` or `Scope: restack of <sha>`
naming a head whose verdict does. Verdicts posted before 2026-12-07 are exempt. The `Proofs:` answers
on the way must name every proof over 60 lines that the PR adds or lengthens, unless the whole
verdict was posted before 2026-12-14; `python3 -B scripts/proof_lengths.py --base origin/main` lists
them. When a restack keeps
an approval, the non-author who ran `check_restack.py` posts the `Scope: restack of` verdict.

A dependency upgrade PR into `main` (from a same-repo branch such as `bump/next`) stays on the
ordinary PR runner while restoring `bump/next`'s published cache (as does its merge-queue build),
and lands under a queue freeze started before the final catch-up merge, through the queue with
`--jump`; while it waits,
`python3 scripts/validate_bump.py <PR> <head>` checks its head on current `main` locally and
reports the commit, head and tree it checked, changing nothing on GitHub
([Landing a pin bump](../../policy/build-and-files.md#landing-a-pin-bump)).
Between upgrades, the daily job keeps `bump/next` at `main` plus the next cslib pin, draining
`bump/next` into `main` on a weekly cadence (and promptly after each Lean toolchain release).
Maintainers, and agents working under their accounts, repair it by pushing to the branch; anyone
else sends a pull request into it that a maintainer merges. What needs a person is in the open
issue "ci: bump/next needs attention" ([policy](../../policy/build-and-files.md#the-bumpnext-branch)),
and `python3 scripts/tender_report.py` surfaces `bump/next` health at the top of every full report.

For a dependency upgrade, a tender holding several approved heads can start one watcher at the
first new-pin `main` commit. Supply the individual PR numbers and the SHAs their reviews cover:

```bash
python3 scripts/queue_status.py cache-ready <landed-main-sha> <PR>@<approved-head> \
  <PR>@<approved-head> --wait 300
```

The watcher probes the configured Lake origins for the landed revision's published mapping.
If main CI coalesced that push, it also checks the five latest successful main pushes. A later
revision qualifies when its first-parent history includes the pin bump and its toolchain,
manifest and Lake configuration match. The watcher waits up to a minute between rounds. Set
`COMPLEXITYLIB_CACHE_URL` to watch a specific origin. It reports each held head, including
moved and closed PRs. A non-author rechecks discussion and remaining holds before using
`queue_pr.py`. Omit `--wait` for one probe. Exit 0 means the mapping was readable and the held
heads were reported, 1 means it was unavailable and 2 means the check could not complete.

Merge `main` into an approved PR only when it conflicts, needs a change on `main` to pass CI, or a lower stacked PR has landed; the merge queue already tests each PR on top of the current `main`. GitHub declines any push to the branch of a PR still in the merge queue, even when its entry is unmergeable, so whoever restacks a queued PR first removes it with **Remove from queue** on the PR page or the `dequeuePullRequest` command in [Restacks](../../AGENTS.md#restacks). Dequeueing merges nothing; a non-author queues the new head again under the rules below. After such a restack, `python3 scripts/check_restack.py <approved head> <new head>`, run from a checkout of current `origin/main` after `git fetch origin`, replays the approved change onto the new head's `main` and compares the result with the new head. For a PR approved while stacked on another branch, add `--approved-base <lower head at approval>`, even when the approved head had also merged a newer `main` than that head: the script then replays from the merge of the two, so `main`'s changes are not counted as the PR's own. When the replay and the new head match and CI passes, the approval carries over: post the result line, and the non-author who queues the new head reruns the command it names. Otherwise review the paths and diffs it prints. When the only conflicts are in the `mk_all` aggregates, `references.bib`, `manual/sources.md`, `manual/sources/*.md`, `manual/programs-crypto-and-probability/assumptions.md` or `scripts/reduction_witnesses_baseline.json`, `python3 scripts/restack_mechanical.py <PR> --approved-head <approved head>` checks that the head is the approved change, merges with the drivers, writes the aggregates as `lake exe mk_all` would and runs this check, without running the PR's code, then prints the final check result and the `queue_pr.py` command for after CI. Report the unprefixed final result line. Output marked `approval pre-check` only verifies the existing head. It refuses any other conflict, pushes only with `--push` (and only if the check passes and the branch has not moved), and never queues or comments. When a hand restack shifts `#L` declaration anchors in maintained `manual/` pages, `python3 scripts/check_operator_manual.py --fix-anchors` repoints unambiguous `[Ns.name](File.lean#Ln)` headers before re-checking. See [Restacks](../../AGENTS.md#restacks).

A restack that only merges entries of `references.bib`, `manual/sources.md`, `manual/sources/*.md`, `manual/programs-crypto-and-probability/assumptions.md` or `scripts/reduction_witnesses_baseline.json` needs no fresh review once `check_restack.py` reports it identical.

## Record evidence at the level of the claim

During ordinary edits, use MCP diagnostics or targeted
`scripts/build.sh <modules and representative clients> --wfail --iofail`. Use
`scripts/check.sh --focused` at ordinary [local checkpoints](contributing.md#choose-a-local-check).
It lists deferred targets and leaves the unchanged global axiom leaf to CI. Status 3 means
the plan is unsupported. Use targeted checks plus hosted full validation. Run full `scripts/check.sh` only when explicitly requested or hosted coverage
is unavailable, and do not duplicate successful CI covering the final revision. The local
[restored-source audit](troubleshooting.md#diagnose-warnings-that-only-ci-reports) recovers
warning/info logs and streams its count, worker mode, current source and elapsed time. It can repeat
elaboration on unchanged restored sources, so it belongs to validation rather than every edit.

| Outcome | Evidence to retain |
|---|---|
| A client compiles | Revision/diff, command or hosted job, outcome |
| The intended theorem is formalized | Definitions, statement, source mapping and model/nonvacuity review |
| An API is easier to use | Representative before/after client and validation |
| A task is complete | Original acceptance criteria and remaining broader objective |
| A change is ready to integrate | Final revision's validation and independent agent review, no open hold |
| A development step took a given time | Defined endpoints, timestamps and measurement convention |

Use issues to coordinate larger work and track remaining scope. When a fix is as easy as filing an
issue, open only the repair PR and record the fix, evidence and review there. At landing, close the
finished issue with a link to the merged PR and link the tracker for any remaining objective,
following the [dispositions in the workflow policy](../../policy/workflow.md#completion-and-scope)
for duplicates and dropped work. Keep speculative findings, polling and internal coordination out of
public records (in the coordinator's private worklist). A coordinator with authority monitors a
queued PR until it lands or receives a concrete disposition: queued work is not integrated work.

## Find ready, stalled and finished work

Three maintenance scripts read the repository through the GitHub REST API with an authenticated
`gh`, one call per page, and refuse to start when fewer than 500 calls remain on the account
(`--min-remaining`). Each prints Markdown, or JSON with `--json`, and exits 2 when GitHub could not
be read. Only the last two write, and only with `--apply`. The first two count a verdict, hold,
claim or release only in a post from a GitHub account with write access
([Verdicts, claims and holds](../../policy/review.md#verdicts-claims-and-holds)). They look up each
posting account's permission once per run, which GitHub answers only for a caller with write
access.

```bash
python3 scripts/tender_report.py --actions
```

This read-only view batches GraphQL checks for up to 40 PRs per call. Use one row per non-draft
head to assign work. The owner column names the author, reviewer, hold owner or responsible role.
Check unresolved requests even when an author replied. A missing or incomplete check snapshot
requires a live check. `--actions --json` retains the detailed sections, including expired holds.
Check the live timeline for releases and allowlisted App verdicts before assigning another
review. The tender can omit bot records that the queue helper counts.
Omit `--actions` for the detailed report.

Start source checks alongside ordinary review once the statement and locator stabilize. Group
access to the same edition, while keeping each result's independent comparison and record.
Recheck affected claims after changes. Supply the evidence for any needed inventory correction.
Surface the meta-directory subtotal and requested scope on the draft so the maintainer can
decide early. Scope authorization and independent review are separate decisions.

After a group failure, compare the failing logs across the queue prefix. Identify the first
entry introducing the failure and check for work already landed. For a repeatable failure,
record a [hold](../../policy/review.md#verdicts-claims-and-holds) with the head, base and evidence
before retrying the affected entry. Retry a transient failure after checking the live head and
discussion. A later entry may merely inherit an earlier failure.

**bump/next health** (on full scans) summarizes whether the "ci: bump/next needs attention"
tracking issue is open, its age, the latest `lean_action_ci.yml` status on `bump/next`, and the
failing module count so tenders spot upgrade breakage immediately. **Needs review** lists
unqueued, non-draft PRs without a verdict or live claim at their exact current head. It shows the full SHA and lists authors without write access first. **Review
deferred** shows active holds, possible free-text holds from accounts with write access, and stacks
whose root is a draft, has an unanswered change request for at least 48 hours, or could not be
checked. A filtered `--pr` scan can check a non-draft stack
root when its number is also included. Recheck the live head and discussion and follow the
[claim procedure](../../policy/review.md#verdicts-claims-and-holds) before reviewing.

The report also lists PRs approved at their exact current head (an approving review of that commit
or a verdict line naming it) whose required checks passed, that GitHub reports mergeable, that are
based on `main` and that no unreleased, unexpired `HOLD` line covers, but that are not queued.
**Primary-source checks needed** surfaces open, non-draft, unqueued PRs carrying an active `HOLD`
for a separate non-author or outside-fleet primary-source check—showing PR, author login, head
SHA, hold owner/expiry, status (`only blocker` vs. other blockers), and reason—so outside fleets
can filter `author != <login>` without digging through generic holds; `python3 scripts/tender_report.py --source-checks`
prints only that queue (or its JSON with `--json`) and skips unrelated checks to save REST calls. It
separates those that need a person to read the thread: free-text holds (including an explicit wait
for human review), any mention of queueing, sequencing or waiting after the approval (such as another
coordinator's note that it will verify a restack before queueing), an expired unswept `HOLD`, a
review claim still in its lease, an unanswered `REQUEST_CHANGES` at the head from another reviewer,
or an approval not written as a verdict line naming a non-author reviewer. With the live `main`
tip available in a full local checkout, it also flags a passing `lean-checks` run whose start
predates the most recent pin change's Git commit timestamp. Check that the candidate builds on the
current pins before queueing. A later run time alone leaves the tested pins unknown. It also lists approved
PRs blocked by checks, conflicts or holds; stacked PRs whose lower PR has landed, and approved PRs
whose head moved after the approval, which need a restack or `scripts/check_restack.py` first;
expired `HOLD` lines; review claims that expired without a verdict; and PRs (draft or ready)
released to coordinators by their author (`RELEASED`) that no authorized coordinator or returning
author has taken over (`TAKEOVER`). **Declared dependencies** lists open PRs whose description has
`Depends-on: #N` lines, those whose dependencies have all merged apart from those still waiting,
with the reason; an approved PR that is still waiting appears among the blocked ones. The report
never queues.
The non-author who queues still reads the PR and runs `queue_pr.py` as above.

```bash
python3 scripts/stale_notices.py
python3 scripts/stale_notices.py --apply --identity '<who is posting, as the first paragraph>'
```

The dry run lists draft PRs with no author push or comment for 7 days (`--draft-days`), issue
claims (`Owner:` or `Claimed by` lines) whose claimant has been silent for 3 days and that no open
PR references (`--claim-days`), and PRs whose latest verdict requests changes at the current head
with no push or author reply for 48 hours (`--changes-hours`), excluding PRs with an open
author-posted `RELEASED` line. On the shared account every agent
posts as one login, so another agent's comment there counts as the author's; read a listed item
before acting on it. `--apply` posts one notice per item, ending with the marker
`<!-- stale-notice:KIND -->`; an item already noticed since its last activity (or within the last
24 hours) is skipped, so a rerun never posts twice for the same stall. `--draft-stalled` also
converts the listed change requests to drafts (leaving released PRs unconverted for takeover). The script closes nothing and takes nothing over:
the report says when 24 hours have passed since a notice with no response, after which
[Workers](../../AGENTS.md#workers), item 3, applies.

```bash
python3 scripts/branch_cleanup.py --delete merged --delete closed --older-than 14d
python3 scripts/branch_cleanup.py --delete merged --apply
python3 scripts/branch_cleanup.py --notice --identity '<who is posting>' --notice-issue <N>
python3 scripts/branch_cleanup.py --delete nopr --notice-issue <N> --apply
```

Every branch is the head of an open PR, the base of an open PR, the head of a merged PR, the head
of a PR closed unmerged, or no PR's head. The default branch, protected and merge-queue branches,
the head or base of any open PR, and a branch pushed to after its PR closed are never deleted.
Closed and no-PR branches are deleted only when their closing date or last commit is older than
`--older-than`. With `--apply` the script writes the plan to a JSON log in the system temporary
directory (`--log` chooses the path), lists the open PRs again, and deletes a branch only if its
ref still points at the planned commit and no open PR uses it. It prints a restore command per
deletion, which works while GitHub still has the commit: a PR's `refs/pull/` ref keeps it, but a
branch with no PR has no such ref, so keep the log (or fetch the commits) before deleting `nopr`
branches.

No-PR branches are announced first. `--notice` writes the notice as one or more Markdown files
(each under GitHub's comment size limit) listing every selected no-PR branch with its last commit
date, author and tip commit, and prints the `gh issue comment` command that posts each; it posts
nothing itself (`--notice-report` prints the Markdown table report to standard output). After the
notice has been up for `--notice-wait` (default 7d), `--delete nopr --notice-issue <N>` selects
only the branches a notice on issue N listed at their current tip and that no later comment there
names; a push changes the tip, so the branch is kept. `--delete nopr --apply` refuses to run
without `--notice-issue`.

## Interpret timing and transcript records

Commit times, provider completion durations, conversation spans, CI runtime and PR elapsed time measure different things. Concurrent sessions overlap; summed duration is not elapsed wall-clock time or human effort. The [timing chapter](../history/timings.md) retains units and denominators. Its selected runs and cases do not estimate an automation success rate or causal speedup.

For new records, retain the initial objective, task/session identities, parent-child links, source revisions, reviews, failed attempts and dispositions. Preserve emitted timestamps and define their event semantics before deriving durations. Retain appropriate excerpts and provenance. The [extraction methods](../history/methods.md) describe deduplication; [study design](../history/study-design.md) identifies evidence needed for comparisons. Desktop conversations remain absent, so this edition's historical corpus is explicitly incomplete.

[complexitylib]: ../sources.md#complexitylib

When using the hierarchy first-noise/payment and completed-preparation clients, keep
structural `Request HP.k` fixed and supply `HP.k_pos` where positivity is required.
Statistical precision indexes estimates and walk lengths independently; specializing
structure to precision does not identify a fixed recursive hierarchy. See
[FirstSignal](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstSignal.lean),
[FirstPayment](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstPayment.lean)
and [SecondSignal](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/SecondSignal.lean)
for the quantitative contracts.

For genuine signed-stage review, inspect the actual normalized index and final structural
dispatch, inherited-terminal usage containment, and the single negative request in
`canonical_residual_bins_mean`. Finite cover/horizon hypotheses remain acceptance limits.
[HierarchySignedMean](../../CslibFrontier/Computability/LogSpaceDerandomization/HierarchySignedMean.lean)
separates this proved stage mean from estimated-child induction and native resource
objectives.

For estimated-child review, inspect `estimated_residual_bins_mean_error` in
[HierarchyEstimatedMean](../../CslibFrontier/Computability/LogSpaceDerandomization/HierarchyEstimatedMean.lean)
and the first-mean bridge in
[FirstMeanError](../../CslibFrontier/Computability/LogSpaceDerandomization/NormalizedAtomRows/FirstMeanError.lean).
Check true-input bounded/canonical routing agreement, the estimated-left/canonical-right
product split, literal importance/midpoint factors and once-negative error accounting.
Finite absolute propagation does not discharge recursive relative budgets or the second
signal's full-terminal-rank maximum.
