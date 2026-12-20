# Review, queueing and restacks

This file is part of the project instructions. [AGENTS.md](../AGENTS.md) states the rules in
brief and says when to read this file; the full text here governs the details.

## Review cycle

Coordinators arrange independent review of correctness and API quality (naming, reuse, placement,
documentation and source credit). Agent review is the gate for merging: no change waits for human
review. Humans intend to read and spot-check merged code, including when it is upstreamed to
CSLib, and agent review is never presented as human review. One non-authoring reviewer may cover
both questions. Add a reviewer for a specific uncovered question or needed expertise, not to reach
an approval count.

Read the actual definitions, statements and proof arguments, and inspect representative clients.
Review adversarially: assume the author (which may share your model family) shares your blind
spots, never defer to fluent docstrings or PR prose over the Lean text, and be exhaustive—once you
find one instance of a defect (a redundant hypothesis, a `def ... := by`, a missed shared helper),
scan the whole PR and list every instance in one verdict.

**Check the author's `Quality pass:` (Q1–Q5).** On library PRs opened after the
`Quality pass:` block in
[`.github/pull_request_template.md`](../.github/pull_request_template.md) lands, inspect the
author's newest `Quality pass:` block (in the PR description or a later comment by the PR author)
for completeness across `Q1`–`Q5`, currency at the current head, and consistency with the diff; a
missing, stale, placeholder, or contradicted claim is a finding. PRs opened before this template
change, and non-library PRs, are not blocked on a missing `Quality pass:` block.

For substantive mathematics, explain briefly what is proved, its limiting hypotheses/model/resource
conventions, and a checked instance or edge case.
For a refactor or proof edit, check declaration preservation (inspecting public signatures in the
diff and building affected clients), helper and import cleanup made necessary by the change
([Review record](#review-record), *Removals*), and a client using the intended API.
**`SigSnapshot` fast-lane (#17900):** When a refactor PR's compiled declarations, signatures,
exposed bodies, and standard-axiom dependencies are verified unchanged against the base by running
`scripts/check_sig_unchanged.py` (`SigSnapshot`) from trusted `main` in strict mode (inspecting
compiled `.olean` artifacts and `exportedAxiomsExt` without `--ignore-exposed-bodies`; any newly
added declarations permitted under `--allow-added-*` still receive full review), reviewers may skip
redundant statement and faithfulness re-review of unchanged declarations and focus on proof/API
hygiene, removals, elaboration cost, diff cleanliness, and surfaces `SigSnapshot` intentionally
does not check (unexposed `public def` runtime bodies, `private` `@[implemented_by]` /
`partial def` `._unsafe_rec` / `initialize` bodies, attributes such as `@[simp]`/`@[grind]`/
`@[fun_prop]`/notation, binder display names, and docstring, PR title, or inventory edits).
`CslibFrontier/` refactors still require the 5-field [Review record](#review-record) enforced by
`scripts/queue_pr.py` (citing the verified `check_sig_unchanged.py` run under `Strength:`), plus
long-proof and refactor ROI checks. For a
long-proof refactor ([Targeting long proofs](workflow.md#targeting-long-proofs)), also run
`python3 -B scripts/proof_lengths.py --file-totals REF` (with `--ref REV` if checking from
another checkout) to verify that total proof-body lines across touched and added files actually
shrink rather than moving into single-use helpers, inspect the diff to confirm proof blocks were
not shifted into `def` or `instance` bodies (which `proof_lengths.py` does not count), check that
elaboration cost does not regress, and confirm that every refactored proof remaining over 100
lines carries a brief rationale in the PR description. For a standalone `refactor` PR, check the
[refactor ROI bar](workflow.md#refactor-roi-bar); while the open PR queue is elevated, ask for ROI
justification or defer pure line-count leaf-file splits that add substantial net lines (for
example, `> +100` lines) without deduplication or a hub-cone reduction.
For changed APIs, new helpers and reuse refactors, follow
[Check the API through its callers](workflow.md#check-the-api-through-its-callers) and
[Placement and reuse](workflow.md#placement-and-reuse): inspect the actual caller and relevant
sibling implementation, including generated certificates and any representation bridge, and reject
general infrastructure buried in application leaf modules—a helper about `PMF`, `Game`, `List`,
`WordRAM.Realization` or another shared abstraction belongs in its natural low-fan-out topic module
with sibling callers migrated, never in a leaf construction. Compilation alone does not check
placement or duplicated behavior.
Check new and changed statements against
[Structures for domain objects and records](statements.md#structures-for-domain-objects-and-records),
[Encodings in statements](statements.md#encodings-in-statements) and
[Running-time claims](statements.md#running-time-claims); a PR with any `TimeM` import or use,
`Cslib.Algorithms.Lean.MergeSort.MergeSort` import, tick/tactic extension (`✓`, `time_simps`,
`time_spec`), or replacement hand-charged cost monad is blocked.
Read new and changed proofs against the rest of their file and nearby modules, not only the diff:
a new copy of an argument the library already makes is a finding when the
[library quality standard](../CONTRIBUTING.md#library-quality-standard) says a shared lemma pays.
Lean acceptance under audited axioms does not establish that a definition matches its intended
mathematics; state material limits of the review.

**Check every new or changed headline before anything else**
([Faithful headlines](statements.md#faithful-headlines)). In the review, quote its statement (abridged) and
compare the name, docstring, PR title and any inventory entry with what the statement proves. For
a theorem that claims a cited result, classify each hypothesis as one of:

- (i) an assumption the cited source names, stated relative to the problem, sampler or component
  it concerns. In cryptography it is listed in the
  [assumptions inventory](../manual/programs-crypto-and-probability/assumptions.md) with that source
  and a checked locator: when its row says "locator not verified" or "status pending", the
  reviewer checks the source before classifying the hypothesis as (i). For a parametric
  assumption or a vocabulary notion, the instance the theorem supplies must be the source's
  ([Security theorems](statements.md#security-theorems));
- (ii) membership of the adversary or input in the admitted class;
- (iii) a property of a generic component that the source takes as given;
- (iv) anything else: a step of the cited proof, a property of an object the proof builds, a
  caller-supplied object whose existence or efficiency is what the result proves, or unassumed
  idealized behaviour of the construction's own algorithms.

For original mathematics or internal library infrastructure
([New statements and definitions](statements.md#new-statements-and-definitions)), an absent cited source is not
a defect: check instead that its name, docstring and PR title accurately match its actual
hypotheses and scope, that it is non-vacuous and genuinely reusable, and that it does not imply a
cited endpoint was proved.

Any vacuous hypothesis blocks approval. When a statement is presented as the cited endpoint, or
advertises a headline property that its premises assume rather than establish, any (iv)
hypothesis, undisclosed deviation, overclaiming name/title or weaker stand-in blocks approval.
Such a finding is not a nit, and it is not deferred to a follow-up under
[Improving library ergonomics](workflow.md#improving-library-ergonomics); a reviewer does not offer "document
it as a milestone" in place of fixing it. Resolve it either by proving the faithful statement,
or—when the conditional statement is a useful, non-vacuous intermediate step—by renaming
(`…_of_reduction_le`, `…_of_realization`) and documenting it as a helper under rule 2 of
[Faithful headlines](statements.md#faithful-headlines): such a helper is permitted provided the published
theorem stays open and the helper never occupies its name, PR title or
[results inventory](../results/README.md) entry. Also check that the change removes or demotes any
stand-in it supersedes (rule 4). In `Cslib.Crypto`, read what the advisory report of
`scripts/check_security_premises.py` and the reduction-witness check
`scripts/check_reduction_witnesses.py` report for the changed modules and baseline
([Security theorems](statements.md#security-theorems)): each item is a prompt to open a statement,
a baseline entry does not clear one, and a clean report is not evidence. Unfold the admitted class
before classifying it as (ii). Check whether it contains a witness for a constructed reduction,
whether length caps cover the actual game inputs, and what the machine witness charges.
Use the [concrete resource checks](../manual/workflows/probabilistic-workflows.md#carry-the-certificate-into-a-security-proof)
for pointwise time bounds. In numerical examples, identify the premises instantiated by the test
and the ones it still assumes.

**Ask what should not exist.** For each new public declaration, definition, file and test, ask
whether the library is better with it ([taste.md](taste.md)). Is it used by a caller in this PR, by
a stated next step or by a reader applying the cited result?
Is it a one-line restatement of another declaration (a `.not_superset` or negated-containment
companion, a re-export, a specialization a caller obtains with `simpa`)? Does it parallel a
neighbouring API? Reject unnecessary new per-module test files under `CslibFrontierTests/`,
preferring downstream library theorems, inline `private example` witnesses, or existing subsystem
test files ([What belongs in CslibFrontierTests](build-and-files.md#what-belongs-in-cslibfrontiertests)).
For helper and import cleanup made necessary by the change, see
[Review record](#review-record) (*Removals*). In the review, name what you asked the author to
delete, merge, move or make private, or say that you looked and found nothing to remove. A review
without an answer to this question is incomplete. Do not use a zero reference count alone to remove
expected mathematical API
([Check the API through its callers](workflow.md#check-the-api-through-its-callers)).

**Automation must pay for itself.** When a change to a tactic, `simp` set, `fun_prop` rule or
other automation is justified by the client code it removes, check that claim against the diff.

- **Count both sides.** Compare what the change adds to the automation, its tests and supporting
  lemmas with what it removes from clients, and have the PR description state the split. Net
  growth is a finding unless the PR names a benefit other than length, such as a class of goals
  that no longer needs manual plumbing, robustness against unfolding, or a measured speedup.
- **Name each branch's callers.** For each new branch or feature of the automation, name the
  callers that use it. A branch that recognises one definition's shape, one constant or one
  module's hypotheses, and serves only that family of callers, belongs in a lemma those callers
  apply, not in the automation. Ask the author to replace it with the lemma, or to show callers
  outside the family that need it.
- **Finish the migration.** Sibling sites of the pattern the automation now handles are migrated
  in the same change. A migration that neither shortens nor clarifies a proof is left out.

**Name the first real property.** For each new definition, construction or transcribed algorithm,
say what its first non-trivial property is (signatures verify under the transcribed signer, the
padding is block-aligned, no revealed node is an ancestor of the hidden leaf, the simulator's
output is close to the real view) and whether this PR proves it. Unfoldings, `rfl` equalities,
`simpa` restatements of library lemmas and tests on toy instances are not results, and are not
listed under "Main results". If the property is missing, request it, or have the PR title, body
and module documentation say plainly that the change provides definitions only.

**Read the statement before the prose, and open what it names.** For each headline, first read the
Lean statement without its docstring and say what it proves; open the games, schemes and
predicates it mentions, since a clean list of hypotheses can sit on a game that samples ideally or
a scheme that is a stand-in. Then read the docstring. An unresolved gap the docstring admits is
still a finding: it is tracked by an issue or a baseline entry and shows in the name
([taste.md](taste.md#a-stated-limitation-is-tracked)), or the review asks for that. A source's own
hypothesis or a deliberate model boundary is not a gap.

Before a published theorem enters the [results inventory](../results/README.md), its statement is
checked against the source by a non-author: someone who took no part in its implementation or
design, working in a separate context, who may be an agent of the authoring fleet or account. The
checker reads the cited passages in the source itself, not locators copied from the PR, reads the
definitions the statement names, as the step "Read the statement before the prose, and open what
it names" asks of every headline, and records the check in a comment that says who made it (the
agent or session, or the person), which version of the source and which passages were read, which
deviations were accepted and what was not checked. The comment answers each point
listed under
[The cited result is the unit of quality](statements.md#the-cited-result-is-the-unit-of-quality),
and the affected points are checked again, as a delta, when the statement or a definition it names
changes in meaning. A headline for a cited result is registered after this check, or is presented
as a step under [Faithful headlines](statements.md#faithful-headlines) rule 2. An agent's check says that it is an agent's and is never presented as a
human one. The check is a step of its own, separate from the ordinary independent review, which
is still required. **Parallel bundling:** Coordinators and reviewers are encouraged to launch a
separate fresh-context non-author primary-source checker in parallel with code review so cited
results clear both checks in one round rather than suffering a two-hop wait.

Before approving library changes, read the **Parallel-definition**, **Duplicate-statement**,
**Repeated-proof-block** and **Long-proof** notices in the CI job summary or step logs for the
reviewed revision. Before accepting any new helper lemma—even `private`—check
`scripts/parallel_defs.py --theorems` (or the **Duplicate-statement** notice) and neighbouring
topic modules for a pre-existing helper or specialization. Inspect both declarations or proof
blocks for each relevant candidate. Record its resolution by reuse or generalization, or the
concrete mathematical or API difference that justifies keeping both; link an existing author
explanation rather than duplicating it. Locally, after a build, use
`python3 -B scripts/parallel_defs.py --base REF` and the same command with `--theorems`;
`python3 -B scripts/proof_copies.py --base REF` compares source proof blocks. `--limit N` expands
truncated reports. Resolve skipped or incomplete scans, or record their coverage limits and
perform targeted source checks. A successful exit, an empty report or a private declaration is
not evidence of uniqueness; the tools supplement source search and semantic review.

For a PR that moves the cslib pin, rerun the query for upstream PRs labelled
`cslib-frontier-adaptation` and check that the description accounts for each
([Upstream changes labelled for adaptation](build-and-files.md#upstream-changes-labelled-for-adaptation)).

Check the writing where a change explains itself: the docstring's mapping from statement to
source and the PR description. When a change alters a procedure, a role or a registry-backed fact,
check the procedure page or registry it updates
([Maintaining the manuals](../CONTRIBUTING.md#maintaining-the-manuals)). The manual's frozen
reference chapters are not reviewed.

Review API and proof quality for private helpers as well as public declarations, following
[Improving library ergonomics](workflow.md#improving-library-ergonomics). Request changes for concrete,
avoidable complexity or duplication affecting the PR; reserve nits for optional preferences.
Use inline comments for local findings, explain the problem and a concrete change or question,
and group related points. Authors may disagree: discuss the technical reason and settle the point.

After a small fix, review the delta and affected reasoning; after a substantial one, the PR needs a
[fresh whole review](#fresh-review-after-substantial-change). Before merging, confirm that the
current revision is covered and required validation passes.

A coordinator may fix conflicts and review findings directly when authorized to edit the branch.
Check its head and coordinate ownership first; add commits on top, or announce a necessary rebase.
Preserve author credit and record the delta and validation.

Existing independent approval can carry across a mechanical delta when the coordinator verifies
that it preserves meaning, exported availability, attributes, imports and automation behavior,
and checks affected clients. Record that limited carry-forward decision. A typo fix may qualify,
and [Restacks](#restacks) gives a mechanical check for merging `main` or rebasing; a proof repair,
privatization, changed test coverage or a conflict resolution that changes the PR's own lines is
not automatically mechanical. Changed reasoning, API, source claims or security claims, and
uncertain cases, need fresh non-author review of the affected delta.

A non-authoring agent may independently review work from the same coordinator or account. It must
inspect the source and evidence in a separate review context and reach its own verdict; an
implementation agent's self-check or a coordinator's summary is not independent review. Reviewers
who participated in the implementation or its design cannot supply that review. The coordinator
may integrate after this review and required validation, but must not present it as self-approval
or human review. Add expertise for uncovered questions, not an approval count or agent affiliation.

Every review ends in a verdict for the head it read: a short approval or a clear request for
changes, written as below. A request to split the PR is a request for changes. A substantive
concern may need a long explanation; a clean approval needs the [review record](#review-record)
and no other checklist. Record the reviewed revision, meaningful findings and resolutions once in the PR,
following [CONTRIBUTING.md](../CONTRIBUTING.md#ai-assistance-and-review).

### Review record

Approvals on recent PRs missed duplicates, hand-built constructions, callerless API and overclaims
that the rules above already cover: the questions had gone unanswered, or a clean scan or a list of
earlier requests had stood in for the answer. An approval of library changes therefore records,
for the whole PR and in a few lines each, with declaration names:

1. **Callers.** Each new public declaration's library caller, the issue naming its next use, or the
   cited result it states; related declarations may be grouped. Interface lemmas count with their
   definition. Otherwise ask for it to be removed, made private or landed with its first user. The
   declaring file, its tests and "reusable primitive" are not callers. Also check placement
   ([Placement and reuse](workflow.md#placement-and-reuse)): a general helper about shared
   abstractions (such as `PMF`, `Game`, `List` or `WordRAM.Realization`) belongs in its natural
   shared topic module with sibling callers migrated, never buried in an application leaf module.
2. **Nearest results.** For each headline, each hand-built object (machine, program, circuit,
   reduction, invariant) and each new helper lemma (including `private` ones), the closest results
   in the library, CSLib and Mathlib and what they lack. Check `scripts/parallel_defs.py --theorems`
   (or its CI notice) and search by meaning across neighbouring topic modules and imported files:
   the conclusion's predicate and object, weaker, stronger and differently encoded forms, and
   private lemmas. For a hand-built object, name the closest composition of existing results and
   the step where it fails; if none fails, request the composition. Also ask what on `main` the PR
   can now replace. "None found" names the searches; a scan's empty report is not a search.
3. **Strength.** What the statement adds over those results and who needs the difference. Try to
   meet or break it cheaply (degenerate witness, input-ignoring program, or boundary junk;
   [taste.md](taste.md#check-lean-junk-values-at-boundaries)) and check hypotheses and generality
   ([taste.md](taste.md#hypotheses-are-checked-one-at-a-time)). Disclosing a gap does not close it.
4. **Proofs.** Name each proof over 60 lines that the PR adds or lengthens, as the **Long-proof**
   notice in CI or `python3 -B scripts/proof_lengths.py --base REF` lists them, and the longest new
   proof if there is none (or, for a refactor with none listed, the longest rewritten proof). Also
   name every refactored proof remaining over 100 lines, even when other proofs are listed. For
   each, give its idea in one sentence and what you looked for to shorten it:
   - *Route:* another argument, representation, coordinate system, invariant or statement;
     parallel cases merged; a higher layer (see the causes in
     [Targeting long proofs](workflow.md#targeting-long-proofs)).
   - *Facts:* steps that the library, CSLib, Mathlib or another proof already has. Name the searches.
   - *Tactics:* the same route and the same steps in fewer lines. Try one `simp`, `grind`, `omega`,
     `fun_prop` or similar call for a run of `have`, `rw`, `exact` and `simp only` steps; the library's
     [own tactics](../manual/design-and-assurance/automation.md#find-the-tactic-for-a-goal); `<;>` or
     `all_goals` for cases closed alike; `rintro` and `obtain` patterns; inlining a `have` used once;
     tagging a lemma that is rewritten with again and again. Plumbing that is needed can still be
     short.

   Elaborate what you request where that is cheap. A shorter proof is a finding when it elaborates,
   keeps the main steps visible and is no slower or more brittle; joining lines with `;` does not
   make a proof shorter. Inspect CI's **Semicolon-packing** notice
   (`scripts/proof_lengths.py --base REF`) alongside named proofs over 60 lines to catch
   `;`-packing that ducks under a review threshold (60, 100 or 200 lines), and inspect the diff
   for long (`> 60`-line) unnamed `example` proofs that should be compressed or factored into
   reusable helpers. Over 100
   lines, request changes unless the answer says, for each of the
   three, why it does not help, and why no step is a lemma worth stating—or, for a shrinking
   refactor whose rewritten proof remains over 100 lines, confirms that the PR resolved its
   diagnosed cause and that both the PR description and review record give a brief rationale naming
   the distinct remaining cause or out-of-scope API gap left for later
   ([Targeting long proofs](workflow.md#targeting-long-proofs)). Cutting a proof into
   helpers that only it uses, with no meaning of their own, is no answer: count them as one proof.
5. **Removals.** What should not exist: the declarations, files, imports and tests asked to be
   deleted, merged, moved or made private, or that none were found. Check helper and import cleanup
   made necessary by the change across both library modules and test files (`CslibFrontierTests/`):
   remove any `private` helper or import (such as an import for a
   removed tactic or lemma) that the change adds or leaves unused, without pulling unrelated
   pre-existing helpers in the file into the acceptance gate. Check ordinary new test files for
   `module` headers (barring documented internal, metaprogramming or axiom access;
   [Public surface under the module system](../CONTRIBUTING.md#public-surface-under-the-module-system)),
   inspect CI's unused-import and hub-impact notices (`scripts/frontier_lint.py dead-code --pure-imports`
   in `lean-advisory-notices`, `scripts/check_hub_impact.py`), and inspect the diff for proof-only `public import`s or newly
   added cross-topic heavy-leaf `public import`s that should be demoted to plain `import` or split.
   Registered automation—such as a
   `private` `[simp]`, `fun_prop`, `grind` or Aesop lemma, or a local `instance`—counts as a use
   even when it has no direct call. Flag newly added `import all` and data-bearing `def ... := by`
   blocks that should be terms. Ask to delete a test that no rule requires and that would still
   pass if the declaration it covers were removed or wrong, that only restates or instantiates a
   statement, or that repeats what a library client or another test already exercises.

The verdict gives its scope and each answer on labelled lines, which may continue below the label:

```text
**APPROVE** at <sha> by <reviewer-id>
Scope: whole
Callers: ...
Nearest results: ...
Strength: ...
Proofs: ...
Removals: ...
```

A whole review that requests changes carries the same lines. A later verdict at a new head says
`Scope: delta from <sha>` or, after a check that [a restack](#restacks) preserves the change,
`Scope: restack of <sha>`, naming a head with such a verdict; a restack names an approved head. A
rollup's verdict is `Scope: whole`, and its answers may link the records of the layers, with the
names of the long proofs. For PRs that change library modules, `scripts/queue_pr.py` refuses a head
whose approval does not lead back to a whole verdict with every answer, or whose *Proofs* answers on
the way do not name every listed proof; verdicts posted before 2026-12-07, and for the names before
2026-12-14, are exempt. The script reads labels and names, not the quality of the answers; a short name counts when it
fits only one listed proof.

**Do not ask for tests by default.** Tests that another rule requires, listed in
[criterion 8](../CONTRIBUTING.md#library-quality-standard), stay required; the rest of this paragraph is
about all others. The proof checks the statement, and a library caller is the best
client. Request a test only for a specific risk that neither covers: whether a definition means what
it should at a boundary, what an executable program, tactic or instance does, or whether clients can
use an API that no library module uses yet and whose access is in doubt. Name that risk, and ask for
one test. None is needed for a refactor, a migrated client, a removed declaration or a certificate
that a machine or bound exists. Checks the reviewer makes for this record, such as a degenerate
witness, stay in the review. Absence of a test that no rule requires does not block approval.

Say what was not read. While a new statement or proof is unread, the verdict is not an approval.
Read one PR per review context, and post the claim before reading, not with the verdict.

### Fresh review after substantial change

A change made after a review began is *substantial* when it adds or strengthens, weakens or
otherwise changes a public statement or definition, replaces a construction, or adds or replaces
a proof of more than 30 lines. The next review then covers the PR's
whole contribution against its actual base: `main`, or for a stacked layer the verified lower head,
so lower layers keep their own reviews. It is done by a reviewer who took no part in earlier rounds
or in the change, in a context that has not seen them. Before starting, that reviewer checks the
live head, ownership, claims and holds, for example with
`gh api --paginate repos/OWNER/NAME/issues/N/comments --jq '.[].body | split("\n")[] |
select(test("CLAIM|HOLD|RELEASED|TAKEOVER"))'` and the same for `pulls/N/reviews`, without reading
earlier findings. The record is drafted first; then the reviewer reads those findings and checks
that each is resolved or no longer applies.

Deletions, privatizations, renames, moves, documentation, tests, and shorter proofs of unchanged
statements get a delta review, which may be by the same reviewer. A delta review asks the questions of the
record about the new lines, not only whether the request was met. It completes an earlier review and
cannot replace one: if earlier rounds left parts unread, those are read before approval.

To keep rounds finite, a fresh reviewer blocks only on what this file, [taste.md](taste.md),
[statements.md](statements.md) or the library quality standard requires, and reports everything
found in one verdict. A preference that the author may decline is marked as such. If a third whole
review would be needed, the coordinator splits or rescopes the PR.

A reviewer says what is wrong and what must hold, and may name an existing result to use. A reviewer
who supplies the construction, statement or proof has taken part in its design and does not approve
the result.

### Verdicts, claims and holds

Agents sharing one GitHub account cannot rely on GitHub's review states, so verdicts, review claims,
holds and releases are lines in a PR comment or review body that agents and tools can read. Each line stands
alone; matching is case-sensitive, and leading whitespace and a leading `**` are tolerated. Times
are UTC, written `YYYY-MM-DDTHH:MMZ`.

These lines count only when the comment or review is posted from a GitHub account with write
access to the repository. An id in a line (` by <id>`, `by=<id>`, `owner=<id>`) is a label that
anyone can type, so a verdict, claim, hold or release from any other account approves, blocks and
releases nothing: before relying on a line, check which account posted it. `scripts/queue_pr.py`
looks up the permission of each account in the discussion, prints the lines it ignored, and
refuses while the only `**APPROVE**` at the head is one of them. Among accounts with write access
an id is still only a label, with one exception: a hold with `owner=maintainer`, or the
maintainer's login, is released only by a line posted from the maintainer's own GitHub account.

- **Verdict.** The first non-empty line of the review or comment begins
  `**APPROVE** at <sha> by <reviewer-id>` or `**REQUEST_CHANGES** at <sha> by <reviewer-id>`,
  naming the head reviewed (its full SHA, or at least the first 7 hex digits) and the reviewer.
  Since a shared account does not identify the agent, ` by <reviewer-id>` may be omitted, from a
  comment or a formal review, only when the posting account is used by that reviewer alone; tools
  still recognize verdicts without ` by <reviewer-id>`, and read it when present to end claims and
  match `Supersedes:` overrides (an unlabelled `**REQUEST_CHANGES**` requires `Supersedes: <reason>`). A request to split the PR is `**REQUEST_CHANGES**`. A reviewer
  who comments without a verdict, for example to ask a question, still owes one. Right before
  posting `**APPROVE**`, re-read the PR's comments and reviews; if another reviewer already posted
  `**REQUEST_CHANGES**` at that head, either wait for them to resolve and approve it or include an
  unfenced `Supersedes: <reviewer-id> — <reason>` line (`-` and `:` separators also accepted, or
  `Supersedes: <reason>` if the earlier verdict omitted ` by <reviewer-id>`) justifying why the
  earlier finding does not block.
- **Review claim.** Before starting, a reviewer checks the PR for another reviewer's unexpired
  claim and posts `CLAIM review head=<40-hex sha> by=<reviewer-id> until=<time>`, at most 45
  minutes ahead. Immediately after posting `CLAIM`, re-read the claims on that head and step back
  if an earlier unexpired claim already exists. A claim is an exclusive lease: while it is unexpired, nobody else reviews that
  head, except a second reviewer arranged for a named uncovered question
  ([Review cycle](#review-cycle)). The same reviewer may renew it once with a fresh line, and its
  verdict ends it. A reviewer stepping back or cancelling a claim before posting a verdict releases
  it with a later line `CLAIM-RELEASED head=<40-hex sha> by=<reviewer-id> reason=<text>`.
- **Hold.** `HOLD owner=<id> until=<time> reason=<text>`, where `owner` is the agent or GitHub login
  that can release it and `maintainer` means the repository's human maintainer. Its owner releases
  it with a later line `HOLD-RELEASED by=<id> reason=<text>`, and it lapses when `until` passes.
  Every hold, including one an approval names, is written this way. Non-maintainer holds are capped
  at **one single non-renewable window of at most 2 hours (`≤2h`; no manual or silent renewal)**
  (prefer reviewing PRs whose `lean-checks` run has already succeeded so approval and queueing
  happen in one step with no hold). **Reviewers and bots must not use `HOLD` to impose
  stricter-than-policy gates (such as demanding an "outside-authoring-fleet" primary-source
  check)**: this policy already authorizes any separate-context non-author agent (including
  same-fleet or same-account) to perform the 6-point primary-source check. When a hold waits only
  on a running CI check or its advisory notices, write `owner=ci-wait:<reviewer-id>` (or
  `owner=ci-wait`) with `until` at most 25 minutes ahead—never multi-hour holds that leave an
  approved PR stranded into merge conflicts after a reviewer exits. Tools currently auto-cap only
  `ci-wait` holds at 25 minutes after posting (matching the `CLAIM` lease model), and any
  write-access non-author may release one early with `HOLD-RELEASED by=<id> reason=<text>` (with a
  non-empty reason) once `ci-checks` passes and any pending advisory notices are inspected and
  recorded; a release line that matches another open hold's exact owner releases only that hold.
  Holds written as free text before this format took effect bind until a coordinator converts them.
  Expiry ends a hold, never a policy-required gate: pending source or advisory-notice review,
  required human maintainer sign-off, and declared dependencies still bind before queueing.
- **Release.** `RELEASED by=<id> reason=<text>`, posted from the PR author's GitHub account, hands
  the PR (draft or ready) to the coordinators: the author will not push to it or answer review. Any
  coordinator may then fix, restack, rescope, split, close or land it without asking the author, and
  records that it has done so with `TAKEOVER by=<id>`. Tools recognize `TAKEOVER` from a repository
  collaborator, member or owner, or from the returning PR author while no one else has taken it
  over; unverified `TAKEOVER` lines from other accounts do not clear the release. Review is
  unchanged: the releasing author cannot approve the PR, and whoever pushes substantive changes
  needs a different reviewer for them.

Do not queue a PR while a hold on it is in force or another reviewer's claim on its head is
unexpired, or when a `**REQUEST_CHANGES**` at the approved head has not been cleared by a later
`**APPROVE**` from its reviewer or containing an unfenced `Supersedes: <reviewer-id> — <reason>`
line (or `Supersedes: <reason>` when unlabelled). Check the thread for these before queueing;
`scripts/queue_pr.py` may refuse in some of these cases, but its refusal is a backstop, not the
check.

Coordinators sweep these records as part of tending
([Tending](workflow.md#tending)):

- an expired hold: post `HOLD-RELEASED by=<id> reason=expired` after checking that its condition
  no longer applies or notifying its owner;
- an expired claim without a verdict: the head is free for another reviewer;
- a released PR without a later `TAKEOVER`: take it over or arrange an owner;
- a non-draft PR whose current head has gone 12 hours without a verdict: arrange a reviewer.

### Approve and queue

Approving a PR's exact current head and queueing it are one step. A non-authoring reviewer with
write access who approves uses `scripts/queue_pr.py` from a trusted checkout of current `main`,
or an isolated copy obtained from a pinned revision of current `main`. Do not use the PR branch's
helper or an old copy. Invoke the trusted script by its path; from private scratch, pass `--repo OWNER/NAME`
explicitly ([queue command](../manual/workflows/agent-operations.md#queue-approved-work-and-keep-its-approval)).
Keep the approved PR head; do not refresh its branch just to obtain the tool. The helper queues
exactly that head once its required check passes; `--wait 30` waits up to 30 minutes for a running
check. Write access is sufficient authority to queue a head approved under this cycle, except when
recorded human maintainer authorization is required under
[Closing the loop](workflow.md#closing-the-loop-post-mortems-and-front-door-hardening) (CI gate
weakening, baseline/allowlist additions, GitHub workflow or permission changes, `policy/` or
`AGENTS.md` relaxations, or other non-exempt net-positive meta-directory changes). Otherwise a
request for human review is not a hold, while a hold a maintainer posts on the PR is. Approve
without queueing, and say why in the approval, when the approval names a hold, such as an unlanded
lower PR, a migration, an upstream dependency, or missing maintainer sign-off on a qualifying
change; queue once the hold clears.

Pending source or advisory-notice review is also a hold. Inspect that material,
record the hold's resolution and link the existing proof/API/caller assessment before queueing;
do not start a waiting helper while completing CI will still produce material that needs review.
A successful check does not release a review hold, and the helper does not judge whether review
is complete. Updating `main` does not upgrade a running copy of the helper: its owner stops an old
waiter before replacing it after holds clear. The helper's waiting behavior is described in the
module docstring of `scripts/queue_pr.py` and in
[the queueing procedure](../manual/workflows/agent-operations.md#queue-approved-work-and-keep-its-approval).

The script refuses a head other than the approved one, a draft, a PR not based on `main`, a
conflicting PR and failed checks. When the reviewer cannot queue, any other non-author agent with
write access may run the same command for the approved head; coordinators sweep for approved heads
still waiting. Authors do not queue their own PRs.

#### Declared dependencies

A PR that must land after another PR says so in its description, on a whole line outside fenced
code blocks: `Depends-on: #N`, with further numbers after commas or on further lines. Use it when
the order matters and the branch does not already contain the other PR's commits: a dependency
bump waiting for a forward-compatible fix, a migration whose clients land first, or two halves of
a change split across PRs. `scripts/queue_pr.py` refuses to enqueue until every named PR has
merged into `main`; a dependency that is open, even one already in the queue, or closed without
merging refuses, and so does a `Depends-on:` line that is not a list of `#N` numbers. Such a line
replaces the free-text hold "queue after #N" and needs no release: the tender report lists a PR
under **Declared dependencies** as soon as its dependencies have merged, and a non-author queues
the approved head then. Only the description counts. When a dependency no longer applies, the
author edits the line out and says why in a comment; the non-author who queues reads that
comment. The line orders landing only: a [stacked layer](#stacked-chains) still merges `main`
after its lower PR lands, and the approval still covers one exact head.

**Every merge to `main` goes through the merge queue.** Enqueue with `scripts/queue_pr.py`. Never
call a direct merge endpoint: the REST merge API, a GitHub connector's `merge_pull_request` tool,
or `gh pr merge --admin`. With admin rights such a call skips the queue: it lands a combination
that the queue never built, and every queued build restarts on the new `main`. The only exception
is a human maintainer's explicit request for that PR, recorded in the PR.

### Queue freeze

A landing that invalidates every build cache, such as a pin bump, needs one cold build of its
head on current `main`, and any PR that enters the queue meanwhile is written for the old `main`
and can break that build. A maintainer, or a coordinator acting on a maintainer's decision
recorded in the PR, freezes the queue for such a landing instead of asking in a comment:

```bash
python3 scripts/queue_freeze.py start <PR> --owner <id> --until <time> --reason "<text>"
```

This labels the PR `queue-freeze` and posts `FREEZE owner=<id> until=<time> reason=<text>`. While
that line is in force, `scripts/queue_pr.py` refuses every other PR. A line binds for at most 12
hours after it is posted and is renewed with a fresh one. The freeze ends when `until` passes,
when its owner posts `FREEZE-RELEASED by=<id> reason=<text>` (`queue_freeze.py release`; from the
maintainer's own account, `by=maintainer` ends any freeze), or when the holder is closed or
merged. `release` posts nothing for an id that is neither the owner nor the maintainer. The
label only makes the holder discoverable and stays until the holder closes: without a line in
force it freezes nothing, and removing it could hide a freeze started at the same moment. An issue can hold a freeze for a reason that has no PR, such as a CI outage. These lines
follow the [record conventions](#verdicts-claims-and-holds) and count only from accounts with
write access.

- **Review continues.** A freeze stops enqueueing, not review or approval. Approve as usual and
  queue when it ends; `python3 scripts/queue_freeze.py status` says whether one is in force.
- **Admissions.** A fix that the landing needs on `main` first is admitted by
  `FREEZE-ADMIT #<N> by=<id> reason=<text>` on the holder (`queue_freeze.py admit`). Admit only
  such fixes, with the freeze owner's id as `by=`. An admission lasts for that owner's freeze
  and its renewals, not for a later freeze on the same holder.
- **Two owners.** Each owner's freeze on a holder is its own: a release ends only its owner's,
  and while two are in force a PR is admitted only when both owners admit it.
- **Entries already queued** keep building. The holder may pass them with `queue_pr.py --jump`,
  which puts it at the front and is refused for any PR that does not hold a freeze. Nothing is
  ahead of the holder then, so its queue-prefix replay and hub pacing are skipped. Every entry it
  passes is rebuilt on top of it; one that then conflicts with it or fails under it leaves the
  queue, and its author repairs and requeues it after the landing. That cost to the displaced
  entries is the accepted price of the landing.
- **Keep it short.** For an ordinary landing, freeze when the head is approved and ready to
  land; for a pin bump, freeze right before the final catch-up merge (once repairs and review
  feedback are settled) so `main` does not move underneath the final build and sign-off
  ([Landing a pin bump](build-and-files.md#landing-a-pin-bump)). Release the freeze as soon as
  the landing succeeds or is abandoned.

### Restacks

Merge `main` into a PR only when it conflicts with `main`, needs a change on `main` to pass CI, or a
lower stacked PR has landed. The merge queue tests every PR on top of the current `main`, and `main`
does not require branches to be up to date, so refreshing an approved PR only replaces the approved
head. After the merge, regenerate the import aggregates with `lake exe mk_all`, or let the opt-in
[`leanagg` driver](../CONTRIBUTING.md#optional-git-merge-drivers) merge them and then check them
with `lake exe mk_all --check`, since the driver sees only the aggregates and not the merged tree;
never trust a `merge=union` result, which keeps deleted imports and can misorder added ones.

GitHub declines every push to the branch of a PR that is in the merge queue ("protected branch
hook declined"), even when its entry is `UNMERGEABLE`. Whoever restacks a queued PR, by hand or
with `--push` below, first removes it with **Remove from queue** on the PR page or:

```bash
gh api graphql -f id="$(gh pr view <PR> --json id --jq .id)" -f query='
  mutation($id: ID!) { dequeuePullRequest(input: {id: $id}) { mergeQueueEntry { state } } }'
```

Dequeueing merges nothing, so the author may do it; the new head is queued again only by a
non-author, once the `check_restack.py` check below passes or the delta is reviewed.

When the only conflicts with `main` are in the aggregates, `references.bib`, `manual/sources.md`,
`manual/programs-crypto-and-probability/assumptions.md` or
`scripts/reduction_witnesses_baseline.json`,
`python3 scripts/restack_mechanical.py <PR> --approved-head <approved head>` does the whole restack
without running the PR's code. It verifies the current head by exact approved-commit identity or
the `check_restack.py` check below, merges `origin/main` with their drivers, writes the aggregates
as `lake exe mk_all` would for the merged tree, and checks the result, using a checkout of
`origin/main`. It refuses any other conflict and is a dry run unless given `--push`, which pushes
the merge only when the check passes and the PR's branch still points at the head it merged. It
never queues and never comments: post its result line, and queue the new head under the rules
below once CI passes.

A restack keeps its approval when `python3 scripts/check_restack.py <approved head> <new head>`
passes and CI passes at the new head. The script replays the approved change onto the `main` that
the new head is based on, which is what the merge queue would have built from the approved head,
and passes only when the new head's tree is exactly that replay. The one exception is the
`mk_all` import aggregates, which must instead be exactly what `lake exe mk_all` writes for the new
head's tree. A conflict in the replay elsewhere, and any other difference, fails it. The replay merges `references.bib`, `manual/sources.md`,
`manual/programs-crypto-and-probability/assumptions.md` and
`scripts/reduction_witnesses_baseline.json` entry by entry, as
`scripts/resolve_bib_conflict.py`, `scripts/resolve_sources_conflict.py`,
`scripts/resolve_assumptions_conflict.py` and `scripts/resolve_witnesses_conflict.py` do, so a
merge written by those scripts, with nothing else changed, passes. After
`git fetch origin`, run the script from a checkout of current `origin/main`, not of the PR's
branch, which could change it.
An approval given while a PR is based on another branch also names that branch's head, and the
check then needs `--approved-base <that head>`. Without it, the lower branch's changes, which this
review did not cover, would carry the approval if the lower PR never landed. Pass that head even
when the approved head had also merged a newer `main`: the script then replays from the merge of
the lower head and that `main`, and names it in the result. Anyone, including
the author, may post the script's result line, which names both heads and the exact command. The
non-author who queues the new head runs that command again rather than relying on the posted line.
A restack whose only differences from the approved head are entry-wise merges of `references.bib`,
`manual/sources.md`, `manual/programs-crypto-and-probability/assumptions.md` or
`scripts/reduction_witnesses_baseline.json` keeps its approval whenever the script reports it
identical (its docstring names the files it merges by entry): nobody reviews it again.
When the script reports differences, review the paths and diffs it prints as a delta, under the
carry-forward rule above.

### Stacked chains

A stacked chain has at most three open, unlanded layers. Do not open a fourth layer until the
lowest lands; land or roll up what is approved first. A chain that already has more layers is not
closed for it, but gets no new layer until it is within the cap.

A layer cannot land while the root of its chain cannot: the root is a draft, or its author has not
answered a request for changes for 48 hours. Reviewers do not review layers above such a root; they
review the root's fix, or leave the chain until it moves, and no sweep assigns reviewers to those
layers.

Approved contiguous layers may land together as a rollup instead of one by one. When the root and
the layers directly above it are each approved at their current heads, and each of those heads
contains the head of the layer below, the topmost of them carries the whole change: retarget it to
`main`, or open a new PR at its head, and list in its description every included PR with its
approved head. Each layer's approval covers its own delta, so the rollup needs no new review; the
non-author who queues it checks the list against the approvals, and checks that no included PR is
held or has a request for changes at its listed head posted after its approval. A restack of the
rollup is checked with `check_restack.py` without `--approved-base`, since the lower layers' changes
belong to the rollup. Once it lands, close the included PRs with a link to it.
