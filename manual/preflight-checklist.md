# One-Page Preflight & Cold-Review Quality Checklist

Run this check before `git push` or `gh pr create` to catch the recurring defects that trigger
first-round `REQUEST_CHANGES` verdicts in cold review. Policies in [`AGENTS.md`](../AGENTS.md)
and `policy/` remain authoritative; this page is a fast operational gate.

## 1. Sixty-Second Pre-Push Gate

Run against live `origin/main` from a clean isolated worktree after building changed modules:

```bash
git fetch origin main --quiet
python3 -B scripts/pr_preflight.py \
  --base origin/main \
  --title "feat(Area): concise subject without trailing period" \
  --body-file /tmp/pr_body.md \
  --with-lean
```

Pass `--require-noreply` as optional privacy hygiene when enforcing `@users.noreply.github.com`
commit emails. For Lean changes, pair preflight with `scripts/check.sh --focused` (or
`--quick --no-full-fallback`) and `python3 -B scripts/proof_lengths.py --file-totals origin/main`
on refactors. For `manual/` edits, run `python3 -B scripts/check_operator_manual.py`.

## 2. Top Twelve Cold-Review Failure Modes

Check every item that touches your diff before opening or updating a PR:

| # | Recurring defect class | What to verify before push | Automated check / policy |
|---|---|---|---|
| 1 | **Callerless public surface** | Every new public `def`/`theorem`/`lemma` is a headline API, an expected interface lemma of a public definition (`_iff` characterizations, bounds, `simp` equations), the stated next step of a tracked issue, or called by a non-test downstream library module (the declaring file and its own test file are not callers); demote internal proof steps to `private` and delete dead wrappers. | `audit_queries.py references [--unused] PREFIX` (public callers), `frontier_lint.py dead-code` (orphaned `private` helpers); [A declaration has a caller](../policy/taste.md#a-declaration-has-a-caller) |
| 2 | **Long proofs, single-use `private` splits & `;`-packing** | No added/lengthened proof hides length behind single-use `private` helpers or `;`-packing; refactors shrink net `proof_lengths.py --file-totals` without shifting proofs into `def`/`instance` bodies. | `proof_lengths.py --base origin/main`; [Targeting long proofs](../policy/workflow.md#targeting-long-proofs) |
| 3 | **Proof-only `public import`s & `import all`** | Use `public import` only for dependencies needed in public signatures or `@[expose]` bodies; demote proof-only tactic and pure-lemma imports to plain `import`, and avoid `import all` without a documented justification. | `frontier_lint.py tactics` (`public-tactic-import`, `added-import-all`), `frontier_lint.py dead-code --pure-imports` (private & pure-lemma imports); [File rules](../policy/build-and-files.md#file-rules) |
| 4 | **Duplicate or re-proved lemmas** | Search Mathlib, CSLib, and sibling `CslibFrontier/` modules before adding lemmas; reuse existing APIs and place general helpers in the lowest natural topic module rather than a leaf or hub. | `parallel_defs.py --theorems --base origin/main`, `proof_copies.py`; [Placement and reuse](../policy/workflow.md#placement-and-reuse) |
| 5 | **Headline overclaims & vacuous premises** | Read the Lean signature before the docstring: quantifiers, model, resource convention, uniformity, and hypotheses match the advertised claim; test a concrete non-vacuous instance and name conditional steps honestly (`…_of_…`). | [Faithful headlines](../policy/statements.md#faithful-headlines), [Check Lean junk values at boundaries](../policy/taste.md#check-lean-junk-values-at-boundaries) |
| 6 | **Module docstrings & `## Main results` drift** | Keep `/-! ... -/` module headers intact during refactors; every backticked name heading a bullet in `## Main …` sections of `CslibFrontier/` module docstrings—and every symbol named in PR descriptions or prose guides (`README.md`, `**/AGENTS.md`)—must exist verbatim in source. | `check_changed_files.py` (post-build, without `--source-only`), `check_pr_names.py --file <path>` (or `--pr N`); [File rules](../policy/build-and-files.md#file-rules) |
| 7 | **Derived hypotheses & monomorphic universes** | Audit public theorem hypotheses one by one to drop redundant/derived premises (while keeping hypotheses that guard Lean junk values), and generalize `{α : Type}` to `{α : Type*}` on polymorphic public APIs where natural. | `frontier_lint.py tactics` (`foundations-mono-type` in `Foundations/`); [Hypotheses are checked one at a time](../policy/taste.md#hypotheses-are-checked-one-at-a-time) |
| 8 | **Blanket `@[expose]` & dropped/dead `simp`/`grind` tags** | Do not default to blanket `@[expose] public section`; expose only definitions clients must unfold. Preserve pre-existing public `@[simp]`/`@[scoped grind =]`/`@[fun_prop]` tags on refactors, and drop new tags that have zero paying callers. | `check_changed_files.py --source-only` (no-op `@[expose]` sections), `lake lint` (`simpNF`/`docBlame`); [File rules](../policy/build-and-files.md#file-rules) |
| 9 | **Tactic-mode `def ... := by` & `TimeM` / axiom hygiene** | Write data-bearing `def` bodies in term mode rather than `:= by`; maintain zero `sorry`, custom `axiom`, `native_decide`, `TimeM`, `opaque` in `CslibFrontier/` (`CslibFrontierTests/` permits `opaque` for stuck-reduction tests), and unallowlisted `maxHeartbeats` (`> 200000` or `0`) / `maxRecDepth` (`> 512` or `0`) overrides, with adjacent justifying comments on every override. | `frontier_lint.py tactics` (`tactic-mode-def`), `check_hygiene.py`, `check_timem.py`; [Proof hygiene](../AGENTS.md#proof-hygiene) |
| 10 | **Tuple synonyms, `.1.2` chains & undocumented/repeated encodings** | Use documented `structure`s with `enc_structure` (framing every field except the last; trailing or fixed-width components may be unframed) rather than tuple `abbrev`s or nested `.1.2` chains; document framing choices and name compound encodings used in ≥ 3 public declarations of a module with a reducible `abbrev` (never `local notation`). | `check_encoding_readability.py`, `frontier_lint.py projections`; [Encodings in statements](../policy/statements.md#encodings-in-statements) |
| 11 | **Bare `rfl` / restatement tests & per-module test sprawl** | Do not add one-to-one mirror test files, `#check`-only tests, or bare `rfl` tautologies (`x = x := rfl`); prefer downstream theorems, meaningful inline `private example` checks, or existing subsystem test suites. | `check_changed_files.py --source-only`; [What belongs in CslibFrontierTests](../policy/build-and-files.md#what-belongs-in-cslibfrontiertests) |
| 12 | **Unverified citations, PR title/body & meta-dir holds** | Verify primary-source locators (`references.bib`, `manual/sources.md`), match CI title syntax (`doc(…)`, never `docs(…)`, no trailing period), keep `Quality pass:` (`Q1`–`Q5`) consistent with the diff, and never enqueue net-positive edits under `scripts/`, `tools/`, `policy/`, `AGENTS.md`, or `.agents/` without human maintainer authorization (outside the strictly scoped necessary-fix exception for broken CI, workflows, or tool bugs). | `check_bib_sources.py --check` (bibliography hygiene/cross-index), `check_hardness_assumptions.py --check-locator-ratchet`, `check_quality_pass.py --file <pr-body>` (or `--pr N`), `pr_preflight.py`; [Closing the loop](../policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening) |

## 3. Ready-to-Open Sign-Off

Before running `gh pr create`, confirm four final invariants:

- **Diff & identity:** `git diff --stat origin/main...HEAD` (or `git diff --stat $(git merge-base origin/main HEAD)` before committing) contains only intended files, commit author/committer identities pass `pr_preflight.py` (valid non-local/non-internal emails; pass `--require-noreply` as optional privacy hygiene), and `lake exe mk_all --check` passes when library files were added or removed.
- **No stale or contradictory prose:** every symbol, file path, line count, and `Q1`–`Q5` claim in the PR body matches the exact commit SHA being pushed.
- **Zero-regression verification:** on refactors, no public declaration signature or automation tag was silently dropped and checking cost (`count_heartbeats in`, never left committed, or `lake env lean -Dprofiler=true`) did not regress.
- **Clean handoff:** disclose AI assistance under `## AI assistance`, link the tracking issue when one exists, and flag any non-exempt net-positive meta-directory diff explicitly for human maintainer sign-off before queueing.
