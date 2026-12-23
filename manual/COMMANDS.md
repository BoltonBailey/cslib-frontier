# Commands and vocabulary

Run repository commands from its root. The [getting-started exercise](workflows/getting-started.md)
shows the complete first use; [contribution policy](../AGENTS.md#validation-sequence) governs
which evidence is required. A zero exit status means that command's stated scope passed.

| Situation | Command | Result and next step |
|---|---|---|
| Cold editor checkout | `scripts/cache/ensure.sh` | Attempts cache restoration; if imports are still missing, build the affected target or follow the cache guide |
| Check a complete named client | `scripts/build.sh CslibFrontierTests.NPCompleteness --wfail --iofail` | Builds that client and dependencies; inspect the first error before broadening the build |
| Build one domain slice without the whole library | `scripts/build.sh CslibFrontierSQL --wfail --iofail` | Builds only a self-contained slice library declared in [`lakefile.toml`](../lakefile.toml) (`CslibFrontierSQL`, `CslibFrontierSAT`, `CslibFrontierStreaming`, `CslibFrontierCryptoMLDSA`, `CslibFrontierCryptoMLKEM`, `CslibFrontierBooleanAnalysis`); none is in `defaultTargets` |
| Check library changes and importing clients | `scripts/check.sh --quick --no-full-fallback` | Checks manuals, changed sources and transitive importing clients; inspect the reported scope. Status 3 means quick mode cannot plan the change: run focused checks and use hosted CI for full validation |
| Full local validation when explicitly requested or hosted CI is unavailable | `scripts/check.sh` | Runs the manuals and every locally runnable required CI step, including the six Lean gates; any failure prevents treating the run as full validation. Successful CI covering the final revision need not be repeated locally |
| Add a library module | `lake exe mk_all` | Regenerates the library aggregate; inspect its diff and check the affected client |
| Check aggregate completeness | `lake exe mk_all --check` | Fails if an aggregate is stale; regenerate it and review the change |
| Check manual links and contextual excerpts | `python3 scripts/check_operator_manual.py` | Reports current-source matches, broken links, source line links that no longer start a declaration or that miss the declaration of the linked file their link text names, list items directly after a paragraph line (which the PDF prints as running text), locators such as `Section 5.6` inside the label of a link into `sources.md` or `sources/*.md` (which the PDF replaces by a citation number), lines of `sources.md` or `sources/*.md` with more than one sentence, pages missing from the book's chapter lists, and broken local links in `results/*.md` and the `CslibFrontier/**/AGENTS.md` area guides; repair the affected prose, link, canonical example or list |
| Format the manual bibliography one sentence per line | `python3 scripts/sources_format.py --write` | Splits multi-sentence lines of `manual/sources.md` and any flat `manual/sources/*.md` shards while keeping every word and block unchanged |
| Repoint drifted declaration line anchors in manuals | `python3 scripts/check_operator_manual.py --fix-anchors` | Updates drifted `[Ns.name](File.lean#Ln)` links whose named declaration has a unique current header before running the link check; inspect remaining ambiguous, range or prose anchor errors by hand |
| Check the manual checker | `python3 scripts/test_operator_manual.py` | Runs isolated positive and negative controls; failure identifies a checker regression |
| Generate an editable book | `python3 scripts/build_operator_manual.py` | Writes LaTeX/PDF under ignored `manual/_build/`; inspect changed pages before distributing |
| See isolated worktrees | `scripts/worktree.sh list` | Lists registered work; inspect ownership before takeover or removal |
| Run a 4-angle clean-room PR review pilot | `python3 -B /path/to/main/scripts/review_pr.py <PR> --trusted-root /path/to/main [--shadow --label <name>] [--angle <name>]` | Phase A dry-run and `--shadow` pilot only (never posts to GitHub, never emits `**APPROVE**` or `**REQUEST_CHANGES**` merge-queue verdicts). Runs Phase 1 (`faithfulness`, `reuse-and-scope`) and Phase 2 (`proof-and-automation`, `api-and-generality`) using trusted scripts/rubrics/policy from `--trusted-root`, Linux `bwrap` read-only sandboxing when available, and token redaction (`exit 4` on angle error with no adverse finding); see [Run multi-angle PR review](workflows/multi-angle-review.md) |
| Queue an approved PR | `python3 <trusted-helper> <PR> <approved head> --repo OWNER/NAME` | Use the [helper from current main](workflows/agent-operations.md#queue-approved-work-and-keep-its-approval); queues exactly the approved head after review holds clear and required checks pass |
| Find PRs that need review or queueing | `python3 scripts/tender_report.py` | Read-only. Summarizes `bump/next` health and lists unclaimed heads without a verdict, holds and stack blockers, PRs ready to queue, PRs waiting on primary-source checks (`--source-checks`), restack candidates, expired holds and claims, and released PRs awaiting takeover. [Recheck the PR](workflows/agent-operations.md#find-ready-stalled-and-finished-work) before acting |
| Estimate per-author improvement share (advisory proxy) | `python3 scripts/tender_report.py --share` | Local Git only (advisory): title-based per-author proxy of `refactor`/`perf`/`style` merges on `origin/main` over 7 days, noting authors with ≥10 merges below [one in five](../policy/workflow.md#improvement-share); combines fleets on a shared account and does not check evidence; fetch first |
| Find the longest proofs to triage for refactoring | `python3 scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30` | Source-only scan ranking handwritten theorem/lemma bodies under the given path (omit `--path` for the whole library; `--file-totals origin/main` prints per-file and per-declaration before/after body-line deltas; `--base origin/main` lists added or lengthened proofs over 60 lines on a branch, highlights targets over `--warn-over` (default 200, `0` disables) with per-file body-line deltas, appends an advisory `Semicolon-packing notice` when sequential `;`-packing hides review thresholds or jumps sharply, appends a per-file proof-body summary table when any changed file adds > 100 net proof-body lines, and ignores untracked files so `git add` new `.lean` files first). Check open PRs with `gh pr list --state open --limit 300 --json number,isDraft,title,files` and run a read-only triage pass before assigning refactors ([targeting long proofs](../policy/workflow.md#targeting-long-proofs)) |
| Check pre-landing tactic adoption and hygiene notices | `python3 scripts/frontier_lint.py tactics --base origin/main` | Advisory Lean-native `.olean`/`.ilean` scan (`scripts/FrontierLint.lean`) on added or modified lines in `CslibFrontier/` for bypassed tactics (`polytime`, `cast_linarith`, `pmf_swap`/`pmf_norm`, `finset_card`, `update_simp`, `enc_len`, `supp_cases`, `wram_omega`, `fits`, `realize_ppt`, `negligible`, `ennreal_to_real`, `ennreal_to_nnreal`, `game_trans`/`peel_binds`, `logspace`/`space`, `stride_omega`, `growth_poly`, `compute_degree`/`nat_degree`, `valid_prog`/`prog_cost`, `circuit_bound`, `fin_index`, `total_degree`, `relabel_uniform`/`drop_uniform`, `framed_triple`/`wram_call`/`wram_fold`), boilerplate `EqvGen` inductions, `Function.extend` hand-rolls, tactic-mode `def`s, undocumented `import all` additions, `public import` of pure tactics, junk-boundary lemmas, and monomorphic `Type` binders in `Foundations/` (`--report` scans the whole library; run `lake build @/frontier_lint` first) |
| Check dead code and unused imports | `python3 scripts/frontier_lint.py dead-code --base origin/main` | Lean-native `.olean`/`.ilean` gate (`scripts/FrontierLint.lean`) blocking newly introduced or refactor-orphaned `private` declarations, unused tracked plain-private tactic imports, and exact/same-phase subsumed duplicate imports (`--pure-imports` runs the advisory scan for unused plain private imports and unused or proof-only `public import`s of pure-lemma `CslibFrontier.*` modules; run after building changed modules) |
| Check positional projection chains | `python3 scripts/frontier_lint.py projections --base origin/main` | Lean-native `.olean` ratchet (`scripts/FrontierLint.lean`) blocking newly introduced or unbaselined depth-≥2 `Prod`/`PProd`/`Sigma`/`PSigma` projection chains (and `let`-bound projection aliases) in public statements and definition bodies against `scripts/projection_chains_baseline.json` (`--list PREFIX` lists remaining chains; `--report` audits built modules; run after building changed modules) |
| Find stalled drafts, claims and change requests | `python3 scripts/stale_notices.py` | Dry run lists drafts idle 7 days, issue claims idle 3 days and change requests unanswered 48 hours, excluding PRs currently released to coordinators. `--apply --identity <text>` posts one marked notice per stall (skipping items already noticed since their last activity or within 24 hours); it never closes anything |
| Find branches that can be deleted | `python3 scripts/branch_cleanup.py --delete merged` | Dry run categorizes every branch and lists unprotected ones of the selected kinds (`merged`, `closed`, `nopr`; the last two need `--older-than`, default 14d). `--apply` deletes them, writes a JSON log and prints a restore command per branch. No-PR branches need a notice first: `--notice --identity <text>` writes comment file(s) (`--notice-report` prints the table), and `--delete nopr --apply` needs `--notice-issue <N>` |
| Remove a PR from the merge queue before pushing to it | `gh api graphql -f id="$(gh pr view <PR> --json id --jq .id)" -f query='mutation($id: ID!) { dequeuePullRequest(input: {id: $id}) { mergeQueueEntry { state } } }'` | GitHub declines pushes to a queued PR's branch; this (or **Remove from queue** on the PR page) removes it and merges nothing. Push the restack, then queue the new head under [Restacks](../AGENTS.md#restacks) |
| Check a restacked PR | `python3 scripts/check_restack.py <approved head> <new head>` | Run from a checkout of current `origin/main`. For a PR approved while stacked, add `--approved-base <lower head at approval>`. Exit 0: the new head is the approved change replayed onto newer `main`, and the approval carries once CI passes at the new head; exit 1: review the printed diffs |
| Restack a PR whose only conflicts are in generated files, `references.bib`, `manual/sources.md`, `manual/sources/*.md`, `assumptions.md` or `reduction_witnesses_baseline.json` | `python3 scripts/restack_mechanical.py <PR> --approved-head <approved head>` | Dry run: refuses a head that is not the approved change, merges `origin/main` with the aggregate, bibliography, sources, assumptions and reduction-witness drivers, writes the aggregates as `mk_all` would and runs the restack check; refuses any other conflict. Add `--push` to publish the merge, which happens only if the check passes and the branch has not moved; once CI passes and review holds clear, use the printed PR/head with the [trusted queue helper](workflows/agent-operations.md#queue-approved-work-and-keep-its-approval) |

The full validation sequence is maintained in [AGENTS.md](../AGENTS.md#validation-sequence),
and cache behavior in [the cache guide](../scripts/cache/README.md). Commands above call
those same scripts; they do not define an independent validation policy.

## Verified command-line tools and differential tests

Non-default `[[lean_exe]]` targets in [`lakefile.toml`](../lakefile.toml) compile formalized
solvers, proof checkers and evaluators; build a binary first with `lake build <name>`.

| Tool or check | Command | Result and scope |
|---|---|---|
| Solve DIMACS CNF and emit LRAT | `lake exe cdcl [options] INPUT.cnf [PROOF.lrat]` | Runs the verified CDCL solver ([`scripts/Cdcl.lean`](../scripts/Cdcl.lean)); prints `s SATISFIABLE` with a model (exit `10`) or `s UNSATISFIABLE` and optional LRAT certificate (exit `20`) |
| Check a DIMACS CNF + LRAT refutation | `lake exe lrat_check FORMULA.cnf PROOF.lrat` | Runs `CNF.checkDIMACSLRAT` on text or binary LRAT ([`scripts/LratCheck.lean`](../scripts/LratCheck.lean)); prints `s VERIFIED UNSAT` (exit `0`) or `s REJECTED` (exit `1`) |
| Elaborate and kernel-check a VeriPB proof | `lake exe veripb_elab [--cnf] [--emit OUT.pbp] FORMULA PROOF` | Elaborates an augmented VeriPB proof and checks the resulting kernel proof ([`scripts/VeriPBElab.lean`](../scripts/VeriPBElab.lean)); exits `0` on `s VERIFIED`. Reads version 3.0, and of version 2.0 the subset RoundingSat writes: `f`, `p`/`pol`, `rup`, `ia`, `e`, `soli`, `del id`, `red` (with `begin`/`proofgoal`/`end`; an empty witness becomes `pbc`), `output`, `conclusion`; other 2.0 rules are rejected with their line (translate those with `veripb --elaborate`) |
| Encode or check subgraph isomorphism and clique | `lake exe pb_graph iso P.lad T.lad [PROOF.pbp]` | Prints the labelled OPB encoding, or checks a kernel VeriPB proof (`iso` or `clique`; [`scripts/PBGraph.lean`](../scripts/PBGraph.lean)) |
| Evaluate and simplify a `Cslib.SQL` query | `lake exe sql_eval [--simplify] [--join-size] [INPUT.json]` | Evaluates a JSON-encoded typed schema and query or expression (`--batch` for JSONL) through `Cslib.SQL` and `Cslib.Streaming.joinSize` ([`scripts/SqlEval.lean`](../scripts/SqlEval.lean)); emits deterministic JSON with exact bag multiplicities |
| Differential-test `Cslib.SQL` against SQLite | `python3 -B scripts/diff_test_sql.py --cases 300 --seed 42` | Compares `.lake/build/bin/sql_eval` (raw and `Query.simplify` outputs plus equijoin sizes) against in-memory `sqlite3` on curated edge cases and seeded random queries ([`scripts/diff_test_sql.py`](../scripts/diff_test_sql.py)) |
| Differential-test `cdcl` and `lrat_check` | `python3 -B scripts/diff_test_sat.py --random 60 --seed 42` | Runs `.lake/build/bin/cdcl` across structured and phase-transition 3-SAT families, checks every `SAT` model independently, feeds every `UNSAT` proof to `.lake/build/bin/lrat_check`, and checks corrupted-proof rejection ([`scripts/diff_test_sat.py`](../scripts/diff_test_sat.py)) |

## Search before adding an API

The following read-only searches use `rg` (ripgrep). If it is unavailable, use editor
workspace search. After dependencies are present, search all three libraries:

```bash
rg -n 'ComputableInPolyTime' CslibFrontier CslibFrontierTests .lake/packages/cslib/Cslib
rg -n 'iterate_spec|iterateWith_spec' CslibFrontier .lake/packages/cslib/Cslib
rg -n 'yourCandidateName' CslibFrontier .lake/packages/cslib/Cslib .lake/packages/mathlib/Mathlib
```

A hit gives a source location to inspect, not an interchangeable theorem. Read its full
statement and imports. If there are no hits, check spelling and namespace, related notions,
the [model routes](workflows/finding-results.md) and [upstream coordination](../CONTRIBUTING.md#upstreaming)
before declaring the API absent.

## Vocabulary

| Term | Meaning in the manual |
|---|---|
| Model | A specified syntax or state space, semantics and resource convention |
| Encoding | The representation of an input or output as a finite word; its length affects bounds |
| Plain computability | The public machine-existence/resource contract; tidy machine machinery stays inside proofs |
| Certificate | A Lean proof of a stated property, such as computation cost; it does not supply unrelated functional correctness |
| Program | Free syntax that can be interpreted with semantics and resource bounds; a PMF alone describes a distribution |
| Native realization | A theorem connecting a program or abstract model to the selected machine interface |
| Uniformity | A single effective construction or machine across inputs/sizes; separate per-size existence is weaker |
| Bridge | A proved translation between specified models, preserving the advertised semantics and charging its overhead |
| Contextual excerpt | Exact code from a linked complete client; imports, namespaces and preceding assumptions remain necessary |
| Validation | The checks actually run on a stated revision, with their scope and outcome |
| Independent review | Inspection by a non-author who did not design or implement the reviewed change |
| Snapshot evidence | A dated source or development observation; it does not automatically describe later revisions |

For the model-specific meaning of time, workspace, error, query cost, circuit size, advice,
adversary access and other resources, use the [model selection table](workflows/choosing-models.md)
and its linked reference chapters. Do not infer one resource convention from another's name.
