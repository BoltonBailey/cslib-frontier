# Contributing

Follow the mathematical, API and style conventions in CSLib's
[contribution guidelines](https://github.com/leanprover/cslib/blob/main/CONTRIBUTING.md) and
[code style](https://github.com/leanprover/cslib/blob/main/CODESTYLE.md), using the pinned copies
in `.lake/packages/cslib/` after fetching dependencies. [AGENTS.md](AGENTS.md) defines this
repository's workflow, file layout, proof, validation and review requirements. Upstream
submissions follow the target repository's current process.

For setup, start with [Get oriented and build](manual/workflows/getting-started.md). The
[guide](https://www.cslib.io/cslib-frontier/guide/) and
[examples by topic](manual/README.md#library-map) introduce the APIs before you change them.

| If you want to… | Start here |
|---|---|
| Open a PR or suggest a result (no agent required) | [Proposing and contributing work](#proposing-and-contributing-work) |
| Set up Lean and build a single module | [Get oriented and build](manual/workflows/getting-started.md) |
| Check statement, API, encoding, and proof standards | [Library quality standard](#library-quality-standard) · [policy/statements.md](policy/statements.md) · [policy/taste.md](policy/taste.md) |
| Understand review, CI checks, and AI disclosure | [AI assistance and review](#ai-assistance-and-review) · [policy/review.md](policy/review.md) |
| Update docs, manuals, or `ROADMAP.md` | [Documentation](#documentation) · [Maintaining the manuals](#maintaining-the-manuals) |
| Upstream a module to CSLib or Mathlib | [Upstreaming](#upstreaming) · [Coordination threads](#coordination-threads) |

## Proposing and contributing work

**Submitting through GitHub.** Open a pull request from your branch or fork. Explain the result,
why it matters and any limitations. A link to an existing explanation is fine. Say which AI
tools you used and how, if any. You can push a correction or reply in the conversation.
Reviewers handle CI evidence, independent review and the merge queue. You can use your usual
GitHub account without giving anyone access, installing an agent or filling out review forms.
See [what to expect from reviewers](review/rubrics/_conduct.md).

A suggestion can start with a result you would like to see and a source or example.
Agree on a substantial development before implementing it. An issue in this repository, written
with the [development template](.github/ISSUE_TEMPLATE/development.md), is one good way to
propose a new direction; a pull request can also start the discussion. There is no separate
roadmap repository. State the endpoint, cite its source, identify existing APIs and missing
dependencies, and propose a first independently useful milestone. If you write an issue on
someone else's behalf, for example from their short description, name them in its "Originated
by" field. [ROADMAP.md](ROADMAP.md) lists the accepted directions; an item there is not an
assignment or a claim that its prerequisites are complete.

If we ask whether an issue should stay open, a quick “still interested” from anyone is enough.
You have [at least a week to reply](policy/workflow.md#checking-interest-before-closing-issues).
If you miss the check-in, reply on the original thread and ask us to reopen it.

Small fixes and API improvements can go directly to a pull request. Use the existing issue or
PR to record ownership and handoffs; do not create duplicate task records. Prioritize fixes and
landing open PRs when review or integration is the bottleneck.

A new file's `Copyright` and `Authors:` lines name the originator(s) of the issue or proposal it
implements and the person whose agents did the implementation (the human, not a fleet or bot
account); the [file rules](AGENTS.md#file-rules) give the details. The originator is the person
named in the issue's "Originated by" field when present, and otherwise the issue's author. The
rule applies going forward: existing headers stay unless someone asks for a correction, and ports
keep their original authors.

Keep a pull request small enough to review as one mathematical or engineering change. Batch
related mechanical fixes when they share a contract and validation. Split at independently useful
boundaries. Include a checked client for a new API and instances showing that bundled hypotheses
can be met. Preserve the original authors and licenses when porting code. Cite mathematical
sources in module docstrings through [references.bib](references.bib), sorted by key.

Develop against representative clients and state the public contract: model or encodings,
mathematical behavior, and resource or security claim. Test automation on ordinary expressions,
alternative encodings, and important failure cases. Distinguish correctness, executability,
certified efficiency, and security in declaration docstrings.

For documentation-only changes, check links, claims against source, and Lean examples with the
imports shown. Record the scope of validation and review accurately.

Prepare the PR using the [writing guidance](AGENTS.md#writing-in-issues-and-prs) and
[template](.github/pull_request_template.md), adapting the explanation to the reader and change.
For concurrent edits, see [`leanagg` and other optional Git merge drivers](#optional-git-merge-drivers).

## Library quality standard

The bar is Mathlib's [style guidelines](https://leanprover-community.github.io/contribute/style.html)
and CSLib's [CODESTYLE](https://github.com/leanprover/cslib/blob/main/CODESTYLE.md), applied
uniformly to every area ([#587](https://github.com/cslib-community/cslib-frontier/issues/587)).
Mathlib's standard linter set already enforces the mechanical part; reviews enforce the rest:

1. **Reuse.** Use existing abstractions, in CSLib, Mathlib or this library, instead of parallel
   representations; formalize shared concepts once, at the level where they are general.
2. **Surface.** Public declarations are the intended API; helpers are `private`, and `@[expose]`
   marks only definitions whose bodies downstream proofs must unfold.
3. **Statements.** User-facing statements use mathematical notions and plain computability. Proof
   devices such as tidy machines stay inside proofs and the combinator layer that needs them.
   Names follow Mathlib's conventions.
4. **Automation as API.** Curate `simp`, `grind` and `fun_prop` sets so routine facts follow
   without unfolding; a fact that repeatedly needs plumbing signals a missing lemma or interface.
   Specifications are interfaces too: when callers re-derive the same frame or invariant after
   each call to a routine, state the frame in the routine's specification in a form they can
   apply, such as a `Finset` of written registers, or prove the invariant's transfer across the
   call once, as a corollary of that specification.
5. **Definitions and proofs.** Definitions are terms where possible. Proofs keep their logical
   progression visible: `simp only` mid-proof (a `simp` closed at once by `omega`, `linarith` or
   a similar finishing tactic counts as terminal), and no large terminal `simpa` hiding the
   argument. Keep them short: routine steps are closed by `simp`, `grind` or another tactic, also
   the library's own, rather than written out. Before review, look for a shorter route, existing
   facts and shorter tactics in each proof over 60 lines, which
   `python3 scripts/proof_lengths.py --base origin/main` lists
   ([what reviewers check](policy/review.md#review-record)). For proactive maintenance, rank
   existing large proofs in an area with
   `python3 scripts/proof_lengths.py --path CslibFrontier/<Area> --top 30`, run a read-only triage
   pass to separate substantial incidental length from essential or API-blocked length, and
   refactor only those long for bad reasons
   ([targeting long proofs](policy/workflow.md#targeting-long-proofs)); after a batch of
   improvement PRs lands, review recurring findings and repeated helpers to upstream shared
   combinators and harden front-door checks
   ([closing the loop](policy/workflow.md#closing-the-loop-post-mortems-and-front-door-hardening)).
   Do not copy a proof block into another proof. When a proof you add or change needs an
   argument that another proof makes, first look for an existing lemma in this library, CSLib,
   Mathlib or core. If there is none and a lemma would make both proofs clearer, state it once and
   use it in both, `private` if it is plumbing ([Placement and reuse](AGENTS.md#placement-and-reuse)
   covers proofs in different modules); otherwise leave them. Derive variants, such as a special
   case or the same result with another constant, from the general result instead of copying and
   editing its proof. Whether a shared lemma pays is judged on the code: repeated constructions,
   bounds and changes of variables usually do; a routine side goal of a few lines does only when
   the lemma states a fact a reader would look up by name, such as a round trip, and replaces a
   fragile `simpa` or a similar opaque step. A shared lemma pays when each call site can supply
   its hypotheses directly; one whose hypotheses restate most of what the copied block derives
   saves nothing.
6. **Placement.** No duplicates (check `scripts/parallel_defs.py --theorems` and neighbouring topic
   modules even for `private` helpers); put general helpers in small shared topic modules rather
   than application leaves ([Placement and reuse](policy/workflow.md#placement-and-reuse)); remove
   `private` helpers and imports left unused by the change
   ([review cleanup rule](policy/review.md#review-record)).
7. **Documentation.** Definitions and theorems are documented, citing sources; module docstrings
   list the actual public API; each area has a chapter in the guide.
8. **Tests.** Do not create a new 1-to-1 per-module test file under `CslibFrontierTests/` for
   ordinary mathematical or CS formalizations; see
   [What belongs in CslibFrontierTests](policy/build-and-files.md#what-belongs-in-cslibfrontiertests).
   Required checks stay required, such as
   [boundary witnesses](policy/statements.md#new-statements-and-definitions) (including a
   model-appropriate non-trivial witness for a new or changed admitted class bounding runtime,
   space or input length—input-reading when the class's intended model includes reading
   inputs—when the library has none), the layout equality of an
   [encoding migration](policy/statements.md#encodings-in-statements), and
   the nonvacuity/falsifiability test of an assumption—supplied via a library theorem or instance, an
   inline `private example`, or an existing subsystem test file. A structure that bundles bounds
   needs an instance, in a subsystem test only if the library has none. Keep permanent
   regression, metaprogramming, executable `decide`, encoding, `Axioms.lean`/reduced-axiom,
   `assumptions.md`-linked, and Operator's Manual client tests in `CslibFrontierTests/`; any other
   test is optional and has to earn its place. Delete a standalone witness-only example once
   downstream library theorems establish the *specific property* it checks (without removing
   uncovered negative, boundary-guard, or assumption falsification checks, or files linked by
   `assumptions.md` or the Operator's Manual). A test that stays must not be weakened.

For changed APIs and reuse refactors, authors and reviewers
[check the API through its callers](AGENTS.md#check-the-api-through-its-callers): inspect named
access, semantic matcher/range facts, shared operational definitions, representation bridges and
the intended public surface. Identify a representative caller that benefits, with evidence
proportional to the change; a successful build alone does not establish these design properties.

**Structures for domain objects and records**
([#4385](https://github.com/cslib-community/cslib-frontier/issues/4385)). Model domain objects,
problem instances, certificates, configurations, and multi-field algorithm contexts, states or
records as documented `structure`s with named, documented fields, and declare their field-tuple
encodings with `enc_structure` ([AGENTS.md](AGENTS.md#structures-for-domain-objects-and-records)).
A migration keeps the encoded words, with a checked equality; a left-grouped tuple needs nested
sub-records or `encOfEquiv` ([encoding rule 5](AGENTS.md#encodings-in-statements)).
Do not introduce tuple type synonyms such as
`abbrev HittingSetInstance := (List ℕ × List (List ℕ)) × ℕ` or bare-product problem sets such as
`Set (List (ℕ × ℕ) × ℕ × ℕ)` or `Set (Graph × ℕ)`. Named fields document the mathematical
components in `doc-gen4`, enable dot-notation, and eliminate positional projections before they
start, while `enc_structure` supplies the embedding and its `fun_prop` projection and constructor
certificates across degree, `ComputableInOWithOutput`, `ComputableInSpaceWithOutput` and `ComputableInPolyTime`. Keep
ordinary `Prod` (`×`) for generic binary combinators, Cartesian products and uncurried
multi-argument inputs such as an NP verifier `Instance × List Bool → Bool`.

**Named components instead of positional projections**
([#1764](https://github.com/cslib-community/cslib-frontier/issues/1764)). Public statements and
the bodies of public definitions do not reach into nested tuples with projection chains such as
`c.1.2` or `s.1.1.2`. A reader should not have to reconstruct the tuple layout. In order of
preference:

1. Bind the components by name: `fun ((d, x), c) => step d x c`, not
   `fun c => step c.1.1 c.1.2 c.2`.
2. Use `Function.uncurry`, `Prod.map` or composed projections, as the plain calculus rules
   already do.
3. Turn a recurring tuple context into a small `structure` with named fields.
4. If restructuring is too invasive, add named `abbrev` accessors such as
   `LocalIncidence.route`.

The rewritten form should stay definitionally equal to the old one, so that clients and automation
(`fun_prop`, `@[program_certificate]`) keep working. Single projections (`p.1`) and
destructuring inside proofs (`obtain ⟨⟨d, x⟩, c⟩ := s`) are fine. "Composed projections" means
point-free composition such as `Prod.fst ∘ Prod.snd`; respelling `p.2.1` as `Prod.fst (Prod.snd p)`
or naming a tail with `let rest := p.2` does not name anything.

Two places keep projections, as standing exceptions:

- **Conclusions that automation looks up by head.** Destructuring turns the function into a
  `match` auxiliary, so `@[program_certificate]` and efficiency-key lookups no longer find the
  certificate. Keep the projection form there.
- **Section `variable` hypotheses in `module` files.** On the current toolchain a destructuring
  lambda in a section `variable` of a `public section` elaborates to `sorry`, with only a warning
  ([#1764](https://github.com/cslib-community/cslib-frontier/issues/1764)). Use projections there,
  or bind the hypothesis in the theorem's own signature.

`scripts/frontier_lint.py projections` checks depth-≥2 chains (dotted, nested `.fst`/`.snd`, or
`let`-aliased) in public statements and definition bodies from compiled `.olean`s, exempting proofs,
point-free compositions, named accessors, and the two exceptions above. CI enforces the
`scripts/projection_chains_baseline.json` ratchet on changed modules (new modules start at 0;
removing chains needs no baseline edit). Use `--list PREFIX` to inspect remaining chains in an area.

**Readable encodings** ([#1656](https://github.com/cslib-community/cslib-frontier/issues/1656)).
An encoding is part of what a statement claims, so statements show it; they should not make the
reader parse the same nested encoding again and again. Name a compound encoding that recurs in a
module's statements with a documented, reducible `abbrev`, give domain encodings their own names,
declare field-tuple structure encodings with `enc_structure`, and keep unary versus binary,
representations and framing visible in the name or its docstring. For example, the query-machine
certificates take
`ComputableInSpaceWithOutput M.next (encStateRead encS) encS fun p => (encStateRead encS p).length`
rather than restating `encProd encS (encOption encBool)` twice; `encStateRead` is documented as a
state paired with the bit read, with the state framed. Because the name is reducible, the
statement is definitionally unchanged, and `enc_len`, `fun_prop` and the combinators' simp lemmas
see through it; syntactic tools such as `omega` do not. New and changed statements follow the
exact rules in [AGENTS.md](AGENTS.md#encodings-in-statements); the encoding-readability lint
checks the repetition rule and rejects compound-encoding `local notation`s.

To sweep an area, `python3 scripts/check_encoding_readability.py --list CslibFrontier/Logics` lists
its repeated compound encodings with their declarations, ignoring the baseline, and the local
notations that abbreviate a compound encoding. A sweep must leave every statement unchanged:
compare each changed public declaration's type with its type on `main`, either after
`Lean.Meta.deltaExpand` of the new names and of the reducible type synonyms they mention, or with
`isDefEq` at reducible transparency. Expanding only the new names is not enough: a coercion's type
argument can read `CNF V` on one side and `List (List (V × Bool))` on the other.

Improving an interface never weakens the mathematics: keep the models, encodings, independent
resource bounds and nonvacuity of the results it touches.

**Security premises** ([#5293](https://github.com/cslib-community/cslib-frontier/issues/5293)).
A security theorem assumes nothing about an object that its proof constructs, from the adversary
or not ([policy/statements.md](policy/statements.md#security-theorems)). After a build,
`python3 scripts/check_security_premises.py` performs an advisory scan over elaborated public
Crypto statements in `.olean`s for suspicious premises (`Negligible`, advantage bounds, `IsPPT…`,
admissibility, indistinguishability, post-adversary `∃`, or caller-supplied realizations) on
constructed Crypto programs, comparing against `scripts/security_premises_baseline.json` (see the
script's docstring for `--list`, `--base`, `--update-baseline`, and JSON flags). A baseline entry
is a tracking note, not a clearance, and a clean scan supplements review rather than certifying
soundness or source faithfulness.

**Reduction witnesses** ([#5293](https://github.com/cslib-community/cslib-frontier/issues/5293)).
Each explicit reduction has an efficiency witness (`IsPPT…`, `IsOraclePPT…`, `ComputableIn…`, or a
certified wrapping program; [policy/statements.md](policy/statements.md#security-theorems)). After
a build, `python3 scripts/check_reduction_witnesses.py` enforces
`scripts/reduction_witnesses_baseline.json` on changed PR modules (and reports in `Daily lint`).
When a reduction gains a witness, drop its stale baseline entry with `--update-baseline` in the
same PR; when introducing a reduction, prove its efficiency certificate rather than adding a `gap`.
See the script's docstring for `gap`, `exempt`, and `via_certified_program` fields and CLI options.
Baseline entries are tracking notes, not clearances — do not open PRs solely to reclassify entries,
and rely on review to verify inline reductions and witness assumptions.

**Named assumptions** ([#5578](https://github.com/cslib-community/cslib-frontier/issues/5578)).
Every named assumption taken by a Crypto theorem belongs in the
[assumptions inventory](manual/programs-crypto-and-probability/assumptions.md) as *standard*
(citing a verified source locator and naming deviations), *novel* (stating "novel to this library"
and relation to standard assumptions), or *vocabulary* (generic parameterized notion;
[policy/statements.md](policy/statements.md#security-theorems)). After a build,
`python3 scripts/check_hardness_assumptions.py` audits the whole library across PRs and merge
groups against the inventory and the strictly shrinking
`scripts/hardness_assumptions_baseline.json` (checking citations, nonvacuity tests, `"not verified"`
locators, and novel-assumption framing; see the script's docstring for CLI options). A row drops
`"locator not verified"` only in a PR recording a reviewer-confirmed source check. Review still
verifies source match and inline or indirect assumptions outside the syntactic scan (listed in full
on the [assumptions inventory](manual/programs-crypto-and-probability/assumptions.md), #5578
finding 9).

### Algorithms are programs

Probabilistic algorithms, such as key generation, signing, provers, verifiers, simulators,
extractors, samplers and reductions, are `ProbComp` or `OracleComp` programs. `PMF` is reserved
for their semantics, `OracleComp.evalWith` and its instances such as `ProbComp.eval`, and for
genuinely semantic objects: ideal distributions, the laws of games and the distributions compared
in a statistical argument. A program can be run against different oracles, budgeted, realized by a
machine and substituted into a reduction. A `PMF`-valued algorithm can do none of these, and
needs a separate hypothesis that some program realizes it. Exact theorems stay exact, as
statements about `evalWith`; see `CslibFrontier/Languages/Probabilistic/Semantics.lean`.

Programs over the memory oracle (`Memory.Prog`) state a specification as a `Memory.FramedTriple`
(`CslibFrontier/DataStructure/Memory/TripleFrame.lean`): admissible operations, a cost bound, a
modifies-set and a postcondition; `CslibFrontierTests/DataStructure/Memory/TripleFrame.lean`
checks standalone examples. A program certified for `realize` conjoins its realization safety
predicate with the triple, as the copy loop in the module docstring of
`CslibFrontier/Computability/WordRAM/Realization/FramedLoop.lean` does with `iterationSafe`. Both
forms are proved with the loop, call and bridge rules and the `framed_triple` driver of that
module. Older files state the same facts as separate conjuncts and prove loop bodies by rewriting
`ValidHistory`, `clientState` and `memoryCost` through each bind; new code should not copy that
pattern.

### Public surface under the module system

Under an ordinary `import`, importers rebuild only when a module's exported `.olean` changes. That
file holds public statements, exposed bodies, attributes of public declarations, and the axioms
each public declaration depends on. Editing docstrings, private declarations, proofs or
non-exposed bodies leaves it unchanged, with two exceptions: a proof edit that changes that axiom
set, and a body that the module itself rewrites with `simp [f]` or `rw [f]`. That rewrite
generates the equation lemma `f.eq_1`, whose statement is the body, and stores it in the exported
file even when `f` is private (Lean v4.36; `unfold f`, `dsimp only [f]` and `rfl` did not in our
tests, [#4243](https://github.com/cslib-community/cslib-frontier/issues/4243)). `import all` also
loads private information, so such edits do reach its clients.

A public API is usable when a `module` client with ordinary imports of it can perform the intended
operations through exposed bodies or public equations. A library module that does so is the
preferred evidence, and then no test client is needed. A test client such as
[QuantumOracleModule.lean](CslibFrontierTests/QuantumOracleModule.lean) is for an API that no library
module uses yet and whose access is in doubt.
A client without `module`, or using `import all` for that API, has broader access and cannot
establish usability for ordinary clients. Intentional internal, metaprogramming and axiom tests
keep their documented access.

- **What is a helper.** A helper is proof plumbing: a step meaningful only inside one proof, or a
  fact about a module-local construction, encoding or intermediate quantity. Helpers are `private`
  by default. Keep `@[expose]` for bodies that downstream proofs unfold.
- **What `@[expose]` reaches.** A section-level `@[expose]` affects only the section's `def`-kind
  declarations and derived instances. Theorems, structures and inductives ignore it, and
  abbreviations and non-Prop instances are exposed without it. A header over a section with
  nothing to expose only suggests that bodies are exported; `check_changed_files.py` rejects one in
  a changed file, so write `public section`. When a public proof needs a body that is not exposed,
  Lean may report `Expected a definition with an exposed body`, or only an indirect failure:
  `omega`, `decide` or a projection that cannot see through the definition in a client, or the
  definition's own `@[simps]` lemmas rejected as not `rfl`. Expose that definition, or state the
  lemma the client needs.
- **What stays public, even if nothing outside the module uses it yet.** Facts stated only in terms
  of public definitions that a user of those definitions would expect: characterizations (`_iff`),
  bounds, monotonicity and closure properties, simp and extensionality equations, invariance
  lemmas, and named results from the literature. Move general mathematics (lists, finsets,
  probability, bit strings) to `CslibFrontier/Foundations` instead of making it private. Reference
  counts are evidence about current use, not the criterion; privatize by intent.
- **Reuse before re-proving.** If a fact you need already exists as a private declaration, make it
  public, moving it to its natural home if needed, instead of proving it again. Reviewers treat a
  re-proof of an existing private fact as a finding.
- A private `@[fun_prop]` theorem still exports its rule, and `fun_prop` then fails in importers.
  Write `attribute [local fun_prop] helper` instead. Private `simp` lemmas, Aesop rules and
  instances stay local.
- Ordinary imports cannot name private declarations. When privatizing, update the tests and
  results inventory entries that name them in the same PR, or give a companion module
  `import all`.
- **Before reaching for `import all`.** Prefer a public lemma, such as an equation lemma for an
  unexposed definition, or `@[expose]` on the one definition whose body importers unfold. An
  exposed body is interface, so editing it rebuilds every importer; through `import all`, private
  and body edits rebuild only that client. Each remaining `import all` states its reason in one
  sentence, in the importer's module docstring or a comment beside the import, naming the private
  lemmas or unexposed bodies it reads.
- For an audit, `python3 scripts/audit_queries.py references PREFIX` lists where each declaration
  under a source path is referenced, and `duplicates` lists declarations with alpha-equivalent
  statements in different modules. Uses through `rfl`, `decide`, simp sets or instances leave no
  reference, and a declaration nobody references may still be wanted API: privatize by intent
  (#926), not because the helper lists it. It is an on-demand helper, never run in CI.

Tidy computability (`ComputableTidily…`, `ComputesTidily…`, `IsTidy…`) may appear anywhere inside
proofs, through `.tidy`, `.of_tidy`, a proof-local `attribute [local fun_prop] … in` or a tidy
`have`. It never appears in a public statement: a theorem's type, or a definition's type, exposed
body or fields. Only the raw machine constructions in `scripts/tidy_allowlist.txt` are exempt.
CI enforces this with `scripts/check_tidy_surface.py`. The existing tidy statements, which #862 is
removing, are counted per module in `scripts/tidy_surface_baseline.json`, and CI fails when a
module's count differs from its entry. When you remove some, lower the baseline in the same PR
with `python3 scripts/check_tidy_surface.py --update`, so that they cannot come back. Until your
PR lands, any other merge that removes tidy statements makes your baseline stale: rebase and
rerun `--update`.

## AI assistance and review

The same standards apply to human and AI-assisted work. Check your contribution and address
substantive findings. Maintainers decide scope. Agents perform the required independent review
under the [review policy](policy/review.md). An agent review never counts as human approval.

Use the [validation sequence](AGENTS.md#validation-sequence) for the project gates and
when focused local checks or hosted CI supply the required evidence. `scripts/build.sh` and
`scripts/check.sh` attempt cache restoration automatically. Bootstrap cold checkouts before MCP
elaboration with `scripts/cache/ensure.sh`; retry for missing outputs or changed dependencies,
not merely a new commit with warm artifacts. See the
[cache guide](scripts/cache/README.md#automatic-restoration) for actual retries and opt-out.

For ordinary edits, use editor/MCP diagnostics or a targeted
`scripts/build.sh <modules and representative clients> --wfail --iofail`. At a local checkpoint,
use `scripts/check.sh --focused` to keep affected clients and defer the unedited global axiom
leaf to CI. See [local checks](manual/workflows/contributing.md#choose-a-local-check) for
preflight and advisory coverage. Status 3 means quick mode cannot plan the
change: run the relevant focused checks and use hosted CI for full validation. Run a full local
`scripts/check.sh` only when explicitly requested or hosted coverage is unavailable; do not
repeat it after successful CI covering the final revision. The restored-source audit belongs to
the validation helpers and recovers missing warning/info logs; ordinary builds still reuse caches.

The test suite audits the axiom dependencies of every declaration stored in imported `CslibFrontier`
modules. Named `#print axioms` checks are added only for results meant to depend on fewer axioms
than the standard `propext`, `Classical.choice` and `Quot.sound`, such as choice-free results. The
audit trusts the compiled Lean artifacts and permits `Classical.choice`; it does not certify
efficient computation or agreement with a textbook statement.

For concurrent local validation, choose a thread budget for the shared host, for example
`LEAN_NUM_THREADS=2 scripts/check.sh`. Lean's
[thread-pool setting](https://lean-lang.org/doc/reference/latest/IO/Tasks-and-Threads/)
defaults to the number of logical processors and is not a hard process or memory cap; check the
observed concurrency and memory use. Together, concurrent builds can also exhaust the host's
file-handle table, so bound the number of builds as well as their threads; see
[the troubleshooting chapter](manual/workflows/troubleshooting.md#diagnose-too-many-open-files-in-system).
Keep mutable build outputs separate between worktrees with
`scripts/worktree.sh create <branch> [dir_name]` (pass `--source-only` to skip copying
`.lake/build`; see the [cache guide](scripts/cache/README.md#automatic-restoration)). The helper
hard-links package sources by default, copies root and dependency build caches independently,
isolates dependency `.git` pointers, dereferences escaping symlinks, and runs
`scripts/cache/ensure.sh` before the first build. It never points a worktree at the primary
checkout. Do not edit shared package sources (use `--copy-cslib` or `--copy-packages` when
dependencies must change), and use a fresh worktree if an older one shared dependency caches.

CI runs the full check suite listed in
[policy/build-and-files.md](policy/build-and-files.md#validation-sequence). Key scripts you can
also run locally (see each script's docstring for options):

- `python3 scripts/check_hygiene.py`: audits `-- upstream:` markers, forbidden tokens, `set_option`
  justifications, `references.bib` order/citations, `ROADMAP.md` format, `AGENTS.md` size caps,
  and non-terminal bare `simp` (`--no-check-simp` skips the heuristic locally).
- `python3 scripts/check_changed_files.py`: verifies names in `"Main …"` docstring sections,
  non-trivial new tests, and non-empty `@[expose]` sections (`--source-only` skips `.olean` checks).
- `python3 scripts/check_encoding_readability.py` ([#1656](https://github.com/cslib-community/cslib-frontier/issues/1656)):
  enforces the repeated-compound-encoding ratchet and forbids compound-encoding `local notation`s on
  changed PR modules.
- `python3 scripts/check_timem.py` ([#7636](https://github.com/cslib-community/cslib-frontier/issues/7636),
  [#6301](https://github.com/cslib-community/cslib-frontier/issues/6301)): unconditionally forbids
  `TimeM`, `✓`, `time_simps`, `time_spec`, and `Cslib.Algorithms.Lean.MergeSort.MergeSort`
  ([policy/statements.md](policy/statements.md#running-time-claims)).
- `python3 scripts/parallel_defs.py` (and `--theorems`): advisory PR notice detecting parallel
  public definitions and alpha-equivalent theorem statements across the library and dependencies;
  reviewers resolve relevant candidates before approval ([AGENTS.md](AGENTS.md#review-cycle)).
- `python3 scripts/proof_copies.py` ([#3725](https://github.com/cslib-community/cslib-frontier/issues/3725)):
  advisory source-only notice flagging repeated ≥4-line tactic blocks; extract a shared lemma when
  it clarifies both proofs, not to drive down a count.

Coordinate with a run's owner before rescheduling it, preserve completed artifacts, and record
an interrupted run as incomplete. Full validation must cover the final source revision as
specified in [AGENTS.md](AGENTS.md#validation-sequence); a successful hosted run counts, and
required merge-group checks still apply.

Reviewers record the checked revision, scope, evidence and any unresolved limitations once
in the PR. Link the hosted checks and relevant discussion. For work without a PR, record
validation in the commit. Keep the [verdict](policy/review.md#verdicts-claims-and-holds) concise.
For descriptions with Lean declaration names, `python3 scripts/check_pr_names.py --pr N` can
catch backticked names absent from the PR head. CI posts the same advisory notice; fix relevant
findings without requiring a duplicate local run.

## Optional Git merge drivers

Git can report a conflict when two branches add independent entries in the same place. To merge
them locally, run the commands you need once per clone from the repository root.
[`.gitattributes`](.gitattributes) maps files to drivers. GitHub and unconfigured clones use text merges.

```bash
git config merge.bibkeys.driver 'python3 scripts/resolve_bib_conflict.py --driver %O %A %B'
git config merge.sourcesmd.driver 'python3 scripts/resolve_sources_conflict.py --driver %O %A %B'
git config merge.leanagg.driver 'python3 scripts/resolve_aggregate_conflict.py %O %A %B'
git config merge.assumptionsmd.driver 'python3 scripts/resolve_assumptions_conflict.py --driver %O %A %B'
git config merge.witnessesjson.driver 'python3 scripts/resolve_witnesses_conflict.py --driver %O %A %B'
```

- `bibkeys` merges [references.bib](references.bib) by key and rejects conflicting changes to an
  entry. For [manual/sources.md](manual/sources.md) and `manual/sources/*.md`, `sourcesmd` also
  merges each entry's lines three ways, accepting edits to different lines.
- `CslibFrontier/`, `CslibFrontierResults/`, and `CslibFrontierTests/` are all built via Lake
  `.submodules` globs (`lakefile.toml`, #13909), so no checked-in root import aggregator exists.
  (The optional `leanagg` driver remains available for restacking pre-#13909 branches.)
- `assumptionsmd` and `witnessesjson` merge the
  [assumptions inventory](manual/programs-crypto-and-probability/assumptions.md) and
  [reduction-witness baseline](scripts/reduction_witnesses_baseline.json) entry by entry.
  Both accept independent additions, edits and deletions and reject conflicts or malformed data.

## Documentation

[references.bib](references.bib) is the canonical bibliography. Entries may also go in a `bib/<name>.bib`
file, which avoids conflicts between concurrent PRs; keys must be unique across all of them. Run
`python3 scripts/check_bib_sources.py --check` to validate fields and identifiers and cross-check
the [manual bibliography](manual/sources.md). Use `--report` for an alignment summary or
`--export-json FILE` for the unified index. Keep one sentence per line in `manual/sources.md` and
`manual/sources/*.md` with `python3 scripts/sources_format.py --write`. `scripts/check_operator_manual.py` reports
formatting violations.

Keep each fact in one maintained location. The README explains the purpose and points to useful
entry points; module docstrings explain the mathematics and API; checked Lean examples show usage.
ROADMAP lists accepted directions only: `ROADMAP.md` holds the programs and an index, and each area
has its own file under `roadmap/`, so that changes in different areas do not conflict.
Each entry states one direction's scope in a few sentences, one sentence per line, with its issue
linked inline as `[#N](https://github.com/cslib-community/cslib-frontier/issues/N)`.
Status and progress live on issues and PRs, so a PR edits ROADMAP only when it opens or closes a
direction, and a direction leaves ROADMAP only when it is completed or deliberately dropped.
`scripts/check_hygiene.py` rejects link reference definitions, nested bullets and entries over 600
characters of Markdown (a link counts as its text): definitions appended to the end of the file and
growing progress notes conflicted between PRs in the merge queue.
[Upstreaming](#upstreaming) lists live coordination threads, while source markers record module
status and module docstrings record provenance.
Batch measurements and validation/review evidence belong in commit or PR descriptions.
Link to these sources instead of repeating them in new guides. Add a separate document only when
it provides useful explanation that does not already have a suitable home.

The [Operator's Manual](manual/README.md) is the substantial codebase reference for human and
agent contributors: installation, first use, tactics, models and resource conventions, design
and proof patterns, development procedures and troubleshooting. The short
[Agent Operator's Manual](manual/AGENT_OPERATORS.md) explains to humans how to direct agents,
choose roles, assign work and judge review and handoffs. The Operator's Manual's tutorial layer
includes the guide (`guide/`): a chapter per area, written as a newcomer
should meet it, with checked Lean examples whose names link to the API documentation.
When a chapter needs proof plumbing or a missing lemma, improve the library rather than
documenting around it.

The [build instructions](manual/BUILD.md#build-the-api-reference) explain how to generate API
documentation using [doc-gen4](https://github.com/leanprover/doc-gen4) and how to build the guide
with [Verso](https://github.com/leanprover/verso). Their separate `docbuild` and `guide` projects share
the library's toolchain and dependency checkouts, and `docbuild` its bibliography. After changing
library dependencies, run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d docbuild update cslib-frontier`
and the same with `-d guide`. When changing the Lean toolchain, also update the doc-gen4 tag in
`docbuild/lakefile.toml` and the Verso tag in `guide/lakefile.toml`, both named after the Lean
version, and run `MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d docbuild update doc-gen4` and
`MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d guide update verso`. Commit the refreshed lockfiles and
run the documentation checks and builds.

### Maintaining the manuals

The manuals' pages fall into three groups.

- **Registries** are kept current: the
  [assumptions inventory](manual/programs-crypto-and-probability/assumptions.md), checked by
  `scripts/check_hardness_assumptions.py`; the
  [bibliography and pinned revisions](manual/sources.md); and the
  [results inventory](results/README.md). A PR that changes a fact a registry records updates
  the registry in the same change.
- **Procedure pages** are updated only when a procedure or role changes: `manual/workflows/` and
  `README.md`, `canonical-spines.md`, `BUILD.md`, `COMMANDS.md`, `MAINTAINING.md` and
  `AGENT_OPERATORS.md` in `manual/` (`canonical-spines.md` is a non-exhaustive starting-point index
  whose linked Lean files and docstrings remain authoritative if they move ahead).
  A PR that changes a build or validation command, a development or review procedure, or an agent
  role, delegation or handoff rule updates the page that describes it in the same change.
- **Reference chapters** are frozen: `manual/index.md`, `manual/model-map.md` and every other page
  of `manual/design-and-assurance/`, `manual/machines-and-classes/`,
  `manual/circuits-logic-and-other-models/`, `manual/programs-crypto-and-probability/` and
  `manual/algorithms-and-memory/`. PRs do not update or review them and nobody keeps them current;
  the Lean source, its docstrings and the API documentation are authoritative. `manual/history/`
  is a dated record.

A change explains itself in the docstring's mapping from statement to source and in the PR
description ([policy/statements.md](policy/statements.md),
[policy/workflow.md](policy/workflow.md#writing-in-issues-and-prs)), not in the manual.

Write a procedure so that a human with basic Lean, editor and terminal skills can follow it
without agent tools or prior conversation: state its prerequisites and starting point, give the
commands or code with their context, describe the expected result, and explain how to check it
and recover from likely failures. Keep the Agent Operator's Manual short and directed at the
person driving the agents; put participant procedures in the Operator's Manual. Review of a
changed procedure page follows it from its documented starting point.

Keep executable Lean examples in `CslibFrontierTests/` or the checked Verso guide and link their
complete source, including imports and local context. Use checked excerpts rather than a second
independently maintained copy. Check new or changed examples with Lean; source comparison alone
does not establish that an example elaborates. The live checker and its controls are required
in CI and in both full and quick `scripts/check.sh` runs. For documentation-only validation, run
`python3 scripts/check_operator_manual.py` and `python3 scripts/test_operator_manual.py`
directly; they use only Python and need no generated data or publishing tools. The checker does
not check a frozen chapter's links to Lean source or to maintained pages, so no edit elsewhere
forces a change to one. See the manual's build instructions for PDF generation; inspect rendered
pages when changing the converter or layout. The **Operator's Manual PDFs** workflow builds both
books for pull requests that change the manual or its scripts.
Generated LaTeX, PDFs and research exports stay untracked; retain their scripts and
maintained source inputs. Keep historical measurements and transcript evidence explicitly dated;
do not present their frozen counts as current library state.

## Upstreaming

```bash
python3 scripts/upstream.py CslibFrontier.Computability.DecisionTree.Basic --cslib ../cslib --dry-run
```

This previews copying a module to its mirrored CSLib path, rewriting imports, and removing the
upstream marker. Omit `--dry-run` to prepare the worktree and regenerate its root imports.
The script writes whole new files and refuses to overwrite an existing destination; integrate
additions to existing files and alternative destinations manually.
Validate there according to CSLib's current instructions before opening a PR. Record its number
and head SHA in the module's `-- upstream:` marker.

Coordinate cross-cutting abstractions with CSLib before proposing them upstream. Follow
[AGENTS.md](AGENTS.md#staying-current-with-upstream) for pin updates, synchronization checks,
and replacing superseded local files with deprecated shims.

Upstream status is recorded in source. Each module's `-- upstream:` marker gives its status, PR
number, copied revision and, when it is not the mirrored CSLib path, its destination; markers can
also introduce copied blocks. `-- vendored:` comments record local adaptations of copies, and
module docstrings and [NOTICE](NOTICE) record provenance and credit. `lakefile.toml`,
`lake-manifest.json` and `lean-toolchain` pin versions. `python3 scripts/upstream_sync.py --offline`
lists copies; without `--offline` it compares recorded revisions and the base pin with upstream
(head revisions only, not source equality).

### Coordination threads

These are pointers to upstream discussions that affect local work, not a record of live PR status;
check the thread before starting or submitting overlapping work. Add a line when a thread starts to
affect local work and remove it when it no longer does; keep details in the linked thread or the
module docstring. A destination named in a `candidate` marker is a proposal for upstream review,
not a decision.

* **Machine calculus (Christian Reitwiessner).** The calculus copies
  [`crei/tidy-universal`](https://github.com/crei/cslib/tree/crei/tidy-universal),
  [#1111](https://github.com/leanprover/cslib/pull/1111) and
  [#1138](https://github.com/leanprover/cslib/pull/1138); the branch's `IterateWhile` supersedes
  [#1112](https://github.com/leanprover/cslib/pull/1112). Shared encodings are coordinated in
  [#611](https://github.com/leanprover/cslib/issues/611) and
  [#590](https://github.com/leanprover/cslib/issues/590) (`TapeEncodable`). Markers at
  `@9cce4cc7` name an unpublished later revision of the branch, so `upstream_sync.py` reports them
  as moved until it is published.
* **Complexity classes.** [#767](https://github.com/leanprover/cslib/pull/767) proposes
  language-indexed `DTIME`/`DSPACE`. Check it before adding space-to-time inclusions or overlapping
  classes; once it lands, derive the local encoded-instance `DSPACE`, `L`, `DTIME` and `EXP` from
  it (see `Classes/Space`).
* **Probability and security games.** Local copies of
  [#1129](https://github.com/leanprover/cslib/pull/1129),
  [#1062](https://github.com/leanprover/cslib/pull/1062),
  [#1069](https://github.com/leanprover/cslib/pull/1069),
  [#1070](https://github.com/leanprover/cslib/pull/1070) and
  [#1072](https://github.com/leanprover/cslib/pull/1072). Coordinate `PFunctor.FreeM` with
  [#1086](https://github.com/leanprover/cslib/pull/1086)–[#1089](https://github.com/leanprover/cslib/pull/1089),
  the arbitrary-type metric with [#1065](https://github.com/leanprover/cslib/pull/1065), and
  `Crypto/Primitives/PRG/Game` with [#1071](https://github.com/leanprover/cslib/pull/1071).
* **Decision trees.** Align `Computability/DecisionTree` with
  [#925](https://github.com/leanprover/cslib/pull/925), and coordinate its certificate follow-up
  `D ≤ C₀ C₁`.
* **Word RAM and algorithm models.** `Computability/WordRAM` adapts Erik Demaine's
  [lean-trominoes](https://github.com/edemaine/lean-trominoes); coordinate submission and
  attribution with him. Before submitting WordRAM, GenericRAM or `DataStructure/StateTransition`,
  coordinate with Shreyas Srinivas's [#685](https://github.com/leanprover/cslib/pull/685) and his
  Algolean register models, and with the merged [#401](https://github.com/leanprover/cslib/pull/401).
* **PAC learning.** `PACLearning/Realizable` is an unchanged copy of
  [#858](https://github.com/leanprover/cslib/pull/858).
  `PACLearning/VCDimension` uses the extended VC dimension `evcDim` from
  [#966](https://github.com/leanprover/cslib/pull/966). When the pin adopts it, remove the local
  definition and order lemmas, use the upstream finite-dimension bridge, and migrate the natural
  sample-complexity and dimension arguments in `FiniteClass`, `VCUpperBound`,
  `AgnosticFiniteClass`, `AgnosticVC` and `GrowthFunction`. `PACLearning/SampleComplexityLower*`
  vendors the EHKV `Ω(d/ε)` lower bound from
  [`feat/pac-learning-ehkv-headline`](https://github.com/SamuelSchlesinger/cslib/tree/feat/pac-learning-ehkv-headline);
  submit or update it through that branch, not as a competing copy, and reconcile `VCLowerBound`
  and `FundamentalTheorem` with its names before submitting them.
* **Tree decompositions.** Upstream `SimpleGraph/TreeDecomposition` through Justin Lai's
  [mathlib4#38334](https://github.com/leanprover-community/mathlib4/pull/38334),
  [#39939](https://github.com/leanprover-community/mathlib4/pull/39939) and
  [#39864](https://github.com/leanprover-community/mathlib4/pull/39864), not as a competing
  candidate; the module docstring records the differences. Renaming to match the unmerged PRs is
  not required.
* **Oracle codes.** Upstream `Foundations/Computability/{RecursiveInCode,RecursiveInEvalnPrimrec,KleenePost,KleenePostJump}` by reconciling with
  [mathlib4#38973](https://github.com/leanprover-community/mathlib4/pull/38973) (oracle codes, a
  relativized `evaln` and the jump), not by competing with it; the module docstring records the
  design differences. The prefix-based `evaln`, the use principle and `KleenePost` / `KleenePostJump`
  are what that PR lacks.
* **Withdrawn submissions.** The redos of
  [#1099](https://github.com/leanprover/cslib/pull/1099)–[#1101](https://github.com/leanprover/cslib/pull/1101)
  (`Circuit/Boolean/{PPoly,MachineSimulation,PolynomialTime}`) should answer the review requests
  for abstract word encodings and textbook sources. The review of
  [#874](https://github.com/leanprover/cslib/pull/874) (series #869, #871–#875) asked for
  composition above the configuration level; `TransformsTapes`-style specifications are the local
  answer.

Earlier coordination notes, placement suggestions and the pre-release deprecation list are in
[`UPSTREAM.md` at its retirement](https://github.com/cslib-community/cslib-frontier/blob/0bbbdafaf2d44d77661d080b1edec5daac176cab/UPSTREAM.md).
