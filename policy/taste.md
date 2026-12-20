# Taste: what earns a place in the library

Part of [AGENTS.md](../AGENTS.md). Authors self-check here before review; reviewers use it to
answer "what should not exist?" and "what is the first real property?"
([Review cycle](../AGENTS.md#review-cycle)). Prefer fewer declarations and one way to say each thing.

## A result is something a reader could not have written down for free

Not results, and never listed under "Main results":

- **Unfoldings:** `rfl` / `Iff.rfl` against an exposed definition's body.
- **Restated library lemmas:** `simpa` wrappers around Mathlib/CSLib lemmas (`List.length_map`, `Fin.findSome?_eq_none_iff`, `Embedding.injective`).
- **Properties true by construction:** a predicate defined solely for the object just built.
- **Tests:** `decide` / `#guard` on toy instances.

Non-exposed public definitions legitimately provide `rfl` interface lemmas (`@[simp]`, `_apply`,
`_iff`, `enc_structure`), though still outside "Main results". Never add bare `rfl` restatements of
exposed defs/`abbrev`s with no `simp`-normal-form role. Label definition-only modules **definitions
only** in PR title and module docs.

## Prove the first real property with the definition

Every new construction or transcribed algorithm ships with a non-trivial property validating it
(signatures verify, padding aligns, simulator matches real view). Pair subtle boundaries with a
checked witness via library theorem, inline `private example`, or existing subsystem test
([CslibFrontierTests](build-and-files.md#what-belongs-in-cslibfrontiertests),
[statements.md](statements.md#new-statements-and-definitions)), never under "Main results".

## One name per fact

No negated/weakened companions (`¬ B ⊆ A` beside `A ⊂ B`; `⊆` beside `=`); no corollary grids
(`{subset, eq} × {classes} × {encodings}`); no eta-copies/re-exports; no arity series (`_six` →
`k`-ary); no trivial wrapper defs (`leafCount h := 2 ^ h`, `FixedBytes.take` for `Fin.take`).

## A declaration has a caller

Public declarations need a caller: another module, the issue's stated next step, a reader applying
the cited result, or expected interface of a public definition
([public surface](../CONTRIBUTING.md#public-surface-under-the-module-system)). A declaring file or
its test is **not** a caller (test-only results belong in module docs). Keep file-local steps
`private`; never land unconsumed certificates or speculative "layer 1" surface. Reference counts
are evidence, not the sole criterion: keep expected mathematical API public.

## Replace, do not accumulate

Migrate clients and delete superseded APIs in the same PR (except accepted
[deferrals](../AGENTS.md#improving-library-ergonomics) or upstream shims; #11759). Bridges between
parallel notions signal one should go ([Faithful headlines](../AGENTS.md#faithful-headlines) rule 4).
Never fork a Mathlib/CSLib/library API to avoid an import (`assert_not_exists`): parameterize,
generalize, or factor the shared module instead.

## Hypotheses are checked one at a time

- Check necessity and strength (`=` vs `≤`, domain scope) from the *statement*, classifying each
  hypothesis as: **dropped**, **derived** (except Lean junk-value guards like `HasFiniteVCDim C`
  with `1 ≤ vcDim C`; #10956), **needed to state**, or **kept** (counterexample to the *public
  statement* when dropped, not merely a helper's route; #9654, #9889, #10316, #10809, #11696, #11752).
- Strip unneeded headline hypotheses from corollaries.
- Prefer natural generality (`Type*`, `[RCLike K]`, `[CharP F 2]`, #10317–#10319; keep `AntitoneOn`
  and `ε`-bounds the proof already yields, #9654).
- No ignored proof args, dangling hypotheses, or auto-params (`:= by fun_prop`) on headline math
  hypotheses; bundle repeated sets into a `structure` or `variable` block.

## Check Lean junk values at boundaries

Check totalized defaults (`x / 0 = 0`, `sSup ∅ = 0`, `sInf ∅ = 0` on `ℕ`, off-support `0`,
`a - b = 0`, `Real.log 0 = 0`) and degenerate ranges (`α ≤ 0`, `ρ < 1`, `δ ≤ 0`, `k < 2`). Prefer
`ℝ≥0∞`, `ℕ∞`, `Option`, division-free predicates, or explicit domain hypotheses (#7841, #9816,
#9826, #9829, #9882–#9884, #10328). For `ℕ`-valued infima (`sInf`), return `ℕ∞` (`⨅`) unless
nonemptiness holds for all admitted inputs (including dual/transposed uses; #12134).

## Words match what is proved

"Exact", "complete", "native", "uniform", and "secure" describe what is proved, not intent. Never
present `noncomputable` defs as executable algorithms/runtimes (#9535). Keep module docstrings
timeless mathematics without PR/review chatter (`scripts/check_docs.py --pr-chatter`). Separate
source claims from Lean conclusions and cite verified pinned-source locators.

## A stated limitation is tracked

Prose limitations never satisfy [Faithful headlines](../AGENTS.md#faithful-headlines) rule 2. Every
unresolved gap (stand-in, missing efficiency certificate, unfinished-work premise, unremoved
superseded version—not a source's own hypothesis or deliberate query-only boundary) must:

- cite a tracking issue or baseline entry (`check_reduction_witnesses.py`, `check_security_premises.py`);
- surface the gap in its name (`ideal`, stand-in name, `…_of_…`) and opening docstring sentence;
- be removed if callerless with no planned consumer ([A declaration has a caller](#a-declaration-has-a-caller));
- be deleted when superseded ([Replace, do not accumulate](#replace-do-not-accumulate)).

## Small facts are shared

Share identities needed in a second file in a low-fan-out module; delete pass-through helpers after
migrations; parameterize mirrored branches once (`Bool`, direction, `wlog`) and factor shared
wiring/builders across modules.
