/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GGM.Security
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete double-hybrid bounds for the GGM PRF

Quantitative finite-resource bounds for the GGM tree construction
(`CslibFrontier.Crypto.Computational.GGM.eval`), building on
`CslibFrontier.Crypto.Computational.GGM.Hybrid` and
`CslibFrontier.Crypto.Computational.GGM.Reduction`:

* **Unconditional `n * q` double-hybrid inequality** (`GGM.advantage_le_doubleHybrid`): for every
  `q`-query adversary, GGM PRF distinguishing advantage is bounded by the `(depth, split)` sum over
  `Finset.range n × Finset.range q` of single-challenge PRG advantages of
  `GGM.spliceDistinguisher` (no runtime or `#5285` description-size assumption; compare
  `GGM.reduction_advantage` for the uniform `(dyadicSize n * dyadicSize (count n))`-factor single
  reduction and `PseudorandomGenerator.ggm` for the uniform strict-PPT asymptotic theorem). Each
  `spliceDistinguisher generator adversary depth split count` truncates `count - split - 1` at
  `0` when `split ≥ count` and fixes `(depth, split, count)` in the machine without claiming a
  uniform `IsPPTOn` certificate across coordinates.

## Main definitions

* `Cslib.Crypto.GGM.spliceDistinguisher`: fixed-`(depth, split, count)` hybrid distinguisher.

## Main results

* `Cslib.Crypto.GGM.isPPT_spliceDistinguisher`: strict PPT certificate for each fixed-coordinate
  hybrid distinguisher.
* `Cslib.Crypto.GGM.advantage_le_doubleHybrid`: unconditional `n * q` double-hybrid bound.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

namespace GGM

/-! ### Fixed-coordinate hybrid distinguishers -/

/-- The fixed-`(depth, split, count)` hybrid distinguisher plugging one PRG challenge into the
saved list at level `depth` and coordinate `split` (using `count - split - 1`, which truncates to
`0` for `split ≥ count`). -/
@[expose] noncomputable def spliceDistinguisher (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (depth split count : ℕ) : Distinguisher :=
  fun m challenge =>
    spliceTest (BitString.sampleList (2 * m)) (generator <$> BitString.sampleList m)
      split (count - split - 1) (sampleGame generator adversary m depth) challenge

/-- Each fixed-coordinate splice distinguisher is strict PPT for fixed `(depth, split, count)`. -/
theorem isPPT_spliceDistinguisher {generator : List Bool → List Bool}
    (hgenerator : ComputableInPolyTime generator encBits encBits)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary)
    (depth split count : ℕ) :
    IsPPT encBool (spliceDistinguisher generator adversary depth split count) :=
  isPPTOn_spliceTest (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (isPPTOn_sampleGame hgenerator (by realize_ppt) (by realize_ppt) (by realize_ppt) hadversary)
    (by realize_ppt)

/-! ### Unconditional double-hybrid bound -/

private theorem advantage_hybrid_level_le (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n depth q : ℕ) (hdepth : depth < n)
    (hqueries : (adversary n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval (hybridGame generator adversary n depth))
      (ProbComp.eval (hybridGame generator adversary n (depth + 1))) ≤
      ∑ split ∈ Finset.range q, Game.advantage
        (ProbComp.eval (prgRealGame generator
          (spliceDistinguisher generator adversary depth split q) n))
        (ProbComp.eval (prgIdealGame (fun m => 2 * m)
          (spliceDistinguisher generator adversary depth split q) n)) := by
  let orig := generator <$> BitString.sampleList n
  let repl := BitString.sampleList (2 * n)
  let test := sampleGame generator adversary n depth
  rw [← expansionGame_generated generator adversary n depth hdepth,
    ← expansionGame_uniform generator adversary n depth hdepth,
    ← sampleGame_replicate generator orig adversary n depth q hqueries,
    ← sampleGame_replicate generator repl adversary n depth q hqueries,
    ← sequenceHybrid_zero repl orig q, ← sequenceHybrid_self repl orig q]
  hybrid_step
  intro split hsplit
  have h1 := eval_spliceTest_step_original repl orig q split hsplit test
  have h2 := eval_spliceTest_step_replacement repl orig q split test
  rw [← h1, ← h2]
  simp only [orig, repl, test, spliceDistinguisher, prgRealGame, prgIdealGame,
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def, le_rfl]

/-- **Unconditional `n * q` double-hybrid inequality** for GGM: for every `q`-query adversary,
GGM PRF distinguishing advantage is at most the sum over `(depth, split) ∈ [0, n) × [0, q)` of the
single-challenge PRG advantages of `GGM.spliceDistinguisher` (no runtime or `#5285` description-size
assumption). -/
theorem advantage_le_doubleHybrid (generator : List Bool → List Bool)
    (adversary : OracleDistinguisher) (n q : ℕ)
    (hqueries : (adversary n []).IsQueryBounded q) :
    Game.advantage (ProbComp.eval (prfRealGame id (eval generator) adversary n))
      (ProbComp.eval (prfIdealGame id id adversary n)) ≤
      ∑ depth ∈ Finset.range n, ∑ split ∈ Finset.range q,
        Game.advantage
          (ProbComp.eval (prgRealGame generator
            (spliceDistinguisher generator adversary depth split q) n))
          (ProbComp.eval (prgIdealGame (fun m => 2 * m)
            (spliceDistinguisher generator adversary depth split q) n)) := by
  rw [← hybridGame_zero generator adversary n, ← hybridGame_self generator adversary n]
  hybrid_step using fun depth hdepth =>
    advantage_hybrid_level_le generator adversary n depth q hdepth hqueries

end GGM

end Cslib.Crypto
