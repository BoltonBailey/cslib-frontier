/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Concrete Game-Based Liu–Pass Bounds and Boundary Attacks

This module packages quantitative concrete security bounds and exact probability-`1` boundary breaks
around `CslibFrontier.Crypto.Computational.OneWay.LiuPassConverse` and
`CslibFrontier.Computability.Kolmogorov.AverageCase` (`[LiuPass2020]`) in the resource-indexed
concrete game framework (`Cslib.Crypto.Game.SuccWithin`,
`Cslib.Crypto.Game.IndistinguishableWithin`).

## Main definitions

* `Cslib.Crypto.kolmogorovExactGame`, `Cslib.Crypto.kolmogorovOneSidedGame`,
  `Cslib.Crypto.kolmogorovApproxGame`: concrete `Game` formulations of exact and `g`-approximate
  average-case `ℕ∞`-valued `timeBounded t` prediction over `x ← BitString.uniformList n` (so
  infeasible step budgets `⊤` never match any finite output `v : ℕ`).
* `Cslib.Crypto.liuPassInverterHeuristic`: seeded `K^t` search heuristic invoking
  `LiuPassConverse.heuristicCand` from a deterministic inverter evaluator.
* `Cslib.Crypto.kolmogorovThresholdGame`: threshold distinguisher testing `threshold ≤ v` for
  generator-to-`K^t` reductions.
* `Cslib.Crypto.constZeroHeuristic`, `Cslib.Crypto.liuPassZeroTimeInverter`: concrete boundary
  attackers witnessing `= 1` success when the approximation window collapses
  (`maxComplexity n ≤ g n`) or when the `liuPassCore` clock constraint `n + 1 ≤ t n` fails
  (`t n = 0`).

## Main results

* `Cslib.Crypto.kolmogorovExact_succ_le_oneSided`,
  `Cslib.Crypto.kolmogorovOneSided_succ_le_approx`: concrete prediction-game monotonicity chain.
* `Cslib.Crypto.succProbability_liuPassCore_familyInversion_le`,
  `Cslib.Crypto.liuPassCore_familyInversion_of_within`: pointwise inequality and Rule-2 conditional
  concrete Theorem 4.1 transfer step reducing `OneWayReindex.familyInversionGame inputSchedule
  (liuPassCore t)` to `kolmogorovExactGame t`.
* `Cslib.Crypto.mildlyHardOnAverage_of_kolmogorovExact_succWithin`,
  `Cslib.Crypto.mildlyHardOnAverageToOneSidedApprox_of_kolmogorovOneSided_succWithin`: shared
  resource-schedule exact and one-sided $g$-approximation `MildlyHardOnAverage` recovery bridges
  from concrete `Game.SuccWithin` bounds.
* `Cslib.Crypto.succProbability_kolmogorovOneSided_le_of_generator`,
  `Cslib.Crypto.kolmogorovOneSided_succWithin_of_generator_within`,
  `Cslib.Crypto.mildlyHardOnAverage_of_concrete_generator_within`: pointwise generator inequality,
  Rule-2 conditional concrete Theorem 5.2 transfer step, and conditional generator-to-asymptotic
  recovery helper.
* `Cslib.Crypto.succProbability_kolmogorovOneSided_largeWindow_eq_one`,
  `Cslib.Crypto.not_kolmogorovOneSided_largeWindow_succWithin`,
  `Cslib.Crypto.succProbability_kolmogorovApprox_largeWindow_eq_one`,
  `Cslib.Crypto.not_kolmogorovApprox_largeWindow_succWithin`: exact `= 1` approximation-window
  boundary breaks.
* `Cslib.Crypto.succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one`,
  `Cslib.Crypto.not_familyInversion_liuPassCore_zeroTime_succWithin`: exact `= 1` degenerate-clock
  (`t n = 0`) inversion break directly on `liuPassCore`.

## Scope

* **Conditional Rule-2 concrete transfer steps:** `liuPassCore_familyInversion_of_within`,
  `kolmogorovOneSided_succWithin_of_generator_within`, and
  `mildlyHardOnAverage_of_concrete_generator_within` are conditional helper steps (`#4088`, `#5285`)
  that take caller-supplied admissibility-transfer witnesses `hwithin` rather than certifying
  resource preservation across arbitrary abstract `{Within}` predicates.
* **Description-size and resource-schedule caveat (`#5285`):** asymptotic recovery theorems require
  resource-dependent error surfaces `ε : ℕ → Res → ℝ≥0` bounded eventually along admissible
  schedules `PolyResource r` (`Game.IndistinguishableWithin.indistinguishable` pattern). A
  resource-independent `ε n _ = 1 - 1 / p(n)` fails at `n = 0` (`BitString.uniformList 0 =
  PMF.pure []`) and on lookup/brute-force regimes at large budgets `r`, and fixed-circuit predicates
  without schedule growth cannot serve directly as `IsPPTOn` in pointwise `Game.SuccWithin`.

## References

* [Y. Liu and R. Pass, *On One-Way Functions and Kolmogorov Complexity*][LiuPass2020],
  full version `arXiv:2009.11514v1` (Sections 3, 4, and 5).
-/

public section

namespace Cslib.Crypto

open Cslib.Complexity Probability Probability.PMF BitString Kolmogorov Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Concrete `K^t` prediction and approximation games -/

/-- Concrete exact `timeBounded t` prediction game over `x ← {0, 1}^n`: checks
`(v : ℕ∞) = timeBounded t x`, so infeasible step budgets (`⊤`) never match any `v : ℕ`. -/
@[expose] noncomputable def kolmogorovExactGame (t : ℕ → ℕ) (H : List Bool → ProbComp ℕ)
    (n : ℕ) : Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide ((v : ℕ∞) = timeBounded t x)

/-- Concrete one-sided `g`-approximation game `timeBounded t x ≤ v + g n ∧ v ≤ timeBounded t x`
in `ℕ∞` over `x ← {0, 1}^n` (so infeasible budgets `⊤` never match). -/
@[expose] noncomputable def kolmogorovOneSidedGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ)
    (n : ℕ) : Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (timeBounded t x ≤ (v + g n : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t x)

/-- Concrete symmetric `g`-approximation game `timeBounded t x ≤ v + g n ∧
v ≤ timeBounded t x + g n` in `ℕ∞` over `x ← {0, 1}^n` (so infeasible budgets `⊤` never match). -/
@[expose] noncomputable def kolmogorovApproxGame (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ)
    (n : ℕ) : Game := do
  let x ← BitString.uniformList n
  let v ← ProbComp.eval (H x)
  return decide (timeBounded t x ≤ (v + g n : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t x + g n)

/-- Every exact hit lies in the one-sided `g`-approximation window. -/
theorem kolmogorovExact_succ_le_oneSided (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovExactGame t H n) ≤
      Game.succProbability (kolmogorovOneSidedGame t g H n) := by
  refine Game.succProbability_mono ?_
  simp only [kolmogorovExactGame, kolmogorovOneSidedGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun x _ =>
    PMF.map_true_mono _ fun v _ hv => ?_
  simp only [decide_eq_true_eq] at hv ⊢
  rw [← hv]
  exact ⟨ENat.natCast_le_natCast.mpr (Nat.le_add_right v (g n)), le_rfl⟩

/-- One-sided underestimation accuracy is bounded above by symmetric `g`-approximation accuracy. -/
theorem kolmogorovOneSided_succ_le_approx (t g : ℕ → ℕ) (H : List Bool → ProbComp ℕ) (n : ℕ) :
    Game.succProbability (kolmogorovOneSidedGame t g H n) ≤
      Game.succProbability (kolmogorovApproxGame t g H n) := by
  refine Game.succProbability_mono ?_
  simp only [kolmogorovOneSidedGame, kolmogorovApproxGame, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun x _ =>
    PMF.map_true_mono _ fun v _ hv => ?_
  simp only [decide_eq_true_eq] at hv ⊢
  exact ⟨hv.1, hv.2.trans le_self_add⟩

/-- At an infeasible zero step budget `t n = 0`, `timeBounded t x = ⊤` for every `n`-bit string `x`,
so every heuristic `H` has success probability `0` in `kolmogorovApproxGame` (and therefore also in
`kolmogorovOneSidedGame` and `kolmogorovExactGame`). -/
theorem succProbability_kolmogorovApprox_zeroTime_eq_zero {t g : ℕ → ℕ} {n : ℕ}
    (ht0 : t n = 0) (H : List Bool → ProbComp ℕ) :
    Game.succProbability (kolmogorovApproxGame t g H n) = 0 := by
  have hzero : kolmogorovApproxGame t g H n true = 0 := by
    simp only [kolmogorovApproxGame, pmf_norm, PMF.bind_apply, tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ (BitString.uniformList n).support
    · have hlen := BitString.length_of_mem_support_uniformList hx
      have htop : timeBoundedAt (t x.length) x = ⊤ := by
        rw [hlen, ht0, timeBoundedAt_zero]
      simp only [PMF.pure_apply, timeBounded_eq_timeBoundedAt, htop, top_le_iff,
        ENat.natCast_ne_top, false_and, decide_false, Bool.true_eq_false, ↓reduceIte,
        mul_zero, tsum_zero]
    · rw [PMF.mem_support_iff, not_not] at hx
      rw [hx, zero_mul]
  rw [← NNReal.coe_inj, Game.coe_succProbability, hzero]
  simp

/-- At `t n = 0`, every heuristic has success probability `0` in `kolmogorovOneSidedGame`. -/
theorem succProbability_kolmogorovOneSided_zeroTime_eq_zero {t g : ℕ → ℕ} {n : ℕ}
    (ht0 : t n = 0) (H : List Bool → ProbComp ℕ) :
    Game.succProbability (kolmogorovOneSidedGame t g H n) = 0 :=
  le_antisymm
    ((kolmogorovOneSided_succ_le_approx t g H n).trans_eq
      (succProbability_kolmogorovApprox_zeroTime_eq_zero ht0 H))
    zero_le

/-- At `t n = 0`, every heuristic has success probability `0` in `kolmogorovExactGame`. -/
theorem succProbability_kolmogorovExact_zeroTime_eq_zero {t : ℕ → ℕ} {n : ℕ}
    (ht0 : t n = 0) (H : List Bool → ProbComp ℕ) :
    Game.succProbability (kolmogorovExactGame t H n) = 0 :=
  le_antisymm
    ((kolmogorovExact_succ_le_oneSided t (fun _ => 0) H n).trans_eq
      (succProbability_kolmogorovOneSided_zeroTime_eq_zero ht0 H))
    zero_le

/-! ### Concrete Liu–Pass Theorem 4.1 (`K^t` -> `liuPassCore` OWF inversion) -/

open LiuPassConverse

/-- Concrete seeded Liu–Pass `K^t` heuristic delegating candidate recovery to
`LiuPassConverse.heuristicCand` with coin schedule `coins`. -/
@[expose] noncomputable def liuPassInverterHeuristic (t coins : ℕ → ℕ)
    (evalA : (ℕ × List Bool) → List Bool → List Bool) (y : List Bool) : ProbComp ℕ :=
  heuristicCand t evalA y <$> BitString.sampleList (coins y.length)

private theorem kolmogorovExact_liuPassInverterHeuristic_false_eq {t coins : ℕ → ℕ}
    {evalA : (ℕ × List Bool) → List Bool → List Bool} {n : ℕ} :
    kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n false =
      ((BitString.uniformList n).bind fun y =>
        (BitString.uniformList (coins n)).map fun c =>
          decide ((heuristicCand t evalA y c : ℕ∞) = timeBounded t y)) false := by
  rw [kolmogorovExactGame]
  congr 1
  refine PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hlen : y.length = n := BitString.length_of_mem_support_uniformList hy
  simp [liuPassInverterHeuristic, hlen, PMF.map, Function.comp_def, PMF.monad_bind_eq_bind]

/-- Pointwise concrete Theorem 4.1 inequality: when `n + 1 ≤ t n` and inverter `A` is realized at
parameter `n` on all framed challenges `targetImage i y` (`i ≤ maxComplexity n`, `y.length = n`) by
seeded evaluator `evalA` with `coins n` random bits, `A`'s inversion probability in
`familyInversionGame inputSchedule (liuPassCore t)` is bounded by
`1 - (1 - heurSucc) / 2 ^ (lenWidth n + copyOverhead)`. -/
theorem succProbability_liuPassCore_familyInversion_le {t coins : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) {A : Inverter} {evalA : (ℕ × List Bool) → List Bool → List Bool}
    (hlaw : ∀ i ≤ maxComplexity n, ∀ y : List Bool, y.length = n →
      ProbComp.eval (A n (targetImage i y)) =
        (BitString.uniformList (coins n)).map (evalA (n, targetImage i y))) :
    (Game.succProbability (ProbComp.eval
        (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
  have hreal := heuristic_fail_mul_le_family_fail ht (B := coins n) (evalA := evalA) hlaw
  rw [← kolmogorovExact_liuPassInverterHeuristic_false_eq] at hreal
  ennreal_to_real at hreal
  have hsumA := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)))
  have hsumH := congrArg NNReal.toReal (Game.succProbability_add_failProbability
    (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n))
  simp only [NNReal.coe_add, NNReal.coe_one, Game.coe_succProbability, Game.coe_failProbability]
    at hsumA hsumH ⊢
  have hdiv : ((2 : ℝ) ^ (lenWidth n + copyOverhead))⁻¹ *
      ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
      (1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    have hsum1 :
        ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) false).toReal =
        1 - ((kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) true).toReal := by
      linarith
    rw [hsum1]
    ring
  linarith

/-- Intermediate conditional helper step (not the cited Liu–Pass Theorem 4.1; tracked under
`#4088`, `#5285`): reduces `OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)` to
`kolmogorovExactGame t` modulo a caller-supplied seeded-evaluator realization and `WithinK`
admissibility transfer witness `hwithin` rather than certifying resource preservation across
abstract `{WithinInv}` and `{WithinK}` predicates. -/
theorem liuPassCore_familyInversion_of_within {InvRes KRes : Type*} {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n)
    {WithinInv : ℕ → InvRes → Inverter → Prop}
    {WithinK : ℕ → KRes → (List Bool → ProbComp ℕ) → Prop}
    {δ : ℕ → KRes → ℝ≥0} (mapRes : ℕ → InvRes → KRes)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinK (fun n s => 1 - δ n s))
    (hδ : ∀ n r, δ n (mapRes n r) ≤ 1)
    (hwithin : ∀ n r A, WithinInv n r A →
      ∃ coins, ∃ evalA : (ℕ × List Bool) → List Bool → List Bool,
        (∀ i ≤ maxComplexity n, ∀ y : List Bool, y.length = n →
          ProbComp.eval (A n (targetImage i y)) =
            (BitString.uniformList (coins n)).map (evalA (n, targetImage i y))) ∧
        WithinK n (mapRes n r) (liuPassInverterHeuristic t coins evalA)) :
    Game.SuccWithin
      (fun A n =>
        ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n))
      WithinInv (fun n r => 1 - δ n (mapRes n r) / 2 ^ (lenWidth n + copyOverhead)) := by
  intro n r A hw
  obtain ⟨coins, evalA, hlaw, hwk⟩ := hwithin n r A hw
  have hk := NNReal.coe_le_coe.mpr (hK n (mapRes n r) _ hwk)
  rw [NNReal.coe_sub (hδ n r), NNReal.coe_one] at hk
  have hle := succProbability_liuPassCore_familyInversion_le (ht n) hlaw
  have hstep : (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) ≤
      (1 - (Game.succProbability
        (kolmogorovExactGame t (liuPassInverterHeuristic t coins evalA) n) : ℝ)) /
        (2 : ℝ) ^ (lenWidth n + copyOverhead) := by
    gcongr
    linarith [hk]
  have hsub : (Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A n)) : ℝ) ≤
      1 - (δ n (mapRes n r) : ℝ) / (2 : ℝ) ^ (lenWidth n + copyOverhead) := by linarith
  rw [← NNReal.coe_le_coe]
  refine hsub.trans ?_
  rw [NNReal.coe_sub_def]
  simp only [NNReal.coe_one, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat]
  exact le_max_left _ _

/-! ### Shared resource-schedule `MildlyHardOnAverage` bridge -/

private theorem mildlyHardOnAverageWith_of_game_succWithin {HRes : Type*}
    {correct : ℕ → List Bool → ℕ → Bool}
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {ε : ℕ → HRes → ℝ≥0} (PolyResource : (ℕ → HRes) → Prop)
    (hK : Game.SuccWithin
      (fun H n => (BitString.uniformList n).bind fun x =>
        (ProbComp.eval (H x)).map fun v => correct n x v)
      WithinH ε)
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyResource r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hbound : ∀ r : ℕ → HRes, PolyResource r →
      ∀ᶠ n in Filter.atTop, (ε n (r n) : ℝ) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ)) :
    MildlyHardOnAverageWith correct := by
  refine ⟨p, hp_pos, fun H hH => ?_⟩
  obtain ⟨r, hr_poly, hr_within⟩ := hsched H hH
  filter_upwards [hr_within, hbound r hr_poly] with n hw hb
  change (Game.succProbability _ : ℝ) ≤ _
  exact (NNReal.coe_le_coe.mpr (hK n (r n) H hw)).trans hb

/-- Shared concrete-to-asymptotic recovery of guarded `MildlyHardOnAverage` from
resource-dependent `Game.SuccWithin` hardness of `kolmogorovExactGame t` along `PolyResource`
schedules (`Game.IndistinguishableWithin.indistinguishable` pattern). -/
theorem mildlyHardOnAverage_of_kolmogorovExact_succWithin {HRes : Type*} {t : ℕ → ℕ}
    (ht : ∀ n, n + 1 ≤ t n)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {ε : ℕ → HRes → ℝ≥0} (PolyResource : (ℕ → HRes) → Prop)
    (hK : Game.SuccWithin (kolmogorovExactGame t) WithinH ε)
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyResource r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hbound : ∀ r : ℕ → HRes, PolyResource r →
      ∀ᶠ n in Filter.atTop, (ε n (r n) : ℝ) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ)) :
    MildlyHardOnAverage fun x => timeBoundedNat t x (timeBounded_ne_top (ht x.length)) :=
  mildlyHardOnAverageWith_of_game_succWithin PolyResource
    (fun n r H hw => by
      have hk := hK n r H hw
      have heq : kolmogorovExactGame t H n = (BitString.uniformList n).bind fun x =>
          (ProbComp.eval (H x)).map fun v =>
            decide (v = timeBoundedNat t x (timeBounded_ne_top (ht x.length))) := by
        simp only [kolmogorovExactGame, pmf_norm, PMF.map]
        refine PMF.bind_congr_on_support _ _ _ fun x _ =>
          congrArg (ProbComp.eval (H x)).bind (funext fun v => ?_)
        congr 1
        refine decide_eq_decide.mpr ?_
        have hne := timeBounded_ne_top (ht x.length)
        rw [← natCast_timeBoundedNat hne, ENat.natCast_inj]
      rw [heq] at hk
      exact hk)
    hp_pos hsched hbound

/-- Shared concrete-to-asymptotic recovery of guarded `MildlyHardOnAverageToOneSidedApprox g`
from `Game.SuccWithin` hardness of `kolmogorovOneSidedGame t g` for an arbitrary approximation
window `g : ℕ → ℕ`. Callers recover `MildlyHardOnAverage` directly via
`MildlyHardOnAverageToOneSidedApprox.mildlyHardOnAverage`. -/
theorem mildlyHardOnAverageToOneSidedApprox_of_kolmogorovOneSided_succWithin {HRes : Type*}
    {t g : ℕ → ℕ} (ht : ∀ n, n + 1 ≤ t n)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {ε : ℕ → HRes → ℝ≥0} (PolyResource : (ℕ → HRes) → Prop)
    (hK : Game.SuccWithin (kolmogorovOneSidedGame t g) WithinH ε)
    {p : Polynomial ℕ} (hp_pos : ∀ n, 0 < p.eval n)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyResource r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hbound : ∀ r : ℕ → HRes, PolyResource r →
      ∀ᶠ n in Filter.atTop, (ε n (r n) : ℝ) ≤ 1 - 1 / ((Polynomial.eval n p : ℕ) : ℝ)) :
    MildlyHardOnAverageToOneSidedApprox g
      fun x => timeBoundedNat t x (timeBounded_ne_top (ht x.length)) :=
  mildlyHardOnAverageWith_of_game_succWithin PolyResource
    (fun n r H hw => by
      have hk := hK n r H hw
      have heq : kolmogorovOneSidedGame t g H n = (BitString.uniformList n).bind fun x =>
          (ProbComp.eval (H x)).map fun v =>
            decide (timeBoundedNat t x (timeBounded_ne_top (ht x.length)) - g n ≤ v ∧
              v ≤ timeBoundedNat t x (timeBounded_ne_top (ht x.length))) := by
        simp only [kolmogorovOneSidedGame, pmf_norm, PMF.map]
        refine PMF.bind_congr_on_support _ _ _ fun x _ =>
          congrArg (ProbComp.eval (H x)).bind (funext fun v => ?_)
        congr 1
        refine decide_eq_decide.mpr ?_
        have hne := timeBounded_ne_top (ht x.length)
        rw [← natCast_timeBoundedNat hne, ENat.natCast_le_natCast, ENat.natCast_le_natCast]
        omega
      rw [heq] at hk
      exact hk)
    hp_pos hsched hbound

/-! ### Concrete Liu–Pass Theorem 5.2 (generator -> `K^t` hardness) -/

/-- Threshold distinguisher checking `threshold ≤ v` against heuristic `H` on distribution
`dist`. -/
@[expose] noncomputable def kolmogorovThresholdGame (H : List Bool → ProbComp ℕ)
    (dist : PMF (List Bool)) (threshold : ℕ) : Game := do
  let y ← dist
  let v ← ProbComp.eval (H y)
  return decide (threshold ≤ v)

/-- Pointwise concrete Theorem 5.2 generator-transfer inequality (without redundant `1 ≤ m` or
`m + 1 ≤ t m`, both derived directly from `pG.support` and `hlow` on `ℕ∞`-valued `timeBounded`). -/
theorem succProbability_kolmogorovOneSided_le_of_generator {t : ℕ → ℕ} {m : ℕ}
    {pG : PMF (BitString m)} {B : ℝ}
    (hB3 : 3 ≤ B) (hent : B ≤ PMF.entropy pG) (k g_err : ℕ)
    (hlow : ∀ x ∈ pG.support, timeBounded t (List.ofFn x) < ((m - k - g_err : ℕ) : ℕ∞))
    (H : List Bool → ProbComp ℕ) {εPRG : ℝ}
    (hadv : (Game.advantage
      (kolmogorovThresholdGame H (pG.map List.ofFn) (m - k - g_err))
      (kolmogorovThresholdGame H (BitString.uniformList m) (m - k - g_err)) : ℝ) ≤ εPRG) :
    (Game.succProbability (kolmogorovOneSidedGame t (fun _ => g_err) H m) : ℝ) ≤
      1 - (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
        (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) := by
  have hm : 1 ≤ m := by
    obtain ⟨x, hx⟩ := pG.support_nonempty
    have hlt := hlow x hx
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp at hlt
  let p_succ := (kolmogorovOneSidedGame t (fun _ => g_err) H m true).toReal
  have hc1 := uniformList_threshold_accept_ge t m k g_err (fun y => ProbComp.eval (H y))
  have hc2 := generator_threshold_accept_le hm hB3 hent k g_err hlow (fun y => ProbComp.eval (H y))
  have hadv' := (Game.sub_le_coe_advantage_of_le
    (g₁ := kolmogorovThresholdGame H (BitString.uniformList m) (m - k - g_err))
    (g₂ := kolmogorovThresholdGame H (pG.map List.ofFn) (m - k - g_err)) le_rfl le_rfl).trans
    (Game.advantage_comm _ _ ▸ hadv)
  have hp1 : (((BitString.uniformList m).bind fun y => (ProbComp.eval (H y)).map fun v =>
      decide (timeBounded t y ≤ (v + g_err : ℕ) ∧ (v : ℕ∞) ≤ timeBounded t y)) true).toReal =
      p_succ :=
    rfl
  rw [hp1] at hc1 hc2
  simp only [Game.coe_succProbability, kolmogorovThresholdGame, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.map, Function.comp_def] at hadv' hc1 hc2
  have hcomb : (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) * (1 - p_succ) ≥
      1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG := by linarith
  have hpow : (0 : ℝ) < 1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3)) := by positivity
  have hdiv : (1 / (m : ℝ) - (2 : ℝ) ^ (-(k : ℝ)) - εPRG) /
      (1 + (2 : ℝ) ^ ((m : ℝ) - (B - 3))) ≤ 1 - p_succ := (div_le_iff₀' hpow).mpr hcomb
  rw [Game.coe_succProbability]
  change p_succ ≤ _
  linarith

/-- Intermediate conditional helper step (not the cited Liu–Pass Theorem 5.2; tracked under
`#4088`, `#5285`): converts a `Game.IndistinguishableWithin` generator assumption into a
`Game.SuccWithin` bound on `kolmogorovOneSidedGame`, leaving the threshold-distinguisher
admissibility witness `hwithin` to the caller rather than certifying resource preservation from
`WithinH` to `WithinPRG`. -/
theorem kolmogorovOneSided_succWithin_of_generator_within {HRes PRGRes : Type*} {t : ℕ → ℕ}
    (m k g_err : ℕ → ℕ) (pG : ∀ n, PMF (BitString (m n))) (B : ℕ → ℝ)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {WithinPRG : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0} (mapRes : ℕ → HRes → PRGRes)
    (hB3 : ∀ n, 3 ≤ B n) (hent : ∀ n, B n ≤ PMF.entropy (pG n))
    (hlow : ∀ n, ∀ x ∈ (pG n).support,
      timeBounded t (List.ofFn x) < ((m n - k n - g_err n : ℕ) : ℕ∞))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => (pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y))
      (fun D n => (BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y))
      WithinPRG εPRG)
    (hwithin : ∀ n r H, WithinH (m n) r H →
      WithinPRG n (mapRes n r) fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y) :
    Game.SuccWithin
      (fun H n => kolmogorovOneSidedGame t (fun _ => g_err n) H (m n))
      (fun n r H => WithinH (m n) r H)
      (fun n r => Real.toNNReal (1 - (1 / (m n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) -
        (εPRG n (mapRes n r) : ℝ)) / (1 + (2 : ℝ) ^ ((m n : ℝ) - (B n - 3))))) := by
  intro n r H hw
  let D : ℕ → List Bool → ProbComp Bool :=
    fun len y => (fun v => decide (len - k n - g_err n ≤ v)) <$> H y
  have hadv := NNReal.coe_le_coe.mpr (hPRG n (mapRes n r) D (hwithin n r H hw))
  dsimp only at hadv
  have heq1 : ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H ((pG n).map List.ofFn) (m n - k n - g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]; rfl
  have heq2 : ((BitString.uniformList (m n)).bind fun y => ProbComp.eval (D (m n) y)) =
      kolmogorovThresholdGame H (BitString.uniformList (m n)) (m n - k n - g_err n) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map]; rfl
  rw [heq1, heq2] at hadv
  have hreal := succProbability_kolmogorovOneSided_le_of_generator (hB3 n) (hent n)
    (k n) (g_err n) (hlow n) H hadv
  exact Real.toNNReal_coe.symm.trans_le (Real.toNNReal_mono hreal)

/-- Conditional concrete-generator-to-asymptotic recovery helper step (not the cited Liu–Pass
Theorem 5.2; tracked under `#4088`, `#5285`): derives `MildlyHardOnAverageENat (timeBounded t)`
along polynomial schedules `PolyH` from eventual clock, entropy, and low-complexity hypotheses
together with a caller-supplied threshold-distinguisher admissibility witness `hwithin` into
`WithinPRG`. -/
theorem mildlyHardOnAverage_of_concrete_generator_within {HRes PRGRes : Type*} {t : ℕ → ℕ}
    (k : ℕ → ℕ) (pG : ∀ n, PMF (BitString n)) (B : ℕ → ℝ)
    {WithinH : ℕ → HRes → (List Bool → ProbComp ℕ) → Prop}
    {WithinPRG : ℕ → PRGRes → (ℕ → List Bool → ProbComp Bool) → Prop}
    {εPRG : ℕ → PRGRes → ℝ≥0} (mapRes : ℕ → HRes → PRGRes)
    (PolyH : (ℕ → HRes) → Prop)
    (ht : ∀ᶠ n in Filter.atTop, n + 1 ≤ t n)
    (hB3 : ∀ᶠ n in Filter.atTop, 3 ≤ B n)
    (hent : ∀ᶠ n in Filter.atTop, B n ≤ PMF.entropy (pG n))
    (hlow : ∀ᶠ n in Filter.atTop, ∀ x ∈ (pG n).support,
      timeBounded t (List.ofFn x) < ((n - k n : ℕ) : ℕ∞))
    (hPRG : Game.IndistinguishableWithin
      (fun D n => (pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D n y))
      (fun D n => (BitString.uniformList n).bind fun y => ProbComp.eval (D n y))
      WithinPRG εPRG)
    (hwithin : ∀ n r H, WithinH n r H →
      WithinPRG n (mapRes n r) fun len y => (fun v => decide (len - k n ≤ v)) <$> H y)
    (hsched : ∀ H : List Bool → ProbComp ℕ, IsPPTOn encBits encNat H →
      ∃ r : ℕ → HRes, PolyH r ∧ ∀ᶠ n in Filter.atTop, WithinH n (r n) H)
    (hpoly : ∃ p : Polynomial ℕ, (∀ n, 0 < p.eval n) ∧ ∀ r : ℕ → HRes, PolyH r →
      ∀ᶠ n in Filter.atTop,
        1 / ((Polynomial.eval n p : ℕ) : ℝ) ≤
          (1 / (n : ℝ) - (2 : ℝ) ^ (-(k n : ℝ)) - (εPRG n (mapRes n (r n)) : ℝ)) /
            (1 + (2 : ℝ) ^ ((n : ℝ) - (B n - 3)))) :
    MildlyHardOnAverageENat (timeBounded t) := by
  refine ⟨ht.mono fun n htn x hx => timeBounded_ne_top (hx ▸ htn), ?_⟩
  obtain ⟨p, hp_pos, hslack⟩ := hpoly
  refine ⟨p, hp_pos, fun H hH => ?_⟩
  obtain ⟨r, hr_poly, hr_within⟩ := hsched H hH
  filter_upwards [hB3, hent, hlow, hr_within, hslack r hr_poly] with
    n hBn hentn hlown hwn hsl
  let D : ℕ → List Bool → ProbComp Bool :=
    fun len y => (fun v => decide (len - k n ≤ v)) <$> H y
  have hadv := NNReal.coe_le_coe.mpr (hPRG n (mapRes n (r n)) D (hwithin n (r n) H hwn))
  dsimp only at hadv
  have heq1 : ((pG n).map List.ofFn |>.bind fun y => ProbComp.eval (D n y)) =
      kolmogorovThresholdGame H ((pG n).map List.ofFn) (n - k n - 0) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map, Nat.sub_zero]; rfl
  have heq2 : ((BitString.uniformList n).bind fun y => ProbComp.eval (D n y)) =
      kolmogorovThresholdGame H (BitString.uniformList n) (n - k n - 0) := by
    simp only [kolmogorovThresholdGame, D, ProbComp.eval_map, Nat.sub_zero]; rfl
  rw [heq1, heq2] at hadv
  have hreal := succProbability_kolmogorovOneSided_le_of_generator hBn hentn (k n) 0
    (fun x hx => by simpa only [Nat.sub_zero] using hlown x hx) H hadv
  have hsucc : (((BitString.uniformList n).bind fun x =>
      (ProbComp.eval (H x)).map fun v : ℕ => decide ((v : ℕ∞) = timeBounded t x)) true).toReal =
      Game.succProbability (kolmogorovExactGame t H n) := by
    rw [Game.coe_succProbability]
    simp only [kolmogorovExactGame, pmf_norm, PMF.map, Function.comp_def]
  have hexact : (Game.succProbability (kolmogorovExactGame t H n) : ℝ) ≤
      (Game.succProbability (kolmogorovOneSidedGame t (fun _ => 0) H n) : ℝ) :=
    NNReal.coe_le_coe.mpr (kolmogorovExact_succ_le_oneSided t (fun _ => 0) H n)
  rw [PMF.monad_bind_eq_bind, hsucc]
  exact hexact.trans (hreal.trans (by linarith))

/-! ### Exact `= 1` boundary breaks on concrete games -/

/-- Constant zero heuristic for `K^t` approximation boundary checks. -/
@[expose] def constZeroHeuristic : List Bool → ProbComp ℕ := fun _ => pure 0

/-- **One-sided approximation window break (`= 1`):** whenever `n + 1 ≤ t n` and `maxComplexity n ≤
g n`, `constZeroHeuristic` wins `kolmogorovOneSidedGame` with probability `1`. -/
theorem succProbability_kolmogorovOneSided_largeWindow_eq_one {t g : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n) :
    Game.succProbability (kolmogorovOneSidedGame t g constZeroHeuristic n) = 1 := by
  simp only [kolmogorovOneSidedGame, constZeroHeuristic, ProbComp.eval_pure, pmf_norm,
    PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun x hx =>
    Game.succProbability_eq_one_iff.mpr ?_
  have hlen := BitString.length_of_mem_support_uniformList hx
  have htx : x.length + 1 ≤ t x.length := hlen ▸ ht
  have hle : timeBounded t x ≤ ((g n : ℕ) : ℕ∞) :=
    (timeBounded_le_length_add htx).trans (ENat.natCast_le_natCast.mpr (hlen.symm ▸ hg))
  simp only [zero_add, Nat.cast_zero, zero_le, and_true, hle, decide_true]

/-- **One-sided window-boundary refutation:** `kolmogorovOneSidedGame t g` cannot satisfy
`Game.SuccWithin` below `1` over any `{Within}` admitting `constZeroHeuristic` when
`maxComplexity n ≤ g n`. -/
theorem not_kolmogorovOneSided_largeWindow_succWithin {Res : Type*} {t g : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n)
    (hw : Within n r constZeroHeuristic) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovOneSidedGame t g) Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_kolmogorovOneSided_largeWindow_eq_one ht hg ▸ h n r constZeroHeuristic hw)

/-- **Symmetric approximation window break (`= 1`):** deduced directly from
`succProbability_kolmogorovOneSided_largeWindow_eq_one` via `kolmogorovOneSided_succ_le_approx`. -/
theorem succProbability_kolmogorovApprox_largeWindow_eq_one {t g : ℕ → ℕ} {n : ℕ}
    (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n) :
    Game.succProbability (kolmogorovApproxGame t g constZeroHeuristic n) = 1 :=
  le_antisymm (Game.succProbability_le_one _)
    ((succProbability_kolmogorovOneSided_largeWindow_eq_one ht hg).symm.trans_le
      (kolmogorovOneSided_succ_le_approx t g constZeroHeuristic n))

/-- **Symmetric window-boundary refutation:** `kolmogorovApproxGame t g` cannot satisfy
`Game.SuccWithin` below `1` over any `{Within}` admitting `constZeroHeuristic` when
`maxComplexity n ≤ g n`. -/
theorem not_kolmogorovApprox_largeWindow_succWithin {Res : Type*} {t g : ℕ → ℕ}
    {Within : ℕ → Res → (List Bool → ProbComp ℕ) → Prop} {ε : ℕ → Res → ℝ≥0}
    {n : ℕ} {r : Res} (ht : n + 1 ≤ t n) (hg : maxComplexity n ≤ g n)
    (hw : Within n r constZeroHeuristic) (hε : ε n r < 1) :
    ¬ Game.SuccWithin (kolmogorovApproxGame t g) Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_kolmogorovApprox_largeWindow_eq_one ht hg ▸ h n r constZeroHeuristic hw)

/-- Explicit inverter for the degenerate `t n = 0` boundary of `liuPassCore`: extracts the framed
length prefix `i := decodeLen n x` from `(Cslib.Encoding.undelimit w).length` and re-encodes it
into `lenWidth n` bits. -/
@[expose] noncomputable def liuPassZeroTimeInverter : Inverter :=
  fun n w => pure (BitString.binaryWord (lenWidth n) (Cslib.Encoding.undelimit w).length)

/-- **Degenerate-clock inversion break (`= 1`):** whenever `t n = 0` (violating `n + 1 ≤ t n`),
`universalTMRunFor _ 0 = none`, so `liuPassCore t n` depends solely on `decodeLen n x` and
`liuPassZeroTimeInverter` inverts `familyInversionGame inputSchedule (liuPassCore t)` with
probability `1`. -/
theorem succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one {t : ℕ → ℕ} {n : ℕ}
    (ht0 : t n = 0) :
    Game.succProbability (ProbComp.eval
      (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)
        liuPassZeroTimeInverter n)) = 1 := by
  simp only [OneWayReindex.familyInversionGame, liuPassZeroTimeInverter, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList]
  refine Game.succProbability_bind_eq_of_support _ fun x _ =>
    Game.succProbability_eq_one_iff.mpr ?_
  have hcore : liuPassCore t n x =
      encProd encUnary (encSilentOption encBits) (decodeLen n x, none) := by
    simp [liuPassCore, ht0, DescriptionMethod.universalTMRunFor_zero]
  have hlen_und : (Cslib.Encoding.undelimit (liuPassCore t n x)).length = decodeLen n x := by
    rw [hcore, encProd_apply, Cslib.Encoding.undelimit_delimit_append, encUnary_apply,
      List.length_replicate]
  set cand := BitString.binaryWord (lenWidth n) (decodeLen n x)
  have hlt : decodeLen n x < 2 ^ lenWidth n :=
    lt_of_le_of_lt (decodeLen_le n x) (Nat.lt_pow_succ_log_self (by norm_num) (maxComplexity n))
  have hcand_len : cand.length = lenWidth n := BitString.length_binaryWord hlt
  have hcand_le : cand.length ≤ inputSchedule n := by
    rw [hcand_len]
    dsimp [inputSchedule]
    omega
  have hdec_cand : decodeLen n (cand.take (inputSchedule n)) = decodeLen n x := by
    rw [List.take_of_length_le hcand_le, decodeLen, List.take_of_length_le hcand_len.le,
      BitString.boundedBinaryValue_eq, BitString.binaryValue_binaryWord,
      Nat.min_eq_right (decodeLen_le n x)]
  have hcore_cand : liuPassCore t n (cand.take (inputSchedule n)) = liuPassCore t n x := by
    rw [liuPassCore, hdec_cand, ht0, DescriptionMethod.universalTMRunFor_zero, ← hcore]
  simp [hlen_und, cand, hcore_cand]

/-- **Arbitrary-`{Within}` degenerate-clock refutation on `liuPassCore`:** when `t n = 0`,
`OneWayReindex.familyInversionGame inputSchedule (liuPassCore t)` cannot satisfy `Game.SuccWithin`
below `1` over any `{Within}` admitting `liuPassZeroTimeInverter`. -/
theorem not_familyInversion_liuPassCore_zeroTime_succWithin {Res : Type*} {t : ℕ → ℕ}
    {Within : ℕ → Res → Inverter → Prop} {ε : ℕ → Res → ℝ≥0} {n : ℕ} {r : Res}
    (ht0 : t n = 0) (hw : Within n r liuPassZeroTimeInverter) (hε : ε n r < 1) :
    ¬ Game.SuccWithin
        (fun A m =>
          ProbComp.eval (OneWayReindex.familyInversionGame inputSchedule (liuPassCore t) A m))
        Within ε :=
  fun h => not_le_of_gt hε
    (succProbability_familyInversionGame_liuPassCore_zeroTime_eq_one ht0 ▸
      h n r liuPassZeroTimeInverter hw)

end Cslib.Crypto
