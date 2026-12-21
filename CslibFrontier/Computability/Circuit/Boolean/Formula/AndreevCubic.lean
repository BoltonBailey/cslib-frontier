/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Boolean.Formula.Counting
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Andreev's Almost Cubic Formula Lower Bound via Håstad Shrinkage

For Andreev's block-parity function `Boolean.andreev b m` [Andreev1987], choose
`m = 2 ^ b / b` and let `N = 2 ^ b + b * m`. Applying quadratic formula shrinkage to the
fixed-table function yields an almost cubic bound with an explicit polylogarithmic loss.

## Main results

- `Cslib.Circuits.Boolean.andreev_almost_cubic_formulaSize_lower_bound` shows
  `Ω(N^3 / ((log₂ N)^(7/2) (log₂ log₂ N)^3))` formula leaf size by direct formula counting
  and quadratic shrinkage [Hastad1998, Theorem 8.1, author's PDF p. 16].
- `Cslib.Circuits.Boolean.pow_three_sub_le_formulaSize_andreev` absorbs that factor to
  obtain the eventual `N^(3 - ε)` bound for each real `ε > 0`.

## References

- [Andreev1987] A. E. Andreev, *On a method for obtaining more than quadratic effective
  lower bounds for the complexity of π-schemes*.
- [Hastad1998] J. Håstad, *The shrinkage exponent of De Morgan formulas is 2*,
  SIAM J. Comput. 27(1), 48–64 (1998).
-/

public section

open Cslib.ForMathlib (eventually_mul_add_one_pow_lt_pow)

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula.Hastad Cslib.BitString Finset Function Filter

section BridgeToAndreev

/-- If `rpProb p (badBlocks b m) ≤ 1 / 2`, then the expected formula size of the fixed-table
Andreev function `andreev b m ∘ (andreevFixTable b m h).fill` under `R_p` is at least
`(1 / 2) * L(h)`. -/
private theorem half_formulaSize_le_rpExpect_andreevFixTable {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {b m : ℕ} (h : BooleanFunction b)
    (hbad : rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
        ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2) :
    (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      rpExpect p (fun ρ =>
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ)) := by
  let bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
    ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅
  let good := badᶜ
  have hsum1 : rpProb p good + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p good := by linarith
  have hgood_lb : ∀ ρ ∈ good,
      (formulaSize h : ℝ) ≤
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) := by
    intro ρ hρ
    have hnot : ρ ∉ bad := Finset.mem_compl.mp hρ
    have hblocks_ρ : ∀ j : Fin b, (ρ.free ∩ andreevBlock b m j).Nonempty := by
      intro j
      rw [← Finset.ne_empty_iff_nonempty]
      intro hempty
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hempty⟩)
    let σ := union (andreevFixTable b m h) ρ
    have hext : σ.Extends (andreevFixTable b m h) := by
      intro i v hv
      simp [σ, hv]
    have hblocks_σ : ∀ j : Fin b, (σ.free ∩ andreevBlock b m j).Nonempty := by
      intro j
      obtain ⟨i, hi⟩ := hblocks_ρ j
      rw [Finset.mem_inter, PartialAssignment.mem_free] at hi
      have hi0 : andreevFixTable b m h i = none :=
        PartialAssignment.mem_free.mp (andreevBlock_subset_free_andreevFixTable b m h j hi.2)
      refine ⟨i, Finset.mem_inter.mpr ⟨PartialAssignment.mem_free.mpr ?_, hi.2⟩⟩
      simp [σ, hi0, hi.1]
    have hcomp_eq :
      (andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill = andreev b m ∘ σ.fill := by
      funext w
      dsimp only [Function.comp]
      rw [fill_union]
    rw [hcomp_eq]
    exact_mod_cast formulaSize_le_of_andreevBlock_nonempty hext hblocks_σ
  calc
    (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤ (formulaSize h : ℝ) * rpProb p good := by
      rw [mul_comm (1 / 2 : ℝ)]
      gcongr
    _ = rpExpect p (fun ρ => (formulaSize h : ℝ) * (if ρ ∈ good then 1 else 0)) := by
      rw [rpExpect_const_mul, rpExpect_indicator]
    _ ≤ _ := rpExpect_mono hp0 hp1 fun ρ => by
      split_ifs with hρ
      · simpa only [mul_one] using hgood_lb ρ hρ
      · simp only [mul_zero, Nat.cast_nonneg]

end BridgeToAndreev

section CubicAndAlmostCubicBounds

private theorem andreev_input_bounds (b : ℕ) :
    let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
    (2 ^ b : ℝ) ≤ N ∧ N ≤ 2 * (2 ^ b : ℝ) ∧
      (b : ℝ) ≤ Real.logb 2 N ∧ Real.logb 2 N ≤ (b : ℝ) + 1 := by
  let m := 2 ^ b / b
  let N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  have hN_ge : (2 ^ b : ℝ) ≤ N := by
    simp only [N]
    exact_mod_cast Nat.le_add_right (2 ^ b) (b * m)
  have hN_le : N ≤ 2 * (2 ^ b : ℝ) := by
    simp only [N]
    have hmul : b * m ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (by omega : 2 ^ b + b * m ≤ 2 * 2 ^ b)
  have hlogN_ge : (b : ℝ) ≤ Real.logb 2 N := by real_log [Real.logb, hN_ge]
  have hlogN_le : Real.logb 2 N ≤ (b : ℝ) + 1 := by real_log [Real.logb, hN_le]
  exact ⟨hN_ge, hN_le, hlogN_ge, hlogN_le⟩

private theorem andreev_block_size_bounds {b : ℕ} (hb : 1 ≤ b)
    (hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b) :
    let m := 2 ^ b / b
    1 ≤ m ∧ (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
  let m := 2 ^ b / b
  have h2b_ge : 4 * b ^ 2 ≤ 2 ^ b :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
  have hm_pos_nat : 1 ≤ m := by
    have h1 : b ≤ 2 ^ b := by nlinarith
    exact Nat.div_pos h1 (by omega)
  have hm_ge : (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) := by
    have hdiv : 2 ^ b < b * (m + 1) := Nat.lt_mul_div_succ (2 ^ b) (by omega)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
    have h1_le : (1 : ℝ) ≤ (2 ^ b : ℝ) / (2 * (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast (by nlinarith : 2 * b ≤ 2 ^ b)
    have hdiv_m : (2 ^ b : ℝ) / (b : ℝ) - 1 < (m : ℝ) := by
      rw [div_sub_one hb_pos.ne', div_lt_iff₀ hb_pos]
      cast_nlinarith
    have hhalf : (2 ^ b : ℝ) / (b : ℝ) - (2 ^ b : ℝ) / (2 * (b : ℝ)) =
        (2 ^ b : ℝ) / (2 * (b : ℝ)) := by ring
    linarith [h1_le, hhalf, hdiv_m]
  have hm_le : (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
    have hmul : b * m ≤ 2 ^ b := Nat.mul_div_le (2 ^ b) b
    rw [le_div_iff₀ (by positivity)]
    cast_linarith
  exact ⟨hm_pos_nat, hm_ge, hm_le⟩

private theorem andreev_shrinkage_sandwich {b m : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp15 : p ≤ 1 / 5) (h : BooleanFunction b)
    (hbad : rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
      ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2) :
    (formulaSize h : ℝ) / 2 - 1 ≤
      12001 * p ^ 2 * (formulaSize (andreev b m) : ℝ) * Real.logb 2 (1 / p) *
        Real.sqrt (Real.logb 2 (1 / p)) := by
  have hp1 : p ≤ 1 := by linarith
  let g : BooleanFunction (2 ^ b + b * m) := andreev b m ∘ (andreevFixTable b m h).fill
  have hexp_lb : (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      rpExpect p (fun ρ => (formulaSize (g ∘ ρ.fill) : ℝ)) :=
    half_formulaSize_le_rpExpect_andreevFixTable hp0.le hp1 h hbad
  obtain ⟨f, hf_comp, hf_sz⟩ := exists_computes_leafSize_eq g
  have hexp_ub := expected_formulaSize_restrict_le hp0 hp1 f
  rw [show f.eval interpretation = g from funext fun x => hf_comp x] at hexp_ub
  have hLf_le : (f.leafSize : ℝ) ≤ (formulaSize (andreev b m) : ℝ) :=
    hf_sz ▸ Nat.cast_le.mpr (formulaSize_comp_fill_le (andreev b m) (andreevFixTable b m h))
  have h1p_ge5 : (5 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have hlogp_0 : 0 ≤ Real.logb 2 (1 / p) := Real.logb_nonneg one_lt_two (by linarith)
  have hM_bound :
      Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) ≤ Real.logb 2 (1 / p) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity)
      (max_le (by linarith) (min_le_left _ _))
  have hM_nonneg : 0 ≤ Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) :=
    Real.logb_nonneg one_lt_two ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hterm1 :
      12000 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
          Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) ≤
        12000 * p ^ 2 * (formulaSize (andreev b m) : ℝ) * Real.logb 2 (1 / p) *
          Real.sqrt (Real.logb 2 (1 / p)) := by
    gcongr
  have hterm2 :
      2 * p * Real.sqrt (f.leafSize : ℝ) ≤
        2 * p * Real.sqrt (formulaSize (andreev b m) : ℝ) := by
    gcongr
  let L : ℝ := formulaSize (andreev b m)
  let a := Real.logb 2 (1 / p)
  have ha : 1 ≤ a :=
    (Real.logb_self_eq_one one_lt_two).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith))
  have hsqrt : 1 ≤ Real.sqrt a := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ha
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have habs : 2 * p * Real.sqrt L ≤ p ^ 2 * L + 1 := by
    have hsq : (p * Real.sqrt L) ^ 2 = p ^ 2 * L := by
      rw [mul_pow, Real.sq_sqrt hL]
    nlinarith only [sq_nonneg (p * Real.sqrt L - 1), hsq]
  have hquad : p ^ 2 * L ≤ p ^ 2 * L * a * Real.sqrt a :=
    (le_mul_of_one_le_right (by positivity) ha).trans
      (le_mul_of_one_le_right (by positivity) hsqrt)
  change 2 * p * Real.sqrt (f.leafSize : ℝ) ≤ 2 * p * Real.sqrt L at hterm2
  change _ ≤ 12000 * p ^ 2 * L * a * Real.sqrt a at hterm1
  change _ ≤ 12001 * p ^ 2 * L * a * Real.sqrt a
  nlinarith only [hexp_lb, hexp_ub, hterm1, hterm2, habs, hquad]

private theorem andreev_restriction_log_bounds {b m : ℕ} (hb64 : 64 ≤ b) {N p : ℝ}
    (hlogN_ge : (b : ℝ) ≤ Real.logb 2 N)
    (hm_le : (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ))
    (hp : p = Real.log (2 * (b : ℝ)) / (m : ℝ))
    (hlog_pos : 0 < Real.log (2 * (b : ℝ))) (hp0 : 0 < p) :
    (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) ∧
      Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2 ∧
      Real.logb 2 (1 / p) ≤ (b : ℝ) := by
  have hloglogN_ge : (6 : ℝ) ≤ Real.logb 2 (Real.logb 2 N) := by
    have h64 : (64 : ℝ) ≤ Real.logb 2 N := le_trans (by exact_mod_cast hb64) hlogN_ge
    generalize Real.logb 2 N = L at h64 ⊢
    real_log [Real.logb, h64]
  have hlog2b_le : Real.log (2 * (b : ℝ)) ≤ Real.logb 2 (Real.logb 2 N) * 2 := by
    have h2b_le : (2 * (b : ℝ)) ≤ (Real.logb 2 N) ^ 2 := by cast_nlinarith
    have hL1 : 1 ≤ Real.logb 2 N := by cast_linarith
    have hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * Real.log (Real.logb 2 N) := by
      generalize Real.logb 2 N = L at hL1 h2b_le ⊢
      real_log [h2b_le]
    rw [Real.logb, div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [Real.log_two_lt_one, Real.log_nonneg hL1]
  have h1p_le_2b : 1 / p ≤ (2 : ℝ) ^ b := by
    have hlog_ge1 : 1 ≤ Real.log (2 * (b : ℝ)) :=
      (Cslib.ForMathlib.Real.one_lt_log_of_three_le
        (by exact_mod_cast (by omega : 3 ≤ 2 * b))).le
    calc
      1 / p = (m : ℝ) / Real.log (2 * (b : ℝ)) := by simp [hp, one_div]
      _ ≤ (m : ℝ) := div_le_self (Nat.cast_nonneg _) hlog_ge1
      _ ≤ (2 ^ b : ℝ) / (b : ℝ) := hm_le
      _ ≤ (2 ^ b : ℝ) := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ b))
  have hlogp_le_b : Real.logb 2 (1 / p) ≤ (b : ℝ) := by real_log [Real.logb, h1p_le_2b]
  exact ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩

private theorem andreev_quadratic_term_le {L p N : ℝ}
    (hL : 0 ≤ L) (hp : 0 ≤ p) {a z : ℝ} (ha : 0 < a)
    (hlog₀ : 0 ≤ Real.logb 2 (1 / p)) (hlog : Real.logb 2 (1 / p) ≤ a)
    (hp_le : p ≤ 8 * a * z / N) :
    12001 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) ≤
      768064 * L * (a ^ (7 / 2 : ℝ) * z ^ 2) / N ^ 2 := by
  have hrpow : a ^ (7 / 2 : ℝ) = a ^ 3 * Real.sqrt a := by real_log
  calc
    _ ≤ 12001 * (8 * a * z / N) ^ 2 * L * a * Real.sqrt a := by gcongr
    _ = _ := by rw [hrpow]; ring

/-- **Andreev's almost cubic formula leaf-size lower bound via Håstad's `p²` shrinkage.**
For `m = 2 ^ b / b` and `N = 2 ^ b + b * m`, the bound is
`Ω(N ^ 3 / ((log₂ N) ^ (7 / 2) * (log₂ log₂ N) ^ 3))`
[Hastad1998, Theorem 8.1, author's PDF p. 16]. -/
theorem andreev_almost_cubic_formulaSize_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ B : ℕ, ∀ b ≥ B,
      let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
      c * N ^ 3 / ((Real.logb 2 N) ^ (7 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 3) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize_log
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.mp
    (Nat.eventually_mul_add_one_pow_le_pow 1000000 6 (by decide : 1 < 2))
  refine ⟨1 / (24 * 768064), by norm_num, max B₀ (max B₁ 64), fun b hb => ?_⟩
  have hbB : B₀ ≤ b := by omega
  have hb64 : 64 ≤ b := by omega
  have hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b ≤ b + 1) 6)).trans (hB₁ _ (by omega))
  obtain ⟨h, hh⟩ := hB₀ b hbB
  set m := 2 ^ b / b
  set N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  obtain ⟨hm_pos_nat, hm_ge, hm_le⟩ := andreev_block_size_bounds (by omega) hpoly6
  obtain ⟨_, hN_le, hlogN_ge, _⟩ := andreev_input_bounds b
  let p : ℝ := Real.log (2 * (b : ℝ)) / (m : ℝ)
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < 2 * b by omega) :
    (1 : ℝ) < 2 * (b : ℝ))
  have hlog_le : Real.log (2 * (b : ℝ)) ≤ 2 * (b : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have hp0 : 0 < p := div_pos hlog_pos (by positivity)
  have hp15 : p ≤ 1 / 5 := by
    have hmul : 20 * b ^ 2 ≤ 2 ^ b :=
      (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
    have hm' : (10 : ℝ) * b ≤ (2 ^ b : ℝ) / (2 * (b : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast (show (10 * b) * (2 * b) ≤ 2 ^ b by linarith)
    dsimp only [p]
    rw [div_le_iff₀ (by positivity)]
    linarith [hm'.trans hm_ge]
  have hp1 : p ≤ 1 := by linarith
  have hbad := rpProb_exists_block_empty_le_of_log hp0.le hp1 (by norm_num : (0 : ℝ) < 1 / 2)
    (andreevBlock b m) (fun j => (card_andreevBlock b m j).ge) (by
      rw [Fintype.card_fin, show (b : ℝ) / (1 / 2) = 2 * (b : ℝ) by ring]
      exact (mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)).symm.le)
  have hmain_ineq := andreev_shrinkage_sandwich hp0 hp15 h hbad
  obtain ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩ :=
    andreev_restriction_log_bounds hb64 hlogN_ge hm_le rfl hlog_pos hp0
  set L : ℝ := (formulaSize (andreev b (2 ^ b / b)) : ℝ)
  have hN_pos : 0 < N := by positivity
  have hp_le : p ≤ 4 * (b : ℝ) * Real.log (2 * (b : ℝ)) / N := by
    have hm_N : N / (4 * (b : ℝ)) ≤ (m : ℝ) := calc
      _ ≤ (2 * (2 ^ b : ℝ)) / (4 * (b : ℝ)) := by gcongr
      _ = (2 ^ b : ℝ) / (2 * (b : ℝ)) := by ring
      _ ≤ _ := hm_ge
    calc
      p ≤ Real.log (2 * (b : ℝ)) / (N / (4 * (b : ℝ))) :=
        div_le_div_of_nonneg_left hlog_pos.le (by positivity) hm_N
      _ = _ := by rw [div_div_eq_mul_div]; ring
  let a := Real.logb 2 N
  let z := Real.logb 2 a
  have ha : 0 < a := hlogN_ge.trans_lt' (by positivity)
  have hz : 0 < z := by dsimp only [z, a]; linarith
  have hbz : Real.logb 2 (b : ℝ) ≤ z :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hlogN_ge
  have hK : 2 * ((Nat.log 2 b : ℝ) + 3) ≤ 3 * z := by
    have hz6 : 6 ≤ z := hloglogN_ge
    have hlog_le : (Nat.log 2 b : ℝ) ≤ z := (Real.natLog_le_logb b 2).trans hbz
    linarith only [hlog_le, hz6]
  have hfour : 4 ≤ formulaSize h := by
    have hlog := Nat.log_le_self 2 b
    have hmul : 8 * (b + 3) ≤ 2 ^ b := by
      have hb₁ : b ≤ b ^ 6 := Nat.le_self_pow (by decide) b
      nlinarith only [hpoly6, hb₁, hb64]
    have hscaled : (2 * (Nat.log 2 b + 3)) * 4 ≤ (2 * (Nat.log 2 b + 3)) * formulaSize h :=
      (show 2 * (Nat.log 2 b + 3) * 4 ≤ 2 ^ b by omega).trans hh
    exact Nat.le_of_mul_le_mul_left hscaled (by omega)
  have hhReal : (2 ^ b : ℝ) ≤ 2 * ((Nat.log 2 b : ℝ) + 3) * (formulaSize h : ℝ) := by
    exact_mod_cast hh
  have hLower : N ≤ 6 * z * (formulaSize h : ℝ) := calc
    N ≤ 2 * (2 ^ b : ℝ) := hN_le
    _ ≤ 2 * (2 * ((Nat.log 2 b : ℝ) + 3) * (formulaSize h : ℝ)) := by gcongr
    _ ≤ _ := by
      have hKL := mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (formulaSize h) :
        0 ≤ (formulaSize h : ℝ))
      nlinarith only [hKL]
  have hp_bound : p ≤ 8 * a * z / N := hp_le.trans (by
    calc
      _ ≤ 4 * a * (z * 2) / N := by gcongr
      _ = _ := by ring)
  have hq := andreev_quadratic_term_le (by positivity : 0 ≤ L) hp0.le ha
    (Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hp0]; linarith))
    (hlogp_le_b.trans hlogN_ge) hp_bound
  have hquarter : (formulaSize h : ℝ) / 4 ≤
      12001 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) := by
    cast_linarith [hmain_ineq]
  have hbase : N / (24 * z) ≤ (formulaSize h : ℝ) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hLower]
  have hscaled := (le_div_iff₀ (by positivity : 0 < N ^ 2)).mp (hbase.trans (hquarter.trans hq))
  have hcube : N ^ 3 ≤ (768064 * L * (a ^ (7 / 2 : ℝ) * z ^ 2)) * (24 * z) := by
    apply (div_le_iff₀ (by positivity : 0 < 24 * z)).mp
    convert hscaled using 1
    ring
  change (1 / (24 * 768064) : ℝ) * N ^ 3 / (a ^ (7 / 2 : ℝ) * z ^ 3) ≤ L
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [hcube]

/-- **Andreev's `n ^ (3 - ε)` lower bound** for every `ε > 0` at block size `m = 2 ^ b / b`
[Hastad1998, abstract and §1, author's PDF p. 1]. -/
theorem pow_three_sub_le_formulaSize_andreev :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, B₁, hB₁⟩ := andreev_almost_cubic_formulaSize_lower_bound
  have hr := Real.one_lt_rpow one_lt_two hε
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (1 / c) 7 hr)
  refine ⟨max B₁ (max B₂ 2), fun b hb => ?_⟩
  let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
  obtain ⟨hN, _, hlog_lo, hlog_hi⟩ := andreev_input_bounds b
  have hN0 : 0 < N := by positivity
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
  have hlog : 2 ≤ Real.logb 2 N := hb'.trans hlog_lo
  have hloglog0 : 0 < Real.logb 2 (Real.logb 2 N) := Real.logb_pos one_lt_two (by linarith)
  have hloglog : Real.logb 2 (Real.logb 2 N) ≤ b := by
    have h2b : Real.logb 2 N ≤ (2 : ℝ) ^ b :=
      hlog_hi.trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b)))
    generalize Real.logb 2 N = L at hlog h2b ⊢
    real_log [Real.logb, h2b]
  have h74 : (Real.logb 2 N) ^ (7 / 2 : ℝ) ≤ (Real.logb 2 N) ^ (4 : ℕ) := by real_log
  have hD : (Real.logb 2 N) ^ (7 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 3 ≤
      ((b : ℝ) + 1) ^ 7 := by
    have hu : (Real.logb 2 N) ^ (4 : ℕ) ≤ ((b : ℝ) + 1) ^ 4 := by gcongr
    have hv : (Real.logb 2 (Real.logb 2 N)) ^ 3 ≤ ((b : ℝ) + 1) ^ 3 := by gcongr; linarith
    calc
      _ ≤ ((b : ℝ) + 1) ^ 4 * ((b : ℝ) + 1) ^ 3 := by
        exact mul_le_mul (h74.trans hu) hv (by positivity) (by positivity)
      _ = _ := by ring
  have hpow : ((2 : ℝ) ^ ε) ^ b ≤ N ^ ε := by
    have hN' : (2 : ℝ) ^ b ≤ N := hN
    real_log [hN']
  have hden : (Real.logb 2 N) ^ (7 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 3 ≤ c * N ^ ε := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact ((div_le_div_of_nonneg_right hD hc.le).trans (by
      simpa only [div_eq_mul_inv, one_mul, mul_one, mul_comm] using (hB₂ b (by
        omega)).le)).trans hpow
  calc
    N ^ (3 - ε) = (c * N ^ 3) / (c * N ^ ε) := by real_log
    _ ≤ (c * N ^ 3) /
          ((Real.logb 2 N) ^ (7 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 3) := by gcongr
    _ ≤ _ := hB₁ b (by omega)

end CubicAndAlmostCubicBounds

end Cslib.Circuits.Boolean
