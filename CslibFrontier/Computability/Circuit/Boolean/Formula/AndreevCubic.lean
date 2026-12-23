/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Formula.Counting
import CslibFrontier.Computability.Circuit.Boolean.Formula.HastadShrinkage
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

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
  set bad := Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
    ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅
  have hsum1 : rpProb p badᶜ + rpProb p bad = 1 :=
    (Finset.sum_compl_add_sum bad (rpWeight p)).trans (sum_rpWeight p)
  have hgood_prob : (1 / 2 : ℝ) ≤ rpProb p badᶜ := by linarith
  have hgood_lb (ρ : PartialAssignment (Fin (2 ^ b + b * m))) (hρ : ρ ∈ badᶜ) :
      (formulaSize h : ℝ) ≤
        (formulaSize ((andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill) : ℝ) := by
    let σ := union (andreevFixTable b m h) ρ
    have hblocks_σ (j : Fin b) : (σ.free ∩ andreevBlock b m j).Nonempty := by
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp fun hempty =>
        Finset.mem_compl.mp hρ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hempty⟩)
      rw [Finset.mem_inter, PartialAssignment.mem_free] at hi
      have hi0 := PartialAssignment.mem_free.mp
        (andreevBlock_subset_free_andreevFixTable b m h j hi.2)
      exact ⟨i, Finset.mem_inter.mpr ⟨PartialAssignment.mem_free.mpr (by simp [σ, hi0, hi.1]),
        hi.2⟩⟩
    rw [show (andreev b m ∘ (andreevFixTable b m h).fill) ∘ ρ.fill = andreev b m ∘ σ.fill from
      funext fun w => by simp only [Function.comp_apply, σ, fill_union]]
    exact_mod_cast formulaSize_le_of_andreevBlock_nonempty (fun _ _ hv => by simp [σ, hv]) hblocks_σ
  calc
    (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤ rpProb p badᶜ * (formulaSize h : ℝ) := by gcongr
    _ = rpExpect p (fun ρ => (formulaSize h : ℝ) * (if ρ ∈ badᶜ then 1 else 0)) := by
      rw [mul_comm, rpExpect_const_mul, rpExpect_indicator]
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
  intro N
  have hN_ge : (2 ^ b : ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.le_add_right (2 ^ b) (b * (2 ^ b / b))
  have hN_le : N ≤ 2 * (2 ^ b : ℝ) := by
    dsimp only [N]
    have := Nat.mul_div_le (2 ^ b) b
    exact_mod_cast (by omega : 2 ^ b + b * (2 ^ b / b) ≤ 2 * 2 ^ b)
  exact ⟨hN_ge, hN_le, by real_log [Real.logb, hN_ge], by real_log [Real.logb, hN_le]⟩

private theorem andreev_block_size_bounds {b : ℕ} (hb : 1 ≤ b)
    (hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b) :
    let m := 2 ^ b / b
    1 ≤ m ∧ (2 ^ b : ℝ) / (2 * (b : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ (2 ^ b : ℝ) / (b : ℝ) := by
  let m := 2 ^ b / b
  have h2b_ge : 4 * b ^ 2 ≤ 2 ^ b :=
    (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hb (by norm_num))).trans hpoly6
  have hdiv : 2 ^ b < b * (m + 1) := Nat.lt_mul_div_succ (2 ^ b) (by omega)
  refine ⟨Nat.div_pos (by nlinarith) hb, ?_,
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self (2 ^ b) b)⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (by nlinarith : 2 ^ b ≤ m * (2 * b))

private theorem andreev_shrinkage_sandwich {b m : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp15 : p ≤ 1 / 5) (h : BooleanFunction b)
    (hbad : rpProb p (Finset.univ.filter fun ρ : PartialAssignment (Fin (2 ^ b + b * m)) =>
      ∃ j : Fin b, (ρ.free ∩ andreevBlock b m j) = ∅) ≤ 1 / 2) :
    (formulaSize h : ℝ) / 2 - 1 ≤
      12001 * p ^ 2 * (formulaSize (andreev b m) : ℝ) * Real.logb 2 (1 / p) *
        Real.sqrt (Real.logb 2 (1 / p)) := by
  set g : BooleanFunction (2 ^ b + b * m) := andreev b m ∘ (andreevFixTable b m h).fill
  set L : ℝ := (formulaSize (andreev b m) : ℝ)
  set a := Real.logb 2 (1 / p)
  have hexp_lb : (1 / 2 : ℝ) * (formulaSize h : ℝ) ≤
      rpExpect p (fun ρ => (formulaSize (g ∘ ρ.fill) : ℝ)) :=
    half_formulaSize_le_rpExpect_andreevFixTable hp0.le (by linarith) h hbad
  obtain ⟨f, hf_comp, hf_sz⟩ := exists_computes_leafSize_eq g
  have hexp_ub := expected_formulaSize_restrict_le hp0 (by linarith) f
  rw [show f.eval interpretation = g from funext hf_comp] at hexp_ub
  have hLf_le : (f.leafSize : ℝ) ≤ L :=
    hf_sz ▸ Nat.cast_le.mpr (formulaSize_comp_fill_le (andreev b m) (andreevFixTable b m h))
  have h1p_ge5 : (5 : ℝ) ≤ 1 / p := (le_div_iff₀ hp0).mpr (by linarith)
  have ha : 1 ≤ a := (Real.logb_self_eq_one one_lt_two).symm.trans_le
    (Real.logb_le_logb_of_le one_lt_two (by norm_num) (by linarith))
  have hsqrt : 1 ≤ Real.sqrt a := Real.sqrt_one ▸ Real.sqrt_le_sqrt ha
  have hM_bound : Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) ≤ a :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (max_le (by linarith) (min_le_left _ _))
  have hM_nonneg : 0 ≤ Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) :=
    Real.logb_nonneg one_lt_two ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
  have hterm1 :
      12000 * p ^ 2 * (f.leafSize : ℝ) * Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ))) *
          Real.sqrt (Real.logb 2 (max 2 (min (1 / p) (f.leafSize : ℝ)))) ≤
        12000 * p ^ 2 * L * a * Real.sqrt a := by gcongr
  have hterm2 : 2 * p * Real.sqrt (f.leafSize : ℝ) ≤ 2 * p * Real.sqrt L := by gcongr
  have habs : 2 * p * Real.sqrt L ≤ p ^ 2 * L + 1 := by
    have hsq : (p * Real.sqrt L) ^ 2 = p ^ 2 * L := by rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg (p * Real.sqrt L - 1), hsq]
  have hquad : p ^ 2 * L ≤ p ^ 2 * L * a * Real.sqrt a :=
    (le_mul_of_one_le_right (by positivity) ha).trans
      (le_mul_of_one_le_right (by positivity) hsqrt)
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
  exact ⟨hloglogN_ge, hlog2b_le, by real_log [Real.logb, h1p_le_2b]⟩

private theorem andreev_quadratic_term_le {L p N : ℝ}
    (hL : 0 ≤ L) (hp : 0 ≤ p) {a z : ℝ} (ha : 0 < a)
    (hlog₀ : 0 ≤ Real.logb 2 (1 / p)) (hlog : Real.logb 2 (1 / p) ≤ a)
    (hp_le : p ≤ 8 * a * z / N) :
    12001 * p ^ 2 * L * Real.logb 2 (1 / p) * Real.sqrt (Real.logb 2 (1 / p)) ≤
      768064 * L * (a ^ (7 / 2 : ℝ) * z ^ 2) / N ^ 2 := by
  have hrpow : a ^ (7 / 2 : ℝ) = a ^ 3 * Real.sqrt a := by real_log
  calc
    _ ≤ 12001 * (8 * a * z / N) ^ 2 * L * a * Real.sqrt a := by gcongr
    _ = 768064 * L * ((a ^ 3 * Real.sqrt a) * z ^ 2) / N ^ 2 := by ring
    _ = _ := by rw [← hrpow]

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
  dsimp only
  have hb64 : 64 ≤ b := by omega
  have hpoly6 : 1000000 * b ^ 6 ≤ 2 ^ b :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : b ≤ b + 1) 6)).trans (hB₁ _ (by omega))
  obtain ⟨h, hh⟩ := hB₀ b (by omega)
  set m := 2 ^ b / b
  set N : ℝ := ((2 ^ b + b * m : ℕ) : ℝ)
  obtain ⟨hm_pos_nat, hm_ge, hm_le⟩ := andreev_block_size_bounds (by omega) hpoly6
  have h2b_m : (2 ^ b : ℝ) ≤ (m : ℝ) * (2 * b) :=
    (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * b)).mp hm_ge
  obtain ⟨_, hN_le, hlogN_ge, _⟩ := andreev_input_bounds b
  let p : ℝ := Real.log (2 * (b : ℝ)) / (m : ℝ)
  have hlog_pos := Real.log_pos (by exact_mod_cast (show 1 < 2 * b by omega) : (1 : ℝ) < 2 * b)
  have hp0 : 0 < p := div_pos hlog_pos (by positivity)
  have hp15 : p ≤ 1 / 5 := by
    have h20 : (20 : ℝ) * b ^ 2 ≤ 2 ^ b := by
      exact_mod_cast (Nat.mul_le_mul (by norm_num)
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hpoly6
    exact (div_le_iff₀ (by positivity)).mpr (by
      linarith [(Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * b)).trans
        (sub_le_self _ zero_le_one), le_of_mul_le_mul_right (by linarith [h20, h2b_m] :
        10 * (b : ℝ) * (2 * b) ≤ (m : ℝ) * (2 * b)) (by positivity : (0 : ℝ) < 2 * b)])
  have hbad := rpProb_exists_block_empty_le_of_log hp0.le (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (andreevBlock b m) (fun j => (card_andreevBlock b m j).ge) (by
      rw [Fintype.card_fin, show (b : ℝ) / (1 / 2) = 2 * (b : ℝ) by ring]
      exact (mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0)).symm.le)
  have hmain_ineq := andreev_shrinkage_sandwich hp0 hp15 h hbad
  obtain ⟨hloglogN_ge, hlog2b_le, hlogp_le_b⟩ :=
    andreev_restriction_log_bounds hb64 hlogN_ge hm_le rfl hlog_pos hp0
  set L : ℝ := (formulaSize (andreev b m) : ℝ)
  set a := Real.logb 2 N
  set z := Real.logb 2 a
  have ha : 0 < a := hlogN_ge.trans_lt' (by positivity)
  have hz : 0 < z := by linarith [show 6 ≤ z from hloglogN_ge]
  have hK : 2 * ((Nat.log 2 b : ℝ) + 3) ≤ 3 * z := by
    have hnb : (Nat.log 2 b : ℝ) ≤ z := (Real.natLog_le_logb b 2).trans
      (Real.logb_le_logb_of_le one_lt_two (by positivity) hlogN_ge)
    linarith [show 6 ≤ z from hloglogN_ge]
  have hfour : 4 ≤ formulaSize h := Nat.le_of_mul_le_mul_left
    ((by nlinarith [Nat.log_le_self 2 b, Nat.le_self_pow (by decide : 6 ≠ 0) b] :
      2 * (Nat.log 2 b + 3) * 4 ≤ 2 ^ b).trans hh) (by omega)
  have hhReal : (2 ^ b : ℝ) ≤ 2 * ((Nat.log 2 b : ℝ) + 3) * (formulaSize h : ℝ) := by
    exact_mod_cast hh
  have hbase : N / (24 * z) ≤ (formulaSize h : ℝ) / 4 := (div_le_iff₀ (by positivity)).mpr
    (by linarith [hN_le, hhReal, mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg (formulaSize h))])
  have hN_am : N ≤ 4 * a * (m : ℝ) := by
    linarith [hN_le, h2b_m, mul_le_mul_of_nonneg_left hlogN_ge (Nat.cast_nonneg m)]
  have hp_bound : p ≤ 8 * a * z / N := (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by linarith [mul_le_mul hlog2b_le hN_am (by positivity) (by positivity)])
  have hq := hmain_ineq.trans (andreev_quadratic_term_le (by positivity : 0 ≤ L) hp0.le ha
    (Real.logb_nonneg one_lt_two ((le_div_iff₀ hp0).mpr (by linarith)))
    (hlogp_le_b.trans hlogN_ge) hp_bound)
  have hq_lb : (formulaSize h : ℝ) / 4 ≤ 768064 * L * (a ^ (7 / 2 : ℝ) * z ^ 2) / N ^ 2 := by
    cast_linarith [hq]
  have hcube := (div_le_div_iff₀ (by positivity : 0 < 24 * z) (by positivity : 0 < N ^ 2)).mp
    (hbase.trans hq_lb)
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hcube])

/-- **Andreev's `n ^ (3 - ε)` lower bound** for every `ε > 0` at block size `m = 2 ^ b / b`
[Hastad1998, abstract and §1, author's PDF p. 1]. -/
theorem pow_three_sub_le_formulaSize_andreev :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
      ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ) ^ (3 - ε) ≤
        (formulaSize (andreev b (2 ^ b / b)) : ℝ) := by
  intro ε hε
  obtain ⟨c, hc, B₁, hB₁⟩ := andreev_almost_cubic_formulaSize_lower_bound
  obtain ⟨B₂, hB₂⟩ := eventually_atTop.mp
    (eventually_mul_add_one_pow_lt_pow (1 / c) 7 (Real.one_lt_rpow one_lt_two hε))
  refine ⟨max B₁ (max B₂ 2), fun b hb => ?_⟩
  let N : ℝ := ((2 ^ b + b * (2 ^ b / b) : ℕ) : ℝ)
  obtain ⟨hN, _, hlog_lo, hlog_hi⟩ := andreev_input_bounds b
  have hN0 : 0 < N := by positivity
  have hlog : 2 ≤ Real.logb 2 N :=
    (by exact_mod_cast (show 2 ≤ b by omega) : (2 : ℝ) ≤ b).trans hlog_lo
  have hloglog0 : 0 < Real.logb 2 (Real.logb 2 N) := Real.logb_pos one_lt_two (by linarith)
  have hloglog : Real.logb 2 (Real.logb 2 N) ≤ b := by
    have h2b : Real.logb 2 N ≤ (2 : ℝ) ^ b :=
      hlog_hi.trans (by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := b)))
    generalize Real.logb 2 N = L at hlog h2b ⊢
    real_log [Real.logb, h2b]
  have hD : (Real.logb 2 N) ^ (7 / 2 : ℝ) * (Real.logb 2 (Real.logb 2 N)) ^ 3 ≤
      ((b : ℝ) + 1) ^ 7 := by
    have hu : (Real.logb 2 N) ^ (7 / 2 : ℝ) ≤ ((b : ℝ) + 1) ^ 4 :=
      (by real_log : (Real.logb 2 N) ^ (7 / 2 : ℝ) ≤ (Real.logb 2 N) ^ (4 : ℕ)).trans (by gcongr)
    have hv : (Real.logb 2 (Real.logb 2 N)) ^ 3 ≤ ((b : ℝ) + 1) ^ 3 :=
      pow_le_pow_left₀ hloglog0.le (by linarith) 3
    exact (mul_le_mul hu hv (by positivity) (by positivity)).trans_eq (by ring)
  have hN' : (2 : ℝ) ^ b ≤ N := hN
  have hpow : ((2 : ℝ) ^ ε) ^ b ≤ N ^ ε := by real_log [hN']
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
