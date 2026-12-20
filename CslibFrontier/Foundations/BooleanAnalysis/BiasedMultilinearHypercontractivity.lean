/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `p`-biased multilinear and `2`-to-`2m` global hypercontractivity

This module proves the multilinear `2`-to-`2m` `p`-biased inequality and deduces `r`-global
`2`-to-`2m` `p`-biased hypercontractivity at a general multiplicative criterion as well as
explicit logarithmic and power noise rates, building on
`CslibFrontier.Foundations.BooleanAnalysis.BiasedGlobalHypercontractivity` [ODonnell2014].

## Main definitions

* `Cslib.BitString.multilinearWeight`: the multilinear `2`-to-`2m` multiplicity weights
  `w_0 = 1`, `w_s = ((8 / 3) m) ^ s / s! · M_p ^ (2 s - 2)`.

## Main results

* `Cslib.BitString.multilinear_two_to_2m`: multilinear `2`-to-`2m` `p`-biased inequality.
* `Cslib.BitString.global_two_to_2m_of_criterion`,
  `Cslib.BitString.biasedLpNorm_two_mul_le_of_criterion`: `r`-global `2`-to-`2m`
  hypercontractivity under the general criterion.
* `Cslib.BitString.global_two_to_2m_log_rate`: explicit logarithmic rate
  `ρ = √(3 log(m r²) / 8) / (m r)` for `r ≥ 1`.
* `Cslib.BitString.global_two_to_2m_power_rate`: explicit power rate
  `ρ = √(3 / (8 m)) · r ^ (-(1 - 1 / m))` for `r ≥ 2 ^ (m / 2)`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section MultilinearTwoToTwoM

/-- Multiplicity weights for multilinear `2`-to-`2m` `p`-biased hypercontractivity:
`w_0 = 1` and `w_s = ((8 / 3) m)^s / s! · M_p^(2 s - 2)` for `s ≥ 1`. -/
@[expose] noncomputable def multilinearWeight (m : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 1 else ((8 / 3 : ℝ) * m) ^ s / (s.factorial : ℝ) * biasedMaxAbs p ^ (2 * s - 2)

/-- Positivity of `multilinearWeight m p s` for `m ≥ 1` and `0 < p < 1`. -/
theorem multilinearWeight_pos {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (s : ℕ) :
    0 < multilinearWeight m p s := by
  have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  unfold multilinearWeight
  split_ifs <;> positivity

/-- The `r`-th elementary symmetric sum `e_r(z) = ∑_{|I| = r} ∏_{j ∈ I} z_j` on `Fin m`. -/
private def elemSym {m : ℕ} (z : Fin m → ℝ) (r : ℕ) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin m)).powersetCard r, ∏ j ∈ I, z j

private theorem elemSym_zero {m : ℕ} (z : Fin m → ℝ) : elemSym z 0 = 1 := by
  simp [elemSym]

private theorem elemSym_nonneg {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) (r : ℕ) :
    0 ≤ elemSym y r :=
  sum_nonneg fun _ _ => prod_nonneg fun j _ => hy j

/-- Splits a sum over all `I : Finset (Fin m)` by cardinality into `range (m + 1)`. -/
private theorem sum_finset_eq_sum_powersetCard {m : ℕ} (f : Finset (Fin m) → ℝ) :
    ∑ I : Finset (Fin m), f I = ∑ r ∈ range (m + 1), ∑ I ∈ univ.powersetCard r, f I := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (m + 1)) (g := card)
    fun I _ => mem_range.2 (Nat.lt_succ_of_le (by simpa using I.card_le_univ))]
  refine sum_congr rfl fun r _ => sum_congr ?_ fun _ _ => rfl
  ext I
  simp [mem_powersetCard]

/-- Expansion `∏_{j : Fin m} (1 + z_j t) = ∑_{r = 0}^m e_r(z) t^r`. -/
private theorem prod_one_add_mul_eq_sum_elemSym {m : ℕ} (z : Fin m → ℝ) (t : ℝ) :
    (∏ j : Fin m, (1 + z j * t)) = ∑ r ∈ range (m + 1), elemSym z r * t ^ r := by
  rw [Finset.prod_one_add, Finset.powerset_univ, sum_finset_eq_sum_powersetCard]
  refine sum_congr rfl fun r _ => ?_
  rw [elemSym, sum_mul]
  refine sum_congr rfl fun I hI => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, (mem_powersetCard.1 hI).2]

/-- Cauchy–Schwarz bound `e_r(z)² ≤ C(m, r) e_r(z²)`. -/
private theorem elemSym_sq_le_choose_mul {m : ℕ} (z : Fin m → ℝ) (r : ℕ) :
    elemSym z r ^ 2 ≤ (m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r := by
  simpa [elemSym, Finset.prod_pow] using
    Finset.sum_mul_sq_le_sq_mul_sq ((univ : Finset (Fin m)).powersetCard r)
      (fun _ => (1 : ℝ)) (fun I => ∏ j ∈ I, z j)

/-- Disjoint-pair inequality `C(a + b, a) e_{a+b}(y) ≤ e_a(y) e_b(y)` for nonnegative `y`. -/
private theorem choose_mul_elemSym_le_mul {m : ℕ} {y : Fin m → ℝ} (hy : ∀ j, 0 ≤ y j) (a b : ℕ) :
    ((a + b).choose a : ℝ) * elemSym y (a + b) ≤ elemSym y a * elemSym y b := by
  have hkeep : ∑ p ∈ ((univ : Finset (Fin m)).powersetCard a ×ˢ
        (univ : Finset (Fin m)).powersetCard b).filter (fun p => Disjoint p.1 p.2),
        (∏ j ∈ p.1, y j) * ∏ j ∈ p.2, y j ≤ elemSym y a * elemSym y b := by
    rw [elemSym, elemSym, sum_mul_sum, ← sum_product']
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => mul_nonneg (prod_nonneg fun _ _ => hy _) (prod_nonneg fun _ _ => hy _)
  refine le_trans (le_of_eq ?_) hkeep
  have hlhs : ((a + b).choose a : ℝ) * elemSym y (a + b) =
      ∑ p ∈ ((univ : Finset (Fin m)).powersetCard (a + b) ×ˢ
        (univ : Finset (Fin m)).powersetCard a).filter (fun p => p.2 ⊆ p.1),
        ∏ j ∈ p.1, y j := by
    rw [elemSym, mul_sum, sum_filter, Finset.sum_product]
    refine sum_congr rfl fun C hC => ?_
    have hfilt : ((univ : Finset (Fin m)).powersetCard a).filter (· ⊆ C) = C.powersetCard a := by
      ext A
      simp [mem_powersetCard, and_comm]
    dsimp only
    rw [← sum_filter, hfilt, sum_const, card_powersetCard, (mem_powersetCard.1 hC).2, nsmul_eq_mul]
  rw [hlhs]
  refine Finset.sum_nbij' (fun p => (p.2, p.1 \ p.2)) (fun q => (q.1 ∪ q.2, q.1)) ?_ ?_ ?_ ?_ ?_
  · intro ⟨C, A⟩ hp
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hp ⊢
    refine ⟨⟨hp.1.2, ?_⟩, disjoint_sdiff_self_right⟩
    rw [card_sdiff_of_subset hp.2, hp.1.1, hp.1.2]
    exact Nat.add_sub_cancel_left a b
  · intro ⟨A, B⟩ hq
    simp only [mem_filter, mem_product, mem_powersetCard, subset_univ, true_and] at hq ⊢
    exact ⟨⟨by rw [card_union_of_disjoint hq.2, hq.1.1, hq.1.2], hq.1.1⟩, subset_union_left⟩
  · intro ⟨C, A⟩ hp
    exact Prod.ext (union_sdiff_of_subset (mem_filter.1 hp).2) rfl
  · intro ⟨A, B⟩ hq
    exact Prod.ext rfl (union_sdiff_cancel_left (mem_filter.1 hq).2)
  · intro ⟨C, A⟩ hp
    rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset (mem_filter.1 hp).2]

private theorem choose_mul_factorial_le_pow (m r : ℕ) :
    (m.choose r : ℝ) * (r.factorial : ℝ) ≤ (m : ℝ) ^ r := by
  exact_mod_cast
    (mul_comm (m.choose r) r.factorial ▸ Nat.descFactorial_eq_factorial_mul_choose m r ▸
      Nat.descFactorial_le_pow m r)

/-- Weights `α_1 = 3 / 2`, `α_r = 3 · 2^(r - 1)` for `r ≥ 2`. -/
private noncomputable def alphaSeq (r : ℕ) : ℝ :=
  if r ≤ 1 then 3 / 2 else 3 * (2 : ℝ) ^ (r - 1)

private theorem alphaSeq_pos (r : ℕ) : 0 < alphaSeq r := by
  unfold alphaSeq; split_ifs <;> positivity

private theorem sum_inv_alphaSeq (m : ℕ) (hm : 1 ≤ m) :
    ∑ r ∈ Icc 1 m, (alphaSeq r)⁻¹ = 1 - 1 / (3 * (2 : ℝ) ^ (m - 1)) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [alphaSeq]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [alphaSeq, show ¬ k + 1 ≤ 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
    rw [show (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) from by rw [← pow_succ', Nat.sub_add_cancel hk]]
    field_simp
    ring

/-- First step of the quadratic-term bound: dominates the double sum by `(∑ U_r)²`. -/
private theorem one_dim_quad_step1 {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (z : Fin m → ℝ) :
    ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
      ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
        elemSym z r * elemSym z l ≤
      (∑ r ∈ Icc 1 m,
        biasedMaxAbs p ^ (r - 1) * √((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r)) ^ 2 := by
  have hM : 0 ≤ biasedMaxAbs p := Real.sqrt_nonneg _
  have habs (k : ℕ) : |elemSym z k| ≤ √((m.choose k : ℝ) * elemSym (fun j => z j ^ 2) k) :=
    Real.le_sqrt_of_sq_le (sq_abs (elemSym z k) ▸ elemSym_sq_le_choose_mul z k)
  rw [sq, sum_mul_sum]
  refine sum_le_sum fun r hr => sum_le_sum fun l hl => ?_
  have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
  have hl1 : 1 ≤ l := (mem_Icc.1 hl).1
  have hμ := abs_biasedBasis_pow_mean_le hp hp1 (k := r + l) (by omega)
  have hpowM : biasedMaxAbs p ^ (r + l - 2) =
      biasedMaxAbs p ^ (r - 1) * biasedMaxAbs p ^ (l - 1) := by
    rw [← pow_add, show r + l - 2 = (r - 1) + (l - 1) by omega]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_mul hμ (habs r) (abs_nonneg _) (by positivity))
    (habs l) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [hpowM]
  ring

/-- Quadratic-term bound in the 1D multilinear `2m`-norm inequality. -/
private theorem one_dim_quad_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m,
      ((1 - p) * biasedBasis p false ^ (r + l) + p * biasedBasis p true ^ (r + l)) *
        elemSym z r * elemSym z l ≤
      ∑ s ∈ Icc 1 m, alphaSeq s * ((m : ℝ) ^ s / (s.factorial : ℝ) *
        biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s) := by
  let U : ℕ → ℝ := fun r =>
    biasedMaxAbs p ^ (r - 1) * √((m.choose r : ℝ) * elemSym (fun j => z j ^ 2) r)
  refine (one_dim_quad_step1 hp hp1 z).trans ?_
  have hU_eq : ∑ r ∈ Icc 1 m, U r =
      ∑ r ∈ Icc 1 m, (√(alphaSeq r))⁻¹ * (√(alphaSeq r) * U r) :=
    sum_congr rfl fun r _ => (inv_mul_cancel_left₀ (Real.sqrt_pos.2 (alphaSeq_pos r)).ne' _).symm
  have hcs := hU_eq ▸ Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 m)
    (fun r => (√(alphaSeq r))⁻¹) (fun r => √(alphaSeq r) * U r)
  have hA_le : ∑ r ∈ Icc 1 m, ((√(alphaSeq r))⁻¹) ^ 2 ≤ 1 := by
    have hinv : ∑ r ∈ Icc 1 m, ((√(alphaSeq r))⁻¹) ^ 2 = ∑ r ∈ Icc 1 m, (alphaSeq r)⁻¹ :=
      sum_congr rfl fun r _ => by rw [inv_pow, Real.sq_sqrt (alphaSeq_pos r).le]
    rw [hinv, sum_inv_alphaSeq m (by omega)]
    have : (0 : ℝ) < 1 / (3 * (2 : ℝ) ^ (m - 1)) := by positivity
    linarith
  have hB_le : ∑ r ∈ Icc 1 m, (√(alphaSeq r) * U r) ^ 2 ≤
      ∑ s ∈ Icc 1 m, alphaSeq s * ((m : ℝ) ^ s / (s.factorial : ℝ) *
        biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s) := by
    refine sum_le_sum fun r hr => ?_
    have hr1 : 1 ≤ r := (mem_Icc.1 hr).1
    have henn : 0 ≤ elemSym (fun j => z j ^ 2) r := elemSym_nonneg (fun j => sq_nonneg (z j)) r
    have hch : (m.choose r : ℝ) ≤ (m : ℝ) ^ r / r.factorial :=
      (le_div_iff₀ (by positivity)).2 (choose_mul_factorial_le_pow m r)
    rw [mul_pow, Real.sq_sqrt (alphaSeq_pos r).le, mul_pow, ← pow_mul,
      show (r - 1) * 2 = 2 * r - 2 by omega, Real.sq_sqrt (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (alphaSeq_pos r).le
    have hM : 0 ≤ biasedMaxAbs p := Real.sqrt_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hch henn)
      (pow_nonneg hM (2 * r - 2))
    exact h1.trans_eq (by ring)
  exact hcs.trans ((mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) hA_le).trans hB_le)

/-- Auxiliary `W_s = m^s / s! · M_p^(2s - 2) · e_s(z²)`. -/
private noncomputable def multilinearBasisTerm {m : ℕ} (p : ℝ) (z : Fin m → ℝ) (s : ℕ) : ℝ :=
  (m : ℝ) ^ s / (s.factorial : ℝ) * biasedMaxAbs p ^ (2 * s - 2) * elemSym (fun j => z j ^ 2) s

private theorem multilinearBasisTerm_nonneg {m : ℕ} {p : ℝ}
    (z : Fin m → ℝ) (s : ℕ) : 0 ≤ multilinearBasisTerm p z s :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) _))
    (elemSym_nonneg (fun j => sq_nonneg (z j)) s)

/-- Elementary-symmetric square bound
`e_{a + b}(z)² ≤ (m^a/a!)(m^b/b!)/C(a+b,a)² e_a(z²) e_b(z²)`. -/
private theorem elemSym_sq_le_factorial_mul {m : ℕ} (z : Fin m → ℝ) (a b : ℕ) :
    elemSym z (a + b) ^ 2 ≤
      ((m : ℝ) ^ a / a.factorial * ((m : ℝ) ^ b / b.factorial) / ((a + b).choose a : ℝ) ^ 2) *
        (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b) := by
  have hch : (0 : ℝ) < ((a + b).choose a : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hbin : ((a + b).choose a : ℝ) * a.factorial * b.factorial = (a + b).factorial := by
    exact_mod_cast
      (Nat.add_sub_cancel_left a b ▸ Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b))
  have hcf : (m.choose (a + b) : ℝ) ≤ (m : ℝ) ^ (a + b) / (a + b).factorial :=
    (le_div_iff₀ (by positivity)).2 (choose_mul_factorial_le_pow m (a + b))
  have h3 : (m.choose (a + b) : ℝ) / ((a + b).choose a : ℝ) ≤
      (m : ℝ) ^ a / a.factorial * ((m : ℝ) ^ b / b.factorial) / ((a + b).choose a : ℝ) ^ 2 := by
    refine (div_le_div_of_nonneg_right hcf hch.le).trans_eq ?_
    rw [pow_add, ← hbin]
    field_simp
  have h2 : elemSym (fun j => z j ^ 2) (a + b) ≤
      elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b / ((a + b).choose a : ℝ) :=
    (le_div_iff₀ hch).2 (by
      linarith [choose_mul_elemSym_le_mul (y := fun j => z j ^ 2) (fun j => sq_nonneg (z j)) a b])
  calc elemSym z (a + b) ^ 2
      ≤ (m.choose (a + b) : ℝ) * (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b /
          ((a + b).choose a : ℝ)) :=
        (elemSym_sq_le_choose_mul z (a + b)).trans
          (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ = ((m.choose (a + b) : ℝ) / ((a + b).choose a : ℝ)) *
          (elemSym (fun j => z j ^ 2) a * elemSym (fun j => z j ^ 2) b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (elemSym_nonneg (fun j => sq_nonneg _) a)
          (elemSym_nonneg (fun j => sq_nonneg _) b))

/-- Single-term product bound `2 |μ_r| |e_r(z)| ≤ 2 / C(r, a) · √(W_a W_b)` for `a + b = r`. -/
private theorem single_linear_term_le {m : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * |(1 - p) * biasedBasis p false ^ (a + b) + p * biasedBasis p true ^ (a + b)| *
      |elemSym z (a + b)| ≤
      2 / ((a + b).choose a : ℝ) *
        √(multilinearBasisTerm p z a * multilinearBasisTerm p z b) := by
  set r := a + b
  have hμ := abs_biasedBasis_pow_mean_le hp hp1 (k := r) (by omega)
  have habs : biasedMaxAbs p ^ (r - 2) * |elemSym z r| ≤
      (r.choose a : ℝ)⁻¹ * √(multilinearBasisTerm p z a * multilinearBasisTerm p z b) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (r.choose a : ℝ)⁻¹),
      ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs, inv_pow]
    refine (mul_le_mul_of_nonneg_left (elemSym_sq_le_factorial_mul z a b) (sq_nonneg _)).trans_eq ?_
    rw [← pow_mul, show (r - 2) * 2 = (2 * a - 2) + (2 * b - 2) by omega, pow_add]
    unfold multilinearBasisTerm
    ring
  calc 2 * |(1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r| * |elemSym z r|
      ≤ 2 * (biasedMaxAbs p ^ (r - 2) * |elemSym z r|) := by
        nlinarith [abs_nonneg (elemSym z r)]
    _ ≤ 2 * ((r.choose a : ℝ)⁻¹ * √(multilinearBasisTerm p z a * multilinearBasisTerm p z b)) := by
        linarith
    _ = _ := by ring

/-- Coefficient contribution from the linear sum to each `s ≥ 1`. -/
private noncomputable def linCoeff (s : ℕ) : ℝ :=
  if s = 1 then 7 / 6 else if s = 2 then 11 / 10 else 1

/-- Weight of `W_s` coming from linear term `r` in the 1D multilinear bound. -/
private noncomputable def linSplitCoeff (r s : ℕ) : ℝ :=
  if r = 2 then if s = 1 then 1 else 0
  else if r = 3 then (if s = 1 then 1 / 6 else 0) + (if s = 2 then 2 / 3 else 0)
  else ((r.choose (r / 2) : ℝ))⁻¹ *
    ((if s = r / 2 then 1 else 0) + (if s = r - r / 2 then 1 else 0))

/-- Column-sum bound on `linSplitCoeff`: for every `s ≥ 1`, `∑_{r = 2}^m c(r, s) ≤ linCoeff s`. -/
private theorem sum_linSplitCoeff_le (m : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ r ∈ Icc 2 m, linSplitCoeff r s ≤ linCoeff s := by
  have hsupp (T : Finset ℕ) (h0 : ∀ r ∈ Icc 2 m, r ∉ T → linSplitCoeff r s = 0) :
      ∑ r ∈ Icc 2 m, linSplitCoeff r s ≤ ∑ r ∈ T, linSplitCoeff r s := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 2 m) (· ∈ T),
      sum_eq_zero fun r hr => h0 r (mem_filter.1 hr).1 (mem_filter.1 hr).2, add_zero,
      filter_mem_eq_inter]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun r _ _ => by
      unfold linSplitCoeff
      split_ifs <;> positivity
  have hch4 (r : ℕ) (hr : 4 ≤ r) : 4 ≤ r.choose (r / 2) := by
    induction r, hr using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rcases show (k + 1) / 2 = k / 2 ∨ (k + 1) / 2 = k / 2 + 1 by omega with h | h
      · exact ih.trans (h ▸ Nat.choose_le_succ k (k / 2))
      · rw [h, Nat.choose_succ_succ]
        omega
  match s with
  | 0 => omega
  | 1 =>
    refine (hsupp (Icc 2 3) fun r hr hrT => ?_).trans_eq ?_
    · simp only [mem_Icc] at hr hrT
      simp [linSplitCoeff, show r ≠ 2 by omega, show r ≠ 3 by omega,
        show (1 : ℕ) ≠ r / 2 by omega, show (1 : ℕ) ≠ r - r / 2 by omega]
    · rw [Finset.sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
      norm_num [linSplitCoeff, linCoeff]
  | 2 =>
    refine (hsupp (Icc 3 5) fun r hr hrT => ?_).trans_eq ?_
    · simp only [mem_Icc] at hr hrT
      simp [linSplitCoeff, show r ≠ 3 by omega, show (2 : ℕ) ≠ r / 2 by omega,
        show (2 : ℕ) ≠ r - r / 2 by omega]
    · rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Icc_self, sum_singleton]
      norm_num [linSplitCoeff, linCoeff, Nat.choose]
  | s + 3 =>
    refine (hsupp (Icc (2 * s + 5) (2 * s + 7)) fun r _ hrT => ?_).trans ?_
    · simp only [mem_Icc] at hrT
      simp [linSplitCoeff, show s + 3 ≠ r / 2 by omega, show s + 3 ≠ r - r / 2 by omega]
    · have hterm (r : ℕ) (hr : 4 ≤ r) : linSplitCoeff r (s + 3) ≤
          (1 / 4 : ℝ) *
            ((if s + 3 = r / 2 then 1 else 0) + (if s + 3 = r - r / 2 then 1 else 0)) := by
        simp only [linSplitCoeff, show r ≠ 2 by omega, show r ≠ 3 by omega, ↓reduceIte]
        have hinv : ((r.choose (r / 2) : ℝ))⁻¹ ≤ 1 / 4 :=
          (one_div (4 : ℝ)).symm ▸ inv_anti₀ (by norm_num) (by exact_mod_cast hch4 r hr)
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      refine (sum_le_sum fun r hr =>
        hterm r (le_trans (by omega : 4 ≤ 2 * s + 5) (mem_Icc.1 hr).1)).trans ?_
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
        Icc_self, sum_singleton]
      simp only [show (2 * s + 5) / 2 = s + 2 by omega,
        show 2 * s + 5 - (s + 2) = s + 3 by omega,
        show (2 * s + 6) / 2 = s + 3 by omega, show 2 * s + 6 - (s + 3) = s + 3 by omega,
        show (2 * s + 7) / 2 = s + 3 by omega, show 2 * s + 7 - (s + 3) = s + 4 by omega,
        show s + 3 ≠ s + 2 by omega, show s + 3 ≠ s + 4 by omega, ↓reduceIte, linCoeff,
        show s + 3 ≠ 1 by omega, show s + 3 ≠ 2 by omega]
      norm_num

/-- Per-degree linear-term bound `2 μ_r e_r(z) ≤ ∑_s c(r, s) W_s`. -/
private theorem one_dim_linear_term_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ m) :
    2 * (((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r) ≤
      ∑ s ∈ Icc 1 m, linSplitCoeff r s * multilinearBasisTerm p z s := by
  let W := multilinearBasisTerm p z
  have hW_nn (s : ℕ) : 0 ≤ W s := multilinearBasisTerm_nonneg z s
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) two_pos.le).trans ?_
  rw [abs_mul, ← mul_assoc]
  unfold linSplitCoeff
  by_cases h2 : r = 2
  · subst h2
    simp only [↓reduceIte, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_Icc, le_rfl,
      show 1 ≤ m by omega, and_self]
    have hs := single_linear_term_le hp hp1 z (a := 1) (b := 1) le_rfl le_rfl
    simpa [W, Real.sqrt_mul_self (hW_nn 1)] using hs
  · by_cases h3 : r = 3
    · subst h3
      simp only [h2, ↓reduceIte, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_Icc,
        le_rfl, show 1 ≤ m by omega, show 1 ≤ 2 by omega, show 2 ≤ m by omega, and_self]
      have hs := single_linear_term_le hp hp1 z (a := 1) (b := 2) le_rfl (by omega)
      norm_num at hs
      rw [Real.sqrt_mul (hW_nn 1)] at hs
      nlinarith [sq_nonneg (√(W 1) - 2 * √(W 2)), Real.sq_sqrt (hW_nn 1), Real.sq_sqrt (hW_nn 2)]
    · simp only [h2, h3, ↓reduceIte, mul_add, add_mul, sum_add_distrib, ite_mul, mul_ite, mul_one,
        mul_zero, zero_mul, sum_ite_eq', mem_Icc, show 1 ≤ r / 2 by omega, show r / 2 ≤ m by omega,
        show 1 ≤ r - r / 2 by omega, show r - r / 2 ≤ m by omega, and_self]
      rw [← mul_add]
      have hs := single_linear_term_le hp hp1 z (a := r / 2) (b := r - r / 2) (by omega) (by omega)
      rw [show r / 2 + (r - r / 2) = r by omega, Real.sqrt_mul (hW_nn (r / 2))] at hs
      have ham : 2 * (√(W (r / 2)) * √(W (r - r / 2))) ≤ W (r / 2) + W (r - r / 2) := by
        nlinarith [sq_nonneg (√(W (r / 2)) - √(W (r - r / 2))),
          Real.sq_sqrt (hW_nn (r / 2)), Real.sq_sqrt (hW_nn (r - r / 2))]
      refine hs.trans ?_
      rw [div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ham (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Linear-term bound in the 1D multilinear `2m`-norm inequality. -/
private theorem one_dim_linear_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    2 * ∑ r ∈ Icc 2 m,
      ((1 - p) * biasedBasis p false ^ r + p * biasedBasis p true ^ r) * elemSym z r ≤
      ∑ s ∈ Icc 1 m, linCoeff s * multilinearBasisTerm p z s := by
  rw [mul_sum]
  refine (sum_le_sum fun r hr =>
    one_dim_linear_term_bound hm hp hp1 z (mem_Icc.1 hr).1 (mem_Icc.1 hr).2).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_linSplitCoeff_le m (mem_Icc.1 hs).1)
    (multilinearBasisTerm_nonneg z s)

/-- Total coefficient bound `alphaSeq s + linCoeff s ≤ (8 / 3)^s` for all `s ≥ 1`. -/
private theorem alphaSeq_add_linCoeff_le {s : ℕ} (hs : 1 ≤ s) :
    alphaSeq s + linCoeff s ≤ (8 / 3 : ℝ) ^ s := by
  match s with
  | 0 => omega
  | 1 | 2 => norm_num [alphaSeq, linCoeff]
  | s + 3 =>
    have h (k : ℕ) : 3 * (2 : ℝ) ^ (k + 2) + 1 ≤ (8 / 3 : ℝ) ^ (k + 3) := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        change 3 * (2 : ℝ) ^ ((k + 2) + 1) + 1 ≤ (8 / 3 : ℝ) ^ ((k + 3) + 1)
        rw [pow_succ (2 : ℝ) (k + 2), pow_succ (8 / 3 : ℝ) (k + 3)]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) (k + 3)]
    simpa [alphaSeq, linCoeff, show ¬ s + 3 ≤ 1 by omega] using h s

/-- Splits a sum over `range (m + 1)` into the `0`-th term plus `Icc 1 m`. -/
private theorem sum_range_succ_eq_zero_add_Icc (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (m + 1), f r = f 0 + ∑ r ∈ Icc 1 m, f r := by
  have h : range (m + 1) = insert 0 (Icc 1 m) := by
    ext r
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp)]

/-- Polynomial expansion of `∏_j (1 + z_j t)²` into degree `0`, `1`, linear `≥ 2`, and quadratic
terms. -/
private theorem prod_one_add_sq_expand {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) (t : ℝ) :
    (∏ j : Fin m, (1 + z j * t) ^ 2) =
      1 + 2 * t * elemSym z 1 + 2 * ∑ r ∈ Icc 2 m, t ^ r * elemSym z r +
        ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m, t ^ (r + l) * elemSym z r * elemSym z l := by
  rw [Finset.prod_pow, prod_one_add_mul_eq_sum_elemSym, sum_range_succ_eq_zero_add_Icc,
    elemSym_zero, pow_zero, mul_one, add_sq, one_pow, mul_one]
  have h1 : Icc 1 m = insert 1 (Icc 2 m) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  have hquad : (∑ r ∈ Icc 1 m, elemSym z r * t ^ r) ^ 2 =
      ∑ r ∈ Icc 1 m, ∑ l ∈ Icc 1 m, t ^ (r + l) * elemSym z r * elemSym z l := by
    rw [sq]
    sum_ring [pow_add]
  rw [hquad, h1, sum_insert (by simp), pow_one]
  sum_ring

/-- 1D multilinear `2m`-norm inequality in unit form (`a_j = 1`). -/
private theorem one_dim_multilinear_unit {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (z : Fin m → ℝ) :
    (1 - p) * (∏ j : Fin m, (1 + z j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (1 + z j * biasedBasis p true) ^ 2) ≤
      ∑ s ∈ range (m + 1), multilinearWeight m p s * elemSym (fun j => z j ^ 2) s := by
  rw [prod_one_add_sq_expand hm z (biasedBasis p false),
    prod_one_add_sq_expand hm z (biasedBasis p true)]
  refine (le_of_eq ?_).trans
    ((add_le_add (add_le_add (le_refl (1 : ℝ)) (one_dim_linear_bound hm hp hp1 z))
      (one_dim_quad_bound hm hp hp1 z)).trans ?_)
  · conv_rhs =>
      lhs
      lhs
      rw [← add_zero (1 : ℝ), ← mul_zero (2 * elemSym z 1), ← biasedBasis_mean p]
    sum_ring
  · rw [sum_range_succ_eq_zero_add_Icc, elemSym_zero, multilinearWeight, ite_eq_left rfl, mul_one,
      add_assoc, ← sum_add_distrib]
    refine add_le_add le_rfl (sum_le_sum fun s hs => ?_)
    have h1 := mul_le_mul_of_nonneg_right (alphaSeq_add_linCoeff_le (mem_Icc.1 hs).1)
      (multilinearBasisTerm_nonneg (p := p) z s)
    change linCoeff s * multilinearBasisTerm p z s + alphaSeq s * multilinearBasisTerm p z s ≤ _
    refine (by ring : _ = _).trans_le (h1.trans_eq ?_)
    unfold multilinearWeight multilinearBasisTerm
    rw [ite_eq_right (Nat.ne_of_gt (mem_Icc.1 hs).1), mul_pow]
    ring

/-- 1D multilinear `2m`-norm inequality when every `a j ≠ 0`. -/
private theorem one_dim_multilinear_bound_nonzero {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p)
    (hp1 : p < 1) (a b : Fin m → ℝ) (ha : ∀ j, a j ≠ 0) :
    (1 - p) * (∏ j : Fin m, (a j + b j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (a j + b j * biasedBasis p true) ^ 2) ≤
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
  let z : Fin m → ℝ := fun j => b j / a j
  have h1 := mul_le_mul_of_nonneg_left (one_dim_multilinear_unit hm hp hp1 z)
    (prod_nonneg (s := (univ : Finset (Fin m))) fun j _ => sq_nonneg (a j))
  have hlhs (c : ℝ) : (∏ j : Fin m, a j ^ 2) * (∏ j : Fin m, (1 + z j * c) ^ 2) =
      ∏ j : Fin m, (a j + b j * c) ^ 2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      rw [← mul_pow, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (ha j)]
  have hrhs : (∏ j : Fin m, a j ^ 2) *
      (∑ s ∈ range (m + 1), multilinearWeight m p s * elemSym (fun j => z j ^ 2) s) =
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
    rw [mul_sum, sum_finset_eq_sum_powersetCard]
    refine sum_congr rfl fun s _ => ?_
    rw [elemSym, mul_sum, mul_sum]
    refine sum_congr rfl fun I hI => ?_
    rw [(mem_powersetCard.1 hI).2, ← Finset.prod_compl_mul_prod I (fun j => a j ^ 2)]
    have hcancel : (∏ j ∈ I, a j ^ 2) * (∏ j ∈ I, z j ^ 2) = ∏ j ∈ I, b j ^ 2 := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by rw [← mul_pow, mul_div_cancel₀ _ (ha j)]
    rw [mul_left_comm, mul_assoc _ (∏ j ∈ I, a j ^ 2), hcancel, ← mul_assoc]
  rw [mul_add, mul_left_comm _ (1 - p), hlhs, mul_left_comm _ p, hlhs, hrhs] at h1
  exact h1

/-- 1D multilinear `2m`-norm inequality for arbitrary `a, b : Fin m → ℝ`. -/
private theorem one_dim_multilinear_bound {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (a b : Fin m → ℝ) :
    (1 - p) * (∏ j : Fin m, (a j + b j * biasedBasis p false) ^ 2) +
      p * (∏ j : Fin m, (a j + b j * biasedBasis p true) ^ 2) ≤
      ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        (∏ j ∈ Iᶜ, a j ^ 2) * (∏ j ∈ I, b j ^ 2) := by
  let aε : ℝ → Fin m → ℝ := fun ε j => if a j = 0 then ε else a j
  have hcont (j : Fin m) : Continuous (fun ε => aε ε j) := by
    by_cases hj : a j = 0 <;> simp only [aε, hj, ↓reduceIte] <;> fun_prop
  have ha0 : aε 0 = a := funext fun j => by by_cases hj : a j = 0 <;> simp [aε, hj]
  rw [← ha0]
  refine le_of_tendsto_of_tendsto (b := nhdsWithin 0 (Set.Ioi 0))
    (Filter.Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds)
    (Filter.Tendsto.mono_left (Continuous.tendsto ?_ 0) nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi (0 : ℝ)) fun ε hε =>
      one_dim_multilinear_bound_nonzero hm hp hp1 (aε ε) b fun j => by
        by_cases hj : a j = 0 <;> simp [aε, hj, ne_of_gt hε]) <;> fun_prop

/-- Relabels the split multilinear sum on `Fin (n + 1)` into the unified `Fin (n + 1)` index. -/
private theorem multilinear_fin_succ_relabel {m n : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Fin m → (Fin (n + 1) → Bool) → ℝ) :
    let fSub : Finset (Fin m) → Fin m → (Fin n → Bool) → ℝ :=
      fun I j => if j ∈ I then biasedSplitOne p (f j) else biasedSplitZero p (f j)
    ∑ I : Finset (Fin m), multilinearWeight m p I.card *
        ∑ S' : Fin m → Finset (Fin n),
          (∏ i : Fin n, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S' j).card) *
            ∏ j : Fin m, biasedFourierCoeff p (fSub I j) (S' j) ^ 2 =
      ∑ S : Fin m → Finset (Fin (n + 1)),
        (∏ i : Fin (n + 1), multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  intro fSub
  let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => A.map (Fin.succEmb n)
  let cons : Finset (Fin n) → Finset (Fin (n + 1)) := fun A => insert 0 (lift A)
  simp_rw [mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
    (fun q : Finset (Fin m) × (Fin m → Finset (Fin n)) =>
      fun j => if j ∈ q.1 then cons (q.2 j) else lift (q.2 j))
    (fun S => (univ.filter fun j : Fin m => (0 : Fin (n + 1)) ∈ S j,
      fun j => (S j).preimage Fin.succ (Fin.succ_injective n).injOn))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro ⟨I, S'⟩ _
    refine Prod.ext ?_ ?_
    · ext j
      by_cases h : j ∈ I <;> simp [h, cons, lift]
    · funext j
      ext i
      by_cases h : j ∈ I <;> simp [h, cons, lift]
  · intro S _
    funext j
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;>
      (by_cases h0 : (0 : Fin (n + 1)) ∈ S j <;> simp [h0, cons, lift])
  · intro ⟨I, S'⟩ _
    have h0card : (univ.filter fun j : Fin m =>
        (0 : Fin (n + 1)) ∈ (if j ∈ I then cons (S' j) else lift (S' j))) = I := by
      ext j
      by_cases h : j ∈ I <;> simp [h, cons, lift]
    have hsucc (i : Fin n) : (univ.filter fun j : Fin m =>
        i.succ ∈ (if j ∈ I then cons (S' j) else lift (S' j))) =
        univ.filter fun j : Fin m => i ∈ S' j := by
      ext j
      by_cases h : j ∈ I <;> simp [h, cons, lift]
    have hfc (j : Fin m) : biasedFourierCoeff p (fSub I j) (S' j) =
        biasedFourierCoeff p (f j) (if j ∈ I then cons (S' j) else lift (S' j)) := by
      by_cases h : j ∈ I <;> simp only [fSub, h, ↓reduceIte]
      · exact biasedFourierCoeff_biasedSplitOne hp hp1 (f j) (S' j)
      · exact biasedFourierCoeff_biasedSplitZero hp hp1 (f j) (S' j)
    rw [Fin.prod_univ_succ, h0card]
    simp_rw [hsucc, hfc]
    ring

/-- Induction on `Fin n` for the multilinear `2`-to-`2m` `p`-biased inequality. -/
private theorem multilinear_two_to_2m_fin {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) (f : Fin m → (Fin n → Bool) → ℝ),
      bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
        ∑ S : Fin m → Finset (Fin n),
          (∏ i : Fin n, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
            ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro f
    simp [Finset.eq_empty_of_isEmpty, bernoulliAverage, bernoulliWeight]
  | succ n ih =>
    intro f
    let fSub : Finset (Fin m) → Fin m → (Fin n → Bool) → ℝ :=
      fun I j => if j ∈ I then biasedSplitOne p (f j) else biasedSplitZero p (f j)
    have hstep : bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
        ∑ I : Finset (Fin m), multilinearWeight m p I.card *
          bernoulliAverage p (fun x => ∏ j : Fin m, fSub I j x ^ 2) := by
      rw [bernoulliAverage_cons]
      simp_rw [biasedSplit_decomp hp hp1, mul_comm (biasedBasis p _)]
      rw [← bernoulliAverage_const_mul, ← bernoulliAverage_const_mul, ← bernoulliAverage_add]
      simp_rw [← bernoulliAverage_const_mul]
      rw [← bernoulliAverage_sum]
      refine bernoulliAverage_mono hp.le hp1.le fun x => ?_
      refine (one_dim_multilinear_bound hm hp hp1 (fun j => biasedSplitZero p (f j) x)
        (fun j => biasedSplitOne p (f j) x)).trans_eq (sum_congr rfl fun I _ => ?_)
      rw [mul_assoc, ← Finset.prod_compl_mul_prod I (fun j => fSub I j x ^ 2)]
      refine congrArg (multilinearWeight m p I.card * ·) (congrArg₂ (· * ·) ?_ ?_)
      · exact prod_congr rfl fun j hj => by simp [fSub, Finset.mem_compl.1 hj]
      · exact prod_congr rfl fun j hj => by simp [fSub, hj]
    exact (hstep.trans (sum_le_sum fun I _ =>
      mul_le_mul_of_nonneg_left (ih (fSub I)) (multilinearWeight_pos (by omega) hp hp1 _).le)).trans
      (le_of_eq (multilinear_fin_succ_relabel hp hp1 f))

/-- **Multilinear `2`-to-`2m` `p`-biased inequality**: for `m ≥ 2`, `0 < p < 1`, and any
`f : Fin m → (ι → Bool) → ℝ`,
`𝔼_p[∏_j f_j²] ≤ ∑_{S_1, …, S_m} (∏_i w_{mult_i(S)}) ∏_j (f̂_j)_p(S_j)²`. -/
theorem multilinear_two_to_2m {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (f : Fin m → (ι → Bool) → ℝ) :
    bernoulliAverage p (fun x => ∏ j : Fin m, f j x ^ 2) ≤
      ∑ S : Fin m → Finset ι,
        (∏ i : ι, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p (f j) (S j) ^ 2 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : Fin m → (Fin (Fintype.card ι) → Bool) → ℝ :=
    fun j x => f j (fun i => x (e.symm i))
  rw [(bernoulliAverage_reindex e p (fun x => ∏ j : Fin m, f j x ^ 2)).symm]
  refine (multilinear_two_to_2m_fin hm hp hp1 (Fintype.card ι) f').trans_eq ?_
  rw [← (Equiv.piCongrRight fun _ : Fin m => e.finsetCongr).sum_comp]
  refine sum_congr rfl fun S _ => congrArg₂ (· * ·) ?_ ?_
  · rw [← e.prod_comp]
    refine prod_congr rfl fun i _ => ?_
    congr 2
    ext j
    simp [Equiv.finsetCongr]
  · refine prod_congr rfl fun j _ => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.finsetCongr_apply]
    have hU : ((S j).map e.toEmbedding).map e.symm.toEmbedding = S j := by
      ext i
      simp
    rw [← biasedFourierCoeff_reindex e p (f j) ((S j).map e.toEmbedding), hU]

/-- Peel weight `w_j(s)` in the `r`-global `2`-to-`2m` bootstrap. -/
private noncomputable def peelWeight (m : ℕ) (p ρ r : ℝ) (j s : ℕ) : ℝ :=
  let η := (8 / 3 : ℝ) * m * ρ ^ 2
  let θ := max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)
  if s = 0 then 1 else (1 + θ) ^ (m - j) * (ρ ^ (2 * s) * multilinearWeight m p s)

/-- Positivity and consecutive-ratio bounds on `peelWeight`. -/
private theorem peelWeight_bounds {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j ≤ m)
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1) :
    peelWeight m p ρ r j 1 ≤ 1 ∧
    (∀ s, 1 ≤ s → peelWeight m p ρ r j (s + 1) / peelWeight m p ρ r j s ≤
      1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1)) ∧
    (∀ j' s, 0 < peelWeight m p ρ r j' s) := by
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  set θ := max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hθ : 0 ≤ θ :=
    mul_nonneg (le_max_left _ _) (mul_nonneg (mul_pos hp (by linarith)).le (sq_nonneg r))
  refine ⟨?_, ?_, ?_⟩
  · have hw1 : peelWeight m p ρ r j 1 = η * (1 + θ) ^ (m - j) := by
      unfold peelWeight multilinearWeight η θ
      simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
        show 2 * 1 - 2 = 0 by norm_num, pow_zero, mul_one]
      ring
    rw [hw1]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega))
      (by positivity)).trans hcrit
  · intro s hs
    have hM : 0 < biasedMaxAbs p := lt_of_lt_of_le one_pos (one_le_biasedMaxAbs hp hp1)
    have hrew : peelWeight m p ρ r j (s + 1) / peelWeight m p ρ r j s =
        η * biasedMaxAbs p ^ 2 / (s + 1 : ℕ) := by
      unfold peelWeight multilinearWeight η
      simp only [Nat.succ_ne_zero, show s ≠ 0 by omega, ↓reduceIte, Nat.factorial_succ,
        Nat.cast_mul, pow_succ]
      rw [show 2 * (s + 1) - 2 = (2 * s - 2) + 2 by omega, show 2 * (s + 1) = 2 * s + 2 by omega,
        pow_add, pow_add]
      field_simp
    rw [hrew]
    have hdiv : η * biasedMaxAbs p ^ 2 / (s + 1 : ℕ) ≤ η * biasedMaxAbs p ^ 2 / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ s + 1))
    linarith [le_max_right (0 : ℝ) (η * biasedMaxAbs p ^ 2 / 2 - 1)]
  · intro j' s
    have := multilinearWeight_pos (by omega : 1 ≤ m) hp hp1 s
    unfold peelWeight
    split_ifs <;> positivity

/-- Inner peeling sum bound for a fixed multiplicity profile `mult : ι → ℕ`. -/
private theorem peel_inner_sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p r δ : ℝ} (hp : 0 < p) (hp1 : p < 1) (hδ : 0 ≤ δ) {w : ℕ → ℝ}
    (hw_pos : ∀ s, 0 < w s) (hw0 : w 0 = 1) (hw1 : w 1 ≤ 1)
    (hratio : ∀ s, 1 ≤ s → w (s + 1) / w s ≤ 1 + δ)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) (mult : ι → ℕ) :
    let U : Finset ι := univ.filter fun i : ι => 1 ≤ mult i
    ∑ T : Finset ι, (∏ i ∈ T, (w (mult i + 1) / w (mult i))) * biasedFourierCoeff p g T ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) * (1 + δ * (p * (1 - p) * r ^ 2)) ^ U.card := by
  intro U
  have hterm_le (T : Finset ι) :
      ∏ i ∈ T, (w (mult i + 1) / w (mult i)) ≤ (1 + δ) ^ (T ∩ U).card := by
    rw [← prod_const, ← prod_ite_mem]
    refine prod_le_prod₀ (fun _ _ => div_nonneg (hw_pos _).le (hw_pos _).le) fun i _ => ?_
    split_ifs with hi
    · exact hratio _ (mem_filter.1 hi).2
    · have hm0' : mult i = 0 := by
        simp only [U, mem_filter, mem_univ, true_and] at hi
        omega
      rw [hm0', zero_add, hw0, div_one]
      exact hw1
  have hpow (x : ℝ) (A : Finset ι) : (1 + x) ^ A.card = ∑ R ∈ A.powerset, x ^ R.card := by
    simpa [prod_const] using Finset.prod_one_add (s := A) (f := fun _ => x)
  calc ∑ T : Finset ι, (∏ i ∈ T, (w (mult i + 1) / w (mult i))) * biasedFourierCoeff p g T ^ 2
      ≤ ∑ T : Finset ι, ∑ R ∈ U.powerset,
          if R ⊆ T then δ ^ R.card * biasedFourierCoeff p g T ^ 2 else 0 := by
        refine sum_le_sum fun T _ =>
          (mul_le_mul_of_nonneg_right (hterm_le T) (sq_nonneg _)).trans_eq ?_
        rw [hpow, sum_mul, ← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext R
        simp [subset_inter_iff, and_comm]
    _ = ∑ R ∈ U.powerset, δ ^ R.card * ∑ T with R ⊆ T, biasedFourierCoeff p g T ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun R _ => by rw [← sum_filter, mul_sum]
    _ ≤ ∑ R ∈ U.powerset, δ ^ R.card *
          ((p * (1 - p) * r ^ 2) ^ R.card * bernoulliAverage p (fun x => g x ^ 2)) :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left
          (sum_biasedFourierCoeff_sq_le_of_isGlobal hp hp1 hg R) (pow_nonneg hδ _)
    _ = bernoulliAverage p (fun x => g x ^ 2) * (1 + δ * (p * (1 - p) * r ^ 2)) ^ U.card := by
        rw [hpow, mul_sum]
        refine sum_congr rfl fun R _ => ?_
        rw [← mul_assoc, mul_comm _ (bernoulliAverage p _), ← mul_pow]

/-- Peeling step `k → k + 1` in the `r`-global `2`-to-`2m` bootstrap. -/
private theorem global_two_to_2m_peel_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k + 1 ≤ m)
    {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 < ρ)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1) :
    ∑ S : Fin (k + 1) → Finset ι,
        (∏ i : ι, peelWeight m p ρ r (k + 1) (univ.filter fun j : Fin (k + 1) => i ∈ S j).card) *
          ∏ j : Fin (k + 1), biasedFourierCoeff p g (S j) ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) *
        ∑ S : Fin k → Finset ι,
          (∏ i : ι, peelWeight m p ρ r k (univ.filter fun j : Fin k => i ∈ S j).card) *
            ∏ j : Fin k, biasedFourierCoeff p g (S j) ^ 2 := by
  set w := peelWeight m p ρ r
  set θ := max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)
  obtain ⟨hA_le, hratio, hw_pos⟩ := peelWeight_bounds hm (by omega) hkm hp hp1 hρ hcrit
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Finset ι).sum_comp, Fintype.sum_prod_type_right,
    mul_sum]
  refine sum_le_sum fun S' _ => ?_
  let mult : ι → ℕ := fun i => (univ.filter fun j : Fin k => i ∈ S' j).card
  let U : Finset ι := univ.filter fun i : ι => 1 ≤ mult i
  have hmult_cons (T : Finset ι) (i : ι) :
      (univ.filter fun j : Fin (k + 1) =>
          i ∈ Fin.consEquiv (fun _ : Fin (k + 1) => Finset ι) (T, S') j).card =
        mult i + if i ∈ T then 1 else 0 := by
    rw [card_filter, Fin.sum_univ_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mult, card_filter]
    omega
  have hprod_factor (T : Finset ι) :
      ∏ i : ι, w (k + 1) (univ.filter fun j : Fin (k + 1) =>
          i ∈ Fin.consEquiv (fun _ : Fin (k + 1) => Finset ι) (T, S') j).card =
        (∏ i : ι, w (k + 1) (mult i)) * ∏ i ∈ T, (w (k + 1) (mult i + 1) / w (k + 1) (mult i)) := by
    rw [show ∏ i ∈ T, (w (k + 1) (mult i + 1) / w (k + 1) (mult i)) =
        ∏ i : ι, if i ∈ T then w (k + 1) (mult i + 1) / w (k + 1) (mult i) else 1 by
      rw [prod_ite_mem, univ_inter], ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [hmult_cons]
    split_ifs
    · exact (mul_div_cancel₀ _ (hw_pos _ _).ne').symm
    · simp
  have hmerge : (∏ i : ι, w (k + 1) (mult i)) * (1 + θ) ^ U.card = ∏ i : ι, w k (mult i) := by
    rw [← prod_const, show U = univ.filter (fun i => 1 ≤ mult i) from rfl, prod_filter,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h0 : mult i = 0
    · simp [h0, w, peelWeight]
    · simp only [w, peelWeight, θ, h0, show 1 ≤ mult i by omega, ↓reduceIte,
        show m - k = m - (k + 1) + 1 by omega, pow_succ]
      ring
  have hinner := peel_inner_sum_le hp hp1 (le_max_left _ _) (hw_pos (k + 1))
    (by simp [peelWeight]) hA_le hratio hg mult
  have hprod_nn : 0 ≤ (∏ i : ι, w (k + 1) (mult i)) *
      ∏ j : Fin k, biasedFourierCoeff p g (S' j) ^ 2 :=
    mul_nonneg (prod_nonneg fun _ _ => (hw_pos _ _).le) (prod_nonneg fun _ _ => sq_nonneg _)
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hinner hprod_nn).trans_eq ?_)
  · simp_rw [hprod_factor, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    sum_ring
  · rw [← hmerge]
    ring

/-- Rewrites the `m`-fold damped multilinear sum into `peelWeight m p ρ r m`. -/
private theorem global_two_to_2m_rewrite_m {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (p ρ r : ℝ) (g : (ι → Bool) → ℝ) :
    ∑ S : Fin m → Finset ι,
        (∏ i : ι, multilinearWeight m p (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, (ρ ^ (S j).card * biasedFourierCoeff p g (S j)) ^ 2 =
      ∑ S : Fin m → Finset ι,
        (∏ i : ι, peelWeight m p ρ r m (univ.filter fun j : Fin m => i ∈ S j).card) *
          ∏ j : Fin m, biasedFourierCoeff p g (S j) ^ 2 := by
  refine sum_congr rfl fun S _ => ?_
  have hcard : ∑ j : Fin m, (S j).card = ∑ i : ι, (univ.filter fun j : Fin m => i ∈ S j).card := by
    simp only [card_filter, ← sum_comm (s := (univ : Finset (Fin m))) (t := univ)]
    exact sum_congr rfl fun j _ => by simp
  simp_rw [mul_pow, ← pow_mul, mul_comm _ 2]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, ← mul_sum, hcard, mul_sum, ← prod_pow_eq_pow_sum,
    ← mul_assoc, ← prod_mul_distrib]
  refine congrArg (· * _) (prod_congr rfl fun i _ => ?_)
  unfold peelWeight
  split_ifs with h0
  · simp [h0, multilinearWeight]
  · simp only [Nat.sub_self, pow_zero, one_mul]
    ring

/-- Base case `k = 1` of the `r`-global `2`-to-`2m` bootstrap. -/
private theorem global_two_to_2m_base_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ0 : 0 < ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    (g : (ι → Bool) → ℝ) :
    ∑ S : Fin 1 → Finset ι,
        (∏ i : ι, peelWeight m p ρ r 1 (univ.filter fun j : Fin 1 => i ∈ S j).card) *
          ∏ j : Fin 1, biasedFourierCoeff p g (S j) ^ 2 ≤
      bernoulliAverage p (fun x => g x ^ 2) := by
  obtain ⟨hA1, _, hw_pos⟩ := peelWeight_bounds hm le_rfl (by omega) hp hp1 hρ0 hcrit
  rw [bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
    ← (Equiv.funUnique (Fin 1) (Finset ι)).symm.sum_comp]
  refine sum_le_sum fun S _ => ?_
  have hprod : ∏ i : ι, peelWeight m p ρ r 1 (univ.filter fun _ : Fin 1 => i ∈ S).card =
      peelWeight m p ρ r 1 1 ^ S.card := by
    rw [← prod_const, ← univ_inter S, ← prod_ite_mem]
    exact prod_congr rfl fun i _ => by by_cases hi : i ∈ S <;> simp [hi, peelWeight]
  rw [show (Equiv.funUnique (Fin 1) (Finset ι)).symm S = fun _ => S from funext fun _ => rfl,
    Fin.prod_univ_one, hprod]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hw_pos 1 1).le hA1)

/-- **Criterion for `r`-global `2`-to-`2m` `p`-biased hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, `ρ ≥ 0`, and `r`-global `g`, if
`η (1 + max(0, η M_p² / 2 - 1) · p (1 - p) r²)^(m - 1) ≤ 1` with `η = (8 / 3) m ρ²`, then
`𝔼_p[(T_ρ g)^(2 m)] ≤ (𝔼_p[g²])^m`. -/
theorem global_two_to_2m_of_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    bernoulliAverage p (fun x => biasedNoiseOp p ρ g x ^ (2 * m)) ≤
      bernoulliAverage p (fun x => g x ^ 2) ^ m := by
  rcases hρ.eq_or_lt with rfl | hρ0
  · simp_rw [biasedNoiseOp_zero]
    rw [bernoulliAverage_const, bernoulliAverage_sq_eq_sum_biasedFourierCoeff_sq hp hp1,
      ← biasedFourierCoeff_empty p g, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _)
      (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ ∅)) m
  · have hstep0 := multilinear_two_to_2m hm hp hp1 (fun _ : Fin m => biasedNoiseOp p ρ g)
    simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul,
      biasedFourierCoeff_biasedNoiseOp hp hp1] at hstep0
    have hind : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        ∑ S : Fin k → Finset ι,
          (∏ i : ι, peelWeight m p ρ r k (univ.filter fun j : Fin k => i ∈ S j).card) *
            ∏ j : Fin k, biasedFourierCoeff p g (S j) ^ 2 ≤
          bernoulliAverage p (fun x => g x ^ 2) ^ k := fun k hk1 => by
      induction k, hk1 using Nat.le_induction with
      | base =>
        exact fun _ => (global_two_to_2m_base_one hm hp hp1 hρ0 hcrit g).trans_eq (pow_one _).symm
      | succ k hk ih =>
        intro hkm
        exact (global_two_to_2m_peel_step hm hk hkm hp hp1 hρ0 hg hcrit).trans
          ((mul_le_mul_of_nonneg_left (ih (by omega))
            (bernoulliAverage_nonneg hp.le hp1.le fun _ => sq_nonneg _)).trans_eq
            (pow_succ' _ _).symm)
    exact hstep0.trans ((global_two_to_2m_rewrite_m m p ρ r g) ▸ hind m (by omega) le_rfl)

/-- `L^{2m}`-to-`L^2` norm form of `global_two_to_2m_of_criterion`. -/
theorem biasedLpNorm_two_mul_le_of_criterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ)
    (hcrit : (8 / 3 : ℝ) * m * ρ ^ 2 *
      (1 + max 0 ((8 / 3 : ℝ) * m * ρ ^ 2 * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2)) ^
        (m - 1) ≤ 1)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m) (biasedNoiseOp p ρ g) ≤ biasedLpNorm p 2 g :=
  biasedLpNorm_even_le_two hp.le hp1.le (by omega)
    (global_two_to_2m_of_criterion hm hp hp1 hρ hcrit hg)

/-- Simplified `p`-free criterion `η (1 + η r² / 2)^(m - 1) ≤ 1` for `r`-global `2`-to-`2m`
hypercontractivity, derived from `biasedLpNorm_two_mul_le_of_criterion` via `M_p² p (1 - p) < 1`. -/
private theorem biasedLpNorm_two_mul_le_of_eta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p ρ r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hρ : 0 ≤ ρ)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g)
    (hη : (8 / 3 : ℝ) * m * ρ ^ 2 * (1 + (8 / 3 : ℝ) * m * ρ ^ 2 * r ^ 2 / 2) ^ (m - 1) ≤ 1) :
    biasedLpNorm p (2 * m) (biasedNoiseOp p ρ g) ≤ biasedLpNorm p 2 g := by
  refine biasedLpNorm_two_mul_le_of_criterion hm hp hp1 hρ ?_ hg
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  have h1 : max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) ≤ η * biasedMaxAbs p ^ 2 / 2 :=
    max_le (by positivity) (by linarith)
  have hMp := (biasedMaxAbs_sq_mul_pq_lt_one hp hp1).le
  have hδ : max 0 (η * biasedMaxAbs p ^ 2 / 2 - 1) * (p * (1 - p) * r ^ 2) ≤ η * r ^ 2 / 2 := by
    have hpq : 0 ≤ p * (1 - p) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hpq (sq_nonneg r)),
      mul_le_mul_of_nonneg_left hMp (by positivity : 0 ≤ η * r ^ 2 / 2)]
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hδ) _) (by positivity)).trans hη

/-- Elementary bound `log X / √X ≤ 1` for every `X > 0`. -/
private theorem real_log_div_sqrt_le_one {X : ℝ} (hX0 : 0 < X) : Real.log X / √X ≤ 1 := by
  have hu : 0 < √X := Real.sqrt_pos.2 hX0
  have h1 := Real.log_le_sub_one_of_pos (div_pos hu two_pos)
  rw [Real.log_div hu.ne' two_ne_zero, Real.log_sqrt hX0.le] at h1
  have h2 := Real.log_le_sub_one_of_pos two_pos
  exact (div_le_one hu).2 (by linarith)

/-- **Explicit logarithmic rate for `r`-global `2`-to-`2m` hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, and `r ≥ 1`, `‖T_ρ g‖_{2m} ≤ ‖g‖_2` holds at
`ρ = √(3 log(m r²) / 8) / (m r)`. -/
theorem global_two_to_2m_log_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p r : ℝ} (hp : 0 < p) (hp1 : p < 1) (hr : 1 ≤ r)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m) (biasedNoiseOp p (√(3 * Real.log (m * r ^ 2) / 8) / (m * r)) g) ≤
      biasedLpNorm p 2 g := by
  set X : ℝ := (m : ℝ) * r ^ 2
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hX0 : 0 < X := by positivity
  have hlog : 0 < Real.log X := by
    refine Real.log_pos ?_
    unfold X
    nlinarith
  set ρ := √(3 * Real.log X / 8) / ((m : ℝ) * r)
  refine biasedLpNorm_two_mul_le_of_eta hm hp hp1 (by positivity) hg ?_
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  have hη_eq : η = Real.log X / X := by
    unfold η ρ X
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hterm : η * r ^ 2 / 2 = Real.log X / (2 * m) := by
    rw [hη_eq]
    unfold X
    field_simp
  have hexp : (1 + η * r ^ 2 / 2) ^ (m - 1) ≤ √X := by
    rw [hterm, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX0]
    calc (1 + Real.log X / (2 * m)) ^ (m - 1)
        ≤ Real.exp (Real.log X / (2 * m)) ^ (m - 1) :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (Real.log X / (2 * m))]) _
      _ = Real.exp ((m - 1 : ℕ) * (Real.log X / (2 * m))) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (Real.log X * (1 / 2)) := by
          refine Real.exp_le_exp.2 ?_
          have hcast : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
          have hmul : (m : ℝ) * (Real.log X / (2 * m)) = Real.log X / 2 := by field_simp
          nlinarith [div_nonneg hlog.le (by positivity : (0 : ℝ) ≤ 2 * m)]
  calc η * (1 + η * r ^ 2 / 2) ^ (m - 1)
      ≤ η * √X := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.log X / √X := by
        rw [hη_eq]
        field_simp
        rw [Real.sq_sqrt hX0.le]
    _ ≤ 1 := real_log_div_sqrt_le_one hX0

/-- **Explicit power rate for `r`-global `2`-to-`2m` hypercontractivity**: for `m ≥ 2`,
`0 < p < 1`, and `r ≥ 2 ^ (m / 2)`, `‖T_ρ g‖_{2m} ≤ ‖g‖_2` holds at
`ρ = √(3 / (8 m)) · r ^ (-(1 - 1 / m))`. -/
theorem global_two_to_2m_power_rate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (hm : 2 ≤ m) {p r : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hr : (2 : ℝ) ^ ((m : ℝ) / 2) ≤ r)
    {g : (ι → Bool) → ℝ} (hg : IsGlobal p r g) :
    biasedLpNorm p (2 * m)
        (biasedNoiseOp p (√(3 / (8 * (m : ℝ))) * r ^ (-(1 - 1 / (m : ℝ)))) g) ≤
      biasedLpNorm p 2 g := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hr0 : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hr
  set ρ := √(3 / (8 * (m : ℝ))) * r ^ (-(1 - 1 / (m : ℝ)))
  refine biasedLpNorm_two_mul_le_of_eta hm hp hp1 (by positivity) hg ?_
  set η := (8 / 3 : ℝ) * m * ρ ^ 2
  have hη_rpow : η = r ^ (2 / (m : ℝ) - 2) := by
    unfold η ρ
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le,
      ← mul_assoc, show (8 / 3 : ℝ) * m * (3 / (8 * m)) = 1 by field_simp, one_mul]
    congr 1
    push_cast
    ring
  have hη_eq : η = (r ^ (-(2 / (m : ℝ)))) ^ (m - 1) := by
    rw [hη_rpow, ← Real.rpow_natCast (r ^ _), ← Real.rpow_mul hr0.le,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    congr 1
    field_simp
    ring
  have hterm : η * r ^ 2 = r ^ (2 / (m : ℝ)) := by
    rw [hη_rpow, ← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
    congr 1
    push_cast
    ring
  have h2le : (2 : ℝ) ≤ r ^ (2 / (m : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hr (by positivity : (0 : ℝ) ≤ 2 / (m : ℝ))
    rwa [← Real.rpow_mul two_pos.le, show (m : ℝ) / 2 * (2 / (m : ℝ)) = 1 by field_simp,
      Real.rpow_one] at h1
  have hinv_le : r ^ (-(2 / (m : ℝ))) ≤ 1 / 2 := by
    rw [Real.rpow_neg hr0.le, one_div]
    exact inv_anti₀ two_pos h2le
  rw [hterm, hη_eq, ← mul_pow, mul_add, mul_one, mul_div_assoc', ← Real.rpow_add hr0,
    neg_add_cancel, Real.rpow_zero]
  exact pow_le_one₀ (by positivity) (by linarith)

end MultilinearTwoToTwoM

end Cslib.BitString

