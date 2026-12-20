/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.BooleanAnalysis.FourierRestriction
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.Data.BitString.FlipExpect
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The one-sided undirected Talagrand sensitivity inequality

This module proves the **one-sided (`1 → 0`) undirected Talagrand sensitivity inequality**
(`BitString.expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided`): for every
finite decidable coordinate type `ι` and every Boolean function `f : (ι → Bool) → Bool` read as
signs `F = (-1)^f`,

  `Var[F] ≤ 32 𝔼_x √(#{i | f x = true ∧ f (Function.update x i (!x i)) = false})`

(equivalently `(1 / 8) Var_{0,1}(f) ≤ 𝔼[√(sens^{1→0}_f)]`, since `Var[F] = 4 Var_{0,1}(f)`).

The proof combines elementary Fourier analysis (`FourierRestriction.lean`) with independent
coordinate masks (`Bernoulli.lean`):
1. By `abs_fourierCoeff_singleton_le_influence` and Cauchy–Schwarz, the degree-one Fourier weight
   satisfies `∑ᵢ F̂({i})² ≤ 2 𝔼_x √(sens^{1→0}_f(x))`.
2. Applying this bound to the `J.piecewise` restriction along a Bernoulli(`p`) mask `P` isolates
   the Fourier spectrum on sets `T` with `#{i ∈ T | P i = true} = 1` via
   `expect_fourierCoeff_piecewise_sq`, which occurs with probability `|T| p (1 - p) ^ (|T| - 1)`
   by `bernoulliAverage_restrict` and `bernoulliAverage_comp_weight`.
3. Covering all nonempty `T` by dyadic scales `2 ^ k ≤ |T| < 2 ^ (k + 1)` with `p = 2 ^ -(k + 2)`
   and summing the geometric series `∑ (1 / √2) ^ k ≤ 4` bounds the entire variance `Var[F]`.

This one-sided undirected sensitivity bound is the analytic engine behind the Khot–Minzer–Safra
directed Talagrand inequality in
`CslibFrontier.Computability.PropertyTesting.Monotonicity.DirectedTalagrand`.

## Main results

* `Cslib.BitString.bernoulliAverage_sqrt_card_filter_le`: Cauchy–Schwarz bound
  `bernoulliAverage p (fun P => √(#{i ∈ S | P i = true})) ≤ √p * √(#S)`.
* `Cslib.BitString.expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided`:
  Talagrand's one-sided (`1 → 0`) undirected boundary sensitivity inequality [Talagrand1993].

## References

* [M. Talagrand, *Isoperimetry, logarithmic Sobolev inequalities on the discrete cube, and
  Margulis' graph connectivity theorem*][Talagrand1993]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Level-one Fourier bound via one-sided sensitivity -/

private theorem influence_signVal_eq_two_mul_expect_oneSided (f : (ι → Bool) → Bool) (i : ι) :
    influence i (fun x => signVal (f x)) =
      2 * 𝔼 x, if f x = true ∧ f (update x i (!x i)) = false then (1 : ℝ) else 0 := by
  rw [influence_signVal, two_mul]
  nth_rw 2 [← expect_update_not i]
  rw [← expect_add_distrib]
  refine expect_congr rfl fun x _ => ?_
  simp only [update_self, Bool.not_not, update_idem, update_eq_self]
  cases f x <;> cases f (update x i (!x i)) <;> norm_num

private theorem sum_fourierCoeff_singleton_sq_le_two_mul_expect_sqrt_oneSided
    (g : (ι → Bool) → Bool) :
    (∑ i : ι, fourierCoeff (fun x => signVal (g x)) {i} ^ 2) ≤
      2 * 𝔼 x, √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => signVal (g x)
  let R : ι → (ι → Bool) → ℝ := fun i x =>
    if g x = true ∧ g (update x i (!x i)) = false then 1 else 0
  have h1 : (∑ i : ι, fourierCoeff h {i} ^ 2) ≤
      2 * 𝔼 x, ∑ i : ι, |fourierCoeff h {i}| * R i x := by
    rw [expect_sum_comm, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs, sq, ← mul_expect, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((abs_fourierCoeff_singleton_le_influence g i).trans_eq
      (influence_signVal_eq_two_mul_expect_oneSided g i)) (abs_nonneg _)
  have hsqrt : √(∑ i : ι, fourierCoeff h {i} ^ 2) ≤ 1 := Real.sqrt_le_one.mpr <|
    (sum_fourierCoeff_singleton_sq_le h).trans (expect_sub_expect_sq_signVal_le_one g)
  refine h1.trans <| mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => ?_) zero_le_two
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ _ _).trans ?_
  simp only [sq_abs, R, ite_pow, one_pow, zero_pow two_ne_zero, sum_boole]
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hsqrt

/-! ### Restriction Fourier identity and Bernoulli dyadic synthesis -/

private theorem expect_sum_fourierCoeff_singleton_sq_piecewise (J : Finset ι)
    (h : (ι → Bool) → ℝ) :
    (𝔼 z, ∑ i : ι, fourierCoeff (fun x => h (J.piecewise x z)) {i} ^ 2) =
      ∑ T with #(T ∩ J) = 1, fourierCoeff h T ^ 2 := by
  simp only [expect_sum_comm, expect_fourierCoeff_piecewise_sq, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : #(T ∩ J) = 1
  · obtain ⟨a, ha⟩ := card_eq_one.mp hT
    simp [ha]
  · rw [ite_eq_right hT]
    exact sum_eq_zero fun i _ => ite_eq_right fun (hi : T ∩ J = {i}) => hT (hi ▸ card_singleton i)

private theorem bernoulliAverage_card_inter_eq_one (p : ℝ) (T : Finset ι) :
    bernoulliAverage p (fun P : ι → Bool => if #{i ∈ T | P i = true} = 1 then (1 : ℝ) else 0) =
      (#T : ℝ) * p * (1 - p) ^ (#T - 1) := by
  have hrew (P : ι → Bool) :
      (if #{i ∈ T | P i = true} = 1 then (1 : ℝ) else 0) =
        if weight (fun i : {i // decide (i ∈ T) = true} => P i) = 1 then 1 else 0 := by
    rw [weight, ← card_map (Function.Embedding.subtype _)]
    congr 3
    ext i
    simp [and_comm]
  simp_rw [hrew]
  rw [bernoulliAverage_restrict p (fun i => decide (i ∈ T))
      (fun Q => if weight Q = 1 then 1 else 0),
    bernoulliAverage_comp_weight p (fun k => if k = 1 then (1 : ℝ) else 0)]
  simp only [Fintype.card_subtype, decide_eq_true_eq, filter_mem_eq_inter, univ_inter,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
  rcases Nat.eq_zero_or_pos #T with h0 | hpos <;> simp [*, Nat.choose_one_right, pow_one]

/-- Under a `p`-biased Bernoulli mask `P`, the expected square root of the number of selected
elements of `S` is at most `√p * √(#S)`. -/
theorem bernoulliAverage_sqrt_card_filter_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) :
    bernoulliAverage p (fun P : ι → Bool => √(#{i ∈ S | P i = true} : ℝ)) ≤
      √p * √(#S : ℝ) := by
  have hw (P : ι → Bool) : 0 ≤ bernoulliWeight p P :=
    prod_nonneg fun _ _ => by split_ifs <;> linarith
  have h1 : (∑ P : ι → Bool, bernoulliWeight p P) = 1 := by
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := ι) p 1
  have h2 : ∑ P : ι → Bool, bernoulliWeight p P * (#{i ∈ S | P i = true} : ℝ) = p * #S := by
    change bernoulliAverage p (fun P : ι → Bool => (#{i ∈ S | P i = true} : ℝ)) = p * #S
    simp only [← sum_boole, bernoulliAverage_sum, bernoulliAverage_coordinate, sum_const,
      nsmul_eq_mul, mul_comm]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun P => √(bernoulliWeight p P))
    (fun P => √(bernoulliWeight p P * #{i ∈ S | P i = true}))
  simp only [Real.sqrt_mul (hw _), ← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow,
    Real.sq_sqrt (hw _), Real.sq_sqrt (Nat.cast_nonneg _), h1, Real.sqrt_one, one_mul, h2,
    Real.sqrt_mul hp0] at hcs
  exact hcs

private theorem sum_inv_sqrt_two_pow_le_four (N : ℕ) :
    (∑ k ∈ range N, ((1 / √2) ^ k : ℝ)) ≤ 4 := by
  have hr0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hr : (1 / √2 : ℝ) ≤ 3 / 4 := by
    nlinarith [Real.sq_sqrt zero_le_two, div_mul_cancel₀ (1 : ℝ) hpos.ne']
  have hS : 0 ≤ ∑ k ∈ range N, (1 / √2 : ℝ) ^ k := sum_nonneg fun _ _ => pow_nonneg hr0 _
  nlinarith [geom_sum_mul_neg (1 / √2 : ℝ) N, pow_nonneg hr0 N]

private theorem dyadic_scale_fourier_bound (f : (ι → Bool) → Bool) (k : ℕ) :
    (∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff (fun x => signVal (f x)) T ^ 2) ≤
      8 * (1 / √2) ^ k * 𝔼 x, √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => signVal (f x)
  let S (x : ι → Bool) : Finset ι := {i | f x = true ∧ f (update x i (!x i)) = false}
  let p : ℝ := (1 / 4) * (1 / 2) ^ k
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 :=
    (mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans
      (by norm_num)
  have hp1' : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hp_eq : 4 * (2 : ℝ) ^ k * p = 1 := by simp [p, mul_assoc, mul_left_comm]
  have hsqrt_p : √p = (1 / 2 : ℝ) * (1 / √2) ^ k :=
    (Real.sqrt_eq_iff_eq_sq hp0 (by positivity)).mpr <| by
      rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, div_pow, one_pow,
        Real.sq_sqrt zero_le_two]
      norm_num [p]
  have hcomb : (1 / 8 : ℝ) *
      (∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff h T ^ 2) ≤
      2 * √p * 𝔼 x, √(#(S x) : ℝ) := calc
    _ ≤ ∑ T : Finset ι, (#T : ℝ) * p * (1 - p) ^ (#T - 1) * fourierCoeff h T ^ 2 := by
        rw [mul_sum]
        refine (sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
          (sum_le_univ_sum_of_nonneg fun T => by positivity)
        obtain ⟨hlo, hhi⟩ := (mem_filter.mp hT).2
        have hlo' : (2 : ℝ) ^ k ≤ #T := by exact_mod_cast hlo
        have hhi' : ((#T - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
          exact_mod_cast (Nat.sub_le #T 1).trans (hhi.le.trans_eq (pow_succ' 2 k))
        have h1 := one_add_mul_le_pow (a := -p) (by linarith) (#T - 1)
        rw [← sub_eq_add_neg] at h1
        exact (by norm_num : (1 / 8 : ℝ) = (1 / 4) * (1 / 2)) ▸
          mul_le_mul (by nlinarith : (1 / 4 : ℝ) ≤ #T * p)
            (by nlinarith : (1 / 2 : ℝ) ≤ (1 - p) ^ (#T - 1)) (by norm_num) (by positivity)
    _ = bernoulliAverage p (fun P => ∑ T with #{i ∈ T | P i = true} = 1, fourierCoeff h T ^ 2) := by
        simp_rw [sum_filter, bernoulliAverage_sum, ← bernoulliAverage_card_inter_eq_one p,
          mul_comm _ (fourierCoeff h _ ^ 2), ← bernoulliAverage_const_mul]
        exact sum_congr rfl fun T _ =>
          congrArg (bernoulliAverage p) (funext fun P => by split_ifs <;> ring)
    _ ≤ bernoulliAverage p (fun P => 2 * 𝔼 x, √(#{i ∈ S x | P i = true} : ℝ)) := by
        refine bernoulliAverage_mono hp0 hp1 fun P => ?_
        let J : Finset ι := {i | P i = true}
        have hflt (T : Finset ι) : {i ∈ T | P i = true} = T ∩ J := by
          simp only [← filter_mem_eq_inter, J, mem_filter, mem_univ, true_and]
        simp_rw [hflt, ← expect_sum_fourierCoeff_singleton_sq_piecewise J h]
        refine (expect_le_expect fun z _ =>
          sum_fourierCoeff_singleton_sq_le_two_mul_expect_sqrt_oneSided
            (fun x => f (J.piecewise x z))).trans_eq ?_
        rw [← mul_expect]
        congr 1
        conv_rhs => rw [← Fintype.expect_expect_piecewise J, expect_comm]
        refine expect_congr rfl fun z _ => expect_congr rfl fun x _ =>
          congrArg (fun n : ℕ => √(n : ℝ)) <| congrArg Finset.card <| Finset.ext fun i => ?_
        have hupd : J.piecewise (update x i (!x i)) z =
            if P i = true then update (J.piecewise x z) i (!(J.piecewise x z i))
            else J.piecewise x z := funext fun j => by
          by_cases hji : j = i <;> cases hP : P i <;> simp [Finset.piecewise, J, hji, hP]
        cases hP : P i <;> simp [S, J, hP, hupd]
    _ ≤ 2 * √p * 𝔼 x, √(#(S x) : ℝ) := by
        rw [bernoulliAverage_const_mul, bernoulliAverage_expect_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((expect_le_expect fun x _ => bernoulliAverage_sqrt_card_filter_le hp0 hp1 (S x)).trans_eq
            (mul_expect ..).symm) zero_le_two
  rw [hsqrt_p] at hcomb
  linarith

/-- **Talagrand's one-sided (`1 → 0`) undirected boundary sensitivity inequality** [Talagrand1993]:
for every finite decidable coordinate type `ι` and every Boolean function `f : (ι → Bool) → Bool`
read as signs `F = (-1)^f`,
`Var[F] ≤ 32 𝔼_x √(#{i | f x = true ∧ f (Function.update x i (!x i)) = false})`
(equivalently `(1 / 8) Var_{0,1}(f) ≤ 𝔼[√(sens^{1→0}_f)]`). -/
theorem expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided
    (f : (ι → Bool) → Bool) :
    𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2 ≤
      32 * 𝔼 x, √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => signVal (f x)
  let E : ℝ := 𝔼 x, √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ)
  have hE_nn : 0 ≤ E := expect_nonneg fun _ _ => Real.sqrt_nonneg _
  have hcov : (𝔼 x, (h x - 𝔼 y, h y) ^ 2) ≤
      ∑ k ∈ range (Fintype.card ι + 1),
        ∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff h T ^ 2 := by
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq,
      ← sum_fiberwise_of_maps_to (g := fun T : Finset ι => Nat.log 2 #T)
        (t := range (Fintype.card ι + 1)) fun T _ =>
          mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_le_self 2 #T).trans T.card_le_univ))]
    refine sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
      fun _ _ _ => sq_nonneg _
    simp only [mem_filter, mem_univ, true_and] at hT ⊢
    exact ⟨hT.2 ▸ Nat.pow_log_le_self 2 (card_ne_zero.mpr (ne_empty_iff_nonempty.mp hT.1)),
      hT.2 ▸ Nat.lt_pow_succ_log_self one_lt_two #T⟩
  calc 𝔼 x, (h x - 𝔼 y, h y) ^ 2
      ≤ ∑ k ∈ range (Fintype.card ι + 1), 8 * (1 / √2) ^ k * E :=
        hcov.trans (sum_le_sum fun k _ => dyadic_scale_fourier_bound f k)
    _ = 8 * (∑ k ∈ range (Fintype.card ι + 1), (1 / √2) ^ k) * E := by
        simp_rw [mul_assoc, ← mul_sum, ← sum_mul]
    _ ≤ 8 * 4 * E := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_le_four _) (by norm_num)) hE_nn
    _ = 32 * E := by ring

/-- Concrete evaluated non-triviality check for
`expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided` on 2-bit conjunction:
`Var[F] = 3 / 4`, `𝔼[√(sens^{1→0}_f)] = √2 / 4`, and `0 < 3 / 4 ≤ 32 * (√2 / 4)`. -/
private example :
    let f : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
    (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) = 3 / 4 ∧
      (𝔼 x, √(#{i : Fin 2 | f x = true ∧ f (update x i (!x i)) = false} : ℝ)) = √2 / 4 ∧
      (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 32 * (√2 / 4) := by
  intro f
  have hmean : (𝔼 x : Fin 2 → Bool, signVal (f x)) = 1 / 2 := by
    simp only [Fin.expect_univ_cons_bool, Fintype.expect_unique]
    norm_num [f, signVal]
  have hvar : (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) = 3 / 4 := by
    rw [hmean]
    simp only [Fin.expect_univ_cons_bool, Fintype.expect_unique]
    norm_num [f, signVal]
  have hsens :
      (𝔼 x, √(#{i : Fin 2 | f x = true ∧ f (update x i (!x i)) = false} : ℝ)) = √2 / 4 := by
    simp only [Fin.expect_univ_cons_bool, Fintype.expect_unique, Finset.card_filter,
      Fin.sum_univ_two, f, Fin.cons_zero, Fin.cons_one, update_self,
      update_of_ne (by decide : (0 : Fin 2) ≠ 1), update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    norm_num
    ring
  have hbound := expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided f
  rw [hvar, hsens] at hbound
  exact ⟨hvar, hsens, by norm_num, hbound⟩

end Cslib.BitString
