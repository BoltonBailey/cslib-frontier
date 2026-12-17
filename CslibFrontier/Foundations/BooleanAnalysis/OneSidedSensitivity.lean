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
import Mathlib.Tactic.FieldSimp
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
  let R : (ι → Bool) → ℝ := fun x =>
    if f x = true ∧ f (update x i (!x i)) = false then 1 else 0
  have h2 : 2 * 𝔼 x, R x = 𝔼 x, (R x + R (update x i (!x i))) := by
    rw [expect_add_distrib, expect_update_not i R]
    ring
  rw [h2, influence_signVal]
  refine expect_congr rfl fun x _ => ?_
  have hflip : update (update x i (!x i)) i (!(update x i (!x i) i)) = x := by
    rw [update_self, Bool.not_not, update_idem, update_eq_self]
  dsimp only [R]
  rw [hflip]
  cases f x <;> cases f (update x i (!x i)) <;> norm_num

private theorem sum_fourierCoeff_singleton_sq_le_two_mul_expect_sqrt_oneSided
    (g : (ι → Bool) → Bool) :
    (∑ i : ι, fourierCoeff (fun x => signVal (g x)) {i} ^ 2) ≤
      2 * 𝔼 x, √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => signVal (g x)
  set W1 : ℝ := ∑ i : ι, fourierCoeff h {i} ^ 2
  have hW1_nn : 0 ≤ W1 := sum_nonneg fun _ _ => sq_nonneg _
  have hW1_le1 : W1 ≤ 1 :=
    (sum_fourierCoeff_singleton_sq_le h).trans (expect_sub_expect_sq_signVal_le_one g)
  let R : ι → (ι → Bool) → ℝ := fun i x =>
    if g x = true ∧ g (update x i (!x i)) = false then 1 else 0
  have hstep1 : W1 ≤ 2 * 𝔼 x, ∑ i : ι, |fourierCoeff h {i}| * R i x := by
    have hsum : W1 ≤ ∑ i : ι, |fourierCoeff h {i}| * (2 * 𝔼 x, R i x) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs, sq]
      have hle := (abs_fourierCoeff_singleton_le_influence g i).trans_eq
        (influence_signVal_eq_two_mul_expect_oneSided g i)
      exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    refine hsum.trans_eq ?_
    have hterm (i : ι) : |fourierCoeff h {i}| * (2 * 𝔼 x, R i x) =
        2 * 𝔼 x, |fourierCoeff h {i}| * R i x := by
      rw [← mul_expect]
      ring
    simp_rw [hterm, ← mul_sum, ← expect_sum_comm]
  have hpt (x : ι → Bool) : (∑ i : ι, |fourierCoeff h {i}| * R i x) ≤
      √W1 * √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => |fourierCoeff h {i}|)
      (fun i => R i x)).trans_eq ?_
    congr 1
    · simp_rw [sq_abs]
      rfl
    · congr 1
      have hsq (i : ι) : R i x ^ 2 = R i x := by
        dsimp only [R]
        split_ifs <;> norm_num
      simp_rw [hsq, R, sum_boole]
  have hquad : W1 ≤ 2 * √W1 * 𝔼 x, √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) := by
    calc W1 ≤ 2 * 𝔼 x, ∑ i : ι, |fourierCoeff h {i}| * R i x := hstep1
      _ ≤ 2 * 𝔼 x, √W1 * √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) :=
          mul_le_mul_of_nonneg_left (expect_le_expect fun x _ => hpt x) zero_le_two
      _ = 2 * √W1 * 𝔼 x, √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) := by
          rw [← mul_expect, mul_assoc]
  have hsqrt_le1 : √W1 ≤ 1 := (Real.sqrt_le_sqrt hW1_le1).trans_eq Real.sqrt_one
  have hE_nn : 0 ≤ 𝔼 x, √(#{i | g x = true ∧ g (update x i (!x i)) = false} : ℝ) :=
    expect_nonneg fun _ _ => Real.sqrt_nonneg _
  nlinarith [hquad]

/-! ### Restriction Fourier identity and Bernoulli dyadic synthesis -/

private theorem expect_sum_fourierCoeff_singleton_sq_piecewise (J : Finset ι)
    (h : (ι → Bool) → ℝ) :
    (𝔼 z, ∑ i : ι, fourierCoeff (fun x => h (J.piecewise x z)) {i} ^ 2) =
      ∑ T with #(T ∩ J) = 1, fourierCoeff h T ^ 2 := by
  rw [expect_sum_comm]
  simp_rw [expect_fourierCoeff_piecewise_sq h J]
  rw [← sum_biUnion]
  · refine sum_congr ?_ fun _ _ => rfl
    ext T
    simp only [mem_biUnion, mem_univ, true_and, mem_filter, card_eq_one]
  · intro i₁ _ i₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro T h1 h2
    exact hne (singleton_injective ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))

private theorem bernoulliAverage_card_inter_eq_one (p : ℝ) (T : Finset ι) :
    bernoulliAverage p (fun P : ι → Bool => if #{i ∈ T | P i = true} = 1 then (1 : ℝ) else 0) =
      (#T : ℝ) * p * (1 - p) ^ (#T - 1) := by
  let s : ι → Bool := fun i => decide (i ∈ T)
  let g : ({i // s i = true} → Bool) → ℝ := fun Q => if BitString.weight Q = 1 then 1 else 0
  have hcard : Fintype.card {i // s i = true} = #T := by
    simp [s, Fintype.card_subtype]
  have hrew (P : ι → Bool) :
      (if #{i ∈ T | P i = true} = 1 then (1 : ℝ) else 0) = g (fun i => P i) := by
    dsimp only [g]
    congr 1
    congr 1
    rw [BitString.weight]
    refine card_bij (fun i hi => ⟨i, decide_eq_true (mem_filter.mp hi).1⟩)
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun i hi => ⟨i.val, mem_filter.mpr ⟨of_decide_eq_true i.property, (mem_filter.mp hi).2⟩,
        Subtype.ext rfl⟩)
  simp_rw [hrew]
  rw [bernoulliAverage_restrict p s g,
    bernoulliAverage_comp_weight p (fun k => if k = 1 then (1 : ℝ) else 0), hcard]
  rcases Nat.eq_zero_or_pos #T with h0 | hpos
  · simp [h0]
  · rw [sum_eq_single 1]
    · simp [Nat.choose_one_right, pow_one]
    · intro k _ hk
      simp [hk]
    · intro h1
      exact absurd (mem_range.mpr (by omega)) h1

/-- Under a `p`-biased Bernoulli mask `P`, the expected square root of the number of selected
elements of `S` is at most `√p * √(#S)`. -/
theorem bernoulliAverage_sqrt_card_filter_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (S : Finset ι) :
    bernoulliAverage p (fun P : ι → Bool => √(#{i ∈ S | P i = true} : ℝ)) ≤
      √p * √(#S : ℝ) := by
  have hw (P : ι → Bool) : 0 ≤ bernoulliWeight p P :=
    prod_nonneg fun _ _ => by split_ifs <;> linarith
  have hpt (P : ι → Bool) :
      bernoulliWeight p P * √(#{i ∈ S | P i = true} : ℝ) =
        √(bernoulliWeight p P) * √(bernoulliWeight p P * (#{i ∈ S | P i = true} : ℝ)) := by
    rw [Real.sqrt_mul (hw P), ← mul_assoc, Real.mul_self_sqrt (hw P)]
  unfold bernoulliAverage
  simp_rw [hpt]
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ (fun P => √(bernoulliWeight p P))
    (fun P => √(bernoulliWeight p P * (#{i ∈ S | P i = true} : ℝ)))).trans_eq ?_
  have h1 : (∑ P : ι → Bool, √(bernoulliWeight p P) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (hw _)]
    simpa [bernoulliAverage] using bernoulliAverage_const (ι := ι) p 1
  have h2 : (∑ P : ι → Bool, √(bernoulliWeight p P * (#{i ∈ S | P i = true} : ℝ)) ^ 2) =
      p * (#S : ℝ) := by
    have hsq (P : ι → Bool) :
        √(bernoulliWeight p P * (#{i ∈ S | P i = true} : ℝ)) ^ 2 =
          bernoulliWeight p P * ∑ i ∈ S, if P i = true then (1 : ℝ) else 0 := by
      rw [Real.sq_sqrt (mul_nonneg (hw P) (Nat.cast_nonneg _)), sum_boole]
    simp_rw [hsq, mul_sum]
    rw [sum_comm]
    have hinner (i : ι) :
        (∑ P : ι → Bool, bernoulliWeight p P * if P i = true then (1 : ℝ) else 0) = p :=
      bernoulliAverage_coordinate p i
    simp_rw [hinner, sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, Real.sqrt_one, one_mul, h2, Real.sqrt_mul hp0]

private theorem exists_dyadic_scale {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    ∃ k ∈ range (m + 1), 2 ^ k ≤ s ∧ s < 2 ^ (k + 1) := by
  refine ⟨Nat.log 2 s, mem_range.mpr ?_, Nat.pow_log_le_self 2 (by omega),
    Nat.lt_pow_succ_log_self one_lt_two s⟩
  have hlog : Nat.log 2 s ≤ s := Nat.log_le_self 2 s
  omega

private theorem sum_inv_sqrt_two_pow_le_four (N : ℕ) :
    (∑ k ∈ range N, ((1 / √2) ^ k : ℝ)) ≤ 4 := by
  let r : ℝ := 1 / √2
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 3 / 4 := by
    have hsq : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      dsimp [r]
      rw [div_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith
  have htel : (1 - r) * ∑ k ∈ range N, r ^ k = 1 - r ^ N := by
    rw [mul_comm, geom_sum_mul_neg]
  have hprod : (1 / 4 : ℝ) * ∑ k ∈ range N, r ^ k ≤ 1 := by
    calc (1 / 4 : ℝ) * ∑ k ∈ range N, r ^ k
        ≤ (1 - r) * ∑ k ∈ range N, r ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ => pow_nonneg hr_nn _)
      _ = 1 - r ^ N := htel
      _ ≤ 1 := by linarith [pow_nonneg hr_nn N]
  linarith

private theorem dyadic_scale_fourier_bound (f : (ι → Bool) → Bool) (k : ℕ) :
    (∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff (fun x => signVal (f x)) T ^ 2) ≤
      8 * (1 / √2) ^ k * 𝔼 x, √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ) := by
  let h : (ι → Bool) → ℝ := fun x => signVal (f x)
  let E : ℝ := 𝔼 x, √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ)
  let p : ℝ := 1 / (4 * (2 : ℝ) ^ k)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 :=
    div_le_one_of_le₀ (by linarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := k)]) (by positivity)
  have hsqrt_p : √p = (1 / 2 : ℝ) * (1 / √2) ^ k := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 / √2) ^ k)]
    congr 1
    dsimp [p]
    rw [mul_pow, div_pow, one_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
      Real.sq_sqrt zero_le_two, one_div, one_div, one_div, inv_pow, mul_inv]
    ring
  have hP_bound (P : ι → Bool) :
      (∑ T with #{i ∈ T | P i = true} = 1, fourierCoeff h T ^ 2) ≤
        2 * 𝔼 x, √(#{i ∈ {i | f x = true ∧ f (update x i (!x i)) = false} | P i = true} : ℝ) := by
    let J : Finset ι := univ.filter fun i => P i = true
    have hflt_eq (T : Finset ι) : T ∩ J = T.filter fun i => P i = true := by
      ext i
      simp [J]
    simp_rw [← hflt_eq, ← expect_sum_fourierCoeff_singleton_sq_piecewise J h]
    refine (expect_le_expect fun z _ =>
      sum_fourierCoeff_singleton_sq_le_two_mul_expect_sqrt_oneSided
        (fun x => f (J.piecewise x z))).trans_eq ?_
    rw [← mul_expect]
    congr 1
    conv_rhs => rw [← Fintype.expect_expect_piecewise J, expect_comm]
    refine expect_congr rfl fun z _ => expect_congr rfl fun x _ =>
      congrArg (fun n : ℕ => √(n : ℝ)) (congrArg Finset.card ?_)
    ext i
    simp only [mem_inter, mem_filter, mem_univ, true_and]
    by_cases hiJ : i ∈ J
    · have hupd : J.piecewise (update x i (!x i)) z =
          update (J.piecewise x z) i (!(J.piecewise x z i)) := by
        ext j
        by_cases hj : j ∈ J <;> by_cases hji : j = i <;>
          simp [Finset.piecewise, hj, hji, hiJ]
      simp [hiJ, hupd]
    · have hupd : J.piecewise (update x i (!x i)) z = J.piecewise x z := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp [Finset.piecewise, hiJ]
        · simp [Finset.piecewise, hji]
      simp [hiJ, hupd]
  have hsum_P :
      bernoulliAverage p (fun P => ∑ T with #{i ∈ T | P i = true} = 1, fourierCoeff h T ^ 2) ≤
        2 * √p * E := by
    calc bernoulliAverage p (fun P => ∑ T with #{i ∈ T | P i = true} = 1, fourierCoeff h T ^ 2)
        ≤ bernoulliAverage p (fun P => 2 * 𝔼 x,
            √(#{i ∈ {i | f x = true ∧ f (update x i (!x i)) = false} | P i = true} : ℝ)) :=
          bernoulliAverage_mono hp0 hp1 hP_bound
      _ = 2 * 𝔼 x, bernoulliAverage p (fun P =>
            √(#{i ∈ {i | f x = true ∧ f (update x i (!x i)) = false} | P i = true} : ℝ)) := by
          rw [bernoulliAverage_const_mul, bernoulliAverage_expect_comm]
      _ ≤ 2 * 𝔼 x, √p * √(#{i | f x = true ∧ f (update x i (!x i)) = false} : ℝ) :=
          mul_le_mul_of_nonneg_left
            (expect_le_expect fun x _ => bernoulliAverage_sqrt_card_filter_le hp0 hp1 _)
            zero_le_two
      _ = 2 * √p * E := by rw [← mul_expect, mul_assoc]
  have hlhs :
      bernoulliAverage p (fun P => ∑ T with #{i ∈ T | P i = true} = 1, fourierCoeff h T ^ 2) =
        ∑ T : Finset ι, ((#T : ℝ) * p * (1 - p) ^ (#T - 1)) * fourierCoeff h T ^ 2 := by
    simp_rw [sum_filter, bernoulliAverage_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_comm, ← bernoulliAverage_card_inter_eq_one p T, ← bernoulliAverage_const_mul]
    exact congrArg (bernoulliAverage p) (funext fun P => by split_ifs <;> ring)
  rw [hlhs] at hsum_P
  have hsub : (1 / 8 : ℝ) *
      (∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff h T ^ 2) ≤
      ∑ T : Finset ι, ((#T : ℝ) * p * (1 - p) ^ (#T - 1)) * fourierCoeff h T ^ 2 := by
    rw [mul_sum]
    refine (sum_le_sum fun T hT => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
      (sum_le_univ_sum_of_nonneg fun T =>
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0)
          (pow_nonneg (by linarith) _)) (sq_nonneg _))
    obtain ⟨hlo, hhi⟩ := (mem_filter.mp hT).2
    have htp : (1 / 4 : ℝ) ≤ (#T : ℝ) * p :=
      (by dsimp [p]; field_simp : (1 / 4 : ℝ) = (2 : ℝ) ^ k * p).trans_le
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hp0)
    have hbern : (1 / 2 : ℝ) ≤ (1 - p) ^ (#T - 1) := by
      have h1 : 1 - ((#T - 1 : ℕ) : ℝ) * p ≤ (1 - p) ^ (#T - 1) := by
        simpa only [sub_eq_add_neg, mul_neg] using
          one_add_mul_le_pow (a := -p) (by linarith) (#T - 1)
      have hsub_le : ((#T - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        exact_mod_cast (by rw [pow_succ'] at hhi; omega : #T - 1 ≤ 2 * 2 ^ k)
      have hmp : ((#T - 1 : ℕ) : ℝ) * p ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hsub_le hp0).trans_eq (by dsimp [p]; field_simp; norm_num)
      linarith
    nlinarith
  have hcomb := hsub.trans hsum_P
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
    rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, ← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun _ _ _ => sq_nonneg _
      have h1 : 1 ≤ #T := card_pos.mpr (ne_empty_iff_nonempty.mp (mem_filter.mp hT).2)
      obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_scale h1 T.card_le_univ
      exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_univ T, hlo, hhi⟩⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [onFun]
      rw [disjoint_left]
      intro T h1 h2
      obtain ⟨hlo1, hhi1⟩ := (mem_filter.mp h1).2
      obtain ⟨hlo2, hhi2⟩ := (mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have hle : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  calc 𝔼 x, (h x - 𝔼 y, h y) ^ 2
      ≤ ∑ k ∈ range (Fintype.card ι + 1),
          ∑ T with 2 ^ k ≤ #T ∧ #T < 2 ^ (k + 1), fourierCoeff h T ^ 2 := hcov
    _ ≤ ∑ k ∈ range (Fintype.card ι + 1), 8 * (1 / √2) ^ k * E :=
        sum_le_sum fun k _ => dyadic_scale_fourier_bound f k
    _ = 8 * (∑ k ∈ range (Fintype.card ι + 1), (1 / √2) ^ k) * E := by
        simp_rw [mul_assoc, ← mul_sum, ← sum_mul]
    _ ≤ 8 * 4 * E :=
        mul_le_mul_of_nonneg_right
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
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = 4 := by norm_num
  have ht : #{x : Fin 2 → Bool | x 0 = true ∧ x 1 = true} = 1 := by decide
  have hf : #{x : Fin 2 → Bool | ¬(x 0 = true ∧ x 1 = true)} = 3 := by decide
  have hmean : (𝔼 x : Fin 2 → Bool, signVal (f x)) = 1 / 2 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hpt (x : Fin 2 → Bool) :
        signVal (f x) = if x 0 = true ∧ x 1 = true then (-1 : ℝ) else 1 := by
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1, signVal]
    simp_rw [hpt]
    rw [hcard, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ht, hf]
    norm_num
  have hvar : (𝔼 x, (signVal (f x) - 𝔼 y, signVal (f y)) ^ 2) = 3 / 4 := by
    rw [hmean, Fintype.expect_eq_sum_div_card]
    have hpt (x : Fin 2 → Bool) :
        (signVal (f x) - 1 / 2) ^ 2 = if x 0 = true ∧ x 1 = true then (9 / 4 : ℝ) else 1 / 4 := by
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [f, h0, h1, signVal] <;> norm_num
    simp_rw [hpt]
    rw [hcard, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ht, hf]
    norm_num
  have hsens :
      (𝔼 x, √(#{i : Fin 2 | f x = true ∧ f (update x i (!x i)) = false} : ℝ)) = √2 / 4 := by
    rw [Fintype.expect_eq_sum_div_card]
    have hpt (x : Fin 2 → Bool) :
        √(#{i : Fin 2 | f x = true ∧ f (update x i (!x i)) = false} : ℝ) =
          if x 0 = true ∧ x 1 = true then √2 else 0 := by
      cases h0 : x 0 <;> cases h1 : x 1
      · simp [f, h0, h1]
      · simp [f, h0, h1]
      · simp [f, h0, h1]
      · have hall : ∀ i : Fin 2, f x = true ∧ f (update x i (!x i)) = false := fun i => by
          match i with
          | ⟨0, _⟩ => simp [f, h0, h1]
          | ⟨1, _⟩ => simp [f, h0, h1]
        have h2 : #{i : Fin 2 | f x = true ∧ f (update x i (!x i)) = false} = 2 := by
          simp [hall, f, h0, h1]
        simp only [h2, and_self, ite_true, Nat.cast_ofNat]
    simp_rw [hpt]
    rw [hcard, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ht]
    norm_num
  have hbound := expect_sub_expect_sq_signVal_le_thirty_two_mul_expect_sqrt_oneSided f
  rw [hvar, hsens] at hbound
  exact ⟨hvar, hsens, by norm_num, hbound⟩

end Cslib.BitString
