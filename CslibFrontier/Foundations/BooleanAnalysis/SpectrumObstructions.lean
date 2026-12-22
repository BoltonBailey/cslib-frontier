/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.LpNorm
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.LinearityRejection
import CslibFrontier.Foundations.BooleanAnalysis.RelevantCoordinates
import CslibFrontier.Foundations.BooleanAnalysis.SpectralNorm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural properties of Boolean Fourier spectra

Several foundational facts on the Fourier spectrum of Boolean functions from
[O'Donnell, Section 1.7][ODonnell2014]:

* **Odd-cardinality support** (`BitString.fourierCoeff_bitVal_ne_zero_of_odd_card`, Exercise 1.3):
  if a Boolean function `f` takes the value `true` on an odd number of inputs, then every Fourier
  coefficient of its `{0, 1}` indicator `bitVal ℝ ∘ f` is nonzero.
* **At most one coefficient above `1 / 2`** (`BitString.eq_of_one_half_lt_abs_fourierCoeff_signVal`,
  `BitString.exists_lpNorm_two_eq_one_two_large_fourierCoeff`, Exercise 1.5): a `±1`-valued
  Boolean function has at most one Fourier coefficient of magnitude strictly exceeding `1 / 2`,
  whereas for any nonempty coordinate type there exists a real function with `‖f‖₂ = 1` having two
  such coefficients.
* **Random Boolean functions** (`BitString.expect_fourierCoeff_signVal`,
  `BitString.expect_fourierCoeff_signVal_sq`, `BitString.variance_fourierCoeff_signVal`,
  Exercise 1.7): for a uniformly random Boolean function on `n` bits, every Fourier coefficient
  `f̂(S)` has mean `0` and variance `2⁻ⁿ`.
* **Sparsity obstruction for 2 and 3 coefficients**
  (`BitString.four_le_card_fourierSupport_signVal`, Exercise 1.21): a `±1`-valued Boolean function
  with at least two nonzero Fourier coefficients has at least four, so no Boolean function has
  exactly `2` or `3` nonzero Fourier coefficients.
* **Degree-2 Boolean functions** (`BitString.exists_card_le_four_dependsOn_of_mem_lowDegree_two`,
  `BitString.exists_levelWeight_two_signVal_eq_one_four_relevant`, Exercise 1.19(c)): every
  Boolean function with `W^{≤2}[f] = 1` (equivalently `deg(f) ≤ 2`) depends on at most `4`
  coordinates, and this bound is sharp—there exists a `4`-bit Boolean function with `W²[f] = 1`
  whose four coordinates are all relevant (disproving bounds of `2` or `3`, even for `W²[f] = 1`).

## Main results

* `Cslib.BitString.fourierCoeff_bitVal_ne_zero_of_odd_card`: odd support implies all Fourier
  coefficients of `bitVal ℝ ∘ f` are nonzero.
* `Cslib.BitString.eq_of_one_half_lt_abs_fourierCoeff_signVal`,
  `Cslib.BitString.exists_lpNorm_two_eq_one_two_large_fourierCoeff`: at most one coefficient
  exceeds `1 / 2` for Boolean functions, false for unit-`L²` real functions.
* `Cslib.BitString.expect_fourierCoeff_signVal`,
  `Cslib.BitString.expect_fourierCoeff_signVal_sq`,
  `Cslib.BitString.variance_fourierCoeff_signVal`: mean `0` and variance `2⁻ⁿ` for random Boolean
  functions.
* `Cslib.BitString.four_le_card_fourierSupport_signVal`: any `±1` Boolean function with at least
  two nonzero Fourier coefficients has at least four (ruling out support sizes `2` and `3`).
* `Cslib.BitString.exists_card_le_four_dependsOn_of_mem_lowDegree_two`,
  `Cslib.BitString.exists_levelWeight_two_signVal_eq_one_four_relevant`: sharp `4`-coordinate
  characterization for degree-`2` Boolean functions.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators symmDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Odd-cardinality support (Exercise 1.3) -/

/-- **Odd-cardinality support implies all Fourier coefficients are nonzero**
[O'Donnell, Exercise 1.3][ODonnell2014]: if `#{x | f x = true}` is odd, then every Fourier
coefficient of the `{0, 1}` indicator `bitVal ℝ ∘ f` is nonzero. Holds for every finite `ι`. -/
theorem fourierCoeff_bitVal_ne_zero_of_odd_card (f : (ι → Bool) → Bool)
    (hodd : Odd #{x : ι → Bool | f x = true}) (S : Finset ι) :
    fourierCoeff (fun x => bitVal ℝ (f x)) S ≠ 0 := by
  rw [fourierCoeff_eq_sum]
  refine div_ne_zero ?_ (by positivity)
  have hsum : ∑ x, bitVal ℝ (f x) * chi ℝ S x =
      ((∑ x ∈ univ.filter (fun x => f x = true), chi ℤ S x : ℤ) : ℝ) := by
    rw [Int.cast_sum, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    cases hfx : f x <;> simp [chi, bitVal]
  rw [hsum, Int.cast_ne_zero]
  intro hzero
  have hmod : ((∑ x ∈ univ.filter (fun x => f x = true), chi ℤ S x : ℤ) : ZMod 2) = 0 := by
    rw [hzero, Int.cast_zero]
  have hchi_mod (x : ι → Bool) : (chi ℤ S x : ZMod 2) = 1 := by
    rw [chi_eq_neg_one_pow_parityOn]
    cases parityOn S x <;> decide
  rw [Int.cast_sum] at hmod
  simp only [hchi_mod, sum_const, nsmul_eq_mul, mul_one] at hmod
  obtain ⟨k, hk⟩ := hodd
  rw [hk] at hmod
  push_cast at hmod
  have htwo : (2 : ZMod 2) = 0 := rfl
  rw [htwo, zero_mul, zero_add] at hmod
  exact one_ne_zero hmod

/-! ### At most one Fourier coefficient exceeding `1 / 2` (Exercise 1.5) -/

/-- **At most one Fourier coefficient exceeds `1 / 2` in magnitude**
[O'Donnell, Exercise 1.5][ODonnell2014]: a `±1`-valued Boolean function cannot have two distinct
Fourier coefficients both of absolute value strictly greater than `1 / 2`. -/
theorem eq_of_one_half_lt_abs_fourierCoeff_signVal (f : (ι → Bool) → Bool) {S T : Finset ι}
    (hS : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) S|)
    (hT : 1 / 2 < |fourierCoeff (fun x => signVal (f x)) T|) : S = T := by
  by_contra hne
  let b : Bool := decide (fourierCoeff (fun x => signVal (f x)) T < 0)
  let g : (ι → Bool) → Bool := fun x => b ^^ f x
  have hcoeff (U : Finset ι) :
      fourierCoeff (fun x => signVal (g x)) U =
        signVal b * fourierCoeff (fun x => signVal (f x)) U := by
    have hg : (fun x => signVal (g x)) = fun x => signVal b * signVal (f x) :=
      funext fun x => signVal_xor b (f x)
    rw [hg, fourierCoeff_const_mul]
  have hposT : 1 / 2 < fourierCoeff (fun x => signVal (g x)) T := by
    rw [hcoeff T]
    by_cases hneg : fourierCoeff (fun x => signVal (f x)) T < 0
    · simp only [b, decide_eq_true_eq.mpr hneg, signVal_true, neg_one_mul]
      rwa [abs_of_neg hneg] at hT
    · simp only [b, decide_eq_false hneg, signVal_false, one_mul]
      rwa [abs_of_nonneg (not_lt.mp hneg)] at hT
  have hleS : |fourierCoeff (fun x => signVal (g x)) S| ≤
      2 * ((hammingDist g (parityOn T) : ℝ) / 2 ^ Fintype.card ι) :=
    abs_fourierCoeff_signVal_le_of_ne g hne
  have hvalT : fourierCoeff (fun x => signVal (g x)) T =
      1 - 2 * ((hammingDist g (parityOn T) : ℝ) / 2 ^ Fintype.card ι) := by
    rw [fourierCoeff_signVal]; ring
  have habsS : |fourierCoeff (fun x => signVal (g x)) S| =
      |fourierCoeff (fun x => signVal (f x)) S| := by
    rw [hcoeff S, abs_mul]
    cases b <;> simp
  linarith

/-- The `1 / 2` uniqueness bound fails for general real functions with `‖f‖₂ = 1` whenever the cube
has at least one coordinate [O'Donnell, Exercise 1.5][ODonnell2014]. -/
theorem exists_lpNorm_two_eq_one_two_large_fourierCoeff [Nonempty ι] :
    ∃ f : (ι → Bool) → ℝ, lpNorm 2 f = 1 ∧
      ∃ S T : Finset ι, S ≠ T ∧ 1 / 2 < |fourierCoeff f S| ∧ 1 / 2 < |fourierCoeff f T| := by
  let i₀ : ι := Classical.arbitrary ι
  have hne : (∅ : Finset ι) ≠ {i₀} := (singleton_nonempty i₀).ne_empty.symm
  let f : (ι → Bool) → ℝ := fun x => (chi ℝ ∅ x + chi ℝ {i₀} x) / Real.sqrt 2
  have hcoeff (U : Finset ι) :
      fourierCoeff f U =
        ((if ∅ = U then (1 : ℝ) else 0) + (if {i₀} = U then (1 : ℝ) else 0)) / Real.sqrt 2 := by
    have hf : f = fun x => (Real.sqrt 2)⁻¹ * (chi ℝ ∅ x + chi ℝ {i₀} x) :=
      funext fun x => by simp [f, div_eq_inv_mul]
    rw [hf, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_chi, fourierCoeff_chi,
      div_eq_inv_mul]
  have h0 : fourierCoeff f ∅ = 1 / Real.sqrt 2 := by simp [hcoeff, hne.symm]
  have h1 : fourierCoeff f {i₀} = 1 / Real.sqrt 2 := by simp [hcoeff, hne]
  have hsq : ∑ U : Finset ι, fourierCoeff f U ^ 2 = 1 := by
    have hsum : ∑ U : Finset ι, fourierCoeff f U ^ 2 =
        ∑ U ∈ ({∅, {i₀}} : Finset (Finset ι)), fourierCoeff f U ^ 2 := by
      refine (sum_subset (subset_univ _) fun U _ hU => ?_).symm
      simp only [mem_insert, mem_singleton, not_or] at hU
      simp [hcoeff U, Ne.symm hU.1, Ne.symm hU.2]
    rw [hsum, sum_pair hne, h0, h1, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnorm : lpNorm 2 f = 1 := by
    rw [lpNorm_two, expect_sq_eq_sum_fourierCoeff_sq, hsq, Real.sqrt_one]
  have hlt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
    linarith
  exact ⟨f, hnorm, ∅, {i₀}, hne, by rwa [h0, abs_of_pos (by positivity)],
    by rwa [h1, abs_of_pos (by positivity)]⟩

/-! ### Moments of Fourier coefficients of a random Boolean function (Exercise 1.7) -/

/-- **Mean of a random Boolean function's Fourier coefficient is `0`**
[O'Donnell, Exercise 1.7][ODonnell2014]. -/
theorem expect_fourierCoeff_signVal (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S = 0 := by
  let e : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
    Equiv.ofBijective (fun f x => !f x)
      (Function.involutive_iff_iter_2_eq_id.mpr (by ext f x; simp)).bijective
  have hneg (f : (ι → Bool) → Bool) :
      fourierCoeff (fun x => signVal (e f x)) S = -fourierCoeff (fun x => signVal (f x)) S := by
    have h : (fun x => signVal (e f x)) = fun x => (-1 : ℝ) * signVal (f x) :=
      funext fun x => by simp [e, signVal_not]
    rw [h, fourierCoeff_const_mul]
    ring
  have heq := Fintype.expect_equiv e
    (fun f => fourierCoeff (fun x => signVal (e f x)) S)
    (fun f => fourierCoeff (fun x => signVal (f x)) S)
    fun _ => rfl
  simp only [hneg, expect_neg_distrib] at heq
  linarith

/-- **Second moment of a random Boolean function's Fourier coefficient is `2⁻ⁿ`**
[O'Donnell, Exercise 1.7][ODonnell2014], proved via Parseval and character-shift symmetry. -/
theorem expect_fourierCoeff_signVal_sq (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 =
      (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  have hshift (T : Finset ι) :
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 =
        𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    let e : ((ι → Bool) → Bool) ≃ ((ι → Bool) → Bool) :=
      Equiv.ofBijective (fun f x => parityOn (T ∆ S) x ^^ f x)
        (Function.involutive_iff_iter_2_eq_id.mpr (by ext f x; simp)).bijective
    have hcoeff (f : (ι → Bool) → Bool) :
        fourierCoeff (fun x => signVal (e f x)) T = fourierCoeff (fun x => signVal (f x)) S := by
      have h : (fun x => signVal (e f x)) = fun x => chi ℝ (T ∆ S) x * signVal (f x) :=
        funext fun x => by rw [chi_eq_signVal_parityOn, ← signVal_xor]; rfl
      rw [h, fourierCoeff_chi_mul, symmDiff_comm T S, symmDiff_symmDiff_cancel_right]
    exact (Fintype.expect_equiv e
      (fun f => fourierCoeff (fun x => signVal (f x)) S ^ 2)
      (fun f => fourierCoeff (fun x => signVal (f x)) T ^ 2)
      fun f => by rw [hcoeff f]).symm
  have hsum : ∑ T : Finset ι,
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 = 1 := by
    rw [← expect_sum_comm]
    simp only [sum_fourierCoeff_sq_signVal, Fintype.expect_const]
  have hconst : ∑ T : Finset ι,
      𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) T ^ 2 =
        (2 : ℝ) ^ Fintype.card ι *
          𝔼 f : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    simp only [hshift, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hconst] at hsum
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_right hsum

/-- **Variance of a random Boolean function's Fourier coefficient is `2⁻ⁿ`**
[O'Donnell, Exercise 1.7][ODonnell2014]. -/
theorem variance_fourierCoeff_signVal (S : Finset ι) :
    𝔼 f : (ι → Bool) → Bool,
      (fourierCoeff (fun x => signVal (f x)) S -
        𝔼 g : (ι → Bool) → Bool, fourierCoeff (fun x => signVal (g x)) S) ^ 2 =
      (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  simp only [expect_fourierCoeff_signVal, sub_zero, expect_fourierCoeff_signVal_sq]

/-! ### Sparsity obstruction (Exercise 1.21) and degree-2 juntas (Exercise 1.19(c)) -/

/-- If a `±1`-valued Boolean function has two distinct nonzero Fourier coefficients at `S` and `T`,
there exist two further distinct nonzero Fourier coefficients at `A` and `B` with `A ∆ B = S ∆ T`.
This single cancellation lemma yields both Exercise 1.21 (no 2- or 3-sparse Boolean functions) and
the sharp `4`-coordinate bound for degree-`2` Boolean functions in Exercise 1.19(c). -/
private theorem exists_four_symmDiff_eq_of_fourierCoeff_signVal_ne_zero (f : (ι → Bool) → Bool)
    {S T : Finset ι} (hST : S ≠ T)
    (hS : fourierCoeff (fun x => signVal (f x)) S ≠ 0)
    (hT : fourierCoeff (fun x => signVal (f x)) T ≠ 0) :
    ∃ A B : Finset ι,
      fourierCoeff (fun x => signVal (f x)) A ≠ 0 ∧
      fourierCoeff (fun x => signVal (f x)) B ≠ 0 ∧
      A ≠ S ∧ A ≠ T ∧ B ≠ S ∧ B ≠ T ∧ A ≠ B ∧ A ∆ B = S ∆ T := by
  have hU : S ∆ T ≠ ∅ := by rw [← bot_eq_empty]; exact mt symmDiff_eq_bot.mp hST
  have hsq : (fun x => signVal (f x) * signVal (f x)) = fun _ => (1 : ℝ) :=
    funext fun x => by cases f x <;> norm_num [signVal]
  have hzero : ∑ A : Finset ι,
      fourierCoeff (fun x => signVal (f x)) A *
        fourierCoeff (fun x => signVal (f x)) (A ∆ (S ∆ T)) = 0 := by
    rw [← fourierCoeff_mul, hsq, fourierCoeff_const, ite_eq_right hU]
  have hsplit : 2 * (fourierCoeff (fun x => signVal (f x)) S *
      fourierCoeff (fun x => signVal (f x)) T) +
      ∑ A ∈ (univ.erase S).erase T,
        fourierCoeff (fun x => signVal (f x)) A *
          fourierCoeff (fun x => signVal (f x)) (A ∆ (S ∆ T)) = 0 := by
    rw [← add_sum_erase _ _ (mem_univ S),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨hST.symm, mem_univ T⟩)] at hzero
    have hST_S : S ∆ (S ∆ T) = T := by simp
    have hST_T : T ∆ (S ∆ T) = S := by rw [symmDiff_comm S T]; simp
    rw [hST_S, hST_T] at hzero
    linarith
  have hrest_ne : ∑ A ∈ (univ.erase S).erase T,
      fourierCoeff (fun x => signVal (f x)) A *
        fourierCoeff (fun x => signVal (f x)) (A ∆ (S ∆ T)) ≠ 0 := by
    intro h0
    exact mul_ne_zero hS hT (by linarith)
  obtain ⟨A, hA_mem, hmul⟩ := exists_ne_zero_of_sum_ne_zero hrest_ne
  have hAT : A ≠ T := (mem_erase.mp hA_mem).1
  have hAS : A ≠ S := (mem_erase.mp (mem_erase.mp hA_mem).2).1
  refine ⟨A, A ∆ (S ∆ T), left_ne_zero_of_mul hmul, right_ne_zero_of_mul hmul, hAS, hAT, ?_, ?_,
    ?_, by simp⟩
  · intro hBS
    exact hAT (by simpa using congrArg (· ∆ (S ∆ T)) hBS)
  · intro hBT
    exact hAS (by simpa [symmDiff_comm S T] using congrArg (· ∆ (S ∆ T)) hBT)
  · intro hAB
    have h := congrArg (A ∆ ·) hAB
    simp only [symmDiff_self, symmDiff_symmDiff_cancel_left, bot_eq_empty] at h
    exact hU h.symm

/-- **Sparsity jump for Boolean functions**: any `±1`-valued Boolean function with at least two
nonzero Fourier coefficients has at least four [O'Donnell, Exercise 1.21][ODonnell2014]. -/
theorem four_le_card_fourierSupport_signVal (f : (ι → Bool) → Bool)
    (h2 : 2 ≤ #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0}) :
    4 ≤ #{S : Finset ι | fourierCoeff (fun x => signVal (f x)) S ≠ 0} := by
  set supp := univ.filter fun S : Finset ι => fourierCoeff (fun x => signVal (f x)) S ≠ 0
  obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.mp (by omega : 1 < #supp)
  obtain ⟨A, B, hA, hB, hAS, hAT, hBS, hBT, hAB, _⟩ :=
    exists_four_symmDiff_eq_of_fourierCoeff_signVal_ne_zero f hST
      (mem_filter.mp hS).2 (mem_filter.mp hT).2
  have hsub : ({S, T, A, B} : Finset (Finset ι)) ⊆ supp := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact hS
    · exact hT
    · exact mem_filter.mpr ⟨mem_univ _, hA⟩
    · exact mem_filter.mpr ⟨mem_univ _, hB⟩
  have hcard : #({S, T, A, B} : Finset (Finset ι)) = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hAB]
    · simp [hAT.symm, hBT.symm]
    · simp [hST, hAS.symm, hBS.symm]
  exact hcard ▸ card_le_card hsub

omit [Fintype ι] [DecidableEq ι] in
/-- **Degree-`2` Boolean functions are `4`-juntas** [O'Donnell, Exercise 1.19(c)][ODonnell2014]:
every Boolean function with `W^{≤2}[f] = 1` (equivalently `signVal ∘ f ∈ lowDegree ℝ ι 2`) depends
on at most `4` input coordinates. Combined with
`exists_levelWeight_two_signVal_eq_one_four_relevant`, `4` is sharp. -/
theorem exists_card_le_four_dependsOn_of_mem_lowDegree_two [Finite ι] (f : (ι → Bool) → Bool)
    (hf : (fun x => signVal (f x)) ∈ lowDegree ℝ ι 2) :
    ∃ J : Finset ι, #J ≤ 4 ∧ ∀ x y : ι → Bool, (∀ i ∈ J, x i = y i) → f x = f y := by
  have := Fintype.ofFinite ι
  classical
  refine ⟨univ.filter fun i => ∃ x, f (Function.update x i (!x i)) ≠ f x,
    by simpa using card_filter_exists_update_ne_le f hf, fun x y hxy => ?_⟩
  have hflip (B : Finset ι) (hB : ∀ i ∈ B, ¬∃ z, f (Function.update z i (!z i)) ≠ f z) :
      f (flipOn B x) = f x := by
    induction B using Finset.induction with
    | empty => simp
    | @insert i B hi ih =>
      rw [flipOn_insert hi, flipOn_singleton]
      have hstep : f (Function.update (flipOn B x) i (!(flipOn B x i))) = f (flipOn B x) :=
        not_ne_iff.mp fun hne => hB i (mem_insert_self i B) ⟨flipOn B x, hne⟩
      rw [hstep, ih fun j hj => hB j (mem_insert_of_mem hj)]
  rw [← flipOn_filter_ne x y]
  exact (hflip (univ.filter fun i => x i ≠ y i) fun i hi hrel =>
    (mem_filter.mp hi).2 (hxy i (mem_filter.mpr ⟨mem_univ i, hrel⟩))).symm

/-- **Sharpness for degree-`2` Boolean functions** [O'Donnell, Exercise 1.19(c)][ODonnell2014]:
there exists a `4`-bit Boolean function `f` with `W²[f] = 1` (hence `W^{≤2}[f] = 1`) that depends
on all `4` input coordinates, showing that neither `W^{≤2}[f] = 1` nor `W²[f] = 1` forces `f` to
depend on at most `2` or `3` coordinates. -/
theorem exists_levelWeight_two_signVal_eq_one_four_relevant :
    ∃ f : (Fin 4 → Bool) → Bool,
      levelWeight 2 (fun x => signVal (f x)) = 1 ∧
      ∀ i : Fin 4, ∃ x : Fin 4 → Bool, f x ≠ f (Function.update x i (!x i)) := by
  let f : (Fin 4 → Bool) → Bool := fun x =>
    if x 0 = x 3 then (x 0 ^^ x 1) else (x 0 ^^ x 2)
  let S₁ : Finset (Fin 4) := {0, 1}
  let S₂ : Finset (Fin 4) := {1, 3}
  let S₃ : Finset (Fin 4) := {0, 2}
  let S₄ : Finset (Fin 4) := {2, 3}
  have hf_exp (x : Fin 4 → Bool) :
      signVal (f x) =
        (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
        (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x := by
    have hx : ∀ b0 b1 b2 b3 : Bool,
        x 0 = b0 → x 1 = b1 → x 2 = b2 → x 3 = b3 →
        signVal (f x) =
          (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
          (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x := by
      intro b0 b1 b2 b3 h0 h1 h2 h3
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
        simp [f, S₁, S₂, S₃, S₄, chi, signVal, h0, h1, h2, h3] <;> norm_num
    exact hx (x 0) (x 1) (x 2) (x 3) rfl rfl rfl rfl
  have hcoeff (U : Finset (Fin 4)) :
      fourierCoeff (fun x => signVal (f x)) U =
        (if U = S₁ then (1 / 2 : ℝ) else 0) + (if U = S₂ then (1 / 2 : ℝ) else 0) +
        (if U = S₃ then (1 / 2 : ℝ) else 0) + (if U = S₄ then (-1 / 2 : ℝ) else 0) := by
    rw [show (fun x => signVal (f x)) =
        fun x => (1 / 2 : ℝ) * chi ℝ S₁ x + (1 / 2 : ℝ) * chi ℝ S₂ x +
          (1 / 2 : ℝ) * chi ℝ S₃ x + (-1 / 2 : ℝ) * chi ℝ S₄ x from funext hf_exp]
    simp only [fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_chi, mul_ite, mul_one,
      mul_zero, eq_comm]
  have h12 : S₁ ≠ S₂ := by decide
  have h13 : S₁ ≠ S₃ := by decide
  have h14 : S₁ ≠ S₄ := by decide
  have h23 : S₂ ≠ S₃ := by decide
  have h24 : S₂ ≠ S₄ := by decide
  have h34 : S₃ ≠ S₄ := by decide
  refine ⟨f, ?_, ?_⟩
  · rw [levelWeight]
    have hsub : ({S₁, S₂, S₃, S₄} : Finset (Finset (Fin 4))) ⊆
        univ.filter fun S : Finset (Fin 4) => #S = 2 := by decide
    rw [← sum_subset hsub]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
      simp only [hcoeff, ↓reduceIte, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
      norm_num
    · intro U _ hU
      have h1 : U ≠ S₁ := fun h => hU (by simp [h])
      have h2 : U ≠ S₂ := fun h => hU (by simp [h])
      have h3 : U ≠ S₃ := fun h => hU (by simp [h])
      have h4 : U ≠ S₄ := fun h => hU (by simp [h])
      simp [hcoeff U, h1, h2, h3, h4]
  · intro i
    fin_cases i
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun _ => false, by decide⟩
    · exact ⟨fun j => decide (j = 3), by decide⟩
    · exact ⟨fun j => decide (j = 1), by decide⟩

end Cslib.BitString
