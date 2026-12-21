/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.MeanWeight
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Basic.Complex.Basic
import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.Data.Finset.OffDiag
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier expansions and degrees of standard Boolean functions

Formalizes the Fourier expansions of [O'Donnell, Exercise 1.1][ODonnell2014] and the exact real
Fourier degree classification of [O'Donnell, Exercise 1.10(c)][ODonnell2014]:

* **AND / OR (`max` / `min`)** (Exercise 1.1(a), (b)): exact Fourier coefficients and full degree
  `|ι|` for `decide (∀ i, x i = true)` (`max` on `±1`) and `decide (∃ i, x i = true)` (`min` on
  `±1`), specializing to `threshold n n` (`AND_n`, `max₃`) and `threshold n 1` (`OR_n`, `min₂`,
  `min₃`).
* **Point and edge densities** (Exercise 1.1(d), (e)): `uniformDensity {a}` has Fourier
  coefficients `χ_S(a)` and full degree `|ι|`; `uniformDensity {a, update a i (!a i)}` has Fourier
  coefficient `0` when `i ∈ S` and `χ_S(a)` when `i ∉ S`, hence nontrivial degree `|ι| - 1`.
* **Product probability density** (Exercise 1.1(f)): `BitString.prodDensity μ x =
  2 ^ |ι| * meanWeight μ x = ∏ i, (1 + μ i * signVal (x i))` has Fourier coefficient
  `∏ i ∈ S, μ i`, specializing to `ρ ^ #S` for constant mean `ρ ∈ [-1, 1]`, with degree `0` when
  `ρ = 0` and `|ι|` when `ρ ≠ 0`.
* **Equality and Not-All-Equal** (Exercise 1.1(h), (i), (k)): `BitString.equ` (whose `Fin 3`
  instance is `mod₃`) and `BitString.nae`, with exact Fourier coefficients and degrees (nontrivial
  degree `|ι| - 1` for odd `|ι|`, full degree `|ι|` for even `|ι|`, and degree `0` for `nae` when
  `|ι| ≤ 1`).
* **Complete quadratic function `CQ_n`** (Exercise 1.1(p)): `BitString.completeQuadratic n`, with
  exact closed-form Fourier coefficients via complex roots of unity
  (`fourierCoeff_signVal_completeQuadratic`), proving bentness `|f̂(S)| = 2⁻ᵐ` for even `n = 2m`,
  half-support `|f̂(S)| = 2⁻ᵐ` / `0` for odd `n = 2m + 1`, and exact degree `n - 1` when
  `n ≡ 1 (mod 4)` and `n` otherwise (`totalDegree_signVal_completeQuadratic`).
* **Full-degree theorems for existing Exercise 1.1 items** (Exercise 1.1(c), (g), (o)):
  point indicator `1_{a}`, inner product mod 2 `IP_{2n}`, and odd-arity majority `Maj_{2m+1}`
  (including `Maj₅` and `Maj₇`) all have full degree.
* **Concrete 3- and 4-bit functions** (Exercise 1.1(j), (l), (m)): `BitString.sel` (degree `2 < 3`),
  `BitString.oxr` (full degree `3`), and `BitString.sort4` (degree `2 < 4`). Kushilevitz's 6-bit
  hemi-icosahedron function `BitString.hemiIcosahedron` (Exercise 1.1(n), degree `3 < 6`) lives in
  `CslibFrontier.Foundations.BooleanAnalysis.HemiIcosahedron`, where it is shared with
  `CslibFrontier.Computability.QueryComplexity.DegreeSeparation`.

## Main definitions

* `Cslib.BitString.prodDensity`: coordinatewise product density `2 ^ |ι| * meanWeight μ`.
* `Cslib.BitString.equ`, `Cslib.BitString.nae`: equality (`Equ_n`) and not-all-equal (`NAE_n`).
* `Cslib.BitString.completeQuadratic`: the complete quadratic function `CQ_n`.
* `Cslib.BitString.sel`, `Cslib.BitString.oxr`, `Cslib.BitString.sort4`: the concrete 3- and 4-bit
  Exercise 1.1 functions.

## Main results

* `Cslib.BitString.fourierCoeff_signVal_decide_forall`,
  `Cslib.BitString.fourierCoeff_signVal_decide_exists`,
  `Cslib.BitString.fourierCoeff_signVal_threshold_self`,
  `Cslib.BitString.fourierCoeff_signVal_threshold_one_right`,
  `Cslib.BitString.totalDegree_signVal_decide_forall`,
  `Cslib.BitString.totalDegree_signVal_decide_exists`
* `Cslib.BitString.fourierCoeff_uniformDensity_singleton`,
  `Cslib.BitString.fourierCoeff_uniformDensity_edge`,
  `Cslib.BitString.totalDegree_uniformDensity_singleton`,
  `Cslib.BitString.totalDegree_uniformDensity_edge`
* `Cslib.BitString.prodDensity_eq_prod`, `Cslib.BitString.prodDensity_nonneg`,
  `Cslib.BitString.expect_prodDensity`, `Cslib.BitString.prodDensity_eq_sum`,
  `Cslib.BitString.fourierCoeff_prodDensity`, `Cslib.BitString.fourierCoeff_prodDensity_const`,
  `Cslib.BitString.totalDegree_prodDensity_const`
* `Cslib.BitString.equ_fin3_eq_mod3`, `Cslib.BitString.fourierCoeff_bitVal_equ`,
  `Cslib.BitString.fourierCoeff_bitVal_nae`, `Cslib.BitString.totalDegree_bitVal_equ`,
  `Cslib.BitString.totalDegree_bitVal_nae`
* `Cslib.BitString.completeQuadratic_eq_decide_odd_card_pairs`,
  `Cslib.BitString.fourierCoeff_signVal_completeQuadratic`,
  `Cslib.BitString.abs_fourierCoeff_signVal_completeQuadratic_even`,
  `Cslib.BitString.fourierCoeff_signVal_completeQuadratic_odd_eq_zero`,
  `Cslib.BitString.abs_fourierCoeff_signVal_completeQuadratic_odd`,
  `Cslib.BitString.totalDegree_signVal_completeQuadratic`
* `Cslib.BitString.totalDegree_ite_eq`,
  `Cslib.BitString.totalDegree_signVal_dotProduct_fstBits_sndBits`,
  `Cslib.BitString.totalDegree_signVal_majority`
* `Cslib.BitString.signVal_sel_eq`, `Cslib.BitString.fourierCoeff_signVal_sel`,
  `Cslib.BitString.totalDegree_signVal_sel`, `Cslib.BitString.bitVal_oxr_eq`,
  `Cslib.BitString.fourierCoeff_bitVal_oxr`, `Cslib.BitString.totalDegree_bitVal_oxr`,
  `Cslib.BitString.signVal_sort4_eq`, `Cslib.BitString.fourierCoeff_signVal_sort4`,
  `Cslib.BitString.totalDegree_signVal_sort4`

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

/-! ### Helpers -/

private theorem chi_real_ne_zero {ι : Type*} (S : Finset ι) (x : ι → Bool) : chi ℝ S x ≠ 0 :=
  fun h => by
    have := abs_chi S x
    simp [h] at this

private theorem totalDegree_eq_of_fourierCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (d : ℕ)
    (hle : ∀ S : Finset ι, d < #S → fourierCoeff g S = 0)
    (hge : d = 0 ∨ ∃ S : Finset ι, #S = d ∧ fourierCoeff g S ≠ 0) :
    totalDegree g = d := by
  refine le_antisymm (totalDegree_le_iff_fourierCoeff_eq_zero.mpr hle) ?_
  rcases hge with rfl | ⟨S, hS, hne⟩
  · exact Nat.zero_le _
  · exact hS ▸ card_le_totalDegree_of_fourierCoeff_ne_zero hne

private theorem totalDegree_eq_card_of_fourierCoeff_univ_ne_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {g : (ι → Bool) → ℝ} (h : fourierCoeff g univ ≠ 0) :
    totalDegree g = Fintype.card ι :=
  totalDegree_eq_of_fourierCoeff g (Fintype.card ι)
    (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) (Or.inr ⟨univ, card_univ, h⟩)

/-! ### General `n`-bit AND / OR (Exercise 1.1(a), (b)) -/

section AllAny

variable {ι : Type*} [Fintype ι]

/-- Fourier coefficients of `n`-ary logical AND (`max_n` in `{+1, -1}` notation)
[O'Donnell, Exercise 1.1(b)][ODonnell2014]. -/
theorem fourierCoeff_signVal_decide_forall [DecidableEq ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => signVal (decide (∀ i, x i = true))) S =
      (if S = ∅ then (1 : ℝ) else 0) - 2 * (-1 : ℝ) ^ #S / 2 ^ Fintype.card ι := by
  have hfun : (fun x : ι → Bool => signVal (decide (∀ i, x i = true))) =
      fun x => signVal (decide (x = fun _ => true)) := by
    funext x
    simp only [funext_iff]
  rw [hfun, fourierCoeff_signVal_decide_eq, chi_const_true]
  ring

/-- Fourier coefficients of `n`-ary logical OR (`min_n` in `{+1, -1}` notation)
[O'Donnell, Exercise 1.1(a), (b)][ODonnell2014]. -/
theorem fourierCoeff_signVal_decide_exists [DecidableEq ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => signVal (decide (∃ i, x i = true))) S =
      (2 : ℝ) / 2 ^ Fintype.card ι - if S = ∅ then 1 else 0 := by
  have hfun : (fun x : ι → Bool => signVal (decide (∃ i, x i = true))) =
      fun x => (-1 : ℝ) * signVal (decide (x = 0)) := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp [signVal]
    · have hex : ∃ i, x i = true := by
        by_contra h
        push Not at h
        exact hx (funext fun i => Bool.eq_false_iff.mpr (h i))
      simp [hx, hex, signVal]
  rw [hfun, fourierCoeff_const_mul, fourierCoeff_signVal_decide_eq, chi_zero]
  ring

/-- Fourier coefficients of `threshold n n` (`AND_n` / `max_n`, specializing to `max₃`)
[O'Donnell, Exercise 1.1(b)][ODonnell2014]. -/
theorem fourierCoeff_signVal_threshold_self (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (fun x : BitString n => signVal (threshold n n x)) S =
      (if S = ∅ then (1 : ℝ) else 0) - 2 * (-1 : ℝ) ^ #S / 2 ^ n := by
  have hfun : (fun x : BitString n => signVal (threshold n n x)) =
      fun x : Fin n → Bool =>
        signVal (@decide (∀ i, x i = true) Fintype.decidableForallFintype) := by
    funext x
    rw [threshold_self]
    exact congrArg signVal (decide_eq_decide.mpr Iff.rfl)
  simpa only [hfun, Fintype.card_fin] using
    fourierCoeff_signVal_decide_forall (ι := Fin n) S

/-- Fourier coefficients of `threshold n 1` (`OR_n` / `min_n`, specializing to `min₂`, `min₃`)
[O'Donnell, Exercise 1.1(a), (b)][ODonnell2014]. -/
theorem fourierCoeff_signVal_threshold_one_right (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (fun x : BitString n => signVal (threshold n 1 x)) S =
      (2 : ℝ) / 2 ^ n - if S = ∅ then 1 else 0 := by
  have hfun : (fun x : BitString n => signVal (threshold n 1 x)) =
      fun x : Fin n → Bool =>
        signVal (@decide (∃ i, x i = true) Fintype.decidableExistsFintype) := by
    funext x
    rw [threshold_one_right]
    exact congrArg signVal (decide_eq_decide.mpr Iff.rfl)
  simpa only [hfun, Fintype.card_fin] using
    fourierCoeff_signVal_decide_exists (ι := Fin n) S

/-- `n`-ary logical AND (`max_n`) has full Fourier degree `|ι|`
[O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_decide_forall :
    totalDegree (fun x : ι → Bool => signVal (decide (∀ i, x i = true))) = Fintype.card ι := by
  classical
  refine totalDegree_eq_card_of_fourierCoeff_univ_ne_zero ?_
  rw [fourierCoeff_signVal_decide_forall]
  by_cases h0 : (univ : Finset ι) = ∅
  · have hc : Fintype.card ι = 0 := by rw [← card_univ, h0, card_empty]
    simp [h0, hc]
    norm_num
  · have h2 : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
    simp [h0, h2]

/-- `n`-ary logical OR (`min_n`) has full Fourier degree `|ι|`
[O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_decide_exists :
    totalDegree (fun x : ι → Bool => signVal (decide (∃ i, x i = true))) = Fintype.card ι := by
  classical
  refine totalDegree_eq_card_of_fourierCoeff_univ_ne_zero ?_
  rw [fourierCoeff_signVal_decide_exists]
  by_cases h0 : (univ : Finset ι) = ∅
  · have hc : Fintype.card ι = 0 := by rw [← card_univ, h0, card_empty]
    simp [h0, hc]
    norm_num
  · simp only [h0, ↓reduceIte, sub_zero]
    positivity

end AllAny

/-! ### Edge density `φ_{a, a + e_i}` (Exercise 1.1(e)) -/

section EdgeDensity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fourier coefficients of the uniform density on an edge `{a, a + e_i}`
[O'Donnell, Exercise 1.1(e)][ODonnell2014]: `0` if `i ∈ S`, and `χ_S(a)` if `i ∉ S`. -/
theorem fourierCoeff_uniformDensity_edge (a : ι → Bool) (i : ι) (S : Finset ι) :
    fourierCoeff (uniformDensity ({a, Function.update a i (!a i)} : Finset (ι → Bool))) S =
      if i ∈ S then 0 else chi ℝ S a := by
  set b : ι → Bool := Function.update a i (!a i)
  have hab : a ≠ b := fun h => by
    have hi := congrFun h i
    simp [b] at hi
  have hcard : #({a, b} : Finset (ι → Bool)) = 2 := card_pair hab
  have hfun : uniformDensity ({a, b} : Finset (ι → Bool)) =
      fun x => ((2 : ℝ) ^ Fintype.card ι / 2) *
        ((if x = a then (1 : ℝ) else 0) + if x = b then 1 else 0) := by
    funext x
    simp only [uniformDensity, uniformMass, hcard, mem_insert, mem_singleton]
    by_cases hxa : x = a
    · subst hxa
      simp [hab]
      ring
    · by_cases hxb : x = b
      · subst hxb
        simp [hab.symm]
        ring
      · simp [hxa, hxb]
  have hchib : chi ℝ S b = (if i ∈ S then (-1 : ℝ) else 1) * chi ℝ S a := by
    by_cases hi : i ∈ S
    · have ha : chi ℝ S a = (-1 : ℝ) ^ (a i).toNat * chi ℝ (S.erase i) a := by
        simpa [Function.update_eq_self] using chi_update_of_mem (R := ℝ) hi a (a i)
      simp only [hi, ↓reduceIte, b, chi_update_of_mem hi, ha]
      cases a i <;> simp
    · simp [hi, b, chi_update_of_notMem hi]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  rw [hfun, fourierCoeff_const_mul, fourierCoeff_add, fourierCoeff_ite_eq, fourierCoeff_ite_eq,
    hchib]
  split_ifs with hi
  · ring
  · field_simp [hpow]
    ring

/-- The edge density `φ_{a, a + e_i}` has nontrivial Fourier degree `|ι| - 1 < |ι|`
[O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_uniformDensity_edge (a : ι → Bool) (i : ι) :
    totalDegree (uniformDensity ({a, Function.update a i (!a i)} : Finset (ι → Bool))) =
      Fintype.card ι - 1 := by
  refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι - 1) ?_ ?_
  · intro S hS
    have hi : i ∈ S := by
      by_contra hni
      have hsub : S ⊆ univ.erase i := subset_iff.mpr fun j hj =>
        mem_erase.mpr ⟨fun h => hni (h ▸ hj), mem_univ j⟩
      have hcard := card_le_card hsub
      rw [card_erase_of_mem (mem_univ i), card_univ] at hcard
      omega
    rw [fourierCoeff_uniformDensity_edge]
    simp only [hi, ↓reduceIte]
  · refine Or.inr ⟨univ.erase i, ?_, ?_⟩
    · rw [card_erase_of_mem (mem_univ i), card_univ]
    · rw [fourierCoeff_uniformDensity_edge]
      simp only [notMem_erase, ↓reduceIte]
      exact chi_real_ne_zero _ _

end EdgeDensity

/-! ### Product probability density (Exercise 1.1(f)) -/

section ProductDensity

variable {ι : Type*} [Fintype ι]

/-- The product probability density on `ι → Bool` whose `i`-th coordinate has mean `μ i` in
`±1` notation: `2 ^ |ι| * meanWeight μ x = ∏ i, (1 + μ i * signVal (x i))`
[O'Donnell, Exercise 1.1(f)][ODonnell2014]. -/
noncomputable def prodDensity (μ : ι → ℝ) (x : ι → Bool) : ℝ :=
  (2 : ℝ) ^ Fintype.card ι * meanWeight μ x

/-- Bridge between `prodDensity` and `meanWeight`. -/
theorem prodDensity_eq_two_pow_mul_meanWeight (μ : ι → ℝ) (x : ι → Bool) :
    prodDensity μ x = (2 : ℝ) ^ Fintype.card ι * meanWeight μ x := by
  rfl

/-- Product formula for `prodDensity`: `φ_μ(x) = ∏ i, (1 + μ i * signVal (x i))`. -/
theorem prodDensity_eq_prod (μ : ι → ℝ) (x : ι → Bool) :
    prodDensity μ x = ∏ i, (1 + μ i * signVal (x i)) := by
  rw [prodDensity_eq_two_pow_mul_meanWeight, meanWeight_def, prod_div_distrib, prod_const,
    card_univ, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ Fintype.card ι ≠ 0)]
  exact prod_congr rfl fun i _ => by ring

/-- `prodDensity μ` is nonnegative whenever every coordinate mean lies in `[-1, 1]`. -/
theorem prodDensity_nonneg {μ : ι → ℝ} (hμ : ∀ i, |μ i| ≤ 1) (x : ι → Bool) :
    0 ≤ prodDensity μ x :=
  mul_nonneg (by positivity) (meanWeight_nonneg hμ x)

/-- Fourier coefficients of the product density `prodDensity μ`
[O'Donnell, Exercise 1.1(f)][ODonnell2014]: `φ̂_μ(S) = ∏ i ∈ S, μ i`. -/
theorem fourierCoeff_prodDensity [DecidableEq ι] (μ : ι → ℝ) (S : Finset ι) :
    fourierCoeff (prodDensity μ) S = ∏ i ∈ S, μ i := by
  rw [fourierCoeff_eq_sum]
  have hsum : ∑ x : ι → Bool, prodDensity μ x * chi ℝ S x =
      (2 : ℝ) ^ Fintype.card ι * ∑ x : ι → Bool, meanWeight μ x * chi ℝ S x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [prodDensity_eq_two_pow_mul_meanWeight, mul_assoc]
  rw [hsum, sum_meanWeight_mul_chi,
    mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ Fintype.card ι ≠ 0)]

/-- For a constant coordinate mean `ρ`, the `S`-th Fourier coefficient of `prodDensity (fun _ => ρ)`
is `ρ ^ #S` [O'Donnell, Exercise 1.1(f)][ODonnell2014]. -/
theorem fourierCoeff_prodDensity_const [DecidableEq ι] (ρ : ℝ) (S : Finset ι) :
    fourierCoeff (prodDensity fun _ : ι => ρ) S = ρ ^ #S := by
  rw [fourierCoeff_prodDensity, prod_const]

/-- Explicit Fourier expansion of `prodDensity μ`: `φ_μ(x) = ∑ S, (∏ i ∈ S, μ i) * χ_S(x)`. -/
theorem prodDensity_eq_sum (μ : ι → ℝ) (x : ι → Bool) :
    prodDensity μ x = ∑ S : Finset ι, (∏ i ∈ S, μ i) * chi ℝ S x := by
  classical
  rw [← sum_fourierCoeff_mul_chi (prodDensity μ) x]
  exact sum_congr rfl fun S _ => by rw [fourierCoeff_prodDensity]

/-- `prodDensity μ` has uniform expectation `1` for every `μ : ι → ℝ`. -/
theorem expect_prodDensity [inst : Fintype (ι → Bool)] (μ : ι → ℝ) :
    𝔼 x, prodDensity μ x = 1 := by
  classical
  have h : inst = Pi.instFintype := Subsingleton.elim _ _
  subst h
  rw [← fourierCoeff_empty, fourierCoeff_prodDensity, prod_empty]

/-- Real Fourier degree of the constant-mean product density `prodDensity (fun _ => ρ)`
[O'Donnell, Exercise 1.10(c)][ODonnell2014]: `0` if `ρ = 0` (nontrivial for `|ι| ≥ 1`), and `|ι|`
if `ρ ≠ 0`. -/
theorem totalDegree_prodDensity_const (ρ : ℝ) :
    totalDegree (prodDensity fun _ : ι => ρ) = if ρ = 0 then 0 else Fintype.card ι := by
  classical
  split_ifs with hρ
  · subst hρ
    refine totalDegree_eq_of_fourierCoeff _ 0 (fun S hS => ?_) (Or.inl rfl)
    rw [fourierCoeff_prodDensity_const (ι := ι), zero_pow (by omega)]
  · refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι)
      (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) ?_
    refine Or.inr ⟨univ, card_univ, ?_⟩
    rw [fourierCoeff_prodDensity_const (ι := ι)]
    exact pow_ne_zero _ hρ

end ProductDensity

/-! ### Equality `Equ_n` and Not-All-Equal `NAE_n` (Exercise 1.1(h), (i), (k)) -/

section EquNae

variable {ι : Type*} [Fintype ι]

/-- Equality function `Equ_n`: `true` iff all input coordinates are equal. On `Fin 3`, this
coincides with `mod₃` (`3 ∣ #{i | x i = true}`) [O'Donnell, Exercise 1.1(h), (k)][ODonnell2014]. -/
def equ (x : ι → Bool) : Bool :=
  decide (∀ i j, x i = x j)

/-- Evaluation formula for `equ`. -/
theorem equ_apply (x : ι → Bool) : equ x = decide (∀ i j, x i = x j) := by
  rfl

/-- Not-all-equal function `NAE_n`: `true` iff not all input coordinates are equal
[O'Donnell, Exercise 1.1(i)][ODonnell2014]. -/
def nae (x : ι → Bool) : Bool :=
  !equ x

/-- Evaluation formula for `nae`. -/
theorem nae_apply (x : ι → Bool) : nae x = !equ x := by
  rfl

/-- On `Fin 3`, `equ` is `mod₃`: `true` iff the number of `true` bits is divisible by `3`
[O'Donnell, Exercise 1.1(k)][ODonnell2014]. -/
theorem equ_fin3_eq_mod3 (x : Fin 3 → Bool) :
    equ x = decide (3 ∣ #{i : Fin 3 | x i = true}) := by
  revert x
  decide

/-- Fourier coefficients of `Equ_n` in `{0, 1}` reading for nonempty `ι`
[O'Donnell, Exercise 1.1(h)][ODonnell2014]: `2 / 2^|ι|` on even-sized sets and `0` on odd-sized
sets. -/
theorem fourierCoeff_bitVal_equ [DecidableEq ι] [Nonempty ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (equ x)) S =
      if Even #S then (2 : ℝ) / 2 ^ Fintype.card ι else 0 := by
  have hne : (0 : ι → Bool) ≠ (fun _ : ι => true) := fun h => by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact Bool.false_ne_true (congrFun h i₀)
  have hfun : (fun x : ι → Bool => bitVal ℝ (equ x)) =
      fun x => (if x = 0 then (1 : ℝ) else 0) +
        if x = (fun _ => true) then (1 : ℝ) else 0 := by
    funext x
    by_cases h0 : x = 0
    · subst h0
      simp [equ_apply, bitVal, hne]
    · by_cases h1 : x = fun _ => true
      · subst h1
        simp [equ_apply, bitVal, hne.symm]
      · have hnot : ¬ ∀ i j, x i = x j := by
          intro hall
          obtain ⟨i₀⟩ := ‹Nonempty ι›
          cases hx0 : x i₀
          · exact h0 (funext fun j => (hall j i₀).trans hx0)
          · exact h1 (funext fun j => (hall j i₀).trans hx0)
        simp [equ_apply, bitVal, h0, h1, hnot]
  rw [hfun, fourierCoeff_add, fourierCoeff_ite_eq, fourierCoeff_ite_eq, chi_zero, chi_const_true]
  split_ifs with hev
  · rw [hev.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp hev).neg_one_pow]
    ring

/-- Fourier coefficients of `NAE_n` in `{0, 1}` reading for nonempty `ι`
[O'Donnell, Exercise 1.1(i)][ODonnell2014]. -/
theorem fourierCoeff_bitVal_nae [DecidableEq ι] [Nonempty ι] (S : Finset ι) :
    fourierCoeff (fun x : ι → Bool => bitVal ℝ (nae x)) S =
      (if S = ∅ then (1 : ℝ) else 0) - if Even #S then 2 / 2 ^ Fintype.card ι else 0 := by
  have hfun : (fun x : ι → Bool => bitVal ℝ (nae x)) =
      fun x => (1 : ℝ) - bitVal ℝ (equ x) := by
    funext x
    rw [nae_apply]
    cases equ x <;> simp [bitVal]
  rw [hfun, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_bitVal_equ]

/-- Real Fourier degree of `Equ_n` [O'Donnell, Exercise 1.10(c)][ODonnell2014]: `|ι|` if `|ι|` is
even, and `|ι| - 1` (nontrivial) if `|ι|` is odd. -/
theorem totalDegree_bitVal_equ :
    totalDegree (fun x : ι → Bool => bitVal ℝ (equ x)) =
      if Even (Fintype.card ι) then Fintype.card ι else Fintype.card ι - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp only [Fintype.card_eq_zero, Even.zero, ↓reduceIte]
    refine totalDegree_eq_of_fourierCoeff _ 0 (fun S hS => ?_) (Or.inl rfl)
    have hle := card_le_univ S
    rw [Fintype.card_eq_zero] at hle
    omega
  · have : Nonempty ι := hne
    split_ifs with hev
    · refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι)
        (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) (Or.inr ⟨univ, card_univ, ?_⟩)
      rw [fourierCoeff_bitVal_equ, card_univ]
      simp only [hev, ↓reduceIte]
      positivity
    · refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι - 1) ?_ ?_
      · intro S hS
        have hcard : #S = Fintype.card ι := le_antisymm (card_le_univ S) (by omega)
        rw [fourierCoeff_bitVal_equ, hcard]
        simp only [hev, ↓reduceIte]
      · obtain ⟨i₀⟩ := hne
        have hcard : #(univ.erase i₀) = Fintype.card ι - 1 := by
          rw [card_erase_of_mem (mem_univ i₀), card_univ]
        refine Or.inr ⟨univ.erase i₀, hcard, ?_⟩
        have hev' : Even (Fintype.card ι - 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
          exact ⟨k, by omega⟩
        rw [fourierCoeff_bitVal_equ, hcard]
        simp only [hev', ↓reduceIte]
        positivity

/-- Real Fourier degree of `NAE_n` [O'Donnell, Exercise 1.10(c)][ODonnell2014]: `0` when `|ι| ≤ 1`
(where `bitVal ℝ ∘ nae` is identically `0` and `totalDegree 0 = 0`), `|ι|` when `|ι| ≥ 2` is even,
and `|ι| - 1` (nontrivial) when `|ι| ≥ 3` is odd. -/
theorem totalDegree_bitVal_nae :
    totalDegree (fun x : ι → Bool => bitVal ℝ (nae x)) =
      if Fintype.card ι ≤ 1 then 0
      else if Even (Fintype.card ι) then Fintype.card ι else Fintype.card ι - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hemp | hne
  · simp only [Fintype.card_eq_zero, Nat.zero_le, ↓reduceIte]
    refine totalDegree_eq_of_fourierCoeff _ 0 (fun S hS => ?_) (Or.inl rfl)
    have hle := card_le_univ S
    rw [Fintype.card_eq_zero] at hle
    omega
  · have : Nonempty ι := hne
    split_ifs with hle1 hev
    · refine totalDegree_eq_of_fourierCoeff _ 0 (fun S hS => ?_) (Or.inl rfl)
      have hS1 : #S = 1 := le_antisymm ((card_le_univ S).trans hle1) hS
      have hneS : S ≠ ∅ := by
        rw [ne_empty_iff_nonempty, ← card_pos]
        omega
      rw [fourierCoeff_bitVal_nae, hS1]
      simp [hneS]
    · refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι)
        (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) (Or.inr ⟨univ, card_univ, ?_⟩)
      have hneU : (univ : Finset ι) ≠ ∅ := by
        rw [ne_empty_iff_nonempty, ← card_pos, card_univ]
        omega
      rw [fourierCoeff_bitVal_nae, card_univ]
      simp only [hneU, hev, ↓reduceIte, zero_sub]
      exact neg_ne_zero.mpr (by positivity)
    · refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι - 1) ?_ ?_
      · intro S hS
        have hcard : #S = Fintype.card ι := le_antisymm (card_le_univ S) (by omega)
        have hneS : S ≠ ∅ := by
          rw [ne_empty_iff_nonempty, ← card_pos]
          omega
        rw [fourierCoeff_bitVal_nae, hcard]
        simp only [hneS, hev, ↓reduceIte, sub_self]
      · obtain ⟨i₀⟩ := hne
        have hcard : #(univ.erase i₀) = Fintype.card ι - 1 := by
          rw [card_erase_of_mem (mem_univ i₀), card_univ]
        have hneE : univ.erase i₀ ≠ ∅ := by
          rw [ne_empty_iff_nonempty, ← card_pos, hcard]
          omega
        have hev' : Even (Fintype.card ι - 1) := by
          obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hev
          exact ⟨k, by omega⟩
        refine Or.inr ⟨univ.erase i₀, hcard, ?_⟩
        rw [fourierCoeff_bitVal_nae, hcard]
        simp only [hneE, hev', ↓reduceIte, zero_sub]
        exact neg_ne_zero.mpr (by positivity)

end EquNae

/-! ### Complete quadratic function `CQ_n` (Exercise 1.1(p)) -/

section CompleteQuadratic

/-- The **complete quadratic function** `CQ_n : BitString n → Bool`
[O'Donnell, Exercise 1.1(p)][ODonnell2014]: its parity is `∑_{i < j} x_i x_j mod 2`, equivalently
`w (w - 1) / 2 mod 2` where `w` is the Hamming weight of `x`. -/
def completeQuadratic (n : ℕ) (x : BitString n) : Bool :=
  let w := #{i : Fin n | x i = true}
  decide (Odd (w * (w - 1) / 2))

/-- Evaluation formula for `completeQuadratic`. -/
theorem completeQuadratic_apply (n : ℕ) (x : BitString n) :
    completeQuadratic n x =
      decide (Odd (#{i : Fin n | x i = true} * (#{i : Fin n | x i = true} - 1) / 2)) := by
  rfl

/-- `completeQuadratic n x` equals the parity of ordered pairs `i < j` with
`x i = true ∧ x j = true` [O'Donnell, Exercise 1.1(p)][ODonnell2014]. -/
theorem completeQuadratic_eq_decide_odd_card_pairs (n : ℕ) (x : BitString n) :
    completeQuadratic n x =
      decide (Odd #{p : Fin n × Fin n | p.1 < p.2 ∧ x p.1 = true ∧ x p.2 = true}) := by
  set A := univ.filter fun i : Fin n => x i = true
  have hcard : #{p : Fin n × Fin n | p.1 < p.2 ∧ x p.1 = true ∧ x p.2 = true} = (#A).choose 2 := by
    rw [← Finset.card_offDiag_filter_lt A id (Set.injOn_id _)]
    congr 1
    ext ⟨i, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_offDiag, id_eq, A]
    exact ⟨fun ⟨hlt, hi, hj⟩ => ⟨⟨hi, hj, hlt.ne⟩, hlt⟩, fun ⟨⟨hi, hj, _⟩, hlt⟩ => ⟨hlt, hi, hj⟩⟩
  rw [completeQuadratic_apply, hcard, Nat.choose_two_right]

private theorem odd_choose2_iff (k : ℕ) : Odd (k * (k - 1) / 2) ↔ k % 4 = 2 ∨ k % 4 = 3 := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk : k < 4
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have hmul : (m + 4) * (m + 4 - 1) = m * (m - 1) + 2 * (2 * (2 * m + 3)) := by
        rcases m with _ | m
        · rfl
        · change (m + 5) * (m + 4) = (m + 1) * m + 2 * (2 * (2 * (m + 1) + 3))
          ring
      rw [hmul, Nat.add_mul_div_left _ _ (by norm_num), Nat.odd_add,
        iff_true_intro (even_two_mul _), iff_true, Nat.add_mod_right]
      exact ih m (by omega)

private theorem signVal_completeQuadratic_eq_re (n : ℕ) (x : BitString n) :
    signVal (completeQuadratic n x) =
      ((1 - Complex.I) * ∏ i : Fin n,
        (((1 + Complex.I) / 2 : ℂ) + ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ))).re := by
  set w := #{i : Fin n | x i = true}
  have hprod : (∏ i : Fin n,
      (((1 + Complex.I) / 2 : ℂ) + ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ))) =
      Complex.I ^ w := by
    have hterm (i : Fin n) :
        (((1 + Complex.I) / 2 : ℂ) + ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ)) =
          if x i = true then Complex.I else 1 := by
      cases x i <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte] <;>
        apply Complex.ext <;> norm_num
    simp_rw [hterm]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [hprod, completeQuadratic_apply, Complex.I_pow_eq_pow_mod]
  simp only [odd_choose2_iff]
  have hlt := Nat.mod_lt w (by omega : 0 < 4)
  interval_cases (w % 4) <;> simp [signVal, pow_succ]

/-- **Exact Fourier coefficients of `CQ_n`** [O'Donnell, Exercise 1.1(p)][ODonnell2014]:
`CQ_n^(S) = Re((1 - i) (1 + i)^{n - |S|} (1 - i)^{|S|}) / 2^n`. -/
theorem fourierCoeff_signVal_completeQuadratic (n : ℕ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => signVal (completeQuadratic n x)) S =
      ((1 - Complex.I) * (1 + Complex.I) ^ (n - #S) * (1 - Complex.I) ^ #S).re / 2 ^ n := by
  have hexp : (fun x => signVal (completeQuadratic n x)) =
      fun x => ∑ T : Finset (Fin n),
        (((1 - Complex.I) * (1 + Complex.I) ^ (n - #T) * (1 - Complex.I) ^ #T).re / 2 ^ n) *
          chi ℝ T x := by
    funext x
    rw [signVal_completeQuadratic_eq_re]
    have hcomm :
        (∏ i : Fin n,
          (((1 + Complex.I) / 2 : ℂ) + ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ))) =
        ∏ i : Fin n,
          (((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ) + ((1 + Complex.I) / 2 : ℂ)) :=
      prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm,
      Fintype.prod_add (fun i : Fin n => ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ))
        (fun _ => ((1 + Complex.I) / 2 : ℂ)),
      mul_sum, Complex.re_sum]
    refine sum_congr rfl fun T _ => ?_
    have hT : #Tᶜ = n - #T := by rw [card_compl, Fintype.card_fin]
    have hchi : (∏ i ∈ T, (signVal (x i) : ℂ)) = (chi ℝ T x : ℂ) := by
      simp [chi_eq_prod_signVal]
    have hterm : (1 - Complex.I) *
        ((∏ i ∈ T, ((1 - Complex.I) / 2 : ℂ) * (signVal (x i) : ℂ)) *
          ∏ _i ∈ Tᶜ, ((1 + Complex.I) / 2 : ℂ)) =
        (((1 - Complex.I) * (1 + Complex.I) ^ (n - #T) * (1 - Complex.I) ^ #T) /
          (((2 : ℝ) ^ n : ℝ) : ℂ)) * (chi ℝ T x : ℂ) := by
      rw [prod_mul_distrib, prod_const, prod_const, hT, hchi, div_pow, div_pow]
      have hpow : (2 : ℂ) ^ #T * (2 : ℂ) ^ (n - #T) = (2 : ℂ) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le (by simpa using card_le_univ T)]
      push_cast
      rw [← hpow]
      ring
    rw [hterm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.div_ofReal_re]
  rw [hexp, fourierCoeff_sum_mul_chi]

private theorem complex_pair_mul : (1 + Complex.I) * (1 - Complex.I) = (2 : ℂ) := by
  apply Complex.ext <;> norm_num

private theorem complex_one_add_I_sq : (1 + Complex.I) ^ 2 = 2 * Complex.I := by
  rw [sq]
  apply Complex.ext <;> norm_num

private theorem complex_one_sub_I_sq : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
  rw [sq]
  apply Complex.ext <;> norm_num

private theorem re_one_sub_I_mul_I_pow_sq (r : ℕ) :
    (((1 - Complex.I) * Complex.I ^ r).re) ^ 2 = 1 := by
  rw [Complex.I_pow_eq_pow_mod]
  have hlt := Nat.mod_lt r (by omega : 0 < 4)
  interval_cases (r % 4) <;> simp [pow_succ]

private theorem re_sq_even_completeQuadratic (m k : ℕ) (hk : k ≤ 2 * m) :
    (((1 - Complex.I) * (1 + Complex.I) ^ (2 * m - k) * (1 - Complex.I) ^ k).re) ^ 2 =
      2 ^ (2 * m) := by
  rcases le_or_gt k m with hkm | hmk
  · have hz : (1 - Complex.I) * (1 + Complex.I) ^ (2 * m - k) * (1 - Complex.I) ^ k =
        (((2 : ℝ) ^ m : ℝ) : ℂ) * ((1 - Complex.I) * Complex.I ^ (m - k)) := by
      have heq : 2 * m - k = 2 * (m - k) + k := by omega
      rw [heq, pow_add, pow_mul, complex_one_add_I_sq, mul_pow]
      calc (1 - Complex.I) * ((2 : ℂ) ^ (m - k) * Complex.I ^ (m - k) * (1 + Complex.I) ^ k) *
            (1 - Complex.I) ^ k
          = (2 : ℂ) ^ (m - k) * ((1 + Complex.I) * (1 - Complex.I)) ^ k *
            ((1 - Complex.I) * Complex.I ^ (m - k)) := by rw [mul_pow]; ring
        _ = (2 : ℂ) ^ m * ((1 - Complex.I) * Complex.I ^ (m - k)) := by
            rw [complex_pair_mul, ← pow_add, Nat.sub_add_cancel hkm]
        _ = (((2 : ℝ) ^ m : ℝ) : ℂ) * ((1 - Complex.I) * Complex.I ^ (m - k)) := by
            push_cast; rfl
    rw [hz, Complex.re_ofReal_mul, mul_pow, re_one_sub_I_mul_I_pow_sq, mul_one, ← pow_mul,
      mul_comm m 2]
  · have hz : (1 - Complex.I) * (1 + Complex.I) ^ (2 * m - k) * (1 - Complex.I) ^ k =
        ((((2 : ℝ) ^ m * (-1 : ℝ) ^ (k - m) : ℝ) : ℂ)) *
          ((1 - Complex.I) * Complex.I ^ (k - m)) := by
      have hpowk : (1 - Complex.I) ^ k =
          (2 : ℂ) ^ (k - m) * (-1 : ℂ) ^ (k - m) * Complex.I ^ (k - m) *
            (1 - Complex.I) ^ (2 * m - k) := by
        have heq : k = 2 * (k - m) + (2 * m - k) := by omega
        have hneg : (-2 * Complex.I : ℂ) ^ (k - m) =
            (2 : ℂ) ^ (k - m) * (-1 : ℂ) ^ (k - m) * Complex.I ^ (k - m) := by
          rw [show (-2 * Complex.I : ℂ) = 2 * (-1) * Complex.I by ring, mul_pow, mul_pow]
        conv_lhs => rw [heq]
        rw [pow_add, pow_mul, complex_one_sub_I_sq, hneg]
      rw [hpowk]
      calc (1 - Complex.I) * (1 + Complex.I) ^ (2 * m - k) *
            ((2 : ℂ) ^ (k - m) * (-1 : ℂ) ^ (k - m) * Complex.I ^ (k - m) *
              (1 - Complex.I) ^ (2 * m - k))
          = (2 : ℂ) ^ (k - m) * ((1 + Complex.I) * (1 - Complex.I)) ^ (2 * m - k) *
            (-1 : ℂ) ^ (k - m) * ((1 - Complex.I) * Complex.I ^ (k - m)) := by rw [mul_pow]; ring
        _ = (2 : ℂ) ^ m * (-1 : ℂ) ^ (k - m) * ((1 - Complex.I) * Complex.I ^ (k - m)) := by
            rw [complex_pair_mul, ← pow_add, show k - m + (2 * m - k) = m by omega]
        _ = ((((2 : ℝ) ^ m * (-1 : ℝ) ^ (k - m) : ℝ) : ℂ)) *
              ((1 - Complex.I) * Complex.I ^ (k - m)) := by push_cast; rfl
    rw [hz, Complex.re_ofReal_mul, mul_pow, mul_pow, re_one_sub_I_mul_I_pow_sq, mul_one,
      ← pow_mul (-1 : ℝ), show (-1 : ℝ) ^ ((k - m) * 2) = 1 by rw [mul_comm, pow_mul]; norm_num,
      mul_one, ← pow_mul, mul_comm m 2]

/-- **For even `n = 2m`, `CQ_{2m}` is bent**: every Fourier coefficient has magnitude `2⁻ᵐ`
[O'Donnell, Exercise 1.1(p)][ODonnell2014]. -/
theorem abs_fourierCoeff_signVal_completeQuadratic_even (m : ℕ) (S : Finset (Fin (2 * m))) :
    |fourierCoeff (fun x => signVal (completeQuadratic (2 * m) x)) S| = 1 / 2 ^ m := by
  rw [fourierCoeff_signVal_completeQuadratic, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * m))]
  have hsq : (((1 - Complex.I) * (1 + Complex.I) ^ (2 * m - #S) * (1 - Complex.I) ^ #S).re) ^ 2 =
      ((2 : ℝ) ^ m) ^ 2 := by
    rw [re_sq_even_completeQuadratic m #S (by simpa using card_le_univ S), ← pow_mul, mul_comm]
  have habs : |((1 - Complex.I) * (1 + Complex.I) ^ (2 * m - #S) * (1 - Complex.I) ^ #S).re| =
      (2 : ℝ) ^ m := by
    nlinarith [sq_abs ((1 - Complex.I) * (1 + Complex.I) ^ (2 * m - #S) * (1 - Complex.I) ^ #S).re,
      abs_nonneg ((1 - Complex.I) * (1 + Complex.I) ^ (2 * m - #S) * (1 - Complex.I) ^ #S).re,
      pow_pos (by norm_num : (0 : ℝ) < 2) m]
  rw [habs, pow_mul, show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, mul_pow]
  field_simp

private theorem re_I_pow_odd (r : ℕ) (hr : Odd r) : ((Complex.I : ℂ) ^ r).re = 0 := by
  obtain ⟨q, rfl⟩ := hr
  rw [pow_add, pow_mul, Complex.I_sq, pow_one]
  have hcast : ((-1 : ℂ) ^ q) = (((-1 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.I_re, mul_zero]

private theorem abs_re_I_pow_even (r : ℕ) (hr : Even r) : |((Complex.I : ℂ) ^ r).re| = 1 := by
  obtain ⟨q, rfl⟩ := hr
  rw [← two_mul, pow_mul, Complex.I_sq]
  have hcast : ((-1 : ℂ) ^ q) = (((-1 : ℝ) ^ q : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re, abs_pow, abs_neg, abs_one, one_pow]

private theorem z_odd_formula (m k : ℕ) (hk : k ≤ 2 * m + 1) :
    (1 - Complex.I) * (1 + Complex.I) ^ (2 * m + 1 - k) * (1 - Complex.I) ^ k =
      if k ≤ m then (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * Complex.I ^ (m - k)
      else ((((2 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (k - m) : ℝ) : ℂ)) * Complex.I ^ (k - m) := by
  split_ifs with hkm
  · have heq : 2 * m + 1 - k = 2 * (m - k) + (k + 1) := by omega
    rw [heq, pow_add, pow_mul, complex_one_add_I_sq, mul_pow, pow_succ]
    calc (1 - Complex.I) *
          ((2 : ℂ) ^ (m - k) * Complex.I ^ (m - k) * ((1 + Complex.I) ^ k * (1 + Complex.I))) *
          (1 - Complex.I) ^ k
        = (2 : ℂ) ^ (m - k) * ((1 + Complex.I) * (1 - Complex.I)) ^ (k + 1) *
          Complex.I ^ (m - k) := by rw [pow_succ, mul_pow]; ring
      _ = (2 : ℂ) ^ (m + 1) * Complex.I ^ (m - k) := by
          rw [complex_pair_mul, ← pow_add, show m - k + (k + 1) = m + 1 by omega]
      _ = (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * Complex.I ^ (m - k) := by push_cast; rfl
  · have hpowk : (1 - Complex.I) ^ k =
        (2 : ℂ) ^ (k - m - 1) * (-1 : ℂ) ^ (k - m - 1) * Complex.I ^ (k - m - 1) *
          (1 - Complex.I) ^ (2 * m + 1 - k) * (1 - Complex.I) := by
      have heq : k = 2 * (k - m - 1) + (2 * m + 1 - k) + 1 := by omega
      have hneg : (-2 * Complex.I : ℂ) ^ (k - m - 1) =
          (2 : ℂ) ^ (k - m - 1) * (-1 : ℂ) ^ (k - m - 1) * Complex.I ^ (k - m - 1) := by
        rw [show (-2 * Complex.I : ℂ) = 2 * (-1) * Complex.I by ring, mul_pow, mul_pow]
      conv_lhs => rw [heq]
      rw [pow_succ, pow_add, pow_mul, complex_one_sub_I_sq, hneg]
    have h2 : (2 : ℂ) ^ (k - m - 1) * (2 : ℂ) ^ (2 * m + 1 - k) * 2 = (2 : ℂ) ^ (m + 1) := by
      rw [← pow_add, ← pow_succ]
      congr 1
      omega
    have hsub : k - m - 1 + 1 = k - m := by omega
    rw [hpowk]
    calc (1 - Complex.I) * (1 + Complex.I) ^ (2 * m + 1 - k) *
          ((2 : ℂ) ^ (k - m - 1) * (-1 : ℂ) ^ (k - m - 1) * Complex.I ^ (k - m - 1) *
            (1 - Complex.I) ^ (2 * m + 1 - k) * (1 - Complex.I))
        = (2 : ℂ) ^ (k - m - 1) * ((1 + Complex.I) * (1 - Complex.I)) ^ (2 * m + 1 - k) *
          ((1 - Complex.I) ^ 2 * (-1 : ℂ) ^ (k - m - 1) * Complex.I ^ (k - m - 1)) := by
            rw [mul_pow]; ring
      _ = ((2 : ℂ) ^ (k - m - 1) * (2 : ℂ) ^ (2 * m + 1 - k) * 2) *
          ((-1 : ℂ) * (-1 : ℂ) ^ (k - m - 1)) * (Complex.I * Complex.I ^ (k - m - 1)) := by
            rw [complex_pair_mul, complex_one_sub_I_sq]; ring
      _ = (2 : ℂ) ^ (m + 1) * (-1 : ℂ) ^ (k - m) * Complex.I ^ (k - m) := by
            rw [h2, ← pow_succ', ← pow_succ', hsub]
      _ = ((((2 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (k - m) : ℝ) : ℂ)) * Complex.I ^ (k - m) := by
            push_cast; rfl

/-- **For odd `n = 2m + 1`, `CQ_{2m+1}^(S) = 0` whenever `m + |S|` is odd**
[O'Donnell, Exercise 1.1(p)][ODonnell2014]. -/
theorem fourierCoeff_signVal_completeQuadratic_odd_eq_zero (m : ℕ)
    {S : Finset (Fin (2 * m + 1))} (hodd : Odd (m + #S)) :
    fourierCoeff (fun x => signVal (completeQuadratic (2 * m + 1) x)) S = 0 := by
  rw [fourierCoeff_signVal_completeQuadratic, z_odd_formula m #S (by simpa using card_le_univ S)]
  split_ifs with hkm
  · have hr : Odd (m - #S) := by
      obtain ⟨q, hq⟩ := hodd
      exact ⟨q - #S, by omega⟩
    rw [Complex.re_ofReal_mul, re_I_pow_odd _ hr, mul_zero, zero_div]
  · have hr : Odd (#S - m) := by
      obtain ⟨q, hq⟩ := hodd
      exact ⟨q - m, by omega⟩
    rw [Complex.re_ofReal_mul, re_I_pow_odd _ hr, mul_zero, zero_div]

/-- **For odd `n = 2m + 1`, `|CQ_{2m+1}^(S)| = 2⁻ᵐ` whenever `m + |S|` is even**
[O'Donnell, Exercise 1.1(p)][ODonnell2014]. -/
theorem abs_fourierCoeff_signVal_completeQuadratic_odd (m : ℕ)
    {S : Finset (Fin (2 * m + 1))} (heven : Even (m + #S)) :
    |fourierCoeff (fun x => signVal (completeQuadratic (2 * m + 1) x)) S| = 1 / 2 ^ m := by
  rw [fourierCoeff_signVal_completeQuadratic, z_odd_formula m #S (by simpa using card_le_univ S),
    abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (2 * m + 1))]
  have hre : |(if #S ≤ m then (((2 : ℝ) ^ (m + 1) : ℝ) : ℂ) * Complex.I ^ (m - #S)
      else ((((2 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (#S - m) : ℝ) : ℂ)) * Complex.I ^ (#S - m)).re| =
      (2 : ℝ) ^ (m + 1) := by
    split_ifs with hkm
    · have hr : Even (m - #S) := by
        obtain ⟨q, hq⟩ := heven
        exact ⟨q - #S, by omega⟩
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m + 1)),
        abs_re_I_pow_even _ hr, mul_one]
    · have hr : Even (#S - m) := by
        obtain ⟨q, hq⟩ := heven
        exact ⟨q - m, by omega⟩
      rw [Complex.re_ofReal_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m + 1)), abs_pow, abs_neg, abs_one, one_pow,
        mul_one, abs_re_I_pow_even _ hr, mul_one]
  rw [hre, pow_succ, pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, mul_pow]
  field_simp

/-- **Exact real Fourier degree of `CQ_n`** [O'Donnell, Exercise 1.10(c)][ODonnell2014]:
`n - 1` (nontrivial) when `n ≡ 1 (mod 4)`, and `n` otherwise. -/
theorem totalDegree_signVal_completeQuadratic (n : ℕ) :
    totalDegree (fun x => signVal (completeQuadratic n x)) = if n % 4 = 1 then n - 1 else n := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : ¬ (m + m) % 4 = 1 := by omega
    simp only [hmod, ↓reduceIte]
    rw [← two_mul]
    refine totalDegree_eq_of_fourierCoeff _ (2 * m)
      (fun S hS => absurd (by simpa using card_le_univ S) (not_le_of_gt hS))
      (Or.inr ⟨(univ : Finset (Fin (2 * m))), by simp, fun h => by
        have habs := abs_fourierCoeff_signVal_completeQuadratic_even m univ
        rw [h, abs_zero] at habs
        have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
        linarith⟩)
  · by_cases hmod : (2 * m + 1) % 4 = 1
    · simp only [hmod, ↓reduceIte, Nat.add_sub_cancel]
      have hm_even : Even m := ⟨m / 2, by omega⟩
      refine totalDegree_eq_of_fourierCoeff _ (2 * m) ?_ ?_
      · intro S hS
        have hcard : #S = 2 * m + 1 :=
          le_antisymm (by simpa using card_le_univ S) (by omega)
        refine fourierCoeff_signVal_completeQuadratic_odd_eq_zero m ?_
        obtain ⟨q, hq⟩ := hm_even
        exact ⟨q + m, by omega⟩
      · have hzero : (0 : Fin (2 * m + 1)) ∈ (univ : Finset (Fin (2 * m + 1))) := mem_univ _
        have hcard : #(univ.erase (0 : Fin (2 * m + 1))) = 2 * m := by
          rw [card_erase_of_mem hzero, card_univ, Fintype.card_fin]; omega
        refine Or.inr ⟨univ.erase 0, hcard, fun h => ?_⟩
        have hev : Even (m + #(univ.erase (0 : Fin (2 * m + 1)))) := by
          obtain ⟨q, hq⟩ := hm_even
          exact ⟨q + m, by omega⟩
        have habs := abs_fourierCoeff_signVal_completeQuadratic_odd m hev
        rw [h, abs_zero] at habs
        have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
        linarith
    · simp only [hmod, ↓reduceIte]
      have hm_odd : Odd m := ⟨m / 2, by omega⟩
      refine totalDegree_eq_of_fourierCoeff _ (2 * m + 1)
        (fun S hS => absurd (by simpa using card_le_univ S) (not_le_of_gt hS))
        (Or.inr ⟨univ, by simp, fun h => ?_⟩)
      have hev : Even (m + #(univ : Finset (Fin (2 * m + 1)))) := by
        obtain ⟨q, hq⟩ := hm_odd
        rw [card_univ, Fintype.card_fin]
        exact ⟨q + m + 1, by omega⟩
      have habs := abs_fourierCoeff_signVal_completeQuadratic_odd m hev
      rw [h, abs_zero] at habs
      have hpos : (0 : ℝ) < 1 / 2 ^ m := by positivity
      linarith

end CompleteQuadratic

/-! ### Full degrees of existing Exercise 1.1 families (Exercise 1.10(c)) -/

section ExistingFamiliesDegree

variable {ι : Type*} [Fintype ι]

/-- Point indicator `1_{a}` has full Fourier degree `|ι|`
[O'Donnell, Exercises 1.1(c) and 1.10(c)][ODonnell2014]. -/
theorem totalDegree_ite_eq (a : ι → Bool) :
    totalDegree (fun x : ι → Bool => if x = a then (1 : ℝ) else 0) = Fintype.card ι := by
  classical
  refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι)
    (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) (Or.inr ⟨univ, card_univ, ?_⟩)
  have h : fourierCoeff (fun x : ι → Bool => if x = a then (1 : ℝ) else 0) univ =
      chi ℝ univ a / 2 ^ Fintype.card ι := by
    convert fourierCoeff_ite_eq a univ using 2
  rw [h]
  exact div_ne_zero (chi_real_ne_zero _ _) (by positivity)

/-- Fourier coefficients of the point density `φ_{a} = uniformDensity {a}`
[O'Donnell, Exercise 1.1(d)][ODonnell2014]: `φ̂_{a}(S) = χ_S(a)`. -/
theorem fourierCoeff_uniformDensity_singleton [DecidableEq ι] (a : ι → Bool) (S : Finset ι) :
    fourierCoeff (uniformDensity ({a} : Finset (ι → Bool))) S = chi ℝ S a := by
  have hfun : uniformDensity ({a} : Finset (ι → Bool)) =
      fun x => (2 : ℝ) ^ Fintype.card ι * if x = a then (1 : ℝ) else 0 := by
    funext x
    simp [uniformDensity, uniformMass]
  rw [hfun, fourierCoeff_const_mul, fourierCoeff_ite_eq,
    mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ Fintype.card ι ≠ 0)]

/-- Point density `φ_{a} = uniformDensity {a}` has full Fourier degree `|ι|`
[O'Donnell, Exercises 1.1(d) and 1.10(c)][ODonnell2014]. -/
theorem totalDegree_uniformDensity_singleton (a : ι → Bool) :
    totalDegree (uniformDensity ({a} : Finset (ι → Bool))) = Fintype.card ι := by
  classical
  refine totalDegree_eq_of_fourierCoeff _ (Fintype.card ι)
    (fun S hS => absurd (card_le_univ S) (not_le_of_gt hS)) (Or.inr ⟨univ, card_univ, ?_⟩)
  rw [fourierCoeff_uniformDensity_singleton]
  exact chi_real_ne_zero _ _

/-- Inner product mod 2 (`IP_{2n}`) has full Fourier degree `2n`
[O'Donnell, Exercises 1.1(g) and 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_dotProduct_fstBits_sndBits (n : ℕ) :
    totalDegree (fun x : BitString (n + n) =>
      signVal (dotProduct (fstBits x) (sndBits x))) = 2 * n := by
  refine totalDegree_eq_of_fourierCoeff _ (2 * n)
    (fun S hS => absurd (by simpa [two_mul] using card_le_univ S) (not_le_of_gt hS))
    (Or.inr ⟨univ, by simp [two_mul], fun h => ?_⟩)
  have habs := abs_fourierCoeff_signVal_dotProduct_fstBits_sndBits (n := n) univ
  rw [h, abs_zero] at habs
  have hpos : (0 : ℝ) < 1 / 2 ^ n := by positivity
  linarith

/-- Odd-arity majority `Maj_{2m+1}` (including `Maj₅` and `Maj₇`) has full Fourier degree `2m + 1`
[O'Donnell, Exercises 1.1(o) and 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_majority (m : ℕ) :
    totalDegree (fun x : BitString (2 * m + 1) => signVal (majority (2 * m + 1) x)) =
      2 * m + 1 := by
  refine totalDegree_eq_of_fourierCoeff _ (2 * m + 1)
    (fun S hS => absurd (by simpa using card_le_univ S) (not_le_of_gt hS))
    (Or.inr ⟨univ, by simp, ?_⟩)
  rw [fourierCoeff_signVal_majority_of_card_eq (m := m) (j := m) (S := univ) (by simp)]
  have h1 : ((-1 : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (Nat.choose (2 * m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  simp [h1, h2]

end ExistingFamiliesDegree

/-! ### Concrete 3-, 4-, and 6-bit functions (Exercise 1.1(j), (l), (m), (n)) -/

section ConcreteExamples

/-- The **selection function** `Sel : (Fin 3 → Bool) → Bool`
[O'Donnell, Exercise 1.1(j)][ODonnell2014]: outputs `x 1` when `x 0 = true` (`-1` in sign notation)
and `x 2` when `x 0 = false` (`+1` in sign notation). -/
def sel (x : Fin 3 → Bool) : Bool :=
  if x 0 then x 1 else x 2

/-- Evaluation formula for `sel`. -/
theorem sel_apply (x : Fin 3 → Bool) : sel x = if x 0 then x 1 else x 2 := by
  rfl

/-- Fourier expansion of `Sel`: `Sel(x) = (1/2) x₁ + (1/2) x₂ - (1/2) x₀ x₁ + (1/2) x₀ x₂`
[O'Donnell, Exercise 1.1(j)][ODonnell2014]. -/
theorem signVal_sel_eq (x : Fin 3 → Bool) :
    signVal (sel x) = (1 / 2 : ℝ) * chi ℝ {1} x + (1 / 2 : ℝ) * chi ℝ {2} x -
      (1 / 2 : ℝ) * chi ℝ {0, 1} x + (1 / 2 : ℝ) * chi ℝ {0, 2} x := by
  have hint : ∀ y : Fin 3 → Bool,
      2 * (-1 : ℤ) ^ (sel y).toNat =
        (-1 : ℤ) ^ (y 1).toNat + (-1 : ℤ) ^ (y 2).toNat -
          (-1 : ℤ) ^ (y 0).toNat * (-1 : ℤ) ^ (y 1).toNat +
          (-1 : ℤ) ^ (y 0).toNat * (-1 : ℤ) ^ (y 2).toNat := by
    decide
  have hcast : (2 : ℝ) * signVal (sel x) =
      signVal (x 1) + signVal (x 2) - signVal (x 0) * signVal (x 1) +
        signVal (x 0) * signVal (x 2) := by
    have h := congrArg (Int.cast (R := ℝ)) (hint x)
    simpa [signVal_eq_neg_one_pow] using h
  have h1 : chi ℝ ({1} : Finset (Fin 3)) x = signVal (x 1) := by simp [chi_eq_prod_signVal]
  have h2 : chi ℝ ({2} : Finset (Fin 3)) x = signVal (x 2) := by simp [chi_eq_prod_signVal]
  have h01 : chi ℝ ({0, 1} : Finset (Fin 3)) x = signVal (x 0) * signVal (x 1) := by
    simp [chi_eq_prod_signVal]
  have h02 : chi ℝ ({0, 2} : Finset (Fin 3)) x = signVal (x 0) * signVal (x 2) := by
    simp [chi_eq_prod_signVal]
  rw [h1, h2, h01, h02]
  linarith

/-- Fourier coefficients of `Sel` [O'Donnell, Exercise 1.1(j)][ODonnell2014]. -/
theorem fourierCoeff_signVal_sel (S : Finset (Fin 3)) :
    fourierCoeff (fun x => signVal (sel x)) S =
      if S = {1} ∨ S = {2} ∨ S = {0, 2} then (1 / 2 : ℝ)
      else if S = {0, 1} then -(1 / 2 : ℝ) else 0 := by
  let c : Finset (Fin 3) → ℝ := fun T =>
    if T = {1} ∨ T = {2} ∨ T = {0, 2} then (1 / 2 : ℝ)
    else if T = {0, 1} then -(1 / 2 : ℝ) else 0
  have hexp : (fun x => signVal (sel x)) = fun x => ∑ T : Finset (Fin 3), c T * chi ℝ T x := by
    funext x
    rw [signVal_sel_eq, ← sum_subset (subset_univ ({({1} : Finset (Fin 3)), {2}, {0, 1}, {0, 2}}))]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [c, show ({0, 1} : Finset (Fin 3)) ≠ {1} by decide,
        show ({0, 1} : Finset (Fin 3)) ≠ {2} by decide,
        show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
        true_or, or_true, or_self, ↓reduceIte]
      ring
    · intro T _ hT
      simp only [mem_insert, mem_singleton, not_or] at hT
      simp [c, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- `Sel` has nontrivial Fourier degree `2 < 3` [O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_sel : totalDegree (fun x => signVal (sel x)) = 2 := by
  refine totalDegree_eq_of_fourierCoeff _ 2 ?_ (Or.inr ⟨{0, 1}, by decide, ?_⟩)
  · intro S hS
    rw [fourierCoeff_signVal_sel]
    have h1 : S ≠ {1} := fun h => by subst h; simp at hS
    have h2 : S ≠ {2} := fun h => by subst h; simp at hS
    have h02 : S ≠ {0, 2} := fun h => by subst h; simp at hS
    have h01 : S ≠ {0, 1} := fun h => by subst h; simp at hS
    simp [h1, h2, h02, h01]
  · rw [fourierCoeff_signVal_sel]
    simp only [show ({0, 1} : Finset (Fin 3)) ≠ {1} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {2} by decide,
      show ({0, 1} : Finset (Fin 3)) ≠ {0, 2} by decide,
      or_self, ↓reduceIte]
    norm_num

/-- The **`OXR` function** `OXR(x₀, x₁, x₂) = x₀ ∨ (x₁ ⊕ x₂)`
[O'Donnell, Exercise 1.1(l)][ODonnell2014]. -/
def oxr (x : Fin 3 → Bool) : Bool :=
  x 0 || (x 1 ^^ x 2)

/-- Evaluation formula for `oxr`. -/
theorem oxr_apply (x : Fin 3 → Bool) : oxr x = (x 0 || (x 1 ^^ x 2)) := by
  rfl

/-- Fourier expansion of `OXR` in `{0, 1}` reading:
`OXR(x) = 3/4 - (1/4) x₀ - (1/4) x₁ x₂ - (1/4) x₀ x₁ x₂`
[O'Donnell, Exercise 1.1(l)][ODonnell2014]. -/
theorem bitVal_oxr_eq (x : Fin 3 → Bool) :
    bitVal ℝ (oxr x) = (3 / 4 : ℝ) * chi ℝ ∅ x - (1 / 4 : ℝ) * chi ℝ {0} x -
      (1 / 4 : ℝ) * chi ℝ {1, 2} x - (1 / 4 : ℝ) * chi ℝ {0, 1, 2} x := by
  have hint : ∀ y : Fin 3 → Bool,
      4 * (if oxr y then (1 : ℤ) else 0) =
        3 - (-1 : ℤ) ^ (y 0).toNat - (-1 : ℤ) ^ (y 1).toNat * (-1 : ℤ) ^ (y 2).toNat -
          (-1 : ℤ) ^ (y 0).toNat * (-1 : ℤ) ^ (y 1).toNat * (-1 : ℤ) ^ (y 2).toNat := by
    decide
  have hcast : (4 : ℝ) * bitVal ℝ (oxr x) =
      3 - signVal (x 0) - signVal (x 1) * signVal (x 2) -
        signVal (x 0) * signVal (x 1) * signVal (x 2) := by
    have h := congrArg (Int.cast (R := ℝ)) (hint x)
    cases hox : oxr x <;> simp [hox, signVal_eq_neg_one_pow, bitVal] at h ⊢ <;> linarith
  have h0 : chi ℝ ({0} : Finset (Fin 3)) x = signVal (x 0) := by simp [chi_eq_prod_signVal]
  have h12 : chi ℝ ({1, 2} : Finset (Fin 3)) x = signVal (x 1) * signVal (x 2) := by
    simp [chi_eq_prod_signVal]
  have h012 : chi ℝ ({0, 1, 2} : Finset (Fin 3)) x =
      signVal (x 0) * signVal (x 1) * signVal (x 2) := by
    simp [chi_eq_prod_signVal, mul_assoc]
  rw [chi_empty, h0, h12, h012]
  linarith

/-- Fourier coefficients of `OXR` [O'Donnell, Exercise 1.1(l)][ODonnell2014]. -/
theorem fourierCoeff_bitVal_oxr (S : Finset (Fin 3)) :
    fourierCoeff (fun x => bitVal ℝ (oxr x)) S =
      if S = ∅ then (3 / 4 : ℝ)
      else if S = {0} ∨ S = {1, 2} ∨ S = {0, 1, 2} then -(1 / 4 : ℝ) else 0 := by
  let c : Finset (Fin 3) → ℝ := fun T =>
    if T = ∅ then (3 / 4 : ℝ)
    else if T = {0} ∨ T = {1, 2} ∨ T = {0, 1, 2} then -(1 / 4 : ℝ) else 0
  have hexp : (fun x => bitVal ℝ (oxr x)) = fun x => ∑ T : Finset (Fin 3), c T * chi ℝ T x := by
    funext x
    rw [bitVal_oxr_eq, ← sum_subset (subset_univ ({(∅ : Finset (Fin 3)), {0}, {1, 2}, {0, 1, 2}}))]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [c, show ({0} : Finset (Fin 3)) ≠ ∅ by decide,
        show ({1, 2} : Finset (Fin 3)) ≠ ∅ by decide,
        show ({0, 1, 2} : Finset (Fin 3)) ≠ ∅ by decide,
        true_or, or_true, ↓reduceIte]
      ring
    · intro T _ hT
      simp only [mem_insert, mem_singleton, not_or] at hT
      simp [c, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- `OXR` has full Fourier degree `3` [O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_bitVal_oxr : totalDegree (fun x => bitVal ℝ (oxr x)) = 3 := by
  refine totalDegree_eq_of_fourierCoeff _ 3
    (fun S hS => absurd (by simpa using card_le_univ S) (not_le_of_gt hS))
    (Or.inr ⟨{0, 1, 2}, by decide, ?_⟩)
  rw [fourierCoeff_bitVal_oxr]
  norm_num

/-- The **sortedness function** `Sort₄ : (Fin 4 → Bool) → Bool`
[O'Donnell, Exercise 1.1(m)][ODonnell2014]: `true` (`-1` in sign notation) iff the input is
monotone nondecreasing or nonincreasing (`x 0 ≤ x 1 ≤ x 2 ≤ x 3` or `x 3 ≤ x 2 ≤ x 1 ≤ x 0`). -/
def sort4 (x : Fin 4 → Bool) : Bool :=
  decide ((x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3) ∨ (x 3 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0))

/-- Evaluation formula for `sort4`. -/
theorem sort4_apply (x : Fin 4 → Bool) :
    sort4 x =
      decide ((x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ x 3) ∨ (x 3 ≤ x 2 ∧ x 2 ≤ x 1 ∧ x 1 ≤ x 0)) := by
  rfl

/-- Fourier expansion of `Sort₄`:
`Sort₄(x) = -(1/2) x₀ x₁ - (1/2) x₁ x₂ - (1/2) x₂ x₃ + (1/2) x₀ x₃`
[O'Donnell, Exercise 1.1(m)][ODonnell2014]. -/
theorem signVal_sort4_eq (x : Fin 4 → Bool) :
    signVal (sort4 x) = -(1 / 2 : ℝ) * chi ℝ {0, 1} x - (1 / 2 : ℝ) * chi ℝ {1, 2} x -
      (1 / 2 : ℝ) * chi ℝ {2, 3} x + (1 / 2 : ℝ) * chi ℝ {0, 3} x := by
  have hint : ∀ y : Fin 4 → Bool,
      2 * (-1 : ℤ) ^ (sort4 y).toNat =
        -((-1 : ℤ) ^ (y 0).toNat * (-1 : ℤ) ^ (y 1).toNat) -
          (-1 : ℤ) ^ (y 1).toNat * (-1 : ℤ) ^ (y 2).toNat -
          (-1 : ℤ) ^ (y 2).toNat * (-1 : ℤ) ^ (y 3).toNat +
          (-1 : ℤ) ^ (y 0).toNat * (-1 : ℤ) ^ (y 3).toNat := by
    decide
  have hcast : (2 : ℝ) * signVal (sort4 x) =
      -(signVal (x 0) * signVal (x 1)) - signVal (x 1) * signVal (x 2) -
        signVal (x 2) * signVal (x 3) + signVal (x 0) * signVal (x 3) := by
    have h := congrArg (Int.cast (R := ℝ)) (hint x)
    simpa [signVal_eq_neg_one_pow] using h
  have h01 : chi ℝ ({0, 1} : Finset (Fin 4)) x = signVal (x 0) * signVal (x 1) := by
    simp [chi_eq_prod_signVal]
  have h12 : chi ℝ ({1, 2} : Finset (Fin 4)) x = signVal (x 1) * signVal (x 2) := by
    simp [chi_eq_prod_signVal]
  have h23 : chi ℝ ({2, 3} : Finset (Fin 4)) x = signVal (x 2) * signVal (x 3) := by
    simp [chi_eq_prod_signVal]
  have h03 : chi ℝ ({0, 3} : Finset (Fin 4)) x = signVal (x 0) * signVal (x 3) := by
    simp [chi_eq_prod_signVal]
  rw [h01, h12, h23, h03]
  linarith

/-- Fourier coefficients of `Sort₄` [O'Donnell, Exercise 1.1(m)][ODonnell2014]. -/
theorem fourierCoeff_signVal_sort4 (S : Finset (Fin 4)) :
    fourierCoeff (fun x => signVal (sort4 x)) S =
      if S = {0, 3} then (1 / 2 : ℝ)
      else if S = {0, 1} ∨ S = {1, 2} ∨ S = {2, 3} then -(1 / 2 : ℝ) else 0 := by
  let c : Finset (Fin 4) → ℝ := fun T =>
    if T = {0, 3} then (1 / 2 : ℝ)
    else if T = {0, 1} ∨ T = {1, 2} ∨ T = {2, 3} then -(1 / 2 : ℝ) else 0
  have hexp : (fun x => signVal (sort4 x)) = fun x => ∑ T : Finset (Fin 4), c T * chi ℝ T x := by
    funext x
    rw [signVal_sort4_eq,
      ← sum_subset (subset_univ ({({0, 1} : Finset (Fin 4)), {1, 2}, {2, 3}, {0, 3}}))]
    · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      simp only [c, show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({1, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
        show ({2, 3} : Finset (Fin 4)) ≠ {0, 3} by decide,
        true_or, or_true, ↓reduceIte]
      ring
    · intro T _ hT
      simp only [mem_insert, mem_singleton, not_or] at hT
      simp [c, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- `Sort₄` has nontrivial Fourier degree `2 < 4` [O'Donnell, Exercise 1.10(c)][ODonnell2014]. -/
theorem totalDegree_signVal_sort4 : totalDegree (fun x => signVal (sort4 x)) = 2 := by
  refine totalDegree_eq_of_fourierCoeff _ 2 ?_ (Or.inr ⟨{0, 3}, by decide, ?_⟩)
  · intro S hS
    rw [fourierCoeff_signVal_sort4]
    have h03 : S ≠ {0, 3} := fun h => by subst h; simp at hS
    have h01 : S ≠ {0, 1} := fun h => by subst h; simp at hS
    have h12 : S ≠ {1, 2} := fun h => by subst h; simp at hS
    have h23 : S ≠ {2, 3} := fun h => by subst h; simp at hS
    simp [h03, h01, h12, h23]
  · rw [fourierCoeff_signVal_sort4]
    norm_num

end ConcreteExamples

end Cslib.BitString
