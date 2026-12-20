/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreeGranularity
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer weights of polynomial threshold functions: foundations and basis conversions

This module provides shared definitions, basis conversions, dummy-variable padding invariance,
and bidiagonal matrix inverses supporting tight integer-weight lower bounds for linear and
polynomial threshold functions [ODonnell2014] [Muroga1971] [Hastad1994] (reusing Mathlib's
`Matrix.IsHadamard` and `Matrix.sylvesterHadamard` for Hadamard matrices).

We treat both standard Boolean cube representations of a Boolean function
`f : (ι → Bool) → Bool` (read as `signVal (f x) ∈ {-1, +1}` with `false ↦ +1`, `true ↦ -1`):

1. **Sign-basis (`{-1, +1}ⁿ`)**: a real degree-`d` polynomial `q` with unit margin
   `1 ≤ signVal (f x) * q x` everywhere (`Cslib.BitString.IsUnitMarginPTF`), and integer
   representations with `fourierCoeff q S ∈ ℤ` bounded by `W` (`Cslib.BitString.HasIntPTFWeight`,
   and `Cslib.BitString.HasIntLTFLinearWeight` for non-constant `d = 1` weights).
2. **Bit-basis (`{0, 1}ⁿ`)**: integer monomial representations `(a, θ)` separating
   `f x = false` (`θ ≤ ∑ S, a S * monomial ℤ S x`) from `f x = true` (`≤ θ - 1`)
   (`Cslib.BitString.IsBitPTFRep`, `Cslib.BitString.HasBitPTFWeight`), and real unit-margin LTF
   representations (`Cslib.BitString.IsBitLTFUnitMarginRep`).

## Main definitions

* `Cslib.BitString.IsUnitMarginPTF`: real degree-`d` PTF representation with unit margin `≥ 1`.
* `Cslib.BitString.HasIntPTFWeight`, `Cslib.BitString.HasIntLTFLinearWeight`: sign-basis integer
  PTF / LTF weight bounds.
* `Cslib.BitString.IsBitPTFRep`, `Cslib.BitString.HasBitPTFWeight`,
  `Cslib.BitString.IsBitLTFUnitMarginRep`: bit-basis `{0, 1}ⁿ` PTF / LTF representations.
* `Cslib.BitString.padDummy`: pad a Boolean function on `Fin n` to `Fin N` (`n ≤ N`) with dummy
  coordinates.
* `Cslib.BitString.upperShiftMatrix`, `Cslib.BitString.bidiagInv`: the strict upper-shift matrix
  `N_m` and the explicit inverse of `I_m + ρ N_m`.

## Main results

* `Cslib.BitString.HasIntPTFWeight.exists_isUnitMarginPTF`: integer Fourier representations with
  strict sign agreement automatically achieve unit margin `≥ 1`.
* `Cslib.BitString.IsBitPTFRep.exists_isUnitMarginPTF`: top-degree conversion between `{0, 1}ⁿ`
  and `{-1, +1}ⁿ` bases (`fourierCoeff q S = (-1)^d / 2^(d - 1) * a S` for `#S = d`).
* `Cslib.BitString.hasIntLTFLinearWeight_iff_hasBitPTFWeight_one`: for `d = 1`, the minimum
  maximum non-constant linear weight is identical in both bases.
* `Cslib.BitString.exists_isUnitMarginPTF_of_padDummy`: dummy-variable padding preserves unit-margin
  PTF Fourier-coefficient lower bounds.
* `Cslib.BitString.one_add_smul_upperShiftMatrix_mul_bidiagInv`: `(I + ρ N) * bidiagInv = I`.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

section Weights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A real function `q` is a unit-margin degree-`d` PTF representation of `f` if its Fourier
coefficients vanish above degree `d` and `1 ≤ signVal (f x) * q x` for every `x`. -/
@[expose] def IsUnitMarginPTF (d : ℕ) (f : (ι → Bool) → Bool) (q : (ι → Bool) → ℝ) : Prop :=
  (∀ S : Finset ι, d < #S → fourierCoeff q S = 0) ∧ ∀ x, 1 ≤ signVal (f x) * q x

/-- Every unit-margin degree-`d` PTF representation witnesses `IsPTF d f`. -/
theorem IsUnitMarginPTF.isPTF {d : ℕ} {f : (ι → Bool) → Bool} {q : (ι → Bool) → ℝ}
    (hq : IsUnitMarginPTF d f q) : IsPTF d f :=
  isPTF_iff.2 ⟨q, hq.1, fun x => lt_of_lt_of_le zero_lt_one (hq.2 x)⟩

/-- `f` admits an integer degree-`d` PTF representation in the `{-1, +1}ⁿ` Fourier basis whose
coefficients all have absolute value at most `W`. -/
@[expose] def HasIntPTFWeight (d W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ q : (ι → Bool) → ℝ,
    (∀ S : Finset ι, d < #S → fourierCoeff q S = 0) ∧
    (∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z ∧ |z| ≤ W) ∧
    ∀ x, 0 < signVal (f x) * q x

/-- `f` admits an integer degree-`1` LTF representation in the `{-1, +1}ⁿ` Fourier basis whose
non-constant linear coefficients have absolute value at most `W`. -/
@[expose] def HasIntLTFLinearWeight (W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ q : (ι → Bool) → ℝ,
    (∀ S : Finset ι, 1 < #S → fourierCoeff q S = 0) ∧
    (∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z) ∧
    (∀ i : ι, |fourierCoeff q {i}| ≤ W) ∧
    ∀ x, 0 < signVal (f x) * q x

/-- A `{0, 1}ⁿ`-basis integer degree-`d` PTF representation `(a, θ)` of `f`: non-constant integer
monomial weights `a S` supported on `1 ≤ #S ≤ d` and threshold `θ : ℤ` such that the evaluation
is `≥ θ` whenever `f x = false` (`signVal = +1`) and `≤ θ - 1` whenever `f x = true`
(`signVal = -1`). -/
@[expose] def IsBitPTFRep (d : ℕ) (f : (ι → Bool) → Bool)
    (a : Finset ι → ℤ) (θ : ℤ) : Prop :=
  (∀ S : Finset ι, S = ∅ ∨ d < #S → a S = 0) ∧
  ∀ x : ι → Bool,
    (f x = false → θ ≤ ∑ S, a S * monomial ℤ S x) ∧
    (f x = true → ∑ S, a S * monomial ℤ S x ≤ θ - 1)

/-- `f` admits a `{0, 1}ⁿ`-basis integer degree-`d` PTF representation whose non-constant monomial
coefficients have absolute value at most `W`. -/
@[expose] def HasBitPTFWeight (d W : ℕ) (f : (ι → Bool) → Bool) : Prop :=
  ∃ (a : Finset ι → ℤ) (θ : ℤ), IsBitPTFRep d f a θ ∧ ∀ S : Finset ι, |a S| ≤ W

/-- A real unit-margin `{0, 1}ⁿ`-basis LTF representation `(u, θ)` of `f`: `∑ i, u i * bitVal (x i)`
is `≥ θ` when `f x = false` (`signVal = +1`) and `≤ θ - 1` when `f x = true` (`signVal = -1`). -/
@[expose] def IsBitLTFUnitMarginRep (f : (ι → Bool) → Bool) (u : ι → ℝ) (θ : ℝ) : Prop :=
  ∀ x : ι → Bool,
    (f x = false → θ ≤ ∑ i, u i * bitVal ℝ (x i)) ∧
    (f x = true → ∑ i, u i * bitVal ℝ (x i) ≤ θ - 1)

/-- An integer-valued Fourier polynomial with strict sign agreement automatically has unit margin
`1 ≤ signVal (f x) * q x` everywhere. -/
theorem one_le_signVal_mul_of_int_fourierCoeff {f : (ι → Bool) → Bool} {q : (ι → Bool) → ℝ}
    (hint : ∀ S : Finset ι, ∃ z : ℤ, fourierCoeff q S = z)
    (hpos : ∀ x, 0 < signVal (f x) * q x) (x : ι → Bool) :
    1 ≤ signVal (f x) * q x := by
  choose z hz using hint
  set m : ℤ := (if f x then -1 else 1) * ∑ S : Finset ι, z S * chi ℤ S x
  have hprod : signVal (f x) * q x = (m : ℝ) := by
    rw [← sum_fourierCoeff_mul_chi q x]
    simp only [m, hz, chi, Int.cast_mul, Int.cast_sum, Int.cast_prod, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    cases f x <;> simp
  have hm : (0 : ℤ) < m := by exact_mod_cast hprod ▸ hpos x
  rw [hprod]
  exact_mod_cast (hm : (1 : ℤ) ≤ m)

/-- Every sign-basis integer PTF representation of weight at most `W` is a unit-margin real
representation whose Fourier coefficients have absolute value at most `W`. -/
theorem HasIntPTFWeight.exists_isUnitMarginPTF {d W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntPTFWeight d W f) :
    ∃ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q ∧ ∀ S : Finset ι, |fourierCoeff q S| ≤ W := by
  obtain ⟨q, hdeg, hint, hpos⟩ := hf
  exact ⟨q, ⟨hdeg, one_le_signVal_mul_of_int_fourierCoeff
    (fun S => (hint S).imp fun _ h => h.1) hpos⟩,
    fun S => let ⟨_, hz, hzW⟩ := hint S
      hz ▸ by exact_mod_cast hzW⟩

/-- A sign-basis integer degree-1 weight bound implies the linear weight bound. -/
theorem HasIntPTFWeight.hasIntLTFLinearWeight {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntPTFWeight 1 W f) : HasIntLTFLinearWeight W f := by
  obtain ⟨q, hdeg, hint, hpos⟩ := hf
  exact ⟨q, hdeg, fun S => (hint S).imp fun _ h => h.1,
    fun i => let ⟨_, hz, hzW⟩ := hint {i}
      hz ▸ by exact_mod_cast hzW, hpos⟩

/-! ### Basis conversions between `{0, 1}ⁿ` and `{-1, +1}ⁿ` -/

/-- **Lemma 0.2 (Top-degree basis conversion)**: every `{0, 1}ⁿ`-basis integer degree-`d` PTF
representation `(a, θ)` (`d ≥ 1`) induces a real unit-margin degree-`d` PTF representation `q`
whose top-degree Fourier coefficients satisfy `fourierCoeff q S = (-1)^d / 2^(d - 1) * a S`. -/
theorem IsBitPTFRep.exists_isUnitMarginPTF {d : ℕ} (hd : 1 ≤ d) {f : (ι → Bool) → Bool}
    {a : Finset ι → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) :
    ∃ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q ∧
      ∀ S : Finset ι, #S = d →
        fourierCoeff q S = (-1 : ℝ) ^ d / 2 ^ (d - 1) * (a S : ℝ) := by
  let q : (ι → Bool) → ℝ := fun x =>
    (∑ T : Finset ι, (2 * (a T : ℝ)) * monomial ℝ T x) - (2 * (θ : ℝ) - 1)
  have hfc (S : Finset ι) (hS : d ≤ #S) :
      fourierCoeff q S = 2 * (a S : ℝ) * ((-1 : ℝ) ^ #S / 2 ^ #S) := by
    rw [fourierCoeff_sub, fourierCoeff_sum_mul, fourierCoeff_const,
      ite_eq_right (card_pos.1 (by omega)).ne_empty, sub_zero, sum_eq_single S]
    · rw [fourierCoeff_monomial, ite_eq_left subset_rfl]
    · intro T _ hTS
      rw [fourierCoeff_monomial]
      split_ifs with hST
      · have hlt : d < #T :=
          hS.trans_lt (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, hTS.symm⟩))
        simp only [hrep.1 T (Or.inr hlt), Int.cast_zero, mul_zero, zero_mul]
      · simp only [mul_zero]
    · exact fun h => absurd (mem_univ S) h
  refine ⟨q, ⟨fun S hS => by
      rw [hfc S hS.le, hrep.1 S (Or.inr hS), Int.cast_zero, mul_zero, zero_mul],
    fun x => ?_⟩, fun S hSd => ?_⟩
  · have hqx : q x = 2 * ((∑ T : Finset ι, a T * monomial ℤ T x : ℤ) : ℝ) - (2 * (θ : ℝ) - 1) := by
      simp only [q, Int.cast_sum, Int.cast_mul, mul_sum, mul_assoc, monomial, Int.cast_prod,
        bitVal, Int.cast_ite, Int.cast_one, Int.cast_zero]
    cases hfx : f x
    · have hle : (θ : ℝ) ≤ ((∑ T, a T * monomial ℤ T x : ℤ) : ℝ) := by
        exact_mod_cast (hrep.2 x).1 hfx
      rw [hqx, signVal_false, one_mul]
      linarith
    · have hle : ((∑ T, a T * monomial ℤ T x : ℤ) : ℝ) ≤ (θ : ℝ) - 1 := by
        exact_mod_cast (hrep.2 x).2 hfx
      rw [hqx, signVal_true, neg_one_mul]
      linarith
  · rw [hfc S hSd.ge, hSd,
      show (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) by rw [← pow_succ', Nat.sub_add_cancel hd]]
    field_simp

/-- Corollary of Lemma 0.2: any lower bound `L` on top-degree Fourier coefficients of unit-margin
representations lifts to a `2 ^ (d - 1) * L` lower bound on `{0, 1}ⁿ`-basis integer weights. -/
theorem IsBitPTFRep.exists_top_coeff_ge_of_unitMargin {d : ℕ} (hd : 1 ≤ d)
    {f : (ι → Bool) → Bool} {a : Finset ι → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) {L : ℝ}
    (hLB : ∀ q : (ι → Bool) → ℝ, IsUnitMarginPTF d f q →
      ∃ S : Finset ι, #S = d ∧ L ≤ |fourierCoeff q S|) :
    ∃ S : Finset ι, #S = d ∧ (2 : ℝ) ^ (d - 1) * L ≤ |(a S : ℝ)| := by
  obtain ⟨q, hq, htop⟩ := hrep.exists_isUnitMarginPTF hd
  obtain ⟨S, hSd, hL⟩ := hLB q hq
  refine ⟨S, hSd, ?_⟩
  rw [htop S hSd, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (d - 1)), one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hL
  linarith

omit [DecidableEq ι] in
private theorem sum_monomial_eq_sum_singletons {a : Finset ι → ℤ}
    (hzero : ∀ S : Finset ι, S = ∅ ∨ 1 < #S → a S = 0) (x : ι → Bool) :
    ∑ S : Finset ι, a S * monomial ℤ S x = ∑ i : ι, a {i} * bitVal ℤ (x i) := by
  classical
  rw [← sum_subset (subset_univ ((univ : Finset ι).image ({·}))) fun S _ hS => by
      rcases S.eq_empty_or_nonempty with rfl | hne
      · rw [hzero _ (Or.inl rfl), zero_mul]
      · exact mul_eq_zero_of_left (hzero _ (Or.inr (lt_of_le_of_ne hne.card_pos fun h1 =>
          let ⟨i, hi⟩ := card_eq_one.1 h1.symm
          hS (mem_image.2 ⟨i, mem_univ i, hi.symm⟩)))) _,
    sum_image fun _ _ _ _ h => singleton_injective h]
  simp only [monomial_singleton]

omit [DecidableEq ι] in
/-- Every `{0, 1}`-basis integer degree-1 representation induces a real unit-margin bit-basis
LTF representation with the same weights. -/
theorem IsBitPTFRep.to_bitLTFUnitMarginRep {f : (ι → Bool) → Bool} {a : Finset ι → ℤ} {θ : ℤ}
    (hrep : IsBitPTFRep 1 f a θ) :
    IsBitLTFUnitMarginRep f (fun i => (a {i} : ℝ)) (θ : ℝ) := by
  classical
  intro x
  have hcast : ((∑ S : Finset ι, a S * monomial ℤ S x : ℤ) : ℝ) =
      ∑ i : ι, (a {i} : ℝ) * bitVal ℝ (x i) := by
    rw [sum_monomial_eq_sum_singletons hrep.1 x]
    simp only [Int.cast_sum, Int.cast_mul, bitVal, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact ⟨fun hfx => hcast ▸ by exact_mod_cast (hrep.2 x).1 hfx,
    fun hfx => hcast ▸ by exact_mod_cast (hrep.2 x).2 hfx⟩

/-- **Lemma 0.1 (`d = 1` exact identity, sign-to-bit direction)**: every integer sign-basis LTF
representation induces a `{0, 1}ⁿ`-basis integer LTF representation with negated linear weights
`a {i} = -q̂({i})`. -/
theorem hasBitPTFWeight_one_of_hasIntLTFLinearWeight {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasIntLTFLinearWeight W f) : HasBitPTFWeight 1 W f := by
  obtain ⟨q, hdeg, hint, hW, hpos⟩ := hf
  choose z hz using hint
  let s : ℤ := z ∅ + ∑ i : ι, z {i}
  let θ : ℤ := 1 - (s + 1) / 2
  let a : Finset ι → ℤ := fun S => if #S = 1 then -z S else 0
  have ha_zero : ∀ S : Finset ι, S = ∅ ∨ 1 < #S → a S = 0 := fun S hS =>
    ite_eq_right (by rcases hS with rfl | hgt <;> simp_all [ne_of_gt])
  have hqx (x : ι → Bool) :
      q x = ((s + 2 * ∑ i : ι, (-z {i}) * bitVal ℤ (x i) : ℤ) : ℝ) := by
    rw [← sum_fourierCoeff_mul_chi q x,
      ← sum_subset (subset_univ (insert ∅ ((univ : Finset ι).image ({·})))) fun S _ hS => by
        rcases S.eq_empty_or_nonempty with rfl | hne
        · exact absurd (mem_insert_self _ _) hS
        · exact mul_eq_zero_of_left (hdeg S (lt_of_le_of_ne hne.card_pos fun h1 =>
            let ⟨i, hi⟩ := card_eq_one.1 h1.symm
            hS (mem_insert_of_mem (mem_image.2 ⟨i, mem_univ i, hi.symm⟩)))) _,
      sum_insert (by simp), sum_image fun _ _ _ _ h => singleton_injective h, chi_empty, mul_one]
    have hbit (i : ι) : (bitVal ℤ (x i) : ℝ) = bitVal ℝ (x i) := by
      simp only [bitVal, Int.cast_ite, Int.cast_one, Int.cast_zero]
    dsimp only [s]
    push_cast
    sum_ring [hz, chi_singleton, signVal_eq_one_sub_two_mul_bitVal, hbit]
  refine ⟨a, θ, ⟨ha_zero, fun x => ?_⟩, fun S => ?_⟩
  · rw [sum_monomial_eq_sum_singletons ha_zero x]
    simp only [a, card_singleton, ↓reduceIte]
    constructor <;> intro hfx
    · have h := hpos x
      rw [hfx, signVal_false, one_mul, hqx x] at h
      have : (0 : ℤ) < s + 2 * ∑ i : ι, (-z {i}) * bitVal ℤ (x i) := by exact_mod_cast h
      omega
    · have h := hpos x
      rw [hfx, signVal_true, neg_one_mul, hqx x, neg_pos] at h
      have : s + 2 * ∑ i : ι, (-z {i}) * bitVal ℤ (x i) < 0 := by exact_mod_cast h
      omega
  · by_cases h1 : #S = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h1
      simp only [a, card_singleton, ↓reduceIte, abs_neg]
      exact_mod_cast hz {i} ▸ hW i
    · simp only [a, h1, ↓reduceIte, abs_zero, Nat.cast_nonneg]

/-- **Lemma 0.1 (`d = 1` exact identity, bit-to-sign direction)**: every `{0, 1}ⁿ`-basis integer
LTF representation of non-constant weight at most `W` induces an integer sign-basis LTF
representation with the exact same linear weight bound `W`. -/
theorem hasIntLTFLinearWeight_of_hasBitPTFWeight_one {W : ℕ} {f : (ι → Bool) → Bool}
    (hf : HasBitPTFWeight 1 W f) : HasIntLTFLinearWeight W f := by
  obtain ⟨a, θ, hrep, hW⟩ := hf
  let z0 : ℤ := (∑ i : ι, a {i}) - (2 * θ - 1)
  let q : (ι → Bool) → ℝ := fun x =>
    (z0 : ℝ) + ∑ i : ι, (-(a {i} : ℝ)) * chi ℝ {i} x
  have hfc (S : Finset ι) :
      fourierCoeff q S =
        (if S = ∅ then (z0 : ℝ) else 0) + ∑ i : ι, if {i} = S then -(a {i} : ℝ) else 0 := by
    simp only [q, fourierCoeff_add, fourierCoeff_const, fourierCoeff_sum_mul, fourierCoeff_chi,
      mul_ite, mul_one, mul_zero]
  refine ⟨q, fun S hS => ?_, fun S => ?_, fun i => ?_, fun x => ?_⟩
  · have hne : ∀ i : ι, ({i} : Finset ι) ≠ S := fun i h => by
      rw [← h, card_singleton] at hS
      omega
    simp only [hfc, (card_pos.1 (by omega : 0 < #S)).ne_empty, hne, ↓reduceIte, sum_const_zero,
      add_zero]
  · refine ⟨(if S = ∅ then z0 else 0) + ∑ i : ι, if {i} = S then -a {i} else 0, ?_⟩
    simp only [hfc, Int.cast_add, Int.cast_ite, Int.cast_zero, Int.cast_sum, Int.cast_neg]
  · simp only [hfc, (singleton_nonempty i).ne_empty, ↓reduceIte, zero_add, singleton_inj,
      sum_ite_eq', mem_univ, abs_neg]
    exact_mod_cast hW {i}
  · have hltf := hrep.to_bitLTFUnitMarginRep x
    have hqx : q x = 2 * (∑ i : ι, (a {i} : ℝ) * bitVal ℝ (x i)) - (2 * (θ : ℝ) - 1) := by
      simp only [q, z0]
      push_cast
      sum_ring [chi_singleton, signVal_eq_one_sub_two_mul_bitVal]
    cases hfx : f x
    · have := hltf.1 hfx
      rw [signVal_false, one_mul, hqx]
      linarith
    · have := hltf.2 hfx
      rw [signVal_true, neg_one_mul, hqx]
      linarith

/-- **Lemma 0.1 (`d = 1` exact identity)**: for every Boolean function `f`, the minimum maximum
non-constant linear integer weight is identical in the `{-1, +1}ⁿ` and `{0, 1}ⁿ` bases. -/
theorem hasIntLTFLinearWeight_iff_hasBitPTFWeight_one {W : ℕ} {f : (ι → Bool) → Bool} :
    HasIntLTFLinearWeight W f ↔ HasBitPTFWeight 1 W f :=
  ⟨hasBitPTFWeight_one_of_hasIntLTFLinearWeight, hasIntLTFLinearWeight_of_hasBitPTFWeight_one⟩

/-! ### Coordinate relabeling and dummy-variable padding -/

/-- Relabeling coordinates by an equivalence preserves `IsPTF`. -/
theorem IsPTF.comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {f : (ι → Bool) → Bool} (e : ι ≃ κ) (hf : IsPTF d f) :
    IsPTF d fun y : κ → Bool => f fun i => y (e i) := by
  simpa only [Pi.zero_apply, Bool.zero_eq_false, Bool.false_xor, zero_add] using
    hf.comp_add_comp (0 : ι → Bool) e

/-- Relabeling coordinates by an equivalence transfers `IsUnitMarginPTF` lower bounds. -/
theorem IsUnitMarginPTF.comp_equiv_symm {κ : Type*} [Fintype κ] [DecidableEq κ] {d : ℕ}
    {f : (ι → Bool) → Bool} (e : ι ≃ κ) {q : (κ → Bool) → ℝ}
    (hq : IsUnitMarginPTF d (fun y : κ → Bool => f fun i => y (e i)) q) :
    IsUnitMarginPTF d f (fun x : ι → Bool => q fun j => x (e.symm j)) :=
  ⟨fun S hS => by
    rw [fourierCoeff_comp_arrowCongr e q S]
    exact hq.1 _ (by simpa only [card_map] using hS),
  fun x => by simpa only [Equiv.symm_apply_apply] using hq.2 (fun j => x (e.symm j))⟩

/-- Pad a Boolean function on `Fin n` to `Fin N` (`n ≤ N`) by ignoring the last `N - n` dummy
coordinates. -/
@[expose] def padDummy {n N : ℕ} (h : n ≤ N) (f : (Fin n → Bool) → Bool) :
    (Fin N → Bool) → Bool :=
  fun x => f (fun i => x (Fin.castLE h i))

/-- Dummy-variable padding preserves `IsPTF d`. -/
theorem IsPTF.padDummy {n N d : ℕ} (h : n ≤ N) {f : (Fin n → Bool) → Bool} (hf : IsPTF d f) :
    IsPTF d (BitString.padDummy h f) := by
  change IsPTF d fun w => f fun i => w (Fin.castLE h i)
  simpa only [zero_add] using hf.comp_add_comp (0 : Fin n → Bool) (Fin.castLE h)

/-- **Dummy-variable padding invariance**: averaging a unit-margin degree-`d` representation of
`padDummy h f` over the `N - n` dummy coordinates yields a unit-margin degree-`d` representation
of `f` whose Fourier coefficients agree with those of `q` on `Fin n` (embedded via `Fin.castLE`). -/
theorem exists_isUnitMarginPTF_of_padDummy {n N d : ℕ} (h : n ≤ N)
    {f : (Fin n → Bool) → Bool} {q : (Fin N → Bool) → ℝ}
    (hq : IsUnitMarginPTF d (padDummy h f) q) :
    ∃ q' : (Fin n → Bool) → ℝ, IsUnitMarginPTF d f q' ∧
      ∀ S : Finset (Fin n), fourierCoeff q' S = fourierCoeff q (S.map (Fin.castLEEmb h)) := by
  let split : Fin n ⊕ Fin (N - n) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have hsplit_inl (i : Fin n) : split (Sum.inl i) = Fin.castLE h i := by
    ext
    simp [split]
  let merge : (Fin n → Bool) × (Fin (N - n) → Bool) ≃ (Fin N → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin n) (Fin (N - n)) Bool).symm.trans
      (split.arrowCongr (Equiv.refl Bool))
  have hmerge_castLE (x : Fin n → Bool) (y : Fin (N - n) → Bool) (i : Fin n) :
      merge (x, y) (Fin.castLE h i) = x i := by
    simp only [merge, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.refl_apply, ← hsplit_inl i, Equiv.symm_apply_apply,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl]
  let q' : (Fin n → Bool) → ℝ := fun x => 𝔼 y : Fin (N - n) → Bool, q (merge (x, y))
  have hfc (S : Finset (Fin n)) :
      fourierCoeff q' S = fourierCoeff q (S.map (Fin.castLEEmb h)) := by
    rw [fourierCoeff, fourierCoeff, ← Fintype.expect_equiv merge _ _ fun _ => rfl]
    simp only [q', expect_mul]
    simp only [expect_eq_sum_div_card, card_univ, Fintype.card_prod, Nat.cast_mul, ← sum_div,
      div_div, Fintype.sum_prod_type, mul_comm (Fintype.card (Fin n → Bool) : ℝ), chi, prod_map,
      Fin.castLEEmb_apply, hmerge_castLE]
  refine ⟨q', ⟨fun S hS => hfc S ▸ hq.1 _ (by simpa only [card_map] using hS), fun x => ?_⟩, hfc⟩
  rw [mul_expect]
  exact (expect_const univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun y _ => by
    simpa only [padDummy, hmerge_castLE] using hq.2 (merge (x, y)))

end Weights

/-! ### Shared PTF construction and averaging helpers -/

section Helpers

/-- A nowhere-vanishing degree-`d` real polynomial `P` defines a degree-`d` PTF
`fun x => decide (P x < 0)`. -/
theorem isPTF_decide_lt_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {P : (ι → Bool) → ℝ} (hdeg : P ∈ lowDegree ℝ ι d) (hne : ∀ x, P x ≠ 0) :
    IsPTF d (fun x => decide (P x < 0)) := by
  refine isPTF_iff.2 ⟨P, fun S hS => fourierCoeff_eq_zero_of_mem_lowDegree hdeg hS, fun x => ?_⟩
  by_cases hlt : P x < 0
  · simp only [hlt, decide_true, signVal_true, neg_one_mul]
    linarith
  · simp only [hlt, decide_false, signVal_false, one_mul]
    exact lt_of_le_of_ne (not_lt.1 hlt) (hne x).symm

/-- Clearing denominators of a finite family of rationals by a positive common natural multiple. -/
theorem exists_pos_nat_mul_rat_eq_int {α : Type*} [Finite α] (w : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ c : α → ℤ, ∀ i : α, (c i : ℚ) = (D : ℚ) * w i := by
  have := Fintype.ofFinite α
  let D : ℕ := ∏ i : α, (w i).den
  refine ⟨D, prod_pos fun i _ => (w i).pos, fun i => (w i).num * (D / (w i).den : ℕ), fun i => ?_⟩
  have hdiv : ((D / (w i).den : ℕ) : ℚ) * (w i).den = D := by
    exact_mod_cast Nat.div_mul_cancel (dvd_prod_of_mem _ (mem_univ i))
  rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num, mul_assoc, mul_comm ((w i).den : ℚ),
    hdiv, mul_comm]

/-- Every integer cast to `ℝ` equals its absolute value times its `±1` sign. -/
theorem int_cast_eq_abs_mul_sign_ite (c : ℤ) :
    (c : ℝ) = |(c : ℝ)| * ((if 0 ≤ c then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h), Int.cast_one, mul_one]
  · rw [abs_of_neg (by exact_mod_cast (not_le.1 h)), Int.cast_neg, Int.cast_one, mul_neg_one,
      neg_neg]

/-- Every rational cast to `ℝ` equals its absolute value times its `±1` sign. -/
theorem rat_cast_eq_abs_mul_sign_ite (c : ℚ) :
    (c : ℝ) = |(c : ℝ)| * ((if 0 ≤ c then (1 : ℚ) else -1 : ℚ) : ℝ) := by
  split_ifs with h
  · rw [abs_of_nonneg (by exact_mod_cast h), Rat.cast_one, mul_one]
  · rw [abs_of_neg (by exact_mod_cast (not_le.1 h)), Rat.cast_neg, Rat.cast_one, mul_neg_one,
      neg_neg]

/-- Expectation of a product over `Fin d → α` factors into a product of expectations. -/
theorem expect_pi_prod {d : ℕ} {α : Type*} [Fintype α] (g : Fin d → α → ℝ) :
    𝔼 f : Fin d → α, (∏ s : Fin d, g s (f s)) = ∏ s : Fin d, 𝔼 a : α, g s a := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, prod_div_distrib, prod_const, ← Fintype.prod_sum]

end Helpers

/-! ### Strict upper-shift matrix and bidiagonal inverse -/

section UpperShift

/-- The `m × m` strict upper-shift matrix `N_m` with `(N_m)_{i, j} = 1` iff `i + 1 = j`. -/
@[expose] def upperShiftMatrix (R : Type*) [Zero R] [One R] (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  fun i j => if i.val + 1 = j.val then 1 else 0

/-- The explicit inverse of `I_m + ρ • N_m`: entry `(i, j)` is `(-ρ) ^ (j - i)` if `i ≤ j` and
`0` otherwise. -/
@[expose] def bidiagInv (R : Type*) [CommRing R] (m : ℕ) (ρ : R) :
    Matrix (Fin m) (Fin m) R :=
  fun i j => if i.val ≤ j.val then (-ρ) ^ (j.val - i.val) else 0

/-- Multiplication by `upperShiftMatrix` shifts a vector up by one index (zero at the last). -/
theorem upperShiftMatrix_mulVec {R : Type*} [Semiring R] {m : ℕ} (v : Fin m → R) (i : Fin m) :
    (upperShiftMatrix R m).mulVec v i =
      if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, upperShiftMatrix, ite_mul, one_mul, zero_mul]
  split_ifs with h
  · rw [sum_eq_single ⟨i.val + 1, h⟩
      (fun j _ hne => ite_eq_right fun heq => hne (Fin.ext heq.symm))
      (fun hm => absurd (mem_univ _) hm), ite_eq_left rfl]
  · exact sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- Left multiplication of `bidiagInv` by `I_m + ρ • N_m` equals `I_m`. -/
theorem one_add_smul_upperShiftMatrix_mul_bidiagInv {R : Type*} [CommRing R] (m : ℕ) (ρ : R) :
    (1 + ρ • upperShiftMatrix R m) * bidiagInv R m ρ = 1 := by
  ext i j
  rw [add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply]
  change bidiagInv R m ρ i j +
    ρ * (upperShiftMatrix R m).mulVec (fun k => bidiagInv R m ρ k j) i = _
  rw [upperShiftMatrix_mulVec]
  simp only [bidiagInv]
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · simp only [Fin.ne_of_lt hlt, hlt.le, show i.val + 1 < m by omega,
      show i.val + 1 ≤ j.val from hlt, ↓reduceIte, ↓reduceDIte]
    rw [show j.val - i.val = (j.val - (i.val + 1)) + 1 by omega, pow_succ']
    ring
  · obtain rfl := Fin.ext heq
    simp only [le_refl, Nat.sub_self, pow_zero, ↓reduceIte]
    split_ifs <;> first | omega | simp
  · simp only [Fin.ne_of_gt hgt, not_le.2 hgt, ↓reduceIte, zero_add]
    split_ifs <;> first | omega | simp

/-- Right multiplication of a matrix by `upperShiftMatrix` shifts columns right by `1`. -/
theorem mul_upperShiftMatrix_apply {R : Type*} [Semiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (M * upperShiftMatrix R m) i j =
      if h : 0 < j.val then M i ⟨j.val - 1, by omega⟩ else 0 := by
  simp only [Matrix.mul_apply, upperShiftMatrix, mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [sum_eq_single ⟨j.val - 1, by omega⟩
      (fun k _ hne => ite_eq_right fun heq => hne (Fin.ext (show k.val = j.val - 1 by omega)))
      (fun hm => absurd (mem_univ _) hm), ite_eq_left (Nat.sub_add_cancel hj)]
  · exact sum_eq_zero fun k _ => ite_eq_right (by omega)

/-- Right multiplication of `bidiagInv` by `I_m + ρ • N_m` equals `I_m`. -/
theorem bidiagInv_mul_one_add_smul_upperShiftMatrix {R : Type*} [CommRing R] (m : ℕ) (ρ : R) :
    bidiagInv R m ρ * (1 + ρ • upperShiftMatrix R m) = 1 :=
  mul_eq_one_comm.1 (one_add_smul_upperShiftMatrix_mul_bidiagInv m ρ)

end UpperShift

end Cslib.BitString
