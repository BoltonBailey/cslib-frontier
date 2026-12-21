/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity

/-!
# Pseudorandom subset-sum fibers, Gram invertibility, and degree-bounded signed measures

Formalizes Steps 1 and 2 (Sections 4.1–4.2, Equations (30)–(34), and Lemma 17, pp. 22–24) of Ball,
Podolskii, and Prior [BallPodolskiiPrior2026], following their presentation of Sherstov's random
subset-sum fiber construction.

For `b : ℕ`, `d = b / 64`, `M = 2 ^ (d + 1)`, and `a = 2 ^ b / M`, choosing weights
`ω : Fin b → ZMod M` partitions the Boolean cube `{0, 1} ^ b` into `M` residue fibers
`F_r = {X : ω · X = r (mod M)}`. On each fiber, the character matrix `V_r` with rows indexed by
subsets `I ⊆ Fin b` of size at most `d` has Gram matrix `G_r = V_r * V_rᵀ`. In the paper regime
`b ≥ 64` (`d ≥ 1`), averaging the total squared Frobenius deviation `∑_r ‖G_r - a * I‖_F ^ 2` over
all `ω` yields an exact algebraic identity equal to `H ^ 2 * (1 - 1 / M) * 2 ^ b < a ^ 2`
(Lemma 17, Equation (32)), ensuring the existence of weights `ω` for which every `G_r` is
invertible over `ℚ` and `ℤ`.

Applying Hadamard's determinant inequality (`Matrix.norm_det_sq_le_card_pow_mul_of_norm_le`) yields
both the exact integer product bound `∏_r |det G_r| ≤ 2 ^ (2 ^ b)` and the base-2 logarithm sum
bound `∑_r log₂ |det G_r| ≤ 2 ^ b` (Equation (30)) for all `b : ℕ`. On every invertible fiber, the
rational signed measure `σ_r = V_rᵀ * G_r⁻¹ * e_∅` agrees with the uniform distribution on
`{0, 1} ^ b` on all functions in `Cslib.BitString.lowDegree ℚ (Fin b) d` (Equations (33)–(34)),
with every weight an integer multiple of `(det G_r)⁻¹`.

## Main definitions

* `Cslib.Polynomial.FiberSignedMeasure.smallSubsets`: the finset of subsets of `Fin b` of size at
  most `d`.
* `Cslib.Polynomial.FiberSignedMeasure.dotMod`: subset-sum inner product
  `∑ i, if X i then ω i else 0` in `ZMod M`.
* `Cslib.Polynomial.FiberSignedMeasure.fiber`: the residue fiber
  `{X : Fin b → Bool | dotMod M ω X = r}`.
* `Cslib.Polynomial.FiberSignedMeasure.fiberCharMatrix`: the character matrix `V_r` restricted to
  `fiber M ω r` and rows `#I ≤ d`.
* `Cslib.Polynomial.FiberSignedMeasure.fiberGramMatrix`: the Gram matrix `G_r = V_r * V_rᵀ`.
* `Cslib.Polynomial.FiberSignedMeasure.fiberSignedMeasure`: the rational signed measure
  `σ_r = V_rᵀ * G_r⁻¹ * e_∅` supported on `fiber M ω r`.

## Main results

* `Cslib.Polynomial.FiberSignedMeasure.card_smallSubsets_le_real`,
  `Cslib.Polynomial.FiberSignedMeasure.card_smallSubsets_le_two_pow`: **Equation (31)** bounds
  `H ≤ 4 ^ d * (5 / 4) ^ b` and `H ≤ 2 ^ (3 * b / 8)`.
* `Cslib.Polynomial.FiberSignedMeasure.sum_gram_dev_sq_eq`: exact identity for the total squared
  Frobenius deviation summed over all weights `ω` and residues `r`.
* `Cslib.Polynomial.FiberSignedMeasure.avg_frobenius_dev_sq_lt`,
  `Cslib.Polynomial.FiberSignedMeasure.exists_weights_fiberGramMatrix_det_ne_zero`: **Lemma 17**
  (Equation (32)) and existence of weights `ω : Fin b → Fin M` making every `G_r` invertible.
* `Cslib.Polynomial.FiberSignedMeasure.prod_natAbs_det_fiberGramMatrix_le`,
  `Cslib.Polynomial.FiberSignedMeasure.sum_logb_abs_det_fiberGramMatrix_le`: **Equation (30)**
  determinant product and base-2 logarithm sum bounds via Hadamard's inequality.
* `Cslib.Polynomial.FiberSignedMeasure.fiberSignedMeasure_eq_zero_of_notMem`,
  `Cslib.Polynomial.FiberSignedMeasure.sum_fiberSignedMeasure_mul_chi`,
  `Cslib.Polynomial.FiberSignedMeasure.sum_fiberSignedMeasure_mul_eq_avg`,
  `Cslib.Polynomial.FiberSignedMeasure.exists_int_fiberSignedMeasure_eq_div_det`: support,
  **Equations (33)–(34)**, and Cramer/adjugate integrality for `σ_r`.

## References

* [M. Ball, V. Podolskii, M. Prior, *Quasipolynomial-size Private Simultaneous Messages, Improved
  PIR and LDC*][BallPodolskiiPrior2026], Sections 4.1–4.2, Equations (30)–(34), and Lemma 17
  (pp. 22–24).
-/

@[expose] public section

namespace Cslib.Polynomial.FiberSignedMeasure

open scoped Matrix
open Finset Cslib.BitString

/-! ### Small subsets and Equation (31) -/

section SmallSubsets

/-- The degree parameter `d = ⌊b / 64⌋` of Proposition 16 (Section 4, p. 22). -/
def fiberDeg (b : ℕ) : ℕ :=
  b / 64

/-- The modulus parameter `M = 2 ^ (⌊b / 64⌋ + 1)` of Proposition 16 (Section 4, p. 22). -/
def fiberMod (b : ℕ) : ℕ :=
  2 ^ (fiberDeg b + 1)

/-- `fiberMod b` is always nonzero. -/
instance instNeZeroFiberMod (b : ℕ) : NeZero (fiberMod b) :=
  ⟨pow_ne_zero _ (by decide)⟩

/-- `fiberDeg b = b / 64`. -/
@[scoped grind =] theorem fiberDeg_eq (b : ℕ) : fiberDeg b = b / 64 := rfl

/-- The finset of subsets of `Fin b` of cardinality at most `d`. -/
def smallSubsets (b d : ℕ) : Finset (Finset (Fin b)) :=
  Finset.univ.filter fun I => #I ≤ d

/-- Membership characterization of `smallSubsets`. -/
@[simp, scoped grind =] theorem mem_smallSubsets {b d : ℕ} {I : Finset (Fin b)} :
    I ∈ smallSubsets b d ↔ #I ≤ d := by
  simp [smallSubsets]

/-- The subtype `{I : Finset (Fin b) // #I ≤ d}` has cardinality `#(smallSubsets b d)`. -/
theorem card_subtype_smallSubsets (b d : ℕ) :
    Fintype.card {I : Finset (Fin b) // #I ≤ d} = #(smallSubsets b d) := by
  rw [Fintype.card_subtype]
  rfl

/-- Exact natural-number form of the weighted small-subset bound:
`#(smallSubsets b d) * 4 ^ (b - d) ≤ 5 ^ b`. -/
theorem card_smallSubsets_mul_four_pow_le (b d : ℕ) :
    #(smallSubsets b d) * 4 ^ (b - d) ≤ 5 ^ b := by
  have h := Finset.card_filter_card_le_mul_pow_le (Finset.univ : Finset (Fin b)) d 4 (by decide)
  simpa only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin, smallSubsets] using h

/-- **Equation (31) (real form)**: `#(smallSubsets b d) ≤ 4 ^ d * (5 / 4) ^ b`. -/
theorem card_smallSubsets_le_real (b d : ℕ) :
    (#(smallSubsets b d) : ℝ) ≤ (4 : ℝ) ^ d * (5 / 4 : ℝ) ^ b := by
  have hnat : ((#(smallSubsets b d) * 4 ^ (b - d) : ℕ) : ℝ) ≤ ((5 ^ b : ℕ) : ℝ) := by
    exact_mod_cast card_smallSubsets_mul_four_pow_le b d
  push_cast at hnat
  by_cases hd : d ≤ b
  · have hsplit : (4 : ℝ) ^ b = (4 : ℝ) ^ d * (4 : ℝ) ^ (b - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    have h1 : (#(smallSubsets b d) : ℝ) * (4 : ℝ) ^ b ≤ (4 : ℝ) ^ d * (5 : ℝ) ^ b := by
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_left hnat (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d)
      linarith
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ b)]
    exact h1
  · have hsub : b - d = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hd)
    rw [hsub, pow_zero, mul_one] at hnat
    have h4 : (4 : ℝ) ^ b ≤ (4 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (le_of_not_ge hd)
    calc (#(smallSubsets b d) : ℝ) ≤ (5 : ℝ) ^ b := hnat
      _ = (4 : ℝ) ^ b * (5 / 4 : ℝ) ^ b := by rw [← mul_pow]; norm_num
      _ ≤ (4 : ℝ) ^ d * (5 / 4 : ℝ) ^ b := mul_le_mul_of_nonneg_right h4 (by positivity)

/-- **Equation (31) (exact integer bound)**: for every `b : ℕ` and `d = b / 64`,
`#(smallSubsets b d) ≤ 2 ^ (3 * b / 8)`. -/
theorem card_smallSubsets_le_two_pow (b : ℕ) :
    #(smallSubsets b (b / 64)) ≤ 2 ^ (3 * b / 8) := by
  by_cases hb : 64 ≤ b
  · set d := b / 64
    have hbase : #(smallSubsets b d) * 2 ^ (2 * (b - d)) ≤ 5 ^ b := by
      simpa only [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] using
        card_smallSubsets_mul_four_pow_le b d
    have h5_64 : (5 : ℕ) ^ 64 ≤ 2 ^ 149 := by norm_num
    have hpow64 : #(smallSubsets b d) ^ 64 * 2 ^ (126 * b) ≤ 2 ^ (149 * b) := by
      have hexp : 126 * b ≤ 2 * (b - d) * 64 := by omega
      calc #(smallSubsets b d) ^ 64 * 2 ^ (126 * b)
          ≤ #(smallSubsets b d) ^ 64 * 2 ^ (2 * (b - d) * 64) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
        _ = (#(smallSubsets b d) * 2 ^ (2 * (b - d))) ^ 64 := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (5 ^ b) ^ 64 := Nat.pow_le_pow_left hbase 64
        _ = (5 ^ 64) ^ b := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ 149) ^ b := Nat.pow_le_pow_left h5_64 b
        _ = 2 ^ (149 * b) := by rw [← pow_mul]
    have h23 : #(smallSubsets b d) ^ 64 ≤ 2 ^ (23 * b) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 2) (n := 126 * b))
      calc #(smallSubsets b d) ^ 64 * 2 ^ (126 * b)
          ≤ 2 ^ (149 * b) := hpow64
        _ = 2 ^ (23 * b) * 2 ^ (126 * b) := by rw [← pow_add]; congr 1; omega
    have hle64 : #(smallSubsets b d) ^ 64 ≤ (2 ^ (3 * b / 8)) ^ 64 := by
      rw [← pow_mul]
      exact h23.trans (Nat.pow_le_pow_right (by decide) (by omega))
    by_contra hgt
    have hlt : 2 ^ (3 * b / 8) < #(smallSubsets b d) := Nat.lt_of_not_ge hgt
    exact absurd (Nat.pow_lt_pow_left hlt (by decide : 64 ≠ 0)) (not_lt.mpr hle64)
  · have hd0 : b / 64 = 0 := Nat.div_eq_of_lt (by omega)
    have hsing : smallSubsets b (b / 64) = {∅} := by
      ext I
      simp [smallSubsets, hd0]
    rw [hsing, Finset.card_singleton]
    exact Nat.one_le_two_pow

end SmallSubsets

/-! ### Fibers, character matrices, and Gram matrices -/

section FiberGram

/-- Subset-sum inner product `ω · X = ∑ i, if X i then ω i else 0` in `ZMod M`. -/
def dotMod {b : ℕ} (M : ℕ) (ω : Fin b → ZMod M) (X : Fin b → Bool) : ZMod M :=
  ∑ i : Fin b, if X i then ω i else 0

/-- The residue fiber `F_r = {X ∈ {0, 1} ^ b : ω · X = r (mod M)}`. -/
def fiber {b : ℕ} (M : ℕ) (ω : Fin b → ZMod M) (r : ZMod M) : Finset (Fin b → Bool) :=
  Finset.univ.filter fun X => dotMod M ω X = r

/-- Membership characterization of `fiber`. -/
@[simp, scoped grind =] theorem mem_fiber {b M : ℕ} {ω : Fin b → ZMod M} {r : ZMod M}
    {X : Fin b → Bool} : X ∈ fiber M ω r ↔ dotMod M ω X = r := by
  simp [fiber]

/-- The character matrix `V_r` with rows indexed by subsets `#I ≤ d` and columns by
`fiber M ω r`. -/
def fiberCharMatrix (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M) :
    Matrix {I : Finset (Fin b) // #I ≤ d} {X : Fin b → Bool // X ∈ fiber M ω r} R :=
  fun I X => chi R I.val X.val

/-- The Gram matrix `G_r = V_r * V_rᵀ` of characters of degree at most `d` restricted to
`fiber M ω r`. -/
def fiberGramMatrix (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M) :
    Matrix {I : Finset (Fin b) // #I ≤ d} {I : Finset (Fin b) // #I ≤ d} R :=
  fiberCharMatrix R ω r * (fiberCharMatrix R ω r)ᵀ

/-- Entry formula for `fiberGramMatrix`: `(G_r)_{I, I'} = ∑ X ∈ F_r, χ_{I △ I'}(X)`. -/
theorem fiberGramMatrix_apply (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M)
    (r : ZMod M) (I I' : {I : Finset (Fin b) // #I ≤ d}) :
    fiberGramMatrix R ω r I I' = ∑ X ∈ fiber M ω r, chi R (symmDiff I.val I'.val) X := by
  unfold fiberGramMatrix
  rw [Matrix.mul_apply]
  simp only [fiberCharMatrix, Matrix.transpose_apply, chi_mul_chi]
  exact Finset.sum_coe_sort (fiber M ω r) fun X => chi R (symmDiff I.val I'.val) X

/-- Ring homomorphisms preserve `chi`. -/
private theorem map_chi {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
    (I : Finset ι) (X : ι → Bool) : f (chi R I X) = chi S I X := by
  simp [chi, map_prod, map_pow]

/-- Integer-to-ring cast preserves `fiberCharMatrix`. -/
theorem map_fiberCharMatrix (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M)
    (r : ZMod M) :
    (fiberCharMatrix ℤ ω r (d := d)).map (Int.castRingHom R) = fiberCharMatrix R ω r := by
  ext I X
  exact map_chi (Int.castRingHom R) I.val X.val

/-- Integer-to-ring cast preserves `fiberGramMatrix`. -/
theorem map_fiberGramMatrix (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M)
    (r : ZMod M) :
    (fiberGramMatrix ℤ ω r (d := d)).map (Int.castRingHom R) = fiberGramMatrix R ω r := by
  ext I I'
  simp only [Matrix.map_apply, fiberGramMatrix_apply, map_sum, map_chi]

/-- Integer-to-ring cast preserves the determinant of `fiberGramMatrix`. -/
theorem det_fiberGramMatrix_cast (R : Type*) [CommRing R] {b d M : ℕ} (ω : Fin b → ZMod M)
    (r : ZMod M) :
    ((fiberGramMatrix ℤ ω r (d := d)).det : R) = (fiberGramMatrix R ω r (d := d)).det := by
  rw [← map_fiberGramMatrix R ω r]
  exact (Int.castRingHom R).map_det (fiberGramMatrix ℤ ω r (d := d))

/-- `sum_chi` lifted to `ℤ`: `∑ X : Fin b → Bool, chi ℤ U X = if U = ∅ then 2 ^ b else 0`. -/
private theorem sum_chi_int {b : ℕ} (U : Finset (Fin b)) :
    ∑ X : Fin b → Bool, chi ℤ U X = if U = ∅ then (2 : ℤ) ^ b else 0 := by
  have hreal := Cslib.BitString.sum_chi (ι := Fin b) U
  rw [Fintype.card_fin] at hreal
  have hcast : ((∑ X : Fin b → Bool, chi ℤ U X : ℤ) : ℝ) =
      ((if U = ∅ then (2 : ℤ) ^ b else 0 : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    have hlhs : (∑ X : Fin b → Bool, (chi ℤ U X : ℝ)) = ∑ X : Fin b → Bool, chi ℝ U X :=
      Finset.sum_congr rfl fun X _ => map_chi (Int.castRingHom ℝ) U X
    rw [hlhs, hreal]
    split_ifs <;> norm_num
  exact Int.cast_injective hcast

/-- `sum_chi` lifted to `ℚ`: `∑ X : Fin b → Bool, chi ℚ U X = if U = ∅ then 2 ^ b else 0`. -/
private theorem sum_chi_rat {b : ℕ} (U : Finset (Fin b)) :
    ∑ X : Fin b → Bool, chi ℚ U X = if U = ∅ then (2 : ℚ) ^ b else 0 := by
  have hcast := congrArg (Int.castRingHom ℚ) (sum_chi_int U)
  simp only [map_sum, map_chi] at hcast
  rw [hcast]
  split_ifs <;> norm_num

/-! ### Exact Frobenius deviation average and Lemma 17 (Equation (32)) -/

/-- For distinct bitstrings `X ≠ X'`, exactly `M ^ (b - 1)` weight vectors `ω : Fin b → ZMod M`
satisfy `dotMod M ω X = dotMod M ω X'`. -/
theorem card_filter_dotMod_eq {b M : ℕ} [NeZero M] {X X' : Fin b → Bool} (hne : X ≠ X') :
    #{ω : Fin b → ZMod M | dotMod M ω X = dotMod M ω X'} = M ^ (b - 1) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin b, X i ≠ X' i := Function.ne_iff.mp hne
  have hcases : (X i = true ∧ X' i = false) ∨ (X i = false ∧ X' i = true) := by
    cases h1 : X i <;> cases h2 : X' i <;> simp_all
  have hbij :
      #{ω : Fin b → ZMod M | dotMod M ω X = dotMod M ω X'} =
      Fintype.card ({j : Fin b // j ≠ i} → ZMod M) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun ω _ j => ω j.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ω₁ hω₁ ω₂ hω₂ heq
      have h1 := (Finset.mem_filter.mp hω₁).2
      have h2 := (Finset.mem_filter.mp hω₂).2
      have hrest : ∀ j ≠ i, ω₁ j = ω₂ j := fun j hj => congrFun heq ⟨j, hj⟩
      have hsumX : ∑ j ∈ Finset.univ.erase i, (if X j then ω₁ j else 0) =
          ∑ j ∈ Finset.univ.erase i, (if X j then ω₂ j else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
      have hsumX' : ∑ j ∈ Finset.univ.erase i, (if X' j then ω₁ j else 0) =
          ∑ j ∈ Finset.univ.erase i, (if X' j then ω₂ j else 0) :=
        Finset.sum_congr rfl fun j hj => by rw [hrest j (Finset.mem_erase.mp hj).1]
      have hsplit : ∀ ω : Fin b → ZMod M, ∀ Y : Fin b → Bool,
          dotMod M ω Y = (if Y i then ω i else 0) +
            ∑ j ∈ Finset.univ.erase i, if Y j then ω j else 0 := fun ω Y =>
        (Finset.add_sum_erase Finset.univ (fun j => if Y j then ω j else 0)
          (Finset.mem_univ i)).symm
      rw [hsplit ω₁ X, hsplit ω₁ X'] at h1
      rw [hsplit ω₂ X, hsplit ω₂ X'] at h2
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hsumX, hsumX'] at h1
        rcases hcases with ⟨hXi, hX'i⟩ | ⟨hXi, hX'i⟩
        · simp only [hXi, hX'i, ite_true, Bool.false_eq_true, ite_false, zero_add] at h1 h2
          exact add_right_cancel (h1.trans h2.symm)
        · simp only [hXi, hX'i, ite_true, Bool.false_eq_true, ite_false, zero_add] at h1 h2
          exact add_right_cancel (h1.symm.trans h2)
      · exact hrest j hj
    · intro f _
      let sX : ZMod M := ∑ j ∈ Finset.univ.erase i,
        if hj : j = i then 0 else if X j then f ⟨j, hj⟩ else 0
      let sX' : ZMod M := ∑ j ∈ Finset.univ.erase i,
        if hj : j = i then 0 else if X' j then f ⟨j, hj⟩ else 0
      let val : ZMod M := if X i then sX' - sX else sX - sX'
      let ω : Fin b → ZMod M := fun j => if hj : j = i then val else f ⟨j, hj⟩
      refine ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold dotMod
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have h1 : (∑ j ∈ Finset.univ.erase i, if X j then ω j else 0) = sX :=
          Finset.sum_congr rfl fun j hj => by
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [ω, hji]
        have h2 : (∑ j ∈ Finset.univ.erase i, if X' j then ω j else 0) = sX' :=
          Finset.sum_congr rfl fun j hj => by
            have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [ω, hji]
        rw [h1, h2]
        rcases hcases with ⟨hXi, hX'i⟩ | ⟨hXi, hX'i⟩
        · simp [ω, val, hXi, hX'i]
        · simp [ω, val, hXi, hX'i]
      · funext ⟨j, hj⟩
        simp [ω, hj]
  rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_unique]

/-- Exact second-moment identity for a fixed character `U`: summing `(∑_{X ∈ F_r} χ_U(X)) ^ 2` over
all weights `ω : Fin b → ZMod M` and all residues `r : ZMod M` equals
`M ^ (b - 1) * (M - 1) * 2 ^ b + M ^ (b - 1) * 2 ^ (2 * b) * [U = ∅]`. -/
private theorem sum_omega_sum_r_gram_sq {b M : ℕ} [NeZero M] (hb : 1 ≤ b) (U : Finset (Fin b)) :
    ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
      (∑ X ∈ fiber M ω r, chi ℤ U X) ^ 2 =
    (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b +
      if U = ∅ then (M : ℤ) ^ (b - 1) * ((2 : ℤ) ^ b) ^ 2 else 0 := by
  have hinner : ∀ ω : Fin b → ZMod M,
      ∑ r : ZMod M, (∑ X ∈ fiber M ω r, chi ℤ U X) ^ 2 =
        ∑ X : Fin b → Bool, ∑ X' : Fin b → Bool,
          if dotMod M ω X = dotMod M ω X' then chi ℤ U X * chi ℤ U X' else 0 := fun ω => by
    simp_rw [sq, fiber, Finset.sum_filter, Finset.sum_mul_sum, ite_mul, mul_ite,
      zero_mul, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X' _ => by
      simp only [ite_self, Finset.sum_ite_eq', Finset.mem_univ, ite_true, eq_comm]
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hMb : (M : ℤ) ^ b = (M : ℤ) ^ (b - 1) * (M : ℤ) := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have hpair : ∀ X : Fin b → Bool,
      ∑ ω : Fin b → ZMod M, ∑ X' : Fin b → Bool,
          (if dotMod M ω X = dotMod M ω X' then chi ℤ U X * chi ℤ U X' else 0) =
        (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) +
          (M : ℤ) ^ (b - 1) * (chi ℤ U X * ∑ X' : Fin b → Bool, chi ℤ U X') := fun X => by
    rw [Finset.sum_comm]
    have hsplit : ∀ X' : Fin b → Bool,
        ∑ ω : Fin b → ZMod M,
            (if dotMod M ω X = dotMod M ω X' then chi ℤ U X * chi ℤ U X' else 0) =
          (if X = X' then (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) else 0) +
            (M : ℤ) ^ (b - 1) * (chi ℤ U X * chi ℤ U X') := fun X' => by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      by_cases hXX' : X = X'
      · subst hXX'
        simp only [ite_true, Finset.filter_true, Finset.card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, Nat.cast_pow, chi_mul_self, mul_one, hMb]
        ring
      · rw [ite_eq_right fun h => (hXX' h).elim, zero_add]
        have hcard : (#{ω : Fin b → ZMod M | dotMod M ω X = dotMod M ω X'} : ℤ) =
            (M : ℤ) ^ (b - 1) := by exact_mod_cast card_filter_dotMod_eq hXX'
        rw [hcard]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ X, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm ((2 : ℤ) ^ b), ← Finset.mul_sum, ← Finset.sum_mul, sum_chi_int]
  split_ifs with hU
  · ring
  · simp

/-- Exact total squared deviation of `(G_r)_{I, I'}` from `a * [I = I']` summed over all weights
`ω : Fin b → ZMod M` and all residues `r : ZMod M`, when `M * a = 2 ^ b`. -/
theorem sum_gram_entry_dev_sq_eq {b d M a : ℕ} [NeZero M] (hMa : M * a = 2 ^ b)
    (I I' : {I : Finset (Fin b) // #I ≤ d}) :
    ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
      (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2 =
    (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨rfl, rfl⟩ := mul_eq_one.mp hMa
    have hII' : I = I' := Subtype.ext (Subsingleton.elim _ _)
    subst hII'
    have h1 : ∀ (ω : Fin 0 → ZMod 1) (r : ZMod 1), fiberGramMatrix ℤ ω r I I = 1 := fun ω r => by
      have hf : fiber 1 ω r = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
      simp [fiberGramMatrix_apply, hf, chi]
    simp [h1]
  set U := symmDiff I.val I'.val
  have hU_iff : U = ∅ ↔ I = I' := by
    rw [Subtype.ext_iff, ← bot_eq_empty, symmDiff_eq_bot]
  have hsum_r : ∀ ω : Fin b → ZMod M,
      ∑ r : ZMod M, fiberGramMatrix ℤ ω r I I' = if I = I' then (2 : ℤ) ^ b else 0 := fun ω => by
    simp_rw [fiberGramMatrix_apply]
    have hpart : ∑ r : ZMod M, ∑ X ∈ fiber M ω r, chi ℤ U X = ∑ X : Fin b → Bool, chi ℤ U X := by
      simpa only [fiber] using Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin b → Bool))) (t := (Finset.univ : Finset (ZMod M)))
        (g := dotMod M ω) (fun _ _ => Finset.mem_univ _) (fun X => chi ℤ U X)
    rw [hpart, sum_chi_int]
    simp only [hU_iff]
  have hexpand : ∀ ω : Fin b → ZMod M,
      ∑ r : ZMod M, (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2 =
        (∑ r : ZMod M, (fiberGramMatrix ℤ ω r I I') ^ 2) -
          if I = I' then (M : ℤ) * (a : ℤ) ^ 2 else 0 := fun ω => by
    by_cases hII' : I = I'
    · subst hII'
      have hsq : ∀ r : ZMod M, (fiberGramMatrix ℤ ω r I I - (a : ℤ)) ^ 2 =
          (fiberGramMatrix ℤ ω r I I) ^ 2 - 2 * (a : ℤ) * fiberGramMatrix ℤ ω r I I + (a : ℤ) ^ 2 :=
        fun r => by ring
      simp only [ite_true]
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_r,
        ite_true, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hMaZ : (M : ℤ) * (a : ℤ) = (2 : ℤ) ^ b := by exact_mod_cast hMa
      rw [← hMaZ]
      ring
    · simp [hII']
  simp_rw [hexpand, Finset.sum_sub_distrib, fiberGramMatrix_apply]
  rw [sum_omega_sum_r_gram_sq hb U, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
  simp only [hU_iff]
  by_cases hII' : I = I'
  · simp only [hII', ite_true]
    have hMaZ : (M : ℤ) * (a : ℤ) = (2 : ℤ) ^ b := by exact_mod_cast hMa
    have hMb : (M : ℤ) ^ b = (M : ℤ) ^ (b - 1) * (M : ℤ) := by
      rw [← pow_succ, Nat.sub_add_cancel hb]
    have hcancel : (M : ℤ) ^ (b - 1) * ((2 : ℤ) ^ b) ^ 2 =
        (M : ℤ) ^ b * ((M : ℤ) * (a : ℤ) ^ 2) := by
      rw [← hMaZ, hMb]
      ring
    linarith
  · simp [hII']

/-- Exact Frobenius-norm deviation summed over all weights `ω : Fin b → ZMod M` and residues
`r : ZMod M`. -/
theorem sum_gram_dev_sq_eq {b d M a : ℕ} [NeZero M] (hMa : M * a = 2 ^ b) :
    ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
      ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
        (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2 =
    (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b := by
  calc ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
        ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
          (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2
      = ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
          ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
            (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2 := by
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod M)))]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ _I : {I : Finset (Fin b) // #I ≤ d}, ∑ _I' : {I : Finset (Fin b) // #I ≤ d},
          (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b := by
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ =>
          sum_gram_entry_dev_sq_eq hMa I I'
    _ = (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b := by
        simp only [Finset.sum_const, Finset.card_univ, card_subtype_smallSubsets, nsmul_eq_mul]
        ring

/-- Key parameter inequality for `b ≥ 64`, `d = b / 64`, `M = 2 ^ (d + 1)`:
`H ^ 2 * M ^ 2 < 2 ^ b`. -/
private theorem card_smallSubsets_sq_mul_M_sq_lt {b : ℕ} (hb : 64 ≤ b) :
    #(smallSubsets b (b / 64)) ^ 2 * (2 ^ (b / 64 + 1)) ^ 2 < 2 ^ b := by
  have hH := card_smallSubsets_le_two_pow b
  calc #(smallSubsets b (b / 64)) ^ 2 * (2 ^ (b / 64 + 1)) ^ 2
      ≤ (2 ^ (3 * b / 8)) ^ 2 * (2 ^ (b / 64 + 1)) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hH 2)
    _ = 2 ^ (2 * (3 * b / 8) + 2 * (b / 64 + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm _ 2, mul_comm _ 2]
    _ < 2 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Shared integer inequality underlying both the real expectation form (Equation (32)) and the
pigeonhole existence of invertible-fiber weights. -/
private theorem sum_gram_dev_sq_int_lt {b d M a : ℕ} [NeZero M] (hb : 1 ≤ b)
    (hMa : M * a = 2 ^ b) (hlt : #(smallSubsets b d) ^ 2 * M ^ 2 < 2 ^ b) :
    (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b <
      (M : ℤ) ^ b * (a : ℤ) ^ 2 := by
  have hMaZ : (M : ℤ) * (a : ℤ) = (2 : ℤ) ^ b := by exact_mod_cast hMa
  have hMb : (M : ℤ) ^ b = (M : ℤ) ^ (b - 1) * (M : ℤ) := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have hltZ : (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ 2 < (2 : ℤ) ^ b := by
    exact_mod_cast hlt
  have hMpos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h1 : (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b ≤
      (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ b * (2 : ℤ) ^ b := by
    have hnn : 0 ≤ (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) := by positivity
    calc (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * ((M : ℤ) - 1) * (2 : ℤ) ^ b
        ≤ (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ (b - 1) * (M : ℤ) * (2 : ℤ) ^ b :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by omega) hnn) (by positivity)
      _ = (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ b * (2 : ℤ) ^ b := by rw [hMb]; ring
  have h2 : (#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ b * (2 : ℤ) ^ b <
      (M : ℤ) ^ b * (a : ℤ) ^ 2 := by
    have hmul :
        (M : ℤ) ^ 2 * ((#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ b * (2 : ℤ) ^ b) <
        (M : ℤ) ^ 2 * ((M : ℤ) ^ b * (a : ℤ) ^ 2) :=
      calc (M : ℤ) ^ 2 * ((#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ b * (2 : ℤ) ^ b)
          = (M : ℤ) ^ b * ((#(smallSubsets b d) : ℤ) ^ 2 * (M : ℤ) ^ 2 * (2 : ℤ) ^ b) := by ring
        _ < (M : ℤ) ^ b * ((2 : ℤ) ^ b * (2 : ℤ) ^ b) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hltZ (by positivity))
              (pow_pos hMpos b)
        _ = (M : ℤ) ^ 2 * ((M : ℤ) ^ b * (a : ℤ) ^ 2) := by rw [← hMaZ]; ring
    exact lt_of_mul_lt_mul_left hmul (pow_pos hMpos 2).le
  exact h1.trans_lt h2

/-- General expectation bound: whenever `M * a = 2 ^ b` and `H ^ 2 * M ^ 2 < 2 ^ b`, the uniform
average over `ω : Fin b → ZMod M` of `∑_r ‖G_r - a I‖_F ^ 2` is strictly less than `a ^ 2`. -/
private theorem avg_frobenius_dev_sq_lt_of_bound {b d M a : ℕ} [NeZero M] (hb : 1 ≤ b)
    (hMa : M * a = 2 ^ b) (hlt : #(smallSubsets b d) ^ 2 * M ^ 2 < 2 ^ b) :
    ((M : ℝ) ^ b)⁻¹ *
      ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
        ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
          (fiberGramMatrix ℝ ω r I I' - if I = I' then (a : ℝ) else 0) ^ 2 < (a : ℝ) ^ 2 := by
  have hsum_int := sum_gram_dev_sq_eq (b := b) (d := d) (M := M) (a := a) hMa
  have hsum_real :
      ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
        ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
          (fiberGramMatrix ℝ ω r I I' - if I = I' then (a : ℝ) else 0) ^ 2 =
      (#(smallSubsets b d) : ℝ) ^ 2 * (M : ℝ) ^ (b - 1) * ((M : ℝ) - 1) * (2 : ℝ) ^ b := by
    have hc := congrArg (Int.castRingHom ℝ) hsum_int
    have hmap : ∀ (ω : Fin b → ZMod M) (r : ZMod M) (I I' : {I : Finset (Fin b) // #I ≤ d}),
        ((fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0 : ℤ) : ℝ) =
        fiberGramMatrix ℝ ω r I I' - if I = I' then (a : ℝ) else 0 := fun ω r I I' => by
      rw [← map_fiberGramMatrix ℝ ω r, Matrix.map_apply]
      push_cast
      split_ifs <;> simp
    simp only [map_sum, map_pow, map_mul, map_sub, Int.coe_castRingHom, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun I' _ => ?_
    rw [← hmap ω r I I']
    push_cast
    rfl
  rw [hsum_real]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  rw [inv_mul_lt_iff₀ (pow_pos hMpos b)]
  exact_mod_cast sum_gram_dev_sq_int_lt hb hMa hlt

/-- **Lemma 17 (Equation (32), real expectation form)**: for `b ≥ 64`, `d = fiberDeg b`,
`M = fiberMod b`, and `a = 2 ^ (b - (d + 1))`, the uniform expectation over `ω : Fin b → ZMod M`
of `∑_r ‖G_r - a I‖_F ^ 2` is strictly less than `a ^ 2`.
(While the strict inequality already holds for `2 ≤ b` with `fiberDeg b = 0` below `64`, the
paper's `64 ≤ b` threshold is retained here to match the `fiberDeg b ≥ 1` regime of Lemma 17.) -/
theorem avg_frobenius_dev_sq_lt {b : ℕ} (hb : 64 ≤ b) :
    let a : ℕ := 2 ^ (b - (fiberDeg b + 1))
    ((fiberMod b : ℝ) ^ b)⁻¹ *
      ∑ ω : Fin b → ZMod (fiberMod b), ∑ r : ZMod (fiberMod b),
        ∑ I : {I : Finset (Fin b) // #I ≤ fiberDeg b},
          ∑ I' : {I : Finset (Fin b) // #I ≤ fiberDeg b},
            (fiberGramMatrix ℝ ω r I I' - if I = I' then (a : ℝ) else 0) ^ 2 < (a : ℝ) ^ 2 := by
  intro a
  have hMa : fiberMod b * a = 2 ^ b := by
    unfold fiberMod
    dsimp only [a]
    rw [← pow_add, Nat.add_sub_of_le (by rw [fiberDeg_eq]; omega)]
  have hlt : #(smallSubsets b (fiberDeg b)) ^ 2 * (fiberMod b) ^ 2 < 2 ^ b := by
    simpa only [fiberMod, fiberDeg_eq] using card_smallSubsets_sq_mul_M_sq_lt hb
  exact avg_frobenius_dev_sq_lt_of_bound (by omega) hMa hlt

/-- Frobenius norm dominates the `ℓ₂` operator norm over `ℚ`: if `‖G - a I‖_F ^ 2 < a ^ 2`,
then `G.det ≠ 0`. -/
theorem det_ne_zero_of_frobenius_dev_sq_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) (a : ℕ)
    (hdev : ∑ i : ι, ∑ j : ι, (G i j - if i = j then (a : ℤ) else 0) ^ 2 < (a : ℤ) ^ 2) :
    G.det ≠ 0 := by
  intro hdet0
  have hdetQ : (G.map (Int.castRingHom ℚ)).det = 0 := by
    have h := (Int.castRingHom ℚ).map_det G
    rw [hdet0, map_zero] at h
    exact h.symm
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hv_sq_pos : (0 : ℚ) < ∑ j : ι, (v j) ^ 2 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, v j₀ ≠ 0 := Function.ne_iff.mp hv_ne
    refine Finset.sum_pos' (fun j _ => sq_nonneg (v j))
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  let D : Matrix ι ι ℚ := fun i j => (G i j : ℚ) - if i = j then (a : ℚ) else 0
  have hDv : ∀ i : ι, (D *ᵥ v) i = -(a : ℚ) * v i := fun i => by
    have hGi : ((G.map (Int.castRingHom ℚ)) *ᵥ v) i = 0 := congrFun hv_mul i
    simp only [Matrix.mulVec, dotProduct, D, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hGi ⊢
    simp only [Matrix.map_apply, Int.coe_castRingHom] at hGi
    linarith
  have hcs : ∀ i : ι, (a : ℚ) ^ 2 * (v i) ^ 2 ≤ (∑ j : ι, (D i j) ^ 2) * (∑ j : ι, (v j) ^ 2) :=
    fun i => by
      have h1 : (a : ℚ) ^ 2 * (v i) ^ 2 = (∑ j : ι, D i j * v j) ^ 2 := by
        have := hDv i
        simp only [Matrix.mulVec, dotProduct] at this
        rw [this]
        ring
      rw [h1]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => D i j) v
  have hsum_le : (a : ℚ) ^ 2 * (∑ i : ι, (v i) ^ 2) ≤
      (∑ i : ι, ∑ j : ι, (D i j) ^ 2) * (∑ j : ι, (v j) ^ 2) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hcs i
  have ha_le : (a : ℚ) ^ 2 ≤ ∑ i : ι, ∑ j : ι, (D i j) ^ 2 :=
    le_of_mul_le_mul_right hsum_le hv_sq_pos
  have hdevQ : ∑ i : ι, ∑ j : ι, (D i j) ^ 2 < (a : ℚ) ^ 2 := by
    have hcast : ((∑ i : ι, ∑ j : ι, (G i j - if i = j then (a : ℤ) else 0) ^ 2 : ℤ) : ℚ) <
        (((a : ℤ) ^ 2 : ℤ) : ℚ) := by exact_mod_cast hdev
    convert hcast using 1
    · simp only [D, Int.cast_sum, Int.cast_pow, Int.cast_sub]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · norm_cast
  linarith

/-- General existence of invertible-fiber `ZMod M` weights whenever `M * a = 2 ^ b` and
`H ^ 2 * M ^ 2 < 2 ^ b`. -/
private theorem exists_zmodWeights_det_ne_zero_of_bound {b d M a : ℕ} [NeZero M] (hb : 1 ≤ b)
    (hMa : M * a = 2 ^ b) (hlt : #(smallSubsets b d) ^ 2 * M ^ 2 < 2 ^ b) :
    ∃ ω : Fin b → ZMod M,
      ∀ r : ZMod M, (fiberGramMatrix ℤ ω r (d := d)).det ≠ 0 := by
  have hsum_eq := sum_gram_dev_sq_eq (b := b) (d := d) (M := M) (a := a) hMa
  have hlt_dev := sum_gram_dev_sq_int_lt hb hMa hlt
  let F : (Fin b → ZMod M) → ℤ := fun ω =>
    ∑ r : ZMod M, ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
      (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2
  have hsum_lt : ∑ ω : Fin b → ZMod M, F ω < ∑ _ω : Fin b → ZMod M, (a : ℤ) ^ 2 := by
    change ∑ ω : Fin b → ZMod M, ∑ r : ZMod M,
        ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
          (fiberGramMatrix ℤ ω r I I' - if I = I' then (a : ℤ) else 0) ^ 2 < _
    rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    exact hlt_dev
  have hex : ∃ ωZ : Fin b → ZMod M, F ωZ < (a : ℤ) ^ 2 := by
    by_contra hall
    push Not at hall
    exact not_le_of_gt hsum_lt (Finset.sum_le_sum fun ω _ => hall ω)
  obtain ⟨ωZ, hωZ⟩ := hex
  refine ⟨ωZ, fun r => ?_⟩
  have hr_le :
      ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
        (fiberGramMatrix ℤ ωZ r I I' - if I = I' then (a : ℤ) else 0) ^ 2 ≤ F ωZ := by
    refine Finset.single_le_sum (f := fun r' : ZMod M =>
      ∑ I : {I : Finset (Fin b) // #I ≤ d}, ∑ I' : {I : Finset (Fin b) // #I ≤ d},
        (fiberGramMatrix ℤ ωZ r' I I' - if I = I' then (a : ℤ) else 0) ^ 2)
      ?_ (Finset.mem_univ r)
    intro r' _
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact det_ne_zero_of_frobenius_dev_sq_lt (fiberGramMatrix ℤ ωZ r) a (hr_le.trans_lt hωZ)

/-- **Lemma 17 (existence of invertible-fiber weights)**: for `b ≥ 64`, `d = fiberDeg b`,
`M = fiberMod b`, there exists a weight vector `ω : Fin b → Fin M` such that the fiber Gram
matrix `G_r` is invertible (`det ≠ 0`) for every residue `r : ZMod M`.
(Invertible-fiber weights already exist for `1 ≤ b` where `fiberDeg b = 0` gives `1 × 1`
nonempty fibers; the `64 ≤ b` threshold matches the paper's `fiberDeg b ≥ 1` regime of Lemma 17
and Proposition 16.) -/
theorem exists_weights_fiberGramMatrix_det_ne_zero {b : ℕ} (hb : 64 ≤ b) :
    ∃ ω : Fin b → Fin (fiberMod b),
      ∀ r : ZMod (fiberMod b),
        (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r (d := fiberDeg b)).det ≠
          0 := by
  let a : ℕ := 2 ^ (b - (fiberDeg b + 1))
  have hMa : fiberMod b * a = 2 ^ b := by
    unfold fiberMod
    dsimp only [a]
    rw [← pow_add, Nat.add_sub_of_le (by rw [fiberDeg_eq]; omega)]
  have hlt : #(smallSubsets b (fiberDeg b)) ^ 2 * (fiberMod b) ^ 2 < 2 ^ b := by
    simpa only [fiberMod, fiberDeg_eq] using card_smallSubsets_sq_mul_M_sq_lt hb
  obtain ⟨ωZ, hωZ⟩ := exists_zmodWeights_det_ne_zero_of_bound (by omega) hMa hlt
  refine ⟨fun i => ⟨(ωZ i).val, ZMod.val_lt (ωZ i)⟩, fun r => ?_⟩
  have hcast : (fun i : Fin b => ((ωZ i).val : ZMod (fiberMod b))) = ωZ :=
    funext fun i => ZMod.natCast_zmod_val (ωZ i)
  simpa only [hcast] using hωZ r

/-! ### Hadamard determinant bound (Equation (30)) -/

/-- Entrywise bound `‖(G_r)_{I, I'}‖ ≤ 2 ^ b` over `ℝ`. -/
theorem norm_fiberGramMatrix_le {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (I I' : {I : Finset (Fin b) // #I ≤ d}) :
    ‖fiberGramMatrix ℝ ω r I I'‖ ≤ (2 : ℝ) ^ b := by
  rw [fiberGramMatrix_apply, Real.norm_eq_abs]
  calc |∑ X ∈ fiber M ω r, chi ℝ (symmDiff I.val I'.val) X|
      ≤ ∑ X ∈ fiber M ω r, |chi ℝ (symmDiff I.val I'.val) X| := Finset.abs_sum_le_sum_abs _ _
    _ = (#(fiber M ω r) : ℝ) := by simp
    _ ≤ ((2 ^ b : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_le_univ (fiber M ω r)).trans_eq (by simp)
    _ = (2 : ℝ) ^ b := by norm_num

/-- Per-fiber Hadamard determinant bound: `|(det G_r)| ≤ 2 ^ (2 * b * H)`. -/
theorem natAbs_det_fiberGramMatrix_le {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M) :
    (fiberGramMatrix ℤ ω r (d := d)).det.natAbs ≤ 2 ^ (2 * b * #(smallSubsets b d)) := by
  have hhad := Matrix.norm_det_sq_le_card_pow_mul_of_norm_le
    (fiberGramMatrix ℝ ω r (d := d)) (C := (2 : ℝ) ^ b) (norm_fiberGramMatrix_le ω r)
  rw [card_subtype_smallSubsets, ← det_fiberGramMatrix_cast ℝ ω r, Real.norm_eq_abs] at hhad
  have hHle : #(smallSubsets b d) ≤ 2 ^ b := by
    calc #(smallSubsets b d) ≤ #(Finset.univ : Finset (Finset (Fin b))) := Finset.card_le_univ _
      _ = 2 ^ b := by simp
  have hHleR : (#(smallSubsets b d) : ℝ) ≤ (2 : ℝ) ^ (2 * b) := by
    have : #(smallSubsets b d) ≤ 2 ^ (2 * b) :=
      hHle.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast this
  have hsq : (|(fiberGramMatrix ℤ ω r (d := d)).det| : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ (2 * b * #(smallSubsets b d))) ^ 2 := by
    calc (|(fiberGramMatrix ℤ ω r (d := d)).det| : ℝ) ^ 2
        ≤ (#(smallSubsets b d) : ℝ) ^ #(smallSubsets b d) *
            ((2 : ℝ) ^ b) ^ (2 * #(smallSubsets b d)) := hhad
      _ ≤ ((2 : ℝ) ^ (2 * b)) ^ #(smallSubsets b d) *
            ((2 : ℝ) ^ b) ^ (2 * #(smallSubsets b d)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hHleR _) (by positivity)
      _ = ((2 : ℝ) ^ (2 * b * #(smallSubsets b d))) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul,
            show 2 * b * #(smallSubsets b d) + b * (2 * #(smallSubsets b d)) =
              2 * b * #(smallSubsets b d) * 2 by ring]
  have habs : (|(fiberGramMatrix ℤ ω r (d := d)).det| : ℝ) ≤
      (2 : ℝ) ^ (2 * b * #(smallSubsets b d)) :=
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hnatAbs_cast : ((fiberGramMatrix ℤ ω r (d := d)).det.natAbs : ℝ) =
      |((fiberGramMatrix ℤ ω r (d := d)).det : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hnat : ((fiberGramMatrix ℤ ω r (d := d)).det.natAbs : ℝ) ≤
      ((2 ^ (2 * b * #(smallSubsets b d)) : ℕ) : ℝ) := by
    rw [hnatAbs_cast]
    simpa using habs
  exact_mod_cast hnat

/-- Elementary helper: `2 * b ≤ 2 ^ (b / 2)` for all `b ≥ 10`. -/
private theorem two_mul_le_two_pow_half {b : ℕ} (hb : 10 ≤ b) : 2 * b ≤ 2 ^ (b / 2) := by
  have haux : ∀ k : ℕ, 5 ≤ k → 4 * k + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk5 : 5 ≤ k
      · have h1 := ih hk5
        have h2 : 4 ≤ 2 ^ k := by
          have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [pow_succ]
        omega
      · have hk4 : k = 4 := by omega
        subst hk4
        norm_num
  exact (by omega : 2 * b ≤ 4 * (b / 2) + 2).trans (haux (b / 2) (by omega))

/-- When `d = 0`, the fiber Gram matrix is `1 × 1` with determinant `#(fiber M ω r)`. -/
private theorem det_fiberGramMatrix_of_deg_zero {b d M : ℕ} (hd : d = 0)
    (ω : Fin b → ZMod M) (r : ZMod M) :
    (fiberGramMatrix ℤ ω r (d := d)).det = (#(fiber M ω r) : ℤ) := by
  subst hd
  let _ : Unique {I : Finset (Fin b) // #I ≤ 0} :=
    { default := ⟨∅, by simp⟩
      uniq := fun ⟨I, hI⟩ => Subtype.ext (Finset.card_eq_zero.mp (Nat.le_zero.mp hI)) }
  rw [Matrix.det_unique, fiberGramMatrix_apply]
  simp

/-- **Equation (30) (integer product form)**: for every `b : ℕ`, `d = fiberDeg b`, `M = fiberMod b`,
and any weight vector `ω : Fin b → ZMod M`, `∏ r : ZMod M, |(det G_r)| ≤ 2 ^ (2 ^ b)`. -/
theorem prod_natAbs_det_fiberGramMatrix_le {b : ℕ}
    (ω : Fin b → ZMod (fiberMod b)) :
    ∏ r : ZMod (fiberMod b),
      (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs ≤ 2 ^ (2 ^ b) := by
  by_cases hb : 64 ≤ b
  · have hprod :
        ∏ r : ZMod (fiberMod b), (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs ≤
          2 ^ (2 * b * fiberMod b * #(smallSubsets b (fiberDeg b))) := by
      calc ∏ r : ZMod (fiberMod b), (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs
          ≤ ∏ _r : ZMod (fiberMod b), 2 ^ (2 * b * #(smallSubsets b (fiberDeg b))) :=
            Finset.prod_le_prod (fun r _ => natAbs_det_fiberGramMatrix_le ω r)
        _ = (2 ^ (2 * b * #(smallSubsets b (fiberDeg b)))) ^ (fiberMod b) := by
            rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        _ = 2 ^ (2 * b * fiberMod b * #(smallSubsets b (fiberDeg b))) := by
            rw [← pow_mul, show 2 * b * #(smallSubsets b (fiberDeg b)) * fiberMod b =
              2 * b * fiberMod b * #(smallSubsets b (fiberDeg b)) by ring]
    have hexp : 2 * b * fiberMod b * #(smallSubsets b (fiberDeg b)) ≤ 2 ^ b := by
      have h2b : 2 * b ≤ 2 ^ (b / 2) := two_mul_le_two_pow_half (by omega)
      have hH : #(smallSubsets b (fiberDeg b)) ≤ 2 ^ (3 * b / 8) :=
        card_smallSubsets_le_two_pow b
      calc 2 * b * fiberMod b * #(smallSubsets b (fiberDeg b))
          ≤ 2 ^ (b / 2) * 2 ^ (fiberDeg b + 1) * 2 ^ (3 * b / 8) := by
            unfold fiberMod
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h2b) hH
        _ = 2 ^ (b / 2 + (fiberDeg b + 1) + 3 * b / 8) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by rw [fiberDeg_eq]; omega)
    exact hprod.trans (Nat.pow_le_pow_right (by decide) hexp)
  · have hd0 : fiberDeg b = 0 := Nat.div_eq_of_lt (by omega)
    have hM2 : fiberMod b = 2 := by simp [fiberMod, hd0]
    have hdet : ∀ r : ZMod (fiberMod b),
        (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs = #(fiber (fiberMod b) ω r) :=
      fun r => by rw [det_fiberGramMatrix_of_deg_zero hd0 ω r, Int.natAbs_natCast]
    simp_rw [hdet]
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have hempty : #(fiber (fiberMod 0) ω 1) = 0 := by
        rw [Finset.card_eq_zero, fiber, Finset.filter_eq_empty_iff]
        intro X _
        have hdot : dotMod (fiberMod 0) ω X = 0 := by simp [dotMod]
        rw [hdot]
        exact (by decide : (0 : ZMod (fiberMod 0)) ≠ 1)
      rw [Finset.prod_eq_zero (Finset.mem_univ (1 : ZMod (fiberMod 0))) hempty]
      exact Nat.zero_le _
    · have h2b : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          have h2 : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
          rw [pow_succ]; omega
      calc ∏ r : ZMod (fiberMod b), #(fiber (fiberMod b) ω r)
          ≤ ∏ _r : ZMod (fiberMod b), 2 ^ b := Finset.prod_le_prod fun r _ =>
            (Finset.card_le_univ _).trans_eq (by simp)
        _ = (2 ^ b) ^ fiberMod b := by rw [Finset.prod_const, Finset.card_univ, ZMod.card]
        _ = 2 ^ (2 * b) := by rw [hM2, ← pow_mul, mul_comm]
        _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by decide) (h2b b hbpos)

/-- **Equation (30) (base-2 logarithm sum form)**: for every `b : ℕ`, `d = fiberDeg b`,
`M = fiberMod b`, and any weight vector `ω : Fin b → ZMod M` with all fiber Gram matrices
invertible, `∑ r : ZMod M, Real.logb 2 |(det G_r : ℝ)| ≤ (2 : ℝ) ^ b`. -/
theorem sum_logb_abs_det_fiberGramMatrix_le {b : ℕ}
    (ω : Fin b → ZMod (fiberMod b))
    (hinv : ∀ r : ZMod (fiberMod b), (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det ≠ 0) :
    ∑ r : ZMod (fiberMod b),
      Real.logb 2 |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| ≤ (2 : ℝ) ^ b := by
  have hne : ∀ r : ZMod (fiberMod b),
      |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| ≠ 0 := fun r =>
    abs_ne_zero.mpr (Int.cast_ne_zero.mpr (hinv r))
  have hsum :
      ∑ r : ZMod (fiberMod b), Real.logb 2 |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| =
        Real.logb 2 (∏ r : ZMod (fiberMod b),
          |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)|) := by
    simp only [Real.logb, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Real.log_prod fun r _ => hne r]
  rw [hsum]
  have hprod_le :
      ∏ r : ZMod (fiberMod b), |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| ≤
        (2 : ℝ) ^ (2 ^ b) := by
    have hnat : ((∏ r : ZMod (fiberMod b),
        (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs : ℕ) : ℝ) ≤
        ((2 ^ (2 ^ b) : ℕ) : ℝ) := by
      exact_mod_cast prod_natAbs_det_fiberGramMatrix_le ω
    have hlhs : ((∏ r : ZMod (fiberMod b),
        (fiberGramMatrix ℤ ω r (d := fiberDeg b)).det.natAbs : ℕ) : ℝ) =
        ∏ r : ZMod (fiberMod b), |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [hlhs] at hnat
    simpa using hnat
  have hprod_pos :
      0 < ∏ r : ZMod (fiberMod b), |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)| :=
    Finset.prod_pos fun r _ => abs_pos.mpr (Int.cast_ne_zero.mpr (hinv r))
  calc Real.logb 2 (∏ r : ZMod (fiberMod b),
        |((fiberGramMatrix ℤ ω r (d := fiberDeg b)).det : ℝ)|)
      ≤ Real.logb 2 ((2 : ℝ) ^ (2 ^ b)) :=
        Real.logb_le_logb_of_le (by norm_num) hprod_pos hprod_le
    _ = (2 : ℝ) ^ b := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_pow,
          Nat.cast_ofNat]

end FiberGram

/-! ### Step 2: Signed measure on every fiber (Equations (33)–(34)) -/

section SignedMeasure

/-- Indicator vector `e_∅` on `{I : Finset (Fin b) // #I ≤ d}`. -/
private def emptyIndicator (R : Type*) [Zero R] [One R] (b d : ℕ) :
    {I : Finset (Fin b) // #I ≤ d} → R :=
  fun I => if I.val = ∅ then 1 else 0

/-- The rational signed measure `σ_r = V_rᵀ * G_r⁻¹ * e_∅` supported on `fiber M ω r`
(Section 4.2, p. 24). -/
noncomputable def fiberSignedMeasure {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (X : Fin b → Bool) : ℚ :=
  if hX : X ∈ fiber M ω r then
    ((fiberCharMatrix ℚ ω r (d := d))ᵀ *ᵥ
      ((fiberGramMatrix ℚ ω r (d := d))⁻¹ *ᵥ
        fun I : {I : Finset (Fin b) // #I ≤ d} => if I.val = ∅ then (1 : ℚ) else 0)) ⟨X, hX⟩
  else 0

/-- `fiberSignedMeasure ω r` is supported inside `fiber M ω r`. -/
@[scoped grind =] theorem fiberSignedMeasure_eq_zero_of_notMem {b d M : ℕ} (ω : Fin b → ZMod M)
    (r : ZMod M) {X : Fin b → Bool} (hX : X ∉ fiber M ω r) :
    fiberSignedMeasure (d := d) ω r X = 0 :=
  dite_eq_right fun h => (hX h).elim

/-- **Equation (33)**: on any fiber with invertible Gram matrix `G_r`, `σ_r` matches the uniform
cube expectation on every character `χ_I` of degree `#I ≤ d`. -/
theorem sum_fiberSignedMeasure_mul_chi {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (hdet : (fiberGramMatrix ℤ ω r (d := d)).det ≠ 0) {I : Finset (Fin b)} (hI : #I ≤ d) :
    ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * chi ℚ I X =
      if I = ∅ then 1 else 0 := by
  have hdetQ : (fiberGramMatrix ℚ ω r (d := d)).det ≠ 0 := by
    rw [← det_fiberGramMatrix_cast ℚ ω r]
    exact Int.cast_ne_zero.mpr hdet
  have hunit : IsUnit (fiberGramMatrix ℚ ω r (d := d)).det := isUnit_iff_ne_zero.mpr hdetQ
  have hmul : fiberGramMatrix ℚ ω r (d := d) * (fiberGramMatrix ℚ ω r (d := d))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hunit
  have hsum_fib :
      ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * chi ℚ I X =
      ∑ X : {X : Fin b → Bool // X ∈ fiber M ω r},
        fiberCharMatrix ℚ ω r (d := d) ⟨I, hI⟩ X *
          ((fiberCharMatrix ℚ ω r (d := d))ᵀ *ᵥ
            ((fiberGramMatrix ℚ ω r (d := d))⁻¹ *ᵥ emptyIndicator ℚ b d)) X := by
    rw [← Finset.sum_subset (Finset.subset_univ (fiber M ω r))
      (fun X _ hX => by rw [fiberSignedMeasure_eq_zero_of_notMem ω r hX, zero_mul])]
    rw [← Finset.sum_coe_sort (fiber M ω r)]
    refine Finset.sum_congr rfl fun X _ => ?_
    simp only [fiberSignedMeasure, X.property, dite_true, fiberCharMatrix, mul_comm]
    rfl
  rw [hsum_fib]
  have hmv :
      ∑ X : {X : Fin b → Bool // X ∈ fiber M ω r},
        fiberCharMatrix ℚ ω r (d := d) ⟨I, hI⟩ X *
          ((fiberCharMatrix ℚ ω r (d := d))ᵀ *ᵥ
            ((fiberGramMatrix ℚ ω r (d := d))⁻¹ *ᵥ emptyIndicator ℚ b d)) X =
      ((fiberGramMatrix ℚ ω r (d := d) * (fiberGramMatrix ℚ ω r (d := d))⁻¹) *ᵥ
        emptyIndicator ℚ b d) ⟨I, hI⟩ := by
    change (fiberCharMatrix ℚ ω r (d := d) *ᵥ
      ((fiberCharMatrix ℚ ω r (d := d))ᵀ *ᵥ
        ((fiberGramMatrix ℚ ω r (d := d))⁻¹ *ᵥ emptyIndicator ℚ b d))) ⟨I, hI⟩ = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rfl
  rw [hmv, hmul, Matrix.one_mulVec]
  rfl

/-- **Equation (34)**: on any fiber with invertible Gram matrix `G_r`, `σ_r` agrees with the
uniform distribution on `{0, 1} ^ b` for every polynomial in
`Cslib.BitString.lowDegree ℚ (Fin b) d`. -/
theorem sum_fiberSignedMeasure_mul_eq_avg {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (hdet : (fiberGramMatrix ℤ ω r (d := d)).det ≠ 0) {P : (Fin b → Bool) → ℚ}
    (hP : P ∈ lowDegree ℚ (Fin b) d) :
    ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * P X =
      (2 : ℚ) ^ (-(b : ℤ)) * ∑ X : Fin b → Bool, P X := by
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero (by norm_num)
  have hPspan : P ∈ signSpan ℚ (Fin b) d := (lowDegree_eq_signSpan (F := ℚ) (ι := Fin b) d) ▸ hP
  let L : ((Fin b → Bool) → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f =>
        (∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * f X) -
          (2 : ℚ) ^ (-(b : ℤ)) * ∑ X : Fin b → Bool, f X
      map_add' := fun f g => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c f => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * (c * f X) =
            c * ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * f X := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => by ring
        have h2 : ∑ X : Fin b → Bool, c * f X = c * ∑ X : Fin b → Bool, f X :=
          (Finset.mul_sum _ _ _).symm
        rw [h1, h2]
        ring }
  have hker : signSpan ℚ (Fin b) d ≤ LinearMap.ker L := by
    rw [signSpan, Submodule.span_le]
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X * chi ℚ I X) -
        (2 : ℚ) ^ (-(b : ℤ)) * ∑ X : Fin b → Bool, chi ℚ I X = 0
    rw [sum_fiberSignedMeasure_mul_chi ω r hdet hI, sum_chi_rat]
    by_cases hI0 : I = ∅
    · subst hI0
      simp [zpow_neg, zpow_natCast]
    · simp [hI0]
  have hLP : L P = 0 := LinearMap.mem_ker.mp (hker hPspan)
  exact sub_eq_zero.mp hLP

/-- Total mass of `fiberSignedMeasure ω r` is `1` whenever `G_r` is invertible. -/
theorem sum_fiberSignedMeasure {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (hdet : (fiberGramMatrix ℤ ω r (d := d)).det ≠ 0) :
    ∑ X : Fin b → Bool, fiberSignedMeasure (d := d) ω r X = 1 := by
  have h := sum_fiberSignedMeasure_mul_chi ω r hdet (I := ∅) (by simp)
  simpa using h

/-- Cramer/adjugate integrality: every weight `σ_r(X)` equals `k / det G_r` for some `k : ℤ`. -/
theorem exists_int_fiberSignedMeasure_eq_div_det {b d M : ℕ} (ω : Fin b → ZMod M) (r : ZMod M)
    (X : Fin b → Bool) :
    ∃ k : ℤ, fiberSignedMeasure (d := d) ω r X =
      (k : ℚ) / ((fiberGramMatrix ℤ ω r (d := d)).det : ℚ) := by
  by_cases hX : X ∈ fiber M ω r
  · refine ⟨((fiberCharMatrix ℤ ω r (d := d))ᵀ *ᵥ
      ((fiberGramMatrix ℤ ω r (d := d)).adjugate *ᵥ emptyIndicator ℤ b d)) ⟨X, hX⟩, ?_⟩
    simp only [fiberSignedMeasure, hX, dite_true, Matrix.inv_def, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', div_eq_inv_mul]
    rw [← det_fiberGramMatrix_cast ℚ ω r]
    congr 1
    have hmap_e : (fun I : {I : Finset (Fin b) // #I ≤ d} =>
        ((emptyIndicator ℤ b d I : ℤ) : ℚ)) = emptyIndicator ℚ b d := by
      funext I
      unfold emptyIndicator
      split_ifs <;> simp
    have hmap_adj : (fiberGramMatrix ℤ ω r (d := d)).adjugate.map (Int.castRingHom ℚ) =
        (fiberGramMatrix ℚ ω r (d := d)).adjugate := by
      rw [← map_fiberGramMatrix ℚ ω r]
      exact (Int.castRingHom ℚ).map_adjugate (fiberGramMatrix ℤ ω r (d := d))
    have hmap_V : (fiberCharMatrix ℤ ω r (d := d))ᵀ.map (Int.castRingHom ℚ) =
        (fiberCharMatrix ℚ ω r (d := d))ᵀ := by
      ext x I
      exact congrFun (congrFun (map_fiberCharMatrix ℚ ω r) I) x
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h1 : (((fiberCharMatrix ℤ ω r (d := d))ᵀ ⟨X, hX⟩ I : ℤ) : ℚ) =
        (fiberCharMatrix ℚ ω r (d := d))ᵀ ⟨X, hX⟩ I := by
      simpa using congrFun (congrFun hmap_V ⟨X, hX⟩) I
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun I' _ => ?_
    have h2 : (((fiberGramMatrix ℤ ω r (d := d)).adjugate I I' : ℤ) : ℚ) =
        (fiberGramMatrix ℚ ω r (d := d)).adjugate I I' := by
      simpa using congrFun (congrFun hmap_adj I) I'
    rw [h2, congrFun hmap_e I']
    rfl
  · exact ⟨0, by rw [fiberSignedMeasure_eq_zero_of_notMem ω r hX, Int.cast_zero, zero_div]⟩

end SignedMeasure

section Witnesses

-- Non-vacuous witnesses at `b = 64` (`fiberDeg 64 = 1`, `fiberMod 64 = 4`) exercising
-- Equations (30)–(34), Lemma 17, Cramer integrality, and all `scoped grind` tags.
private example :
    (#(smallSubsets 64 (fiberDeg 64)) : ℝ) ≤ 4 ^ (fiberDeg 64) * (5 / 4 : ℝ) ^ 64 ∧
      #(smallSubsets 64 (fiberDeg 64)) ≤ 2 ^ (3 * 64 / 8) ∧
      ((fiberMod 64 : ℝ) ^ 64)⁻¹ *
        ∑ ω : Fin 64 → ZMod (fiberMod 64), ∑ r : ZMod (fiberMod 64),
          ∑ I : {I : Finset (Fin 64) // #I ≤ fiberDeg 64},
            ∑ I' : {I : Finset (Fin 64) // #I ≤ fiberDeg 64},
              (fiberGramMatrix ℝ ω r I I' -
                if I = I' then ((2 ^ (64 - (fiberDeg 64 + 1)) : ℕ) : ℝ) else 0) ^ 2 <
        ((2 ^ (64 - (fiberDeg 64 + 1)) : ℕ) : ℝ) ^ 2 ∧
      ∃ ω : Fin 64 → Fin (fiberMod 64),
        (∀ r : ZMod (fiberMod 64),
          (fiberGramMatrix ℤ (fun i => ((ω i).val : ZMod (fiberMod 64))) r
            (d := fiberDeg 64)).det ≠ 0) ∧
        (∏ r : ZMod (fiberMod 64),
          (fiberGramMatrix ℤ (fun i => ((ω i).val : ZMod (fiberMod 64))) r
            (d := fiberDeg 64)).det.natAbs ≤ 2 ^ (2 ^ 64)) ∧
        (∑ r : ZMod (fiberMod 64),
          Real.logb 2 |((fiberGramMatrix ℤ (fun i => ((ω i).val : ZMod (fiberMod 64))) r
            (d := fiberDeg 64)).det : ℝ)| ≤ (2 : ℝ) ^ 64) ∧
        (∑ X : Fin 64 → Bool,
          fiberSignedMeasure (d := fiberDeg 64) (fun i => ((ω i).val : ZMod (fiberMod 64))) 0 X =
          1) ∧
        (∀ P ∈ lowDegree ℚ (Fin 64) (fiberDeg 64),
          ∑ X : Fin 64 → Bool,
            fiberSignedMeasure (d := fiberDeg 64) (fun i => ((ω i).val : ZMod (fiberMod 64))) 0 X *
              P X =
          (2 : ℚ) ^ (-(64 : ℤ)) * ∑ X : Fin 64 → Bool, P X) := by
  have hb : 64 ≤ 64 := le_rfl
  obtain ⟨ω, hdet⟩ := exists_weights_fiberGramMatrix_det_ne_zero hb
  let ωZ : Fin 64 → ZMod (fiberMod 64) := fun i => ((ω i).val : ZMod (fiberMod 64))
  refine ⟨card_smallSubsets_le_real 64 (fiberDeg 64),
    card_smallSubsets_le_two_pow 64, avg_frobenius_dev_sq_lt hb, ω, hdet,
    prod_natAbs_det_fiberGramMatrix_le ωZ, sum_logb_abs_det_fiberGramMatrix_le ωZ hdet,
    sum_fiberSignedMeasure ωZ 0 (hdet 0),
    fun P hP => sum_fiberSignedMeasure_mul_eq_avg ωZ 0 (hdet 0) hP⟩

-- Boundary witnesses for `b < 64` (`b = 0` and `b = 1`) where `card_smallSubsets_le_two_pow` and
-- `prod_natAbs_det_fiberGramMatrix_le` hold unconditionally without `64 ≤ b`.
private example (ω₀ : Fin 0 → ZMod (fiberMod 0)) (ω₁ : Fin 1 → ZMod (fiberMod 1)) :
    #(smallSubsets 0 (0 / 64)) ≤ 2 ^ (3 * 0 / 8) ∧
      #(smallSubsets 1 (1 / 64)) ≤ 2 ^ (3 * 1 / 8) ∧
      (∏ r : ZMod (fiberMod 0),
        (fiberGramMatrix ℤ ω₀ r (d := fiberDeg 0)).det.natAbs ≤ 2 ^ (2 ^ 0)) ∧
      (∏ r : ZMod (fiberMod 1),
        (fiberGramMatrix ℤ ω₁ r (d := fiberDeg 1)).det.natAbs ≤ 2 ^ (2 ^ 1)) :=
  ⟨card_smallSubsets_le_two_pow 0, card_smallSubsets_le_two_pow 1,
    prod_natAbs_det_fiberGramMatrix_le ω₀, prod_natAbs_det_fiberGramMatrix_le ω₁⟩

private example (I : Finset (Fin 64)) (ω : Fin 64 → ZMod 4) (r : ZMod 4) (X : Fin 64 → Bool)
    (hX : X ∉ fiber 4 ω r) :
    fiberDeg 64 = 1 ∧
      (I ∈ smallSubsets 64 1 ↔ #I ≤ 1) ∧
      (X ∈ fiber 4 ω r ↔ dotMod 4 ω X = r) ∧
      fiberSignedMeasure (d := 1) ω r X = 0 := by
  grind

end Witnesses

end Cslib.Polynomial.FiberSignedMeasure
