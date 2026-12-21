/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.AffineComplexity
public import CslibFrontier.Computability.Circuit.Linear.BatchedListValue
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
public import CslibFrontier.Computability.Circuit.Linear.FourierSpectralPlane
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import CslibFrontier.Computability.Circuit.Linear.BatchedListLower
import CslibFrontier.Computability.Circuit.Linear.FourierUpper
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Exact Pascal–Jordan time expansion and batched Fourier circuit lower bounds

This module bridges the acyclic fan-in-two linear state-space realization
(`Cslib.Circuits.AcyclicStateSpace`) with the block-triangular rank-plus-sparse obstruction
(`Cslib.Circuits.blockTriangular_rankSparse_obstruction`) to establish the uniform
`Ω(J n √(log₂ n))` lower bound for batched finite abelian Fourier transforms over every field
embedding into a spectral plane.

## Key construction (characteristic-free Pascal–Jordan time expansion)

Given any acyclic fan-in-two linear state-space realization `F : AcyclicStateSpace M s` over a
field `K` of arbitrary characteristic and any delay count `d ≥ 1`:
1. Let `N := nilpotentShift K d` (`N a b = 1` iff `a = b + 1`, so `N ^ d = 0`),
   `J₁ := 1 + N` (lower unitriangular Jordan block), and `P := pascalMatrix K d`
   (`P a k = k.choose a`, upper unitriangular with `P.det = 1`).
2. By Pascal's identity (`Nat.choose_succ_succ`), `J₁ * P - P * N` vanishes outside column `d - 1`,
   so `R := P⁻¹ * J₁ * P` satisfies `(R - N).rank ≤ 1` (`jordan_sub_nilpotent_vecMulVec`).
3. Dilating the acyclic feedback system `V = C * V + A`, `M = D + B * V` by any time operator `T`
   gives `V(T) = ∑_{k < s} (C^k * A) ⊗ₖ T^{k+1}` and `M(T) = D ⊗ₖ 1 + (B ⊗ₖ 1) * V(T)`. The
   resolvent identity yields `(M(R) - M(N)).rank ≤ s`.
4. Conjugating by `1 ⊗ₖ P` on the left and `1 ⊗ₖ P⁻¹` on the right produces an **exact**
   decomposition `M̃ = B̃ + Z̃` (`acyclicStateSpace_timeExpansion`):
   - `M̃` is block-lower-triangular on `Fin d` with every diagonal block equal to `M`;
   - `B̃.rank ≤ s`;
   - because `N ^ d = 0` and `F` has fan-in `≤ 2` per state and `≤ 1` per output, each output
     reaches `≤ 2 ^ d` inputs in `< d` steps, so `matrixEntryCount Z̃ ≤ (m * d) * (d * 2 ^ d)`.
5. Transposing and augmenting `U := fromCols 1 M̃ᵀ` across `M = d * J` blocks with
   `d = ⌊√(log₂ n) / 16⌋₊` triggers `blockTriangular_rankSparse_obstruction`, yielding the uniform
   lower bound `batchFourierLowerConst * (J * n) * √(log₂ n) ≤ linearComplexity (batchMatrix B)`.

## Main definitions

* `Cslib.Circuits.batchFourierLowerConst`: explicit positive universal lower-bound constant
  `2 ^ (-100) / 6400`.

## Main results

* `Cslib.Circuits.acyclicStateSpace_timeExpansion`: exact block-lower-triangular rank-plus-sparse
  time expansion of any acyclic fan-in-two linear state-space realization.
* `Cslib.Circuits.batchFourierLowerConst_pos`: strict positivity of `batchFourierLowerConst`.
* `Cslib.Circuits.batchFourier_lower_of_spectralPlane`: `Ω(J n √(log₂ n))` linear-circuit lower
  bound for any field `K` embedding into an infinite field `F` with a homogeneous, jointly convex
  spectral plane `S : SpectralSpace F Plane`.
* `Cslib.Circuits.batchFourier_lower_of_flatCase`,
  `Cslib.Circuits.batchFourier_lower_of_flatCase_algClosure`: specializations to
  `TwoCases.FlatCase F` and `TwoCases.FlatCase (AlgebraicClosure K)`.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Sections 3–4 and Theorem 1.1
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor Finset
open scoped BigOperators Matrix Kronecker

/-! ### Nilpotent shift and Pascal–Jordan rank-one identity -/

section PascalJordan

private def nilpotentShift (K : Type*) [Semiring K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun a b => if a.val = b.val + 1 then 1 else 0

private def pascalMatrix (K : Type*) [Semiring K] (d : ℕ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun a k => (k.val.choose a.val : K)

private theorem nilpotentShift_pow (K : Type*) [Semiring K] (d k : ℕ) :
    (nilpotentShift K d) ^ k = Matrix.of fun a b => if a.val = b.val + k then 1 else 0 := by
  induction k with
  | zero =>
    ext a b
    simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, ih]
    ext a b
    simp only [Matrix.mul_apply, nilpotentShift, Matrix.of_apply]
    by_cases h : b.val + 1 < d
    · let c : Fin d := ⟨b.val + 1, h⟩
      rw [Finset.sum_eq_single c]
      · simp only [c, ↓reduceIte, mul_one, Nat.add_assoc, Nat.add_comm 1 k]
      · intro x _ hx
        rw [ite_eq_right (fun hEq => hx (Fin.ext hEq)), mul_zero]
      · simp
    · rw [ite_eq_right (fun ha => h (by omega))]
      exact Finset.sum_eq_zero fun x _ => by
        rw [ite_eq_right (fun hx : x.val = b.val + 1 => h (hx ▸ x.isLt)), mul_zero]

private theorem nilpotentShift_pow_self (K : Type*) [Semiring K] (d : ℕ) :
    (nilpotentShift K d) ^ d = 0 := by
  rw [nilpotentShift_pow]
  ext a b
  simp [show ¬ a.val = b.val + d by omega]

private theorem pascalMatrix_det (K : Type*) [CommRing K] (d : ℕ) :
    (pascalMatrix K d).det = 1 := by
  have htri : (pascalMatrix K d).BlockTriangular id := fun a k hka => by
    simp only [pascalMatrix, Matrix.of_apply,
      Nat.choose_eq_zero_of_lt (show k.val < a.val from hka), Nat.cast_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun a _ => by simp [pascalMatrix]

private theorem one_add_nilpotentShift_mul_pascal (K : Type*) [CommRing K] (d : ℕ) :
    (1 + nilpotentShift K d) * pascalMatrix K d =
      Matrix.of fun a k => ((k.val + 1).choose a.val : K) := by
  ext a k
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
  simp only [pascalMatrix, nilpotentShift, Matrix.of_apply]
  cases ha : a.val with
  | zero => simp
  | succ a' =>
    let p : Fin d := ⟨a', by omega⟩
    rw [Finset.sum_eq_single p]
    · simp only [p, ↓reduceIte, one_mul, Nat.choose_succ_succ, Nat.cast_add, add_comm]
    · intro x _ hx
      rw [ite_eq_right (fun hEq => hx (Fin.ext (Nat.succ.inj hEq).symm)), zero_mul]
    · simp

private theorem pascal_mul_nilpotentShift (K : Type*) [CommRing K] (d : ℕ) :
    pascalMatrix K d * nilpotentShift K d =
      Matrix.of fun a k => if k.val + 1 < d then ((k.val + 1).choose a.val : K) else 0 := by
  ext a k
  simp only [Matrix.mul_apply, pascalMatrix, nilpotentShift, Matrix.of_apply]
  by_cases h : k.val + 1 < d
  · rw [ite_eq_left h, Finset.sum_eq_single ⟨k.val + 1, h⟩]
    · simp
    · intro x _ hx
      rw [ite_eq_right (fun hEq => hx (Fin.ext hEq)), mul_zero]
    · simp
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun x _ => by
      rw [ite_eq_right (fun hEq : x.val = k.val + 1 => h (hEq ▸ x.isLt)), mul_zero]

/-- Conjugating the lower unitriangular Jordan block `1 + N` by the upper-unitriangular Pascal
matrix `P` differs from `N` by a rank-one outer product `Matrix.vecMulVec u v`. -/
private theorem jordan_sub_nilpotent_vecMulVec {K : Type*} [Field K] (d : ℕ) :
    let P := pascalMatrix K d
    let J₁ := (1 : Matrix (Fin d) (Fin d) K) + nilpotentShift K d
    let R := P⁻¹ * J₁ * P
    ∃ (u v : Fin d → K), R - nilpotentShift K d = Matrix.vecMulVec u v := by
  intro P J₁ R
  have hPdet : IsUnit P.det := pascalMatrix_det K d ▸ isUnit_one
  have hdiff : J₁ * P - P * nilpotentShift K d =
      Matrix.vecMulVec (fun a : Fin d => (d.choose a.val : K))
        (fun k : Fin d => if k.val + 1 = d then 1 else 0) := by
    rw [one_add_nilpotentShift_mul_pascal, pascal_mul_nilpotentShift]
    ext a k
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.vecMulVec_apply]
    by_cases h : k.val + 1 < d
    · simp [h, Nat.ne_of_lt h]
    · simp [show k.val + 1 = d by omega]
  have hRsub : R - nilpotentShift K d = P⁻¹ * (J₁ * P - P * nilpotentShift K d) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc P⁻¹ P, Matrix.nonsing_inv_mul P hPdet, Matrix.one_mul,
      ← Matrix.mul_assoc P⁻¹ J₁ P]
  refine ⟨P⁻¹ *ᵥ (fun a : Fin d => (d.choose a.val : K)),
    fun k : Fin d => if k.val + 1 = d then 1 else 0, ?_⟩
  rw [hRsub, hdiff]
  ext a k
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct]

private theorem one_add_nilpotentShift_pow_lower (K : Type*) [Semiring K] (d r : ℕ) :
    (∀ a b : Fin d, a < b → ((1 + nilpotentShift K d) ^ r) a b = 0) ∧
      (∀ a : Fin d, ((1 + nilpotentShift K d) ^ r) a a = 1) := by
  have hstep : (∀ a b : Fin d, a < b → (1 + nilpotentShift K d) a b = 0) ∧
      (∀ a : Fin d, (1 + nilpotentShift K d) a a = 1) :=
    ⟨fun a b hab => by simp [nilpotentShift, hab.ne, show ¬ a.val = b.val + 1 by omega],
     fun a => by simp [nilpotentShift]⟩
  induction r with
  | zero => exact ⟨fun a b hab => by simp [hab.ne], fun a => by simp⟩
  | succ r ih =>
    rw [pow_succ]
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rcases lt_or_ge a x with hax | hxa
      · rw [ih.left a x hax, zero_mul]
      · rw [hstep.left x b (lt_of_le_of_lt hxa hab), mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · rw [ih.right a, hstep.right a, mul_one]
      · intro x _ hxa
        rcases lt_or_gt_of_ne hxa with hlt | hgt
        · rw [hstep.left x a hlt, mul_zero]
        · rw [ih.left a x hgt, zero_mul]
      · simp

end PascalJordan

/-! ### Acyclic state-space time dilation and sparsity -/

section TimeExpansion

private theorem strictLower_pow_bound {K : Type*} [Semiring K] {s : ℕ}
    (C : Matrix (Fin s) (Fin s) K) (hC : ∀ i j, C i j ≠ 0 → j < i) (k : ℕ) :
    ∀ i j : Fin s, (C ^ k) i j ≠ 0 → j.val + k ≤ i.val := by
  induction k with
  | zero =>
    intro i j hij
    by_contra hne
    have hneq : i ≠ j := fun h => hne (by simp [h])
    exact hij (by simp [hneq])
  | succ k ih =>
    intro i j hij
    rw [pow_succ', Matrix.mul_apply] at hij
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 : x < i := hC i x (left_ne_zero_of_mul hx)
    have h2 : j.val + k ≤ x.val := ih x j (right_ne_zero_of_mul hx)
    omega

private theorem strictLower_pow_self {K : Type*} [Semiring K] {s : ℕ}
    (C : Matrix (Fin s) (Fin s) K) (hC : ∀ i j, C i j ≠ 0 → j < i) :
    C ^ s = 0 := by
  ext i j
  by_contra hij
  have h := strictLower_pow_bound C hC s i j hij
  omega

private theorem geom_sum_mul_one_sub {K : Type*} [Ring K] {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α K} {s : ℕ} (h : A ^ s = 0) :
    (∑ k : Fin s, A ^ k.val) * (1 - A) = 1 := by
  rw [Matrix.sum_mul, Finset.sum_congr rfl fun k _ => by
    rw [Matrix.mul_sub, Matrix.mul_one, ← pow_succ],
    Fin.sum_univ_eq_sum_range (fun k => A ^ k - A ^ (k + 1)) s,
    Finset.sum_range_sub' (fun k => A ^ k) s, pow_zero, h, sub_zero]

private theorem acyclicStateSpace_state_eq_sum {K : Type*} [CommRing K] {m n s : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s) :
    F.V = ∑ k : Fin s, F.C ^ k.val * F.A := by
  have hgeo := geom_sum_mul_one_sub (strictLower_pow_self F.C F.strictLower)
  have h1 : (1 - F.C) * F.V = F.A := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_iff_eq_add, add_comm]
    exact F.stateEq.symm
  rw [← Matrix.one_mul F.V, ← hgeo, Matrix.mul_assoc, h1, Matrix.sum_mul]

private theorem kronecker_pow {K : Type*} [CommSemiring K] {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Matrix α α K) (B : Matrix β β K) (k : ℕ) :
    (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := by
  induction k with
  | zero =>
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
      simp [Matrix.kroneckerMap_apply, ha, hb]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

private def dilatedState {K : Type*} [CommRing K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    (T : Matrix (Fin d) (Fin d) K) : Matrix (Fin s × Fin d) (Fin n × Fin d) K :=
  ∑ k : Fin s, (F.C ^ k.val * F.A) ⊗ₖ (T ^ (k.val + 1))

private def dilatedReadout {K : Type*} [CommRing K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    (T : Matrix (Fin d) (Fin d) K) : Matrix (Fin m × Fin d) (Fin n × Fin d) K :=
  F.D ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) +
    (F.B ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) * dilatedState F T

private theorem dilatedState_eq {K : Type*} [CommRing K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    (T : Matrix (Fin d) (Fin d) K) :
    dilatedState F T =
      ((1 : Matrix (Fin s) (Fin s) K) ⊗ₖ T) *
        ((F.C ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) * dilatedState F T +
          F.A ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext ⟨i, _⟩; exact i.elim0
  have hnil : F.C ^ s = 0 := strictLower_pow_self F.C F.strictLower
  have hmul : ((1 : Matrix (Fin s) (Fin s) K) ⊗ₖ T) *
      ((F.C ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) * dilatedState F T +
        F.A ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) =
      (∑ k : Fin s, (F.C ^ (k.val + 1) * F.A) ⊗ₖ (T ^ (k.val + 2))) + F.A ⊗ₖ T := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, dilatedState, Matrix.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← pow_succ', ← pow_succ']
  rw [hmul, dilatedState]
  rw [Fin.sum_univ_eq_sum_range (fun k => (F.C ^ k * F.A) ⊗ₖ (T ^ (k + 1))) s,
    Fin.sum_univ_eq_sum_range (fun k => (F.C ^ (k + 1) * F.A) ⊗ₖ (T ^ (k + 2))) s]
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [Finset.sum_range_succ' (fun k => (F.C ^ k * F.A) ⊗ₖ (T ^ (k + 1))) s',
    Finset.sum_range_succ (fun k => (F.C ^ (k + 1) * F.A) ⊗ₖ (T ^ (k + 2))) s',
    hnil, Matrix.zero_mul, Matrix.zero_kronecker, add_zero, pow_zero, Matrix.one_mul, pow_one]

private theorem rank_dilatedReadout_sub_le {K : Type*} [Field K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    (R N : Matrix (Fin d) (Fin d) K) (u v : Fin d → K)
    (hRN : R - N = Matrix.vecMulVec u v) :
    (dilatedReadout F R - dilatedReadout F N).rank ≤ s := by
  let Z := (1 : Matrix (Fin s) (Fin s) K) ⊗ₖ R
  let Z₀ := (1 : Matrix (Fin s) (Fin s) K) ⊗ₖ N
  let C' := F.C ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)
  let A' := F.A ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)
  have hV : dilatedState F R = Z * (C' * dilatedState F R + A') := dilatedState_eq F R
  have hV₀ : dilatedState F N = Z₀ * (C' * dilatedState F N + A') := dilatedState_eq F N
  have hdet : IsUnit (1 - Z * C').det := by
    have hnil : (Z * C') ^ s = 0 := by
      rw [show Z * C' = F.C ⊗ₖ R by simp [Z, C', ← Matrix.mul_kronecker_mul],
        kronecker_pow, strictLower_pow_self F.C F.strictLower, Matrix.zero_kronecker]
    have hd := congrArg Matrix.det (geom_sum_mul_one_sub hnil)
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hd)
  have hres : (1 - Z * C') * (dilatedState F R - dilatedState F N) =
      (Z - Z₀) * (C' * dilatedState F N + A') := by
    have h1 : dilatedState F R - Z * (C' * dilatedState F R) = Z * A' := by
      rw [sub_eq_iff_eq_add]
      simpa only [Matrix.mul_add, add_comm] using hV
    calc (1 - Z * C') * (dilatedState F R - dilatedState F N)
        = (dilatedState F R - Z * (C' * dilatedState F R)) -
            dilatedState F N + Z * (C' * dilatedState F N) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
          abel
      _ = (Z - Z₀) * (C' * dilatedState F N + A') := by
          rw [h1, Matrix.sub_mul]
          conv_lhs => enter [1, 2]; rw [hV₀]
          simp only [Matrix.mul_add]
          abel
  have hsub : dilatedReadout F R - dilatedReadout F N =
      (F.B ⊗ₖ (1 : Matrix (Fin d) (Fin d) K)) * (dilatedState F R - dilatedState F N) := by
    simp only [dilatedReadout, add_sub_add_left_eq_sub, Matrix.mul_sub]
  have hinv_rank : (dilatedState F R - dilatedState F N).rank ≤
      ((1 - Z * C') * (dilatedState F R - dilatedState F N)).rank := by
    have heq : (1 - Z * C')⁻¹ * ((1 - Z * C') * (dilatedState F R - dilatedState F N)) =
        dilatedState F R - dilatedState F N := by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    conv_lhs => rw [← heq]
    exact Matrix.rank_mul_le_right _ _
  rw [hsub]
  refine (Matrix.rank_mul_le_right _ _).trans (hinv_rank.trans ?_)
  rw [hres]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [← Matrix.kronecker_sub, hRN]
  calc ((1 : Matrix (Fin s) (Fin s) K) ⊗ₖ Matrix.vecMulVec u v).rank
      ≤ (1 : Matrix (Fin s) (Fin s) K).rank * (Matrix.vecMulVec u v).rank :=
        Matrix.rank_kronecker_le _ _
    _ ≤ s * 1 := Nat.mul_le_mul (by simp) (Matrix.rank_vecMulVec_le u v)
    _ = s := Nat.mul_one s

private theorem card_union_biUnion_le {α β : Type*} [DecidableEq β]
    {S₁ : Finset α} {S₂ : Finset β} {R : α → Finset β} {k c : ℕ}
    (hcard : S₁.card + S₂.card ≤ c) (hR : ∀ y, (R y).card ≤ k) (hk : 1 ≤ k) :
    (S₂ ∪ S₁.biUnion R).card ≤ c * k := by
  calc (S₂ ∪ S₁.biUnion R).card
      ≤ S₂.card + ∑ y ∈ S₁, (R y).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    _ ≤ S₂.card * k + S₁.card * k := Nat.add_le_add (Nat.le_mul_of_pos_right _ hk)
        ((Finset.sum_le_sum fun y _ => hR y).trans_eq (by simp))
    _ ≤ c * k := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right k (by omega)

private theorem reach_support_bound {K : Type*} [Field K] {m n s : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s) (r : ℕ) :
    ∃ R : Fin s → Finset (Fin n),
      (∀ x, (R x).card ≤ 2 ^ (r + 1)) ∧
      (∀ k ≤ r, ∀ x i, (F.C ^ k * F.A) x i ≠ 0 → i ∈ R x) := by
  classical
  choose S₁ S₂ hcard hC hA using F.stateFanIn
  induction r with
  | zero =>
    refine ⟨S₂, fun x => by have := hcard x; omega, fun k hk x i hnz => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk, pow_zero, Matrix.one_mul] at hnz
    exact by_contra fun hi => hnz (hA x i hi)
  | succ r ih =>
    obtain ⟨R, hRcard, hRmem⟩ := ih
    refine ⟨fun x => S₂ x ∪ (S₁ x).biUnion R,
      fun x => (card_union_biUnion_le (hcard x) hRcard Nat.one_le_two_pow).trans_eq (by ring),
      fun k hk x i hnz => ?_⟩
    cases k with
    | zero =>
      rw [pow_zero, Matrix.one_mul] at hnz
      exact Finset.mem_union_left _ (by_contra fun hi => hnz (hA x i hi))
    | succ k =>
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply] at hnz
      obtain ⟨y, _, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨y, by_contra fun hyS => left_ne_zero_of_mul hy (hC x y hyS),
          hRmem k (by omega) y i (right_ne_zero_of_mul hy)⟩)

private theorem dilatedReadout_conjugate_eq {K : Type*} [CommRing K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    {P Pinv T : Matrix (Fin d) (Fin d) K} (hPPinv : P * Pinv = 1) :
    ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) * dilatedReadout F T *
        ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ Pinv) =
      F.D ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) +
        ∑ k : Fin s, (F.B * (F.C ^ k.val * F.A)) ⊗ₖ (P * T ^ (k.val + 1) * Pinv) := by
  simp only [dilatedReadout, dilatedState, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_one, hPPinv]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]

/-- Sparsity of the nilpotent time-dilated readout after any time-axis conjugation: because
`(nilpotentShift K d) ^ d = 0` and each output reaches at most `2 ^ d` inputs within `< d` steps,
the conjugated readout has at most `(m * d) * (d * 2 ^ d)` nonzero entries. -/
private theorem dilatedReadout_nilpotent_entryCount_le {K : Type*} [Field K] [DecidableEq K]
    {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s)
    {P Pinv : Matrix (Fin d) (Fin d) K} (hPPinv : P * Pinv = 1) :
    matrixEntryCount (((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) *
        dilatedReadout F (nilpotentShift K d) *
        ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ Pinv)) ≤
      (m * d) * (d * 2 ^ d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [matrixEntryCount]
  set N := nilpotentShift K d
  set Ztilde := ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) * dilatedReadout F N *
    ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ Pinv)
  have hZtilde_eq : Ztilde = F.D ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) +
      ∑ k : Fin s, (F.B * (F.C ^ k.val * F.A)) ⊗ₖ (P * N ^ (k.val + 1) * Pinv) :=
    dilatedReadout_conjugate_eq F (T := N) hPPinv
  obtain ⟨RS, hRScard, hRSmem⟩ := reach_support_bound F (d - 1)
  choose T₁ T₂ hTcard hB hD using F.outputFanIn
  let reachOut (o : Fin m) : Finset (Fin n) := T₂ o ∪ (T₁ o).biUnion RS
  have hreachCard (o : Fin m) : (reachOut o).card ≤ 2 ^ d := by
    simpa only [Nat.sub_add_cancel hd, Nat.one_mul] using
      card_union_biUnion_le (hTcard o) hRScard Nat.one_le_two_pow
  have hZsupp (o : Fin m) (a : Fin d) (i : Fin n) (b : Fin d)
      (hnz : Ztilde (o, a) (i, b) ≠ 0) : i ∈ reachOut o := by
    rw [hZtilde_eq, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sum_apply] at hnz
    by_cases hDi : F.D o i ≠ 0
    · exact Finset.mem_union_left _ (by_contra fun hi => hDi (hD o i hi))
    · rw [not_not.mp hDi, zero_mul, zero_add] at hnz
      obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
      rw [Matrix.kroneckerMap_apply] at hk
      have hlt : k.val + 1 < d := by
        by_contra! hge
        have hN0 : N ^ (k.val + 1) = 0 := by
          rw [← Nat.add_sub_of_le hge, pow_add, nilpotentShift_pow_self, Matrix.zero_mul]
        exact right_ne_zero_of_mul hk (by simp [hN0])
      have hBCA := left_ne_zero_of_mul hk
      rw [Matrix.mul_apply] at hBCA
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBCA
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x, by_contra fun hxT => left_ne_zero_of_mul hx (hB o x hxT),
          hRSmem k.val (by omega) x i (right_ne_zero_of_mul hx)⟩)
  rw [matrixEntryCount_eq_sum]
  calc _ ≤ ∑ oa : Fin m × Fin d, ((reachOut oa.fst) ×ˢ (Finset.univ : Finset (Fin d))).card :=
        Finset.sum_le_sum fun ⟨o, a⟩ _ => Finset.card_le_card fun ⟨i, b⟩ hmem =>
          Finset.mem_product.mpr ⟨hZsupp o a i b (Finset.mem_filter.mp hmem).2, Finset.mem_univ b⟩
    _ ≤ ∑ _oa : Fin m × Fin d, d * 2 ^ d := Finset.sum_le_sum fun ⟨o, _⟩ _ => by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
        exact Nat.mul_le_mul_left d (hreachCard o)
    _ = (m * d) * (d * 2 ^ d) := by simp

/-- **Exact Pascal–Jordan time expansion:** every acyclic fan-in-two linear state-space
realization `F : AcyclicStateSpace M s` over a field `K` expands at any delay count `d` into an
exact sum `M̃ = B̃ + Z̃` where `M̃` is block-lower-triangular on `Fin d` with every diagonal block
equal to `M`, `B̃.rank ≤ s`, and `matrixEntryCount Z̃ ≤ (m * d) * (d * 2 ^ d)`. -/
theorem acyclicStateSpace_timeExpansion {K : Type*} [Field K] [DecidableEq K] {m n s d : ℕ}
    {M : Matrix (Fin m) (Fin n) K} (F : AcyclicStateSpace M s) :
    ∃ Mtilde Btilde Ztilde : Matrix (Fin m × Fin d) (Fin n × Fin d) K,
      Mtilde = Btilde + Ztilde ∧
      Btilde.rank ≤ s ∧
      matrixEntryCount Ztilde ≤ (m * d) * (d * 2 ^ d) ∧
      (∀ o i a b, a < b → Mtilde (o, a) (i, b) = 0) ∧
      (∀ o i a, Mtilde (o, a) (i, a) = M o i) := by
  let N := nilpotentShift K d
  let P := pascalMatrix K d
  let J₁ := (1 : Matrix (Fin d) (Fin d) K) + N
  let R := P⁻¹ * J₁ * P
  have hPdet : IsUnit P.det := pascalMatrix_det K d ▸ isUnit_one
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPdet
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hPRpow (r : ℕ) : P * R ^ r * P⁻¹ = J₁ ^ r := by
    induction r with
    | zero => simp [hPPinv]
    | succ r ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc P * (R ^ r * R) * P⁻¹
          = (P * R ^ r * P⁻¹) * (P * R * P⁻¹) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc P⁻¹ P, hPinvP, Matrix.one_mul]
        _ = (P * R ^ r * P⁻¹) * J₁ := by
            simp only [R, Matrix.mul_assoc, hPPinv, Matrix.mul_one]
            rw [← Matrix.mul_assoc P P⁻¹, hPPinv, Matrix.one_mul]
  let Mtilde := ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) * dilatedReadout F R *
    ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ P⁻¹)
  let Ztilde := ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) * dilatedReadout F N *
    ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ P⁻¹)
  let Btilde := Mtilde - Ztilde
  have hMtilde_eq : Mtilde = F.D ⊗ₖ (1 : Matrix (Fin d) (Fin d) K) +
      ∑ k : Fin s, (F.B * (F.C ^ k.val * F.A)) ⊗ₖ (J₁ ^ (k.val + 1)) := by
    simp only [Mtilde, dilatedReadout_conjugate_eq F hPPinv, hPRpow]
  refine ⟨Mtilde, Btilde, Ztilde, (sub_add_cancel Mtilde Ztilde).symm, ?_,
    dilatedReadout_nilpotent_entryCount_le F hPPinv, ?_, ?_⟩
  · obtain ⟨u, v, hRN⟩ := jordan_sub_nilpotent_vecMulVec (K := K) d
    have hB : Btilde = ((1 : Matrix (Fin m) (Fin m) K) ⊗ₖ P) *
        (dilatedReadout F R - dilatedReadout F N) *
        ((1 : Matrix (Fin n) (Fin n) K) ⊗ₖ P⁻¹) := by
      simp only [Btilde, Mtilde, Ztilde, Matrix.mul_sub, Matrix.sub_mul]
    rw [hB]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_right _ _).trans (rank_dilatedReadout_sub_le F R N u v hRN))
  · intro o i a b hab
    rw [hMtilde_eq, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      ite_eq_right hab.ne, mul_zero, zero_add, Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.kroneckerMap_apply,
        (one_add_nilpotentShift_pow_lower K d (k.val + 1)).left a b hab, mul_zero]
  · intro o i a
    rw [hMtilde_eq, Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one,
      Matrix.sum_apply]
    have hsum : (∑ k : Fin s,
        ((F.B * (F.C ^ k.val * F.A)) ⊗ₖ (J₁ ^ (k.val + 1))) (o, a) (i, a)) = (F.B * F.V) o i := by
      rw [acyclicStateSpace_state_eq_sum F, Matrix.mul_sum, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.kroneckerMap_apply,
        (one_add_nilpotentShift_pow_lower K d (k.val + 1)).right a, mul_one]
    rw [hsum, ← Matrix.add_apply, F.transferEq]

end TimeExpansion

/-! ### Uniform batched Fourier lower bound -/

section BatchedLower

/-- Explicit positive universal lower-bound constant for batched finite abelian Fourier transforms:
`2 ^ (-100) / 6400`. -/
@[expose] noncomputable def batchFourierLowerConst : ℝ := (2 : ℝ) ^ (-(100 : ℤ)) / 6400

/-- `batchFourierLowerConst` is strictly positive. -/
theorem batchFourierLowerConst_pos : 0 < batchFourierLowerConst := by
  unfold batchFourierLowerConst; positivity

private def blockTimeRow (n J d : ℕ) : (Fin n × Fin (d * J)) ≃ ((Fin n × Fin J) × Fin d) :=
  (Equiv.prodCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm).trans
    { toFun := fun p => ((p.fst, p.snd.snd), p.snd.fst)
      invFun := fun q => (q.fst.fst, (q.snd, q.fst.snd))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def blockTimeCol (n J d : ℕ) :
    ((Fin n ⊕ Fin n) × Fin (d * J)) ≃ (((Fin n × Fin J) × Fin d) ⊕ ((Fin n × Fin J) × Fin d)) :=
  (Equiv.sumProdDistrib (Fin n) (Fin n) (Fin (d * J))).trans
    (Equiv.sumCongr (blockTimeRow n J d) (blockTimeRow n J d))

private structure AugmentedTimeExpansion {K F : Type*} [Field K] [Field F] [DecidableEq F]
    (f : K →+* F) {J n d : ℕ} (B : Fin J → FourierBlock K n) where
  U : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F
  B_err : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F
  Z_err : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F
  decomp : U = B_err + Z_err
  upper : ∀ a b i j, j < i → U (a, i) (b, j) = 0
  diag : ∀ m : Fin (d * J),
    U.submatrix (·, m) (·, m) =
      Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F)
        ((B (finProdFinEquiv.symm m).snd).matrix.map f)ᵀ
  rank_le : B_err.rank ≤ linearComplexity (batchMatrix B)
  entryCount_le : matrixEntryCount Z_err ≤ (n * J * d) * (1 + d * 2 ^ d)

/-- **Augmented transposed time expansion for a batched Fourier matrix:** for any ring homomorphism
`f : K →+* F`, batch `B : Fin J → FourierBlock K n`, and delay `d`, there is an exact
block-upper-triangular matrix `U = B_err + Z_err` over `F` across `d * J` blocks whose diagonal
blocks are `fromCols 1 ((B (finProdFinEquiv.symm m).snd).matrix.map f)ᵀ`, with
`B_err.rank ≤ linearComplexity (batchMatrix B)` and
`matrixEntryCount Z_err ≤ (n * J * d) * (1 + d * 2 ^ d)`. -/
private theorem batchMatrix_augmented_timeExpansion
    {K F : Type*} [Field K] [Field F] [DecidableEq F]
    (f : K →+* F) {J n d : ℕ} (B : Fin J → FourierBlock K n) :
    Nonempty (AugmentedTimeExpansion f B (d := d)) := by
  classical
  obtain ⟨Fss⟩ := exists_acyclicStateSpace_of_linearComplexity
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (batchMatrix B))
  let eRow : ((Fin n × Fin J) × Fin d) ≃ (Fin (n * J) × Fin d) :=
    Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin d))
  obtain ⟨Mtilde, Btilde, Ztilde, hM⟩ := acyclicStateSpace_timeExpansion Fss (d := d)
  obtain ⟨hdecomp, hBrank, hZcard, hMtri⟩ := hM
  let M' := (Mtilde.map f).submatrix eRow eRow
  let B' := (Btilde.map f).submatrix eRow eRow
  let Z' := (Ztilde.map f).submatrix eRow eRow
  let U : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F :=
    (Matrix.fromCols 1 M'ᵀ).submatrix (blockTimeRow n J d) (blockTimeCol n J d)
  let B_err : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F :=
    (Matrix.fromCols 0 B'ᵀ).submatrix (blockTimeRow n J d) (blockTimeCol n J d)
  let Z_err : Matrix (Fin n × Fin (d * J)) ((Fin n ⊕ Fin n) × Fin (d * J)) F :=
    (Matrix.fromCols 1 Z'ᵀ).submatrix (blockTimeRow n J d) (blockTimeCol n J d)
  refine ⟨⟨U, B_err, Z_err, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext i j
    cases hcol : blockTimeCol n J d j with
    | inl p => simp [U, B_err, Z_err, hcol]
    | inr p =>
      simp only [U, B_err, Z_err, Matrix.add_apply, Matrix.submatrix_apply, hcol,
        Matrix.fromCols_apply_inr, Matrix.transpose_apply, M', B', Z', Matrix.map_apply,
        hdecomp, map_add]
  · intro a b i j hji
    rcases b with b | b
    · have hcol : blockTimeCol n J d (Sum.inl b, j) = Sum.inl (blockTimeRow n J d (b, j)) := rfl
      simp only [U, Matrix.submatrix_apply, hcol, Matrix.fromCols_apply_inl, Matrix.one_apply,
        Equiv.apply_eq_iff_eq]
      exact ite_eq_right fun h => hji.ne (congrArg Prod.snd h).symm
    · have hcol : blockTimeCol n J d (Sum.inr b, j) = Sum.inr (blockTimeRow n J d (b, j)) := rfl
      simp only [U, Matrix.submatrix_apply, hcol, Matrix.fromCols_apply_inr, Matrix.transpose_apply,
        M', Matrix.map_apply, blockTimeRow, eRow, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk]
      set pi := finProdFinEquiv.symm i
      set pj := finProdFinEquiv.symm j
      have hval (k : Fin (d * J)) :
          (finProdFinEquiv.symm k).fst.val * J + (finProdFinEquiv.symm k).snd.val = k.val := by
        have h : (finProdFinEquiv.symm k).snd.val + J * (finProdFinEquiv.symm k).fst.val = k.val :=
          congrArg Fin.val (finProdFinEquiv.apply_symm_apply k)
        linarith
      have hij : pj.fst.val * J + pj.snd.val < pi.fst.val * J + pi.snd.val :=
        (hval j).trans_lt ((show j.val < i.val from hji).trans_eq (hval i).symm)
      have hle : pj.fst.val ≤ pi.fst.val := by
        by_contra! hgt
        have := pi.snd.isLt
        nlinarith
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · rw [hMtri.1 _ _ _ _ hlt', map_zero]
      · have hne' : pj.snd < pi.snd := by
          rw [heq'] at hij
          omega
        rw [Fin.ext heq', hMtri.2, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply, batchMatrix,
          Matrix.blockDiagonal_apply, ite_eq_right hne'.ne, map_zero]
  · intro m
    ext a b
    rcases b with b | b
    · simp [U, blockTimeCol, blockTimeRow, Matrix.one_apply]
    · have hcol : blockTimeCol n J d (Sum.inr b, m) = Sum.inr (blockTimeRow n J d (b, m)) := rfl
      simp only [U, Matrix.submatrix_apply, hcol, Matrix.fromCols_apply_inr, Matrix.transpose_apply,
        M', Matrix.map_apply, blockTimeRow, eRow, Equiv.trans_apply, Equiv.prodCongr_apply,
        Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk]
      rw [hMtri.2, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, batchMatrix, Matrix.blockDiagonal_apply_eq]
  · let M0 : Matrix ((Fin n × Fin J) × Fin d) ((Fin n × Fin J) × Fin d) F := 0
    have h2 : Matrix.fromCols M0 B'ᵀ = B'ᵀ * Matrix.fromCols M0 1 := by
      rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one]
    calc B_err.rank = (B'ᵀ * Matrix.fromCols M0 1).rank := by
          rw [Matrix.rank_submatrix _ (blockTimeRow n J d) (blockTimeCol n J d), h2]
      _ ≤ B'ᵀ.rank := Matrix.rank_mul_le_left _ _
      _ = Btilde.rank := by
          rw [Matrix.rank_transpose, Matrix.rank_submatrix, Matrix.rank_map_of_field]
      _ ≤ linearComplexity (batchMatrix B) :=
          hBrank.trans_eq (linearComplexity_reindex ..)
  · have hZmap : matrixEntryCount (Ztilde.map f) = matrixEntryCount Ztilde := by
      simp [matrixEntryCount]
    rw [matrixEntryCount_submatrix, matrixEntryCount_fromCols_one,
      matrixEntryCount_submatrix, hZmap, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    calc n * J * d + matrixEntryCount Ztilde
        ≤ n * J * d + (n * J * d) * (d * 2 ^ d) := Nat.add_le_add_left hZcard _
      _ = (n * J * d) * (1 + d * 2 ^ d) := by ring

/-- **Uniform batched Fourier linear-circuit lower bound on any spectral plane:** for any field
`K` admitting a ring homomorphism `f : K →+* F` into an infinite field `F` equipped with a
homogeneous, jointly convex spectral plane `S : SpectralSpace F Plane`, any batch of `J`
order-`n` (`n ≥ 2`) finite abelian Fourier blocks requires at least
`batchFourierLowerConst * J * n * √(log₂ n)` fan-in-two linear gates. -/
theorem batchFourier_lower_of_spectralPlane {K F : Type*} [Field K] [Field F] [Infinite F]
    (S : SpectralSpace F Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (f : K →+* F) {J n : ℕ} (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) :
    batchFourierLowerConst * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (batchMatrix B) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  by_cases hl : 1000 ≤ Real.sqrt (Real.logb 2 n)
  · by_contra! hlt
    let l := Real.sqrt (Real.logb 2 n)
    let d := ⌊l / 16⌋₊
    have hd1 : 1 ≤ d :=
      le_trans (by decide : 1 ≤ 62) (Nat.le_floor (by linarith [show (1000 : ℝ) ≤ l from hl]))
    have hd_le : (d : ℝ) ≤ l / 16 := Nat.floor_le (by unfold l; positivity)
    have hd_lower : l / 32 ≤ (d : ℝ) := by
      have := Nat.lt_floor_add_one (l / 16)
      unfold l at this ⊢
      linarith
    obtain ⟨E⟩ := batchMatrix_augmented_timeExpansion f B (d := d)
    have hB_err_rank : (E.B_err.rank : ℝ) ≤
        (2 : ℝ) ^ (-(100 : ℤ)) * (((d * J : ℕ) : ℝ) * n) / 200 := by
      have hMn : (0 : ℝ) ≤ (J : ℝ) * n := by positivity
      calc (E.B_err.rank : ℝ) ≤ (linearComplexity (batchMatrix B) : ℝ) := by
            exact_mod_cast E.rank_le
        _ ≤ ((2 : ℝ) ^ (-(100 : ℤ)) / 6400) * ((J : ℝ) * n) * l := hlt.le
        _ = ((2 : ℝ) ^ (-(100 : ℤ)) / 200) * ((J : ℝ) * n) * (l / 32) := by ring
        _ ≤ ((2 : ℝ) ^ (-(100 : ℤ)) / 200) * ((J : ℝ) * n) * (d : ℝ) := by gcongr
        _ = (2 : ℝ) ^ (-(100 : ℤ)) * (((d * J : ℕ) : ℝ) * n) / 200 := by
            rw [Nat.cast_mul]
            ring
    have hZ_err_sparse : (matrixEntryCount E.Z_err : ℝ) ≤
        ((d * J : ℕ) : ℝ) * n * (2 : ℝ) ^ (l / 8) := by
      have hnat : 1 + d * 2 ^ d ≤ 2 ^ (2 * d) := by
        calc 1 + d * 2 ^ d ≤ (d + 1) * 2 ^ d := by nlinarith [Nat.one_le_two_pow (n := d)]
          _ ≤ 2 ^ d * 2 ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
          _ = 2 ^ (2 * d) := by rw [← pow_add, two_mul]
      have hpow : ((1 + d * 2 ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ (l / 8) := by
        have hreal : ((1 + d * 2 ^ d : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((2 * d : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hnat
        refine hreal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_)
        rw [Nat.cast_mul, Nat.cast_ofNat]
        linarith
      calc (matrixEntryCount E.Z_err : ℝ)
          ≤ ((n * J * d : ℕ) : ℝ) * ((1 + d * 2 ^ d : ℕ) : ℝ) := by
            rw [← Nat.cast_mul]
            exact_mod_cast E.entryCount_le
        _ ≤ ((n * J * d : ℕ) : ℝ) * (2 : ℝ) ^ (l / 8) := by gcongr
        _ = ((d * J : ℕ) : ℝ) * n * (2 : ℝ) ^ (l / 8) := by
            simp only [Nat.cast_mul]
            ring
    exact blockTriangular_rankSparse_obstruction S hhom hconv f B
      (fun m => (finProdFinEquiv.symm m).snd) (Nat.mul_pos hd1 hJ) hn hl E.U E.B_err E.Z_err
      E.upper E.diag E.decomp hB_err_rank hZ_err_sparse
  · push Not at hl
    have hcard : ((J : ℝ) * (n : ℝ)) ≤ (linearComplexity (batchMatrix B) : ℝ) := by
      exact_mod_cast batchFourier_card_le B hn
    have hc : batchFourierLowerConst * 1000 ≤ 1 := by
      unfold batchFourierLowerConst
      norm_num
    have hJn : (0 : ℝ) ≤ (J : ℝ) * (n : ℝ) := by positivity
    calc batchFourierLowerConst * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n)
        ≤ batchFourierLowerConst * ((J : ℝ) * (n : ℝ)) * 1000 := by
          gcongr
          exact mul_nonneg batchFourierLowerConst_pos.le hJn
      _ = (batchFourierLowerConst * 1000) * ((J : ℝ) * (n : ℝ)) := by ring
      _ ≤ 1 * ((J : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_right hc hJn
      _ ≤ (linearComplexity (batchMatrix B) : ℝ) := by linarith

/-- **Uniform batched Fourier linear-circuit lower bound under `TwoCases.FlatCase`:** for any field
`K` admitting a ring homomorphism `f : K →+* F` into an infinite field `F : Type` satisfying
`TwoCases.FlatCase F`, any batch of `J` order-`n` (`n ≥ 2`) finite abelian Fourier blocks
requires at least `batchFourierLowerConst * J * n * √(log₂ n)` fan-in-two linear gates. -/
theorem batchFourier_lower_of_flatCase {K : Type*} {F : Type} [Field K] [Field F] [Infinite F]
    (hflat : Arithmetic.Separation.TwoCases.FlatCase F) (f : K →+* F)
    {J n : ℕ} (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) :
    batchFourierLowerConst * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (batchMatrix B) : ℝ) := by
  obtain ⟨S, hhom, hconv⟩ := exists_spectralPlane_of_flatCase hflat
  exact batchFourier_lower_of_spectralPlane S hhom hconv f B hn

/-- **Uniform batched Fourier linear-circuit lower bound via the algebraic closure:** if
`AlgebraicClosure K` satisfies `TwoCases.FlatCase`, every batch of `J` order-`n` (`n ≥ 2`)
finite abelian Fourier blocks over `K` requires at least
`batchFourierLowerConst * J * n * √(log₂ n)` fan-in-two linear gates. -/
theorem batchFourier_lower_of_flatCase_algClosure {K : Type} [Field K]
    (hflat : Arithmetic.Separation.TwoCases.FlatCase (AlgebraicClosure K))
    {J n : ℕ} (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) :
    batchFourierLowerConst * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (batchMatrix B) : ℝ) :=
  batchFourier_lower_of_flatCase hflat (algebraMap K (AlgebraicClosure K)) B hn

end BatchedLower

end Cslib.Circuits
