/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.ClassicalShadows.SingleQubit
public import CslibFrontier.Foundations.Quantum.POVM
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Mathlib.Data.Nat.Factorial.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective 3-Design Classical Shadows and the Six-State Pauli 3-Design

General `d`-dimensional projective 3-design classical shadow variance analysis from
[Huang, Kueng, and Preskill][HuangKuengPreskill2020], together with an unconditional `d = 2`
verification that the six single-qubit Pauli stabilizer eigenstates form a projective 3-design.

## Main definitions

* `Cslib.Quantum.matrixTensorPow`, `Cslib.Quantum.permOperator`: `t`-fold tensor powers and
  permutation operators on `(ℂ^ι)^{⊗ t}`.
* `Cslib.Quantum.Projective3Design`, `Cslib.Quantum.Projective3Design.toPOVM`,
  `Cslib.Quantum.Projective3Design.snapshot`: general `d`-dimensional projective 3-design,
  induced POVM, and inverted classical shadow snapshot.
* `Cslib.Quantum.pauliSixStateDesign`: unconditional `d = 2` six-state projective 3-design.

## Main results

* `Cslib.Quantum.sum_perm_fin3`, `Cslib.Quantum.Projective3Design.secondMoment`,
  `Cslib.Quantum.Projective3Design.channel_eq`,
  `Cslib.Quantum.Projective3Design.variance_estimator_le`: permutation enumeration, 3-design to
  2-design partial-trace reduction, and universal variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)`.
* `Cslib.Quantum.pauliSixState_variance_le`, `Cslib.Quantum.pauliSixState_pauli_variance_eq`:
  unconditional `d = 2` shadow variance bound and exact single-qubit Pauli variance.

## References

* [H.-Y. Huang, R. Kueng, and J. Preskill, *Predicting many properties of a quantum system from
  very few measurements*][HuangKuengPreskill2020].
-/

set_option autoImplicit false

open scoped MatrixOrder ComplexOrder

namespace Cslib.Quantum

public section

/-! ### Tensor powers, permutation operators, and depolarizing channel -/

/-- The `t`-fold tensor power `A^{⊗ t}` acting on `(Fin t → ι)`. -/
def matrixTensorPow {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun i j => ∏ r : Fin t, A (i r) (j r)

/-- Entrywise formula for `matrixTensorPow`. -/
@[simp]
theorem matrixTensorPow_apply {ι : Type*} (t : ℕ) (A : Matrix ι ι ℂ) (i j : Fin t → ι) :
    matrixTensorPow t A i j = ∏ r : Fin t, A (i r) (j r) := by rfl

/-- The permutation operator `W_π` on `(ℂ^ι)^{⊗ t}` sending basis states via `i r = j (π r)`. -/
def permOperator {ι : Type*} [DecidableEq ι] (t : ℕ) (π : Equiv.Perm (Fin t)) :
    Matrix (Fin t → ι) (Fin t → ι) ℂ :=
  Matrix.of fun i j => if ∀ r : Fin t, i r = j (π r) then 1 else 0

/-- Entrywise formula for `permOperator`. -/
@[simp]
theorem permOperator_apply {ι : Type*} [DecidableEq ι] (t : ℕ) (π : Equiv.Perm (Fin t))
    (i j : Fin t → ι) :
    permOperator (ι := ι) t π i j = if ∀ r : Fin t, i r = j (π r) then 1 else 0 := by rfl

private theorem sum_perm_fin2 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 2) → M) :
    ∑ π : Equiv.Perm (Fin 2), f π = f 1 + f (Equiv.swap 0 1) := by
  have huniv : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by decide
  rw [← huniv, Finset.sum_pair (by decide)]

/-- Explicit enumeration of the six permutations in `Equiv.Perm (Fin 3)`. -/
theorem sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ π : Equiv.Perm (Fin 3), f π =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 0 2 * Equiv.swap 1 2) := by
  let l : List (Equiv.Perm (Fin 3)) :=
    [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 1 2]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = l.toFinset := by decide
  rw [huniv, List.sum_toFinset f (by decide)]
  simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel

private theorem sum_perm_fin3_apply {M : Type*} [AddCommMonoid M]
    (g : Fin 3 → Fin 3 → Fin 3 → M) :
    ∑ π : Equiv.Perm (Fin 3), g (π 0) (π 1) (π 2) =
      g 0 1 2 + g 1 0 2 + g 2 1 0 + g 0 2 1 + g 1 2 0 + g 2 0 1 := by
  rw [sum_perm_fin3]
  have h01 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have h02 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have h12 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, h01, h02, h12]

private theorem sum_perm2_apply {ι : Type*} [DecidableEq ι] (u v : Fin 2 → ι) :
    (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π) u v =
      (if u 0 = v 0 ∧ u 1 = v 1 then 1 else 0) + (if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0) := by
  rw [Matrix.sum_apply, sum_perm_fin2]
  simp [Fin.forall_fin_two]

private theorem sum_perm3_apply {ι : Type*} [DecidableEq ι] (u v : Fin 3 → ι) :
    (∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π) u v =
      (if u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 then 1 else 0) +
      (if u 0 = v 1 ∧ u 1 = v 0 ∧ u 2 = v 2 then 1 else 0) +
      (if u 0 = v 2 ∧ u 1 = v 1 ∧ u 2 = v 0 then 1 else 0) +
      (if u 0 = v 0 ∧ u 1 = v 2 ∧ u 2 = v 1 then 1 else 0) +
      (if u 0 = v 1 ∧ u 1 = v 2 ∧ u 2 = v 0 then 1 else 0) +
      (if u 0 = v 2 ∧ u 1 = v 0 ∧ u 2 = v 1 then 1 else 0) := by
  rw [Matrix.sum_apply]
  simp_rw [permOperator_apply, Fin.forall_fin_succ, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
  exact sum_perm_fin3_apply fun a b c => if u 0 = v a ∧ u 1 = v b ∧ u 2 = v c then 1 else 0

/-- Global depolarizing channel `A ↦ (d + 1)⁻¹ (A + Tr(A) I)` induced by any projective
2-design or 3-design on `ℂ^ι`. -/
@[expose] noncomputable def depolShadowChannel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℂ) + 1)⁻¹) • (A + A.trace • (1 : Matrix ι ι ℂ))

/-- Explicit linear inverse `B ↦ (d + 1) B - Tr(B) I` of `depolShadowChannel`
([HuangKuengPreskill2020], Eq. (S37), p. 24). -/
@[expose] noncomputable def depolShadowChannelInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ) + 1) • B - B.trace • (1 : Matrix ι ι ℂ)

/-- `depolShadowChannelInv` is a left inverse of `depolShadowChannel`. -/
theorem depolShadowChannelInv_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) : depolShadowChannelInv (depolShadowChannel A) = A := by
  have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
  rw [depolShadowChannelInv, depolShadowChannel]
  have htr :
      ((((Fintype.card ι : ℂ) + 1)⁻¹) • (A + A.trace • (1 : Matrix ι ι ℂ))).trace = A.trace := by
    simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, smul_eq_mul]
    field_simp [hd1]
    ring
  rw [htr, smul_smul, mul_inv_cancel₀ hd1, one_smul, add_sub_cancel_right]

private theorem trace_depolShadowChannelInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : (depolShadowChannelInv B).trace = B.trace := by
  simp only [depolShadowChannelInv, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul]
  ring

private theorem depolShadowChannelInv_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) : (depolShadowChannelInv B).IsHermitian := by
  have htr : star B.trace = B.trace := by rw [← Matrix.trace_conjTranspose, hB.eq]
  simp [depolShadowChannelInv, Matrix.IsHermitian, hB.eq, htr]

/-! ### General `d`-dimensional projective 3-designs -/

/-- A finite weighted projective 3-design on `ℂ^ι`: an ensemble of unit vectors `state x` with
probability weights `weight x` whose third tensor moment matches the Haar average over the
symmetric subspace `Sym^3(ℂ^ι)`. -/
structure Projective3Design (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] where
  /-- Probability weight of each ensemble member. -/
  weight : α → ℝ
  /-- Unit state vector of each ensemble member. -/
  state : α → EuclideanSpace ℂ ι
  /-- Weights are nonnegative. -/
  weight_nonneg : ∀ x, 0 ≤ weight x
  /-- Weights sum to `1`. -/
  sum_weight : ∑ x, weight x = 1
  /-- Each ensemble vector has unit Euclidean norm. -/
  norm_state : ∀ x, ‖state x‖ = 1
  /-- Exact third-moment projective 3-design identity on `(ℂ^ι)^{⊗ 3}`. -/
  thirdMoment :
    (∑ x, (weight x : ℂ) • matrixTensorPow 3 (pureState (state x))) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π

private theorem ascFactorial_three (d : ℕ) : Nat.ascFactorial d 3 = d * (d + 1) * (d + 2) := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private theorem ascFactorial_two (d : ℕ) : Nat.ascFactorial d 2 = d * (d + 1) := by
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

namespace Projective3Design

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

private theorem sum_ite_eq_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Prop) [Decidable P] (a b : ι) :
    (∑ k : ι, if P ∧ a = k ∧ k = b then (1 : ℂ) else 0) = if P ∧ a = b then 1 else 0 := by
  by_cases h : P ∧ a = b
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun k _ hk =>
      ite_eq_right fun ⟨_, hak, _⟩ => hk hak.symm]
    exact ite_eq_left ⟨h.1, rfl, h.2⟩
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun k _ =>
      ite_eq_right fun ⟨hP, hak, hkb⟩ => h ⟨hP, hak.trans hkb⟩

private theorem sum_matrixTensorPow_traceLast {ι α : Type*} [Fintype ι] [Fintype α]
    (w : α → ℝ) (ψ : α → EuclideanSpace ℂ ι) (hψ : ∀ x, ‖ψ x‖ = 1) (t : ℕ) (i j : Fin t → ι) :
    (∑ k : ι, (∑ x, (w x : ℂ) • matrixTensorPow (t + 1) (pureState (ψ x)))
        (Fin.snoc i k) (Fin.snoc j k)) =
      (∑ x, (w x : ℂ) • matrixTensorPow t (pureState (ψ x))) i j := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
    Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have htr : ∑ k : ι, pureState (ψ x) k k = 1 := (isDensityMatrix_pureState (hψ x)).trace_eq_one
  calc ∑ k : ι, (w x : ℂ) * ((∏ r : Fin t, pureState (ψ x) (i r) (j r)) * pureState (ψ x) k k)
      = (w x : ℂ) * (∏ r : Fin t, pureState (ψ x) (i r) (j r)) *
          ∑ k : ι, pureState (ψ x) k k := by sum_ring
    _ = (w x : ℂ) * ∏ r : Fin t, pureState (ψ x) (i r) (j r) := by rw [htr, mul_one]

/-- Every projective 3-design is automatically a projective 2-design (obtained by partial-tracing
the third tensor copy of `thirdMoment`). -/
theorem secondMoment (D : Projective3Design ι α) :
    (∑ x, (D.weight x : ℂ) • matrixTensorPow 2 (pureState (D.state x))) =
      (((Nat.ascFactorial (Fintype.card ι) 2 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π := by
  by_cases hne : Nonempty ι
  · ext i j
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun k _ =>
      congrFun (congrFun D.thirdMoment (Fin.snoc i k)) (Fin.snoc j k)
    rw [sum_matrixTensorPow_traceLast D.weight D.state D.norm_state 2 i j] at hsum
    have hrhs_perm :
        (∑ k : ι, (∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π)
            (Fin.snoc i k) (Fin.snoc j k)) =
          ((Fintype.card ι : ℂ) + 2) *
            ((∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π) i j) := by
      have hsn0 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 0 = u 0 := by simp [Fin.snoc]
      have hsn1 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 1 = u 1 := by simp [Fin.snoc]
      have hsn2 (u : Fin 2 → ι) (k : ι) : (Fin.snoc u k : Fin 3 → ι) 2 = k := by simp [Fin.snoc]
      have hswap (a b c d : ι) :
          (∑ k : ι, if a = k ∧ b = c ∧ k = d then (1 : ℂ) else 0) =
            if a = d ∧ b = c then 1 else 0 := by
        simpa only [and_assoc, and_left_comm, and_comm] using sum_ite_eq_and_eq (b = c) a d
      change (∑ k : ι, (∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π)
        (Fin.snoc i k : Fin 3 → ι) (Fin.snoc j k : Fin 3 → ι)) = _
      simp_rw [sum_perm3_apply, sum_perm2_apply, hsn0, hsn1, hsn2, and_true]
      simp only [Finset.sum_add_distrib, hswap, sum_ite_eq_and_eq, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      by_cases ha : i 0 = j 0 ∧ i 1 = j 1 <;> by_cases hb : i 0 = j 1 ∧ i 1 = j 0 <;>
        simp only [ha, hb, ↓reduceIte] <;> ring
    rw [hsum]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hrhs_perm, ascFactorial_three, ascFactorial_two]
    have hd2 : ((Fintype.card ι : ℂ) + 2) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι + 1)
    push_cast
    field_simp [hd2]
  · ext i j
    exact False.elim (hne ⟨i 0⟩)

private theorem firstMoment (D : Projective3Design ι α) :
    (∑ x, (D.weight x : ℂ) • pureState (D.state x)) =
      ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ) := by
  by_cases hne : Nonempty ι
  · ext u v
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset ι)) rfl fun k _ =>
      congrFun (congrFun D.secondMoment (Fin.snoc (fun _ : Fin 1 => u) k))
        (Fin.snoc (fun _ : Fin 1 => v) k)
    rw [sum_matrixTensorPow_traceLast D.weight D.state D.norm_state 1
      (fun _ => u) (fun _ => v)] at hsum
    have hrhs_perm :
        (∑ k : ι, (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π)
            (Fin.snoc (fun _ : Fin 1 => u) k) (Fin.snoc (fun _ : Fin 1 => v) k)) =
          ((Fintype.card ι : ℂ) + 1) * (1 : Matrix ι ι ℂ) u v := by
      have hsn0 (w k : ι) : (Fin.snoc (fun _ : Fin 1 => w) k : Fin 2 → ι) 0 = w := by
        simp [Fin.snoc]
      have hsn1 (w k : ι) : (Fin.snoc (fun _ : Fin 1 => w) k : Fin 2 → ι) 1 = k := by
        simp [Fin.snoc]
      change (∑ k : ι, (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π)
        (Fin.snoc (fun _ : Fin 1 => u) k : Fin 2 → ι)
        (Fin.snoc (fun _ : Fin 1 => v) k : Fin 2 → ι)) = _
      simp_rw [sum_perm2_apply, hsn0, hsn1, and_true]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Matrix.one_apply]
      have hswap : (∑ k : ι, if u = k ∧ k = v then (1 : ℂ) else 0) = if u = v then 1 else 0 := by
        simpa only [true_and] using sum_ite_eq_and_eq True u v
      rw [hswap]
      ring
    have hlhs : (∑ x, (D.weight x : ℂ) • pureState (D.state x)) u v =
        (∑ x, (D.weight x : ℂ) • matrixTensorPow 1 (pureState (D.state x)))
          (fun _ => u) (fun _ => v) := by simp [matrixTensorPow_apply]
    rw [hlhs, hsum]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hrhs_perm, ascFactorial_two]
    have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
    push_cast
    field_simp [hd1]
  · ext u v
    exact False.elim (hne ⟨u⟩)

/-- Canonical `POVM α ι` induced by a projective 3-design, with effects
`E_x = (d * weight x) • |ψ_x⟩⟨ψ_x|`. -/
@[expose] noncomputable def toPOVM [Nonempty ι] (D : Projective3Design ι α) : POVM α ι where
  effect x := (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x)
  posSemidef x := by
    change (((Fintype.card ι : ℝ) * D.weight x : ℝ) • pureState (D.state x)).PosSemidef
    exact (posSemidef_pureState (D.state x)).smul
      (mul_nonneg (Nat.cast_nonneg _) (D.weight_nonneg x))
  sum_effect := by
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hfactor :
        (∑ x, (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x)) =
          (Fintype.card ι : ℂ) • ∑ x, (D.weight x : ℂ) • pureState (D.state x) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_smul]
      push_cast
      rfl
    rw [hfactor, D.firstMoment, smul_smul, mul_inv_cancel₀ hd, one_smul]

/-- Effect formula for `Projective3Design.toPOVM`. -/
@[simp]
theorem toPOVM_effect [Nonempty ι] (D : Projective3Design ι α) (x : α) :
    D.toPOVM.effect x =
      (((Fintype.card ι : ℝ) * D.weight x : ℝ) : ℂ) • pureState (D.state x) := by rfl

private theorem densityProb_toPOVM [Nonempty ι] (D : Projective3Design ι α) (ρ : Matrix ι ι ℂ)
    (x : α) :
    D.toPOVM.densityProb ρ x =
      (Fintype.card ι : ℝ) * D.weight x * (pureState (D.state x) * ρ).trace.re := by
  rw [POVM.densityProb, toPOVM_effect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- The projective 3-design measurement channel equals `depolShadowChannel`
([HuangKuengPreskill2020], Eq. (S41), p. 24). -/
theorem channel_eq (D : Projective3Design ι α) (A : Matrix ι ι ℂ) :
    (∑ x, ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * A).trace) •
        pureState (D.state x)) = depolShadowChannel A := by
  by_cases hne : Nonempty ι
  · ext u v
    have hrhs :
        (∑ a : ι, ∑ b : ι, (∑ π : Equiv.Perm (Fin 2), permOperator (ι := ι) 2 π)
            (Fin.cons u (fun _ => a)) (Fin.cons v (fun _ => b)) * A b a) =
          A.trace * (1 : Matrix ι ι ℂ) u v + A u v := by
      simp_rw [sum_perm2_apply, Fin.cons_zero, Fin.cons_one, add_mul, Finset.sum_add_distrib]
      have hterm1 : (∑ a : ι, ∑ b : ι, (if u = v ∧ a = b then (1 : ℂ) else 0) * A b a) =
          A.trace * (1 : Matrix ι ι ℂ) u v := by
        by_cases huv : u = v <;> simp [huv, Matrix.trace, Matrix.diag_apply, Matrix.one_apply]
      have hterm2 : (∑ a : ι, ∑ b : ι, (if u = b ∧ a = v then (1 : ℂ) else 0) * A b a) = A u v := by
        rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ v) fun a _ hav =>
          Finset.sum_eq_zero fun b _ => by simp [hav]]
        rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun b _ hbu => by simp [Ne.symm hbu]]
        simp
      rw [hterm1, hterm2]
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (∑ x, ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * A).trace) •
            pureState (D.state x)) u v
        = (Fintype.card ι : ℂ) * ∑ a : ι, ∑ b : ι,
            (∑ x, (D.weight x : ℂ) • matrixTensorPow 2 (pureState (D.state x)))
              (Fin.cons u (fun _ => a)) (Fin.cons v (fun _ => b)) * A b a := by
          sum_ring [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
            Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one, Matrix.trace, Matrix.diag_apply,
            Matrix.mul_apply]
      _ = (Fintype.card ι : ℂ) * ((((Nat.ascFactorial (Fintype.card ι) 2 : ℕ) : ℂ))⁻¹ *
            (A.trace * (1 : Matrix ι ι ℂ) u v + A u v)) := by
          simp_rw [D.secondMoment, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
            hrhs]
      _ = depolShadowChannel A u v := by
          simp only [depolShadowChannel, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
            ascFactorial_two]
          push_cast
          field_simp [hd]
          ring
  · ext u v
    exact False.elim (hne ⟨u⟩)

/-- Classical shadow snapshot `ρ̂_x = M_d⁻¹(|ψ_x⟩⟨ψ_x|) = (d + 1) |ψ_x⟩⟨ψ_x| - I`. -/
@[expose] noncomputable def snapshot (D : Projective3Design ι α) (x : α) : Matrix ι ι ℂ :=
  depolShadowChannelInv (pureState (D.state x))

/-- Explicit formula `D.snapshot x = (d + 1) |ψ_x⟩⟨ψ_x| - I`. -/
theorem snapshot_eq (D : Projective3Design ι α) (x : α) :
    D.snapshot x = ((Fintype.card ι : ℂ) + 1) • pureState (D.state x) - 1 := by
  rw [snapshot, depolShadowChannelInv, (isDensityMatrix_pureState (D.norm_state x)).trace_eq_one,
    one_smul]

/-- Every projective 3-design snapshot is Hermitian. -/
theorem snapshot_isHermitian (D : Projective3Design ι α) (x : α) :
    (D.snapshot x).IsHermitian :=
  depolShadowChannelInv_isHermitian (posSemidef_pureState (D.state x)).isHermitian

/-- Every projective 3-design snapshot has trace `1`. -/
theorem trace_snapshot (D : Projective3Design ι α) (x : α) : (D.snapshot x).trace = 1 := by
  rw [snapshot, trace_depolShadowChannelInv,
    (isDensityMatrix_pureState (D.norm_state x)).trace_eq_one]

/-- Unbiasedness of the projective 3-design classical shadow snapshot: `E[ρ̂_x] = ρ`. -/
theorem expect_snapshot_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ x, (D.toPOVM.densityProb ρ x : ℂ) • D.snapshot x) = ρ := by
  have hprob (x : α) : (D.toPOVM.densityProb ρ x : ℂ) =
      (Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * ρ).trace := by
    rw [D.densityProb_toPOVM ρ x]
    push_cast
    exact congrArg _ (Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
      (posSemidef_pureState (D.state x)).isHermitian hρ.posSemidef.isHermitian)
  simp_rw [hprob, snapshot]
  have hlin (c : α → ℂ) (B : α → Matrix ι ι ℂ) :
      (∑ x, c x • depolShadowChannelInv (B x)) = depolShadowChannelInv (∑ x, c x • B x) := by
    rw [depolShadowChannelInv, Finset.smul_sum, Matrix.trace_sum, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [depolShadowChannelInv, Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul, smul_smul,
      smul_smul, mul_comm ((Fintype.card ι : ℂ) + 1)]
  rw [hlin, D.channel_eq, depolShadowChannelInv_comp]

/-- Unbiasedness of the projective 3-design observable estimator
`E[Tr(O ρ̂_x)] = Tr(O ρ)`. -/
theorem expect_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ x, D.toPOVM.densityProb ρ x * (O * D.snapshot x).trace.re) = (O * ρ).trace.re := by
  have hC :
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * (O * D.snapshot x).trace) = (O * ρ).trace := by
    conv_rhs => rw [← D.expect_snapshot_eq hρ]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa only [Complex.re_ofReal_mul] using hre

private theorem sum_fin3 {ι M : Type*} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → M) :
    ∑ j : Fin 3 → ι, f (j 0) (j 1) (j 2) = ∑ a : ι, ∑ b : ι, ∑ c : ι, f a b c := by
  let e : (Fin 3 → ι) ≃ ι × ι × ι :=
    { toFun := fun j => (j 0, j 1, j 2)
      invFun := fun (a, b, c) r => match r with | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c
      left_inv := fun j => funext fun r => by fin_cases r <;> rfl
      right_inv := fun (_, _, _) => rfl }
  exact (Fintype.sum_equiv e (fun j => f (j 0) (j 1) (j 2)) (fun (a, b, c) => f a b c)
    (fun _ => rfl)).trans (by simp only [Fintype.sum_prod_type])

private theorem sum_permOperator_contract_three (A B C : Matrix ι ι ℂ) :
    (∑ π : Equiv.Perm (Fin 3), ∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
      permOperator (ι := ι) 3 π i j * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) =
    A.trace * B.trace * C.trace + (A * B).trace * C.trace +
      (A * C).trace * B.trace + A.trace * (B * C).trace +
      (A * B * C).trace + (A * C * B).trace := by
  have hperm_eval (π : Equiv.Perm (Fin 3)) :
      (∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
        permOperator (ι := ι) 3 π i j * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) =
        ∑ j : Fin 3 → ι, A (j 0) (j (π 0)) * B (j 1) (j (π 1)) * C (j 2) (j (π 2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single_of_mem (fun r => j (π r)) (Finset.mem_univ _) fun i _ hne => by
      simp [permOperator_apply, show ¬ ∀ r : Fin 3, i r = j (π r) from fun h => hne (funext h)]]
    simp [permOperator_apply]
  have htr2 (X Y Z : Matrix ι ι ℂ) :
      (∑ x : ι, ∑ y : ι, ∑ z : ι, X x y * Y y x * Z z z) = (X * Y).trace * Z.trace := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h1 : (∑ j : Fin 3 → ι, A (j 0) (j 0) * B (j 1) (j 1) * C (j 2) (j 2)) =
      A.trace * B.trace * C.trace := by
    rw [sum_fin3 (fun x y z => A x x * B y y * C z z)]
    sum_ring [Matrix.trace, Matrix.diag_apply]
  have h2 : (∑ j : Fin 3 → ι, A (j 0) (j 1) * B (j 1) (j 0) * C (j 2) (j 2)) =
      (A * B).trace * C.trace :=
    (sum_fin3 (fun x y z => A x y * B y x * C z z)).trans (htr2 A B C)
  have h3 : (∑ j : Fin 3 → ι, A (j 0) (j 2) * B (j 1) (j 1) * C (j 2) (j 0)) =
      (A * C).trace * B.trace := by
    rw [sum_fin3 (fun x y z => A x z * B y y * C z x)]
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h4 : (∑ j : Fin 3 → ι, A (j 0) (j 0) * B (j 1) (j 2) * C (j 2) (j 1)) =
      A.trace * (B * C).trace := by
    rw [sum_fin3 (fun x y z => A x x * B y z * C z y)]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h5 : (∑ j : Fin 3 → ι, A (j 0) (j 1) * B (j 1) (j 2) * C (j 2) (j 0)) =
      (A * B * C).trace := by
    rw [sum_fin3 (fun x y z => A x y * B y z * C z x)]
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have h6 : (∑ j : Fin 3 → ι, A (j 0) (j 2) * B (j 1) (j 0) * C (j 2) (j 1)) =
      (A * C * B).trace := by
    rw [sum_fin3 (fun x y z => A x z * B y x * C z y)]
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [hperm_eval]
  rw [sum_perm_fin3_apply (fun a b c =>
    ∑ j : Fin 3 → ι, A (j 0) (j a) * B (j 1) (j b) * C (j 2) (j c)), h1, h2, h3, h4, h5, h6]

private theorem sum_weight_mul_trace_three (D : Projective3Design ι α) (A B C : Matrix ι ι ℂ) :
    (∑ x, (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
        (pureState (D.state x) * B).trace * (pureState (D.state x) * C).trace) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ *
        (A.trace * B.trace * C.trace + (A * B).trace * C.trace +
          (A * C).trace * B.trace + A.trace * (B * C).trace +
          (A * B * C).trace + (A * C * B).trace) := by
  calc (∑ x, (D.weight x : ℂ) * (pureState (D.state x) * A).trace *
          (pureState (D.state x) * B).trace * (pureState (D.state x) * C).trace)
      = ∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
          (∑ x, (D.weight x : ℂ) • matrixTensorPow 3 (pureState (D.state x))) i j *
            (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2)) := by
        symm
        simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul,
          Fin.prod_univ_three, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2
          ext j
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        let P := pureState (D.state x)
        have h1 (j : Fin 3 → ι) :
            ∑ i : Fin 3 → ι, (D.weight x : ℂ) * (P (i 0) (j 0) * P (i 1) (j 1) * P (i 2) (j 2)) *
                (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2)) =
              (D.weight x : ℂ) * (A * P) (j 0) (j 0) *
                (B * P) (j 1) (j 1) * (C * P) (j 2) (j 2) := by
          rw [sum_fin3 (fun i0 i1 i2 =>
            (D.weight x : ℂ) * (P i0 (j 0) * P i1 (j 1) * P i2 (j 2)) *
              (A (j 0) i0 * B (j 1) i1 * C (j 2) i2))]
          sum_ring [Matrix.mul_apply]
        rw [Finset.sum_congr rfl fun j _ => h1 j,
          sum_fin3 (fun j0 j1 j2 =>
            (D.weight x : ℂ) * (A * P) j0 j0 * (B * P) j1 j1 * (C * P) j2 j2),
          Matrix.trace_mul_comm P A, Matrix.trace_mul_comm P B, Matrix.trace_mul_comm P C]
        sum_ring [Matrix.trace, Matrix.diag_apply]
    _ = (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ *
          (∑ π : Equiv.Perm (Fin 3), ∑ i : Fin 3 → ι, ∑ j : Fin 3 → ι,
            permOperator (ι := ι) 3 π i j * (A (j 0) (i 0) * B (j 1) (i 1) * C (j 2) (i 2))) := by
        simp_rw [D.thirdMoment, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        sum_ring
    _ = _ := by rw [sum_permOperator_contract_three A B C]

/-- Exact second moment of the traceless projective 3-design estimator
([HuangKuengPreskill2020], Eq. (S43), p. 24). -/
theorem secondMoment_traceless_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((tracelessPart O * D.snapshot x).trace.re) ^ 2) =
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
        ((tracelessPart O * tracelessPart O).trace.re +
          2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hO0tr : O0.trace = 0 := trace_tracelessPart O
  have hC :
      (∑ x, (D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2) =
        (((Fintype.card ι : ℂ) + 1) / ((Fintype.card ι : ℂ) + 2)) *
          ((O0 * O0).trace + 2 * (ρ * (O0 * O0)).trace) := by
    have hterm (x : α) :
        (D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2 =
          (Fintype.card ι : ℂ) * ((Fintype.card ι : ℂ) + 1) ^ 2 *
            ((D.weight x : ℂ) * (pureState (D.state x) * ρ).trace *
              (pureState (D.state x) * O0).trace * (pureState (D.state x) * O0).trace) := by
      have hsnap : (O0 * D.snapshot x).trace =
          ((Fintype.card ι : ℂ) + 1) * (pureState (D.state x) * O0).trace := by
        rw [D.snapshot_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub,
          Matrix.trace_smul, hO0tr, sub_zero, smul_eq_mul, Matrix.trace_mul_comm]
      have hre : ((pureState (D.state x) * ρ).trace.re : ℂ) = (pureState (D.state x) * ρ).trace :=
        Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
          (posSemidef_pureState (D.state x)).isHermitian hρ.posSemidef.isHermitian
      rw [D.densityProb_toPOVM ρ x]
      push_cast
      rw [hre, hsnap]
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, D.sum_weight_mul_trace_three ρ O0 O0, hρ.trace_eq_one, hO0tr,
      ascFactorial_three, Matrix.mul_assoc]
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hd1 : ((Fintype.card ι : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (Fintype.card ι)
    have hd2 : ((Fintype.card ι : ℂ) + 2) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (Fintype.card ι + 1)
    push_cast
    field_simp [hd, hd1, hd2]
    ring
  have hO0sq : (O0 * O0).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hO0.eq]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hlhs : ∑ x, ((D.toPOVM.densityProb ρ x : ℂ) * ((O0 * D.snapshot x).trace) ^ 2).re =
      ∑ x, D.toPOVM.densityProb ρ x * ((O0 * D.snapshot x).trace.re) ^ 2 :=
    Finset.sum_congr rfl fun x _ => by
      have hx : ((O0 * D.snapshot x).trace.re : ℂ) = (O0 * D.snapshot x).trace :=
        Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul hO0 (D.snapshot_isHermitian x)
      rw [← hx]
      simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← hlhs, hre]
  have h1 : ((O0 * O0).trace.re : ℂ) = (O0 * O0).trace :=
    Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul hO0 hO0
  have h2 : ((ρ * (O0 * O0)).trace.re : ℂ) = (ρ * (O0 * O0)).trace :=
    Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul hρ.posSemidef.isHermitian hO0sq
  conv_lhs => rw [← h1, ← h2]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_add, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  rfl

/-- Exact variance formula for a projective 3-design classical shadow estimator. -/
theorem variance_estimator_eq [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) =
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
        ((tracelessPart O * tracelessPart O).trace.re +
          2 * (ρ * (tracelessPart O * tracelessPart O)).trace.re) -
        ((tracelessPart O * ρ).trace.re) ^ 2 := by
  let O0 := tracelessPart O
  have hshift (x : α) :
      (O * D.snapshot x).trace.re - (O * ρ).trace.re =
        (O0 * D.snapshot x).trace.re - (O0 * ρ).trace.re := by
    have h1 : (O * D.snapshot x).trace - (O * ρ).trace =
        (O0 * D.snapshot x).trace - (O0 * ρ).trace := by
      simp only [O0, tracelessPart_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_smul, D.trace_snapshot x, hρ.trace_eq_one]
      ring
    simpa [Complex.sub_re] using congrArg Complex.re h1
  have hsumP : ∑ x, D.toPOVM.densityProb ρ x = 1 := by
    rw [POVM.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  calc (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2)
      = (∑ x, D.toPOVM.densityProb ρ x * ((O0 * D.snapshot x).trace.re) ^ 2) -
          2 * (O0 * ρ).trace.re *
            (∑ x, D.toPOVM.densityProb ρ x * (O0 * D.snapshot x).trace.re) +
          ((O0 * ρ).trace.re) ^ 2 * (∑ x, D.toPOVM.densityProb ρ x) := by
        simp_rw [hshift]
        sum_ring
    _ = _ := by
        rw [D.secondMoment_traceless_estimator_eq hρ hO, D.expect_estimator_eq hρ, hsumP]
        ring

/-- Universal projective 3-design shadow variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)`
([Huang, Kueng, and Preskill][HuangKuengPreskill2020]). -/
theorem variance_estimator_le [Nonempty ι] (D : Projective3Design ι α)
    {ρ O : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x, D.toPOVM.densityProb ρ x * ((O * D.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hO0sq_psd : (O0 * O0).PosSemidef := by
    simpa [hO0.eq] using Matrix.posSemidef_conjTranspose_mul_self O0
  have htr_nn : 0 ≤ (O0 * O0).trace.re := (Complex.nonneg_iff.mp hO0sq_psd.trace_nonneg).1
  have htr_le : (ρ * (O0 * O0)).trace.re ≤ (O0 * O0).trace.re := by
    have hre : 0 ≤ (((1 : Matrix ι ι ℂ) - ρ) * (O0 * O0)).trace.re :=
      (isDensityMatrix_posSemidef_one_sub hρ).re_trace_mul_nonneg hO0sq_psd
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hre
    linarith
  have htr_nn2 : 0 ≤ (ρ * (O0 * O0)).trace.re :=
    hρ.posSemidef.re_trace_mul_nonneg hO0sq_psd
  have hcoef_le : ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 2)]
    linarith
  rw [D.variance_estimator_eq hρ hO]
  nlinarith [sq_nonneg ((O0 * ρ).trace.re),
    mul_le_mul hcoef_le (show (O0 * O0).trace.re + 2 * (ρ * (O0 * O0)).trace.re ≤
      3 * (O0 * O0).trace.re by linarith) (by linarith) (by positivity)]

end Projective3Design

/-! ### Concrete `8 × 8` six-state projective 3-design on `(ℂ^2)^{⊗ 3}` -/

private theorem sum_pauliBasisMatrix_mul_apply (u v u' v' : Bool) :
    (∑ b : PauliBasis, pauliBasisMatrix b u v * pauliBasisMatrix b u' v') =
      2 * (if u = v' ∧ u' = v then (1 : ℂ) else 0) -
        (if u = v ∧ u' = v' then (1 : ℂ) else 0) := by
  rw [sum_pauliBasis]
  cases u <;> cases v <;> cases u' <;> cases v' <;> simp <;> ring

private theorem bool_three_antisym_eq (u v : Fin 3 → Bool) :
    (if u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 then (1 : ℂ) else 0) +
      (if u 0 = v 1 ∧ u 1 = v 2 ∧ u 2 = v 0 then (1 : ℂ) else 0) +
      (if u 0 = v 2 ∧ u 1 = v 0 ∧ u 2 = v 1 then (1 : ℂ) else 0) =
    (if u 0 = v 1 ∧ u 1 = v 0 ∧ u 2 = v 2 then (1 : ℂ) else 0) +
      (if u 0 = v 2 ∧ u 1 = v 1 ∧ u 2 = v 0 then (1 : ℂ) else 0) +
      (if u 0 = v 0 ∧ u 1 = v 2 ∧ u 2 = v 1 then (1 : ℂ) else 0) := by
  have hnat : ∀ a b c x y z : Bool,
      ((if a = x ∧ b = y ∧ c = z then 1 else 0) +
        (if a = y ∧ b = z ∧ c = x then 1 else 0) +
        (if a = z ∧ b = x ∧ c = y then 1 else 0) : ℕ) =
      (if a = y ∧ b = x ∧ c = z then 1 else 0) +
        (if a = z ∧ b = y ∧ c = x then 1 else 0) +
        (if a = x ∧ b = z ∧ c = y then 1 else 0) := by decide
  simpa only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using
    congrArg (Nat.cast (R := ℂ)) (hnat (u 0) (u 1) (u 2) (v 0) (v 1) (v 2))

private theorem pauliSixState_thirdMoment :
    (∑ x : PauliBasis × Bool,
      (6 : ℂ)⁻¹ • matrixTensorPow 3 (pureState (pauliEigenvec x.fst x.snd))) =
      (((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Bool) 3 π := by
  ext u v
  let d00 : ℂ := if u 0 = v 0 then 1 else 0
  let d11 : ℂ := if u 1 = v 1 then 1 else 0
  let d22 : ℂ := if u 2 = v 2 then 1 else 0
  have hmul_ite (p q : Prop) [Decidable p] [Decidable q] :
      (if p then (1 : ℂ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
    split_ifs <;> simp_all
  have hbool_sum (b : PauliBasis) :
      (∑ s : Bool, ∏ r : Fin 3, pureState (pauliEigenvec b s) (u r) (v r)) =
      (4 : ℂ)⁻¹ * (d00 * d11 * d22 +
        d00 * (pauliBasisMatrix b (u 1) (v 1) * pauliBasisMatrix b (u 2) (v 2)) +
        d11 * (pauliBasisMatrix b (u 0) (v 0) * pauliBasisMatrix b (u 2) (v 2)) +
        d22 * (pauliBasisMatrix b (u 0) (v 0) * pauliBasisMatrix b (u 1) (v 1))) := by
    rw [Fintype.sum_bool]
    simp only [Fin.prod_univ_three, pureState_pauliEigenvec, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, smul_eq_mul, d00, d11, d22]
    ring
  calc (∑ x : PauliBasis × Bool,
          (6 : ℂ)⁻¹ • matrixTensorPow 3 (pureState (pauliEigenvec x.fst x.snd))) u v
      = (24 : ℂ)⁻¹ * (2 * (d00 * (if u 1 = v 2 ∧ u 2 = v 1 then 1 else 0) +
          d11 * (if u 0 = v 2 ∧ u 2 = v 0 then 1 else 0) +
          d22 * (if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0))) := by
        simp only [Matrix.sum_apply, Matrix.smul_apply, matrixTensorPow_apply, smul_eq_mul]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hbool_sum]
        rw [← Finset.mul_sum]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_pauliBasis,
          nsmul_eq_mul, ← Finset.mul_sum, sum_pauliBasisMatrix_mul_apply, mul_sub]
        dsimp only [d00, d11, d22]
        rw [← hmul_ite (u 1 = v 1), ← hmul_ite (u 0 = v 0), ← hmul_ite (u 0 = v 0)]
        push_cast
        ring
    _ = ((((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ))⁻¹ •
          ∑ π : Equiv.Perm (Fin 3), permOperator (ι := Bool) 3 π) u v := by
        rw [Matrix.smul_apply, smul_eq_mul, sum_perm3_apply]
        have hasc : (((Nat.ascFactorial (Fintype.card Bool) 3 : ℕ) : ℂ)) = 24 := by
          rw [Fintype.card_bool, ascFactorial_three]
          norm_num
        simp only [hasc, d00, d11, d22, hmul_ite]
        have hc2 : (if u 1 = v 1 ∧ u 0 = v 2 ∧ u 2 = v 0 then (1 : ℂ) else 0) =
            if u 0 = v 2 ∧ u 1 = v 1 ∧ u 2 = v 0 then 1 else 0 := by simp only [and_left_comm]
        have hc3 : (if u 2 = v 2 ∧ u 0 = v 1 ∧ u 1 = v 0 then (1 : ℂ) else 0) =
            if u 0 = v 1 ∧ u 1 = v 0 ∧ u 2 = v 2 then 1 else 0 := by simp only [and_comm, and_assoc]
        rw [hc2, hc3]
        linear_combination -(24 : ℂ)⁻¹ * bool_three_antisym_eq u v

/-- Unconditional `d = 2` `Projective3Design` formed by the six single-qubit Pauli stabilizer
eigenstates with uniform weights `1 / 6`. -/
noncomputable def pauliSixStateDesign : Projective3Design Bool (PauliBasis × Bool) where
  weight _ := (6 : ℝ)⁻¹
  state x := pauliEigenvec x.fst x.snd
  weight_nonneg _ := by norm_num
  sum_weight := by simp [card_pauliBasis]
  norm_state x := norm_pauliEigenvec x.fst x.snd
  thirdMoment := by simpa [Complex.ofReal_inv, Complex.ofReal_ofNat] using pauliSixState_thirdMoment

/-- Weight specification for `pauliSixStateDesign`. -/
@[simp]
theorem pauliSixStateDesign_weight (x : PauliBasis × Bool) :
    pauliSixStateDesign.weight x = (6 : ℝ)⁻¹ := by rfl

/-- State specification for `pauliSixStateDesign`. -/
@[simp]
theorem pauliSixStateDesign_state (x : PauliBasis × Bool) :
    pauliSixStateDesign.state x = pauliEigenvec x.fst x.snd := by rfl

/-- The snapshot of `pauliSixStateDesign` agrees with `singleQubitSnapshot`. -/
theorem pauliSixStateDesign_snapshot_eq (b : PauliBasis) (s : Bool) :
    pauliSixStateDesign.snapshot (b, s) = singleQubitSnapshot b s := by
  rw [Projective3Design.snapshot_eq, singleQubitSnapshot_eq, Fintype.card_bool]
  norm_num

/-- Universal shadow variance bound `Var(tr(O ρ̂)) ≤ 3 tr(O₀²)` instantiated unconditionally
at `d = 2` on the six Pauli stabilizer states ([HuangKuengPreskill2020]). -/
theorem pauliSixState_variance_le {ρ O : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (hO : O.IsHermitian) :
    (∑ x : PauliBasis × Bool,
      pauliSixStateDesign.toPOVM.densityProb ρ x *
        ((O * pauliSixStateDesign.snapshot x).trace.re - (O * ρ).trace.re) ^ 2) ≤
      3 * (tracelessPart O * tracelessPart O).trace.re :=
  pauliSixStateDesign.variance_estimator_le hρ hO

/-- Exact single-qubit Pauli observable shadow variance: `Var(tr(P_b ρ̂)) = 3 - tr(P_b ρ)²`. -/
theorem pauliSixState_pauli_variance_eq {ρ : Matrix Bool Bool ℂ}
    (hρ : IsDensityMatrix ρ) (b : PauliBasis) :
    (∑ x : PauliBasis × Bool,
      pauliSixStateDesign.toPOVM.densityProb ρ x *
        ((pauliBasisMatrix b * pauliSixStateDesign.snapshot x).trace.re -
          (pauliBasisMatrix b * ρ).trace.re) ^ 2) =
      3 - ((pauliBasisMatrix b * ρ).trace.re) ^ 2 := by
  have h := pauliSixStateDesign.variance_estimator_eq hρ (pauliBasisMatrix_isHermitian b)
  have htr0 : tracelessPart (pauliBasisMatrix b) = pauliBasisMatrix b := by
    simp [tracelessPart_eq]
  rw [htr0, pauliBasisMatrix_mul_self, Matrix.mul_one, Matrix.trace_one, Fintype.card_bool,
    hρ.trace_eq_one] at h
  norm_num at h
  linarith

end

end Cslib.Quantum
