/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.PosDef

import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Bareiss
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# Computable Exact-Integer Bareiss PSD Decision Procedure and Entry Bounds

Implements a computable fraction-free Bareiss symmetric Gaussian elimination procedure
`bareissIsPSD : Matrix (Fin d) (Fin d) ℤ → Bool`, together with:

1. **Exact soundness and completeness** (`bareissIsPSD_iff_posSemidef`):
   `bareissIsPSD A = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef`.
2. **Hadamard intermediate entry and bit-length bounds** (`bareissMaxEntry_le`,
   `bareissEntryBound_size_le`): every intermediate table entry and pivot determinant stays
   bounded by `d! * (K + 1) ^ d` with bit-length `Nat.size ≤ d * (d.size + (K + 1).size) + 2`.

## Main definitions

* `Cslib.Matrix.bareissStep`, `Cslib.Matrix.bareissUnpivotedZero`, `Cslib.Matrix.bareissLoop`,
  `Cslib.Matrix.bareissIsPSD`, `Cslib.Matrix.BareissPrefixInv`: computable fraction-free
  symmetric Bareiss PSD verifier over `ℤ` and its incremental loop invariant.
* `Cslib.Matrix.bareissEntryBound`, `Cslib.Matrix.bareissMaxEntry`: Hadamard entry bound
  `d! * (K + 1) ^ d` and maximum intermediate integer magnitude visited by `bareissLoop`.

## Main results

* `Cslib.Matrix.bareissIsPSD_iff_posSemidef`: `bareissIsPSD A = true` iff `A` is PSD over `ℝ`.
* `Cslib.Matrix.BareissPrefixInv.init`, `Cslib.Matrix.BareissPrefixInv.step`,
  `Cslib.Matrix.BareissPrefixInv.neg_diag`, `Cslib.Matrix.BareissPrefixInv.terminal_iff`,
  `Cslib.Matrix.BareissPrefixInv.pDet_pos`, `Cslib.Matrix.BareissPrefixInv.entry_le`:
  incremental Bareiss soundness and Hadamard bounds.
* `Cslib.Matrix.bareissMaxEntry_le`, `Cslib.Matrix.bareissEntryBound_size_le`: polynomial
  bit-length bounds on all intermediate Bareiss table entries and pivots.
-/

public section

namespace Cslib.Matrix

open _root_.Matrix Finset
open scoped BigOperators Matrix

section ComputableVerifier

/-- One fraction-free Bareiss elimination update on unpivoted `(i, j) ∉ {used} ∪ {p}` using
positive diagonal pivot `T p p` and previous pivot determinant `pDet`. -/
@[expose] def bareissStep {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (p : Fin d) (pDet : ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j =>
    if used i || used j || i == p || j == p then 0
    else (T p p * T i j - T i p * T p j) / pDet

/-- All remaining unpivoted `(i, j)` entries of `T` vanish. -/
@[expose] def bareissUnpivotedZero {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ)
    (used : Fin d → Bool) : Bool :=
  (List.finRange d).all fun i => used i ||
    (List.finRange d).all fun j => used j || decide (T i j = 0)

/-- Recursive Bareiss PSD checker tracking remaining unpivoted count `rem`. -/
@[expose] def bareissLoop {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : ℕ → Bool
  | 0 => !((List.finRange d).any fun i => !used i && decide (T i i < 0)) &&
      bareissUnpivotedZero T used
  | rem + 1 =>
    if (List.finRange d).any fun i => !used i && decide (T i i < 0) then false
    else match (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => bareissUnpivotedZero T used
      | some p => bareissLoop (bareissStep T used p pDet) (Function.update used p true) (T p p) rem

/-- Computable exact-integer decision procedure checking whether `A ∈ ℤ^{d × d}` is symmetric
positive semidefinite. -/
@[expose] def bareissIsPSD {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) : Bool :=
  decide (Aᵀ = A) && bareissLoop A (fun _ => false) 1 d

/-- Worst-case Hadamard intermediate magnitude bound `d! * (K + 1) ^ d`. -/
@[expose] def bareissEntryBound (d K : ℕ) : ℕ :=
  d.factorial * (K + 1) ^ d

/-- Maximum integer magnitude among `|pDet|`, active unpivoted entries of `T`, and all future
intermediate tables visited by `bareissLoop`. -/
@[expose] def bareissMaxEntry {d : ℕ} (T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : ℕ → ℕ
  | 0 => max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
      if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0)
  | rem + 1 =>
    let cur := max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
      if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0)
    if (List.finRange d).any fun i => !used i && decide (T i i < 0) then cur
    else match (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => cur
      | some p => max cur (bareissMaxEntry (bareissStep T used p pDet)
          (Function.update used p true) (T p p) rem)

end ComputableVerifier

section SchurComplementEquiv

private noncomputable def splitUnpivotedEquiv {d k : ℕ} (S : Fin k → Fin d)
    (hS : Function.Injective S) :
    Fin k ⊕ { i : Fin d // ∀ a : Fin k, S a ≠ i } ≃ Fin d :=
  Equiv.ofBijective (Sum.elim S Subtype.val)
    ⟨by
      rintro (a₁ | i₁) (a₂ | i₂) h
      · exact congrArg Sum.inl (hS h)
      · exact False.elim (i₂.property a₁ h)
      · exact False.elim (i₁.property a₂ h.symm)
      · exact congrArg Sum.inr (Subtype.ext h),
    fun j => by
      classical
      by_cases h : ∃ a : Fin k, S a = j
      · exact ⟨Sum.inl h.choose, h.choose_spec⟩
      · exact ⟨Sum.inr ⟨j, not_exists.mp h⟩, rfl⟩⟩

private noncomputable def schurComp {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (S : Fin k → Fin d) :
    Matrix { i : Fin d // ∀ a, S a ≠ i } { i : Fin d // ∀ a, S a ≠ i } ℝ :=
  Matrix.of fun i j =>
    A i.val j.val - (fun a => A i.val (S a)) ⬝ᵥ ((A.submatrix S S)⁻¹ *ᵥ fun a => A (S a) j.val)

private theorem dotProduct_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix β β ℝ) (e : α ≃ β) (x : β → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = (x ∘ e) ⬝ᵥ (A.submatrix e e *ᵥ (x ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply]
  refine (Fintype.sum_equiv e _ _ fun z => ?_).symm
  exact congrArg (x (e z) * ·) (Fintype.sum_equiv e _ _ fun _ => rfl)

private theorem fromBlocks_quad_identity {k m : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB_sym : Bᵀ = B) (hB_det : B.det ≠ 0) (C : Matrix (Fin k) (Fin m) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (y₁ : Fin k → ℝ) (y₂ : Fin m → ℝ) :
    let w := y₁ + B⁻¹ *ᵥ (C *ᵥ y₂)
    Sum.elim y₁ y₂ ⬝ᵥ (Matrix.fromBlocks B C Cᵀ D *ᵥ Sum.elim y₁ y₂) =
      w ⬝ᵥ (B *ᵥ w) + y₂ ⬝ᵥ ((D - Cᵀ * B⁻¹ * C) *ᵥ y₂) := by
  intro w
  have hBBinv : B *ᵥ (B⁻¹ *ᵥ (C *ᵥ y₂)) = C *ᵥ y₂ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_det), one_mulVec]
  have hct (z : Fin k → ℝ) : y₂ ⬝ᵥ (Cᵀ *ᵥ z) = z ⬝ᵥ (C *ᵥ y₂) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
  have hcross : (B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (B *ᵥ y₁) = y₁ ⬝ᵥ (C *ᵥ y₂) := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hB_sym, hBBinv, dotProduct_comm]
  have hquad : (B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (C *ᵥ y₂) =
      y₂ ⬝ᵥ ((Cᵀ * B⁻¹ * C) *ᵥ y₂) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hct]
  simp only [w, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hcross, hBBinv, hquad,
    Matrix.sub_mulVec, dotProduct_sub, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  rw [show Sum.elim y₁ y₂ ⬝ᵥ Sum.elim (B *ᵥ y₁ + C *ᵥ y₂) (Cᵀ *ᵥ y₁ + D *ᵥ y₂) =
      y₁ ⬝ᵥ (B *ᵥ y₁) + y₁ ⬝ᵥ (C *ᵥ y₂) + y₂ ⬝ᵥ (Cᵀ *ᵥ y₁) + y₂ ⬝ᵥ (D *ᵥ y₂) by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      mul_add, Finset.sum_add_distrib]
    ring, hct y₁]
  ring

private theorem sym_entry {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hAsym : Aᵀ = A) (u v : Fin d) :
    A v u = A u v :=
  congrFun (congrFun hAsym u) v

private theorem schurComp_isHermitian {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} : (schurComp A S).IsHermitian := by
  have hBinv : (A.submatrix S S)⁻¹ᵀ = (A.submatrix S S)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,
      show (A.submatrix S S)ᵀ = A.submatrix S S from ext fun a b => sym_entry hAsym (S a) (S b)]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, schurComp, Matrix.of_apply, sym_entry hAsym i.val j.val]
  congr 1
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hBinv, dotProduct_comm]
  congr 1
  · exact funext fun a => sym_entry hAsym _ _
  · exact congrArg _ (funext fun a => sym_entry hAsym _ _)

private theorem submatrix_schur_quad_eq {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : (A.submatrix S S).PosDef) :
    let U := { i : Fin d // ∀ a : Fin k, S a ≠ i }
    let eU := Fintype.equivFin U
    let e := (Equiv.sumCongr (Equiv.refl (Fin k)) eU.symm).trans (splitUnpivotedEquiv S hS)
    let B := A.submatrix S S
    let C : Matrix (Fin k) (Fin (Fintype.card U)) ℝ := Matrix.of fun a j => A (S a) (eU.symm j).val
    ∀ (y₁ : Fin k → ℝ) (y₂ : Fin (Fintype.card U) → ℝ),
      (Sum.elim y₁ y₂) ⬝ᵥ (A.submatrix e e *ᵥ Sum.elim y₁ y₂) =
        (y₁ + B⁻¹ *ᵥ (C *ᵥ y₂)) ⬝ᵥ (B *ᵥ (y₁ + B⁻¹ *ᵥ (C *ᵥ y₂))) +
          y₂ ⬝ᵥ ((schurComp A S).submatrix eU.symm eU.symm *ᵥ y₂) := by
  intro U eU e B C y₁ y₂
  let D : Matrix (Fin (Fintype.card U)) (Fin (Fintype.card U)) ℝ :=
    Matrix.of fun i j => A (eU.symm i).val (eU.symm j).val
  have hB_sym : Bᵀ = B := Matrix.ext fun a b => sym_entry hAsym (S a) (S b)
  have hsub : A.submatrix e e = Matrix.fromBlocks B C Cᵀ D := by
    ext (a | i) (b | j) <;> first | rfl | exact sym_entry hAsym (S b) (eU.symm i).val
  have hSchur_eq : (schurComp A S).submatrix eU.symm eU.symm = D - Cᵀ * B⁻¹ * C := by
    ext i j
    sum_ring [schurComp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.sub_apply, D,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, C, B,
      fun b => sym_entry hAsym (eU.symm i).val (S b)]
  rw [hsub, hSchur_eq]
  exact fromBlocks_quad_identity B hB_sym hB_pd.det_pos.ne' C D y₁ y₂

private theorem posSemidef_iff_schurComp {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : (A.submatrix S S).PosDef) :
    A.PosSemidef ↔ (schurComp A S).PosSemidef := by
  let U := { i : Fin d // ∀ a : Fin k, S a ≠ i }
  let eU := Fintype.equivFin U
  let e := (Equiv.sumCongr (Equiv.refl (Fin k)) eU.symm).trans (splitUnpivotedEquiv S hS)
  let B := A.submatrix S S
  let C : Matrix (Fin k) (Fin (Fintype.card U)) ℝ := Matrix.of fun a j => A (S a) (eU.symm j).val
  have hq := submatrix_schur_quad_eq hAsym hS hB_pd
  refine ⟨fun hA => Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (schurComp_isHermitian hAsym)
    fun u => ?_, fun hS_psd => Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]) fun x => ?_⟩
  · let y₂ := u ∘ eU.symm
    let y₁ := -(B⁻¹ *ᵥ (C *ᵥ y₂))
    have h1 := hq y₁ y₂
    rw [neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero, zero_add,
      ← dotProduct_submatrix_equiv (schurComp A S) eU.symm u] at h1
    rw [star_trivial, ← h1]
    simpa only [star_trivial] using (hA.submatrix e).dotProduct_mulVec_nonneg (Sum.elim y₁ y₂)
  · have hy : x ∘ e = Sum.elim (x ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inr) :=
      funext fun z => by rcases z with _ | _ <;> rfl
    rw [star_trivial, dotProduct_submatrix_equiv A e x, hy, hq]
    exact add_nonneg
      (by simpa only [star_trivial] using hB_pd.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa only [star_trivial] using (hS_psd.submatrix eU.symm).dotProduct_mulVec_nonneg _)

private theorem posDef_snoc_of_schur_pos {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d}
    (hB_pd : (A.submatrix S S).PosDef) {p : Fin d} (hp : ∀ a : Fin k, S a ≠ p)
    (hsp : 0 < schurComp A S ⟨p, hp⟩ ⟨p, hp⟩) :
    (A.submatrix (Fin.snoc S p) (Fin.snoc S p)).PosDef := by
  let B := A.submatrix S S
  let C : Matrix (Fin k) (Fin 1) ℝ := Matrix.of fun a _ => A (S a) p
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ => A p p
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hB_sym : Bᵀ = B := Matrix.ext fun a b => sym_entry hAsym (S a) (S b)
  have hsub : (A.submatrix (Fin.snoc S p) (Fin.snoc S p)).submatrix e e =
      Matrix.fromBlocks B C Cᵀ D := by
    have hca (a : Fin k) : (Fin.snoc S p : Fin (k + 1) → Fin d) (Fin.castAdd 1 a) = S a :=
      Fin.snoc_castSucc (α := fun _ => Fin d) p S a
    have hna (i : Fin 1) : (Fin.snoc S p : Fin (k + 1) → Fin d) (Fin.natAdd k i) = p := by
      rw [show Fin.natAdd k i = Fin.last k from Fin.ext (by simp)]
      exact Fin.snoc_last (α := fun _ => Fin d) p S
    ext (a | i) (b | j) <;>
      simp only [B, C, D, e, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.transpose_apply, Matrix.of_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, hca, hna]
    exact sym_entry hAsym (S b) p
  have hSchur1 : (D - Cᵀ * B⁻¹ * C) 0 0 = schurComp A S ⟨p, hp⟩ ⟨p, hp⟩ := by
    sum_ring [D, C, B, schurComp, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.mulVec, dotProduct, fun a => sym_entry hAsym p (S a)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact Matrix.ext fun _ _ => sym_entry hAsym _ _) fun x hx => ?_
  set y := x ∘ e
  have hy : y = Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) :=
    funext fun z => by rcases z with _ | _ <;> rfl
  rw [star_trivial, dotProduct_submatrix_equiv _ e x, show x ∘ e = y from rfl, hy, hsub,
    fromBlocks_quad_identity B hB_sym hB_pd.det_pos.ne' C D (y ∘ Sum.inl) (y ∘ Sum.inr)]
  rw [show (y ∘ Sum.inr) ⬝ᵥ ((D - Cᵀ * B⁻¹ * C) *ᵥ (y ∘ Sum.inr)) =
      y (Sum.inr 0) ^ 2 * schurComp A S ⟨p, hp⟩ ⟨p, hp⟩ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Function.comp_apply, hSchur1]
      ring]
  by_cases hy2 : y (Sum.inr 0) = 0
  · have hyr : y ∘ Sum.inr = 0 := funext fun j => Subsingleton.elim j 0 ▸ hy2
    have hyl : y ∘ Sum.inl ≠ 0 := fun h0 => hx <| funext fun i => by
      have hi : y (e.symm i) = 0 := by
        cases h : e.symm i with
        | inl a => exact congrFun h0 a
        | inr j => exact congrFun hyr j
      simpa [y] using hi
    simpa [hyr, hy2] using hB_pd.dotProduct_mulVec_pos hyl
  · exact add_pos_of_nonneg_of_pos
      (by simpa only [star_trivial] using hB_pd.posSemidef.dotProduct_mulVec_nonneg _)
      (mul_pos (sq_pos_of_ne_zero hy2) hsp)

end SchurComplementEquiv

section BareissSoundnessAndCompleteness

/-- Invariant characterizing valid intermediate tables `(T, used, pDet)` during unpivoted
symmetric fraction-free Bareiss elimination on `A`. -/
def BareissPrefixInv {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) : Prop :=
  Aᵀ = A ∧
  ∃ (k : ℕ) (S : Fin k → Fin d),
    Function.Injective S ∧
    (∀ i : Fin d, used i = true ↔ ∃ a : Fin k, S a = i) ∧
    pDet = Matrix.pivotDet A S S ∧
    0 < pDet ∧
    ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef ∧
    (∀ i j : Fin d, used i = false → used j = false → T i j = Matrix.bareissMatrix A S S i j) ∧
    (∀ i j : Fin d, used i = true ∨ used j = true → T i j = 0)

private structure BareissWitness {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) where
  hAsym : Aᵀ = A
  k : ℕ
  S : Fin k → Fin d
  hSinj : Function.Injective S
  hused : ∀ i : Fin d, used i = true ↔ ∃ a : Fin k, S a = i
  hpDet : pDet = Matrix.pivotDet A S S
  hpDet_pos : 0 < pDet
  hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef
  hT : ∀ i j : Fin d, used i = false → used j = false → T i j = Matrix.bareissMatrix A S S i j
  hZ : ∀ i j : Fin d, used i = true ∨ used j = true → T i j = 0

private theorem BareissWitness.unpivoted {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ}
    {used : Fin d → Bool} {pDet : ℤ} (w : BareissWitness A T used pDet) {i : Fin d}
    (hi : used i = false) : ∀ a : Fin w.k, w.S a ≠ i :=
  fun a ha => Bool.false_ne_true (hi.symm.trans ((w.hused i).mpr ⟨a, ha⟩))

private theorem BareissPrefixInv.elim {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ}
    {used : Fin d → Bool} {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) {P : Prop}
    (h : BareissWitness A T used pDet → P) : P := by
  obtain ⟨hAsym, k, S, hSinj, hrest⟩ := hInv
  obtain ⟨hused, hpDet, hpDet_pos, hrest⟩ := hrest
  obtain ⟨hB_pd, hT, hZ⟩ := hrest
  exact h { hAsym, k, S, hSinj, hused, hpDet, hpDet_pos, hB_pd, hT, hZ }

private def bareissInv {d : ℕ} (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool)
    (pDet : ℤ) (rem : ℕ) : Prop :=
  BareissPrefixInv A T used pDet ∧ rem = (Finset.univ.filter fun i : Fin d => used i = false).card

private theorem schurComp_eq_bareiss_div {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    {S : Fin k → Fin d} (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef)
    {i j : Fin d} (hi : ∀ a, S a ≠ i) (hj : ∀ a, S a ≠ j) :
    ((Matrix.pivotDet A S S : ℤ) : ℝ) *
        schurComp (A.map (Int.cast : ℤ → ℝ)) S ⟨i, hi⟩ ⟨j, hj⟩ =
      ((Matrix.bareissMatrix A S S i j : ℤ) : ℝ) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let A_R := A.map f
  let eqU : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    (Equiv.sumCongr (Equiv.refl (Fin k)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  have hsnoc : (Matrix.border (A_R.submatrix S S) (fun a => A_R (S a) j)
      (fun a => A_R i (S a)) (A_R i j)).det =
      (A_R.submatrix (Fin.snoc S i) (Fin.snoc S j)).det := by
    have heq_l (a : Fin k) : eqU (Sum.inl a) = a.castSucc := rfl
    have heq_r (u : Unit) : eqU (Sum.inr u) = Fin.last k := rfl
    rw [← Matrix.det_submatrix_equiv_self eqU]
    refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
    rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩ <;>
      simp [Matrix.border, Matrix.submatrix_apply, heq_l, heq_r]
  have hbar : (A_R.submatrix (Fin.snoc S i) (Fin.snoc S j)).det =
      ((Matrix.bareissMatrix A S S i j : ℤ) : ℝ) :=
    (Matrix.bareissMatrix_nonPivot A_R S hi j).symm.trans
      (congrFun (congrFun (Matrix.map_bareissMatrix f A S S).symm i) j)
  rw [show ((Matrix.pivotDet A S S : ℤ) : ℝ) = (A_R.submatrix S S).det from
      Matrix.map_pivotDet f A S S,
    ← hbar, ← hsnoc]
  exact (Matrix.det_border hB_pd.det_pos.ne' (fun a => A_R (S a) j)
    (fun a => A_R i (S a)) (A_R i j)).symm

private theorem int_map_sym {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A) :
    (A.map (Int.cast : ℤ → ℝ))ᵀ = A.map Int.cast :=
  Matrix.ext fun a b => congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hAsym a) b)

private theorem submatrix_int_pd {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {S : Fin k → Fin d}
    (hB : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) :
    ((A.map (Int.cast : ℤ → ℝ)).submatrix S S).PosDef := by
  simpa [Matrix.submatrix_map] using hB

private theorem neg_diag_not_posSemidef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) (hp : 0 < Matrix.pivotDet A S S)
    {i : Fin d} (hi : ∀ a, S a ≠ i) (hneg : Matrix.bareissMatrix A S S i i < 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rw [posSemidef_iff_schurComp (int_map_sym hAsym) hS (submatrix_int_pd hB_pd)]
  intro hSc
  have hnn : (0 : ℝ) ≤ (Matrix.bareissMatrix A S S i i : ℤ) :=
    schurComp_eq_bareiss_div hB_pd hi hi ▸ mul_nonneg (Int.cast_pos.mpr hp).le hSc.diag_nonneg
  exact not_lt.mpr hnn (Int.cast_lt_zero.mpr hneg)

private theorem zero_diag_nonzero_off_not_posSemidef {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hAsym : Aᵀ = A) {S : Fin k → Fin d} (hS : Function.Injective S)
    (hB_pd : ((A.submatrix S S).map (Int.cast : ℤ → ℝ)).PosDef) (hp : 0 < Matrix.pivotDet A S S)
    (hdiag0 : ∀ i, (∀ a, S a ≠ i) → Matrix.bareissMatrix A S S i i = 0)
    {i j : Fin d} (hi : ∀ a, S a ≠ i) (hj : ∀ a, S a ≠ j)
    (hne : Matrix.bareissMatrix A S S i j ≠ 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  rw [posSemidef_iff_schurComp (int_map_sym hAsym) hS (submatrix_int_pd hB_pd)]
  intro hSc
  have hii : schurComp (A.map Int.cast) S ⟨i, hi⟩ ⟨i, hi⟩ = 0 := by
    have heq := schurComp_eq_bareiss_div hB_pd hi hi
    rw [hdiag0 i hi, Int.cast_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr hp.ne')
  have hz : schurComp (A.map Int.cast) S *ᵥ Pi.single ⟨i, hi⟩ 1 = 0 :=
    (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hSc (x := Pi.single ⟨i, hi⟩ 1)).mp (by
      rw [star_trivial, single_dotProduct, one_mul, Matrix.mulVec_single_one]
      exact hii)
  have hji : schurComp (A.map Int.cast) S ⟨j, hj⟩ ⟨i, hi⟩ = 0 := by
    simpa [Matrix.mulVec_single_one] using congrFun hz ⟨j, hj⟩
  have hij : schurComp (A.map Int.cast) S ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
    simpa [Matrix.conjTranspose_apply, star_trivial, hji] using
      congrFun (congrFun hSc.isHermitian.eq ⟨j, hj⟩) ⟨i, hi⟩
  have heq := schurComp_eq_bareiss_div hB_pd hi hj
  rw [hij, mul_zero] at heq
  exact hne (Int.cast_eq_zero.mp heq.symm)

private theorem bareissUnpivotedZero_iff {d k : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ}
    {used : Fin d → Bool} {S : Fin k → Fin d}
    (hused : ∀ i, used i = true ↔ ∃ a, S a = i)
    (hT : ∀ i j, used i = false → used j = false → T i j = Matrix.bareissMatrix A S S i j) :
    bareissUnpivotedZero T used = true ↔
      ∀ i j : Fin d, (∀ a, S a ≠ i) → (∀ a, S a ≠ j) → Matrix.bareissMatrix A S S i j = 0 := by
  have huf (i : Fin d) : used i = false ↔ ∀ a, S a ≠ i := by
    rw [Bool.eq_false_iff, ne_eq, hused, not_exists]
  simp only [bareissUnpivotedZero, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, true_implies, ← huf]
  refine ⟨fun h i j hi hj => hT i j hi hj ▸
      ((h i).resolve_left (by simp [hi]) j).resolve_left (by simp [hj]),
    fun h i => (Bool.eq_false_or_eq_true (used i)).imp_right fun hi j =>
      (Bool.eq_false_or_eq_true (used j)).imp_right fun hj =>
        (hT i j hi hj).trans (h i j hi hj)⟩

/-- Initial Bareiss invariant for a symmetric integer matrix `A`. -/
theorem BareissPrefixInv.init {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A) :
    BareissPrefixInv A A (fun _ => false) 1 := by
  refine ⟨hAsym, 0, Fin.elim0, fun a => a.elim0, fun i => by simp,
    (Matrix.pivotDet_zero A _ _).symm, one_pos, ?_,
    fun i j _ _ => by rw [Matrix.bareissMatrix_zero],
    fun _ _ hij => by rcases hij with h | h <;> simp at h⟩
  exact Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.ext fun a => a.elim0)
    fun _ hx => absurd (funext fun a => a.elim0) hx

/-- Advancing one positive unpivoted diagonal pivot `p` preserves `BareissPrefixInv`. -/
theorem BareissPrefixInv.step {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) {p : Fin d}
    (hp_used : used p = false) (hp_pos : 0 < T p p) :
    BareissPrefixInv A (bareissStep T used p pDet) (Function.update used p true) (T p p) :=
  hInv.elim fun w => by
    have hp_unp : ∀ a : Fin w.k, w.S a ≠ p := w.unpivoted hp_used
    have hused' (i : Fin d) : Function.update used p true i = true ↔ ∃ a : Fin (w.k + 1),
        (Fin.snoc w.S p : Fin (w.k + 1) → Fin d) a = i := by
      by_cases hip : i = p
      · subst hip
        exact ⟨fun _ => ⟨Fin.last w.k, Fin.snoc_last _ _⟩, fun _ => Function.update_self _ _ _⟩
      · rw [Function.update_of_ne hip, w.hused]
        refine ⟨fun ⟨a, ha⟩ => ⟨a.castSucc, by simpa using ha⟩, fun ⟨a, ha⟩ => ?_⟩
        cases a using Fin.lastCases with
        | last => exact absurd (by simpa using ha.symm) hip
        | cast a' => exact ⟨a', by simpa using ha⟩
    have hTp_bar := w.hT p p hp_used hp_used
    have hschur_pos : 0 < schurComp (A.map (Int.cast : ℤ → ℝ)) w.S ⟨p, hp_unp⟩ ⟨p, hp_unp⟩ := by
      have heq := (schurComp_eq_bareiss_div w.hB_pd hp_unp hp_unp).trans (by rw [← hTp_bar])
      exact pos_of_mul_pos_right (heq.symm ▸ Int.cast_pos.mpr hp_pos)
        (Int.cast_pos.mpr (w.hpDet ▸ w.hpDet_pos)).le
    refine ⟨w.hAsym, w.k + 1, Fin.snoc w.S p,
      Fin.snoc_injective_of_injective w.hSinj fun ⟨a, ha⟩ => hp_unp a ha, hused',
      hTp_bar.trans (Matrix.bareissMatrix_nonPivot A w.S hp_unp p), hp_pos, by
        simpa [Matrix.submatrix_map] using posDef_snoc_of_schur_pos (int_map_sym w.hAsym)
          (submatrix_int_pd w.hB_pd) hp_unp hschur_pos,
      fun i j hi hj => ?_, fun i j hij => ?_⟩
    · have hip : i ≠ p := fun h => by simp [h] at hi
      have hjp : j ≠ p := fun h => by simp [h] at hj
      rw [Function.update_of_ne hip] at hi
      rw [Function.update_of_ne hjp] at hj
      simp only [bareissStep, Matrix.of_apply, hi, hj, beq_false_of_ne hip, beq_false_of_ne hjp,
        Bool.false_or, hTp_bar, w.hT i j hi hj, w.hT i p hi hp_used, w.hT p j hp_used hj, w.hpDet]
      exact Matrix.bareissStep_ediv_eq_int A (w.hpDet ▸ w.hpDet_pos).ne' hp_unp p
        (hTp_bar ▸ hp_pos).ne' hip j
    · simp only [bareissStep, Matrix.of_apply]
      rcases hij with hi | hj
      · by_cases hip : i = p <;> simp_all [Function.update_of_ne]
      · by_cases hjp : j = p <;> simp_all [Function.update_of_ne]

/-- The previous pivot determinant in `BareissPrefixInv` is strictly positive. -/
theorem BareissPrefixInv.pDet_pos {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) : 0 < pDet :=
  hInv.elim fun w => w.hpDet_pos

/-- A negative unpivoted diagonal entry during Bareiss elimination refutes `PosSemidef`. -/
theorem BareissPrefixInv.neg_diag {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) {i : Fin d}
    (hi : used i = false) (hneg : T i i < 0) :
    ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef :=
  hInv.elim fun w =>
    neg_diag_not_posSemidef w.hAsym w.hSinj w.hB_pd (w.hpDet ▸ w.hpDet_pos) (w.unpivoted hi)
      (w.hT i i hi hi ▸ hneg)

/-- When all unpivoted diagonal entries vanish, `bareissUnpivotedZero T used = true` iff `A` is
real positive semidefinite. -/
theorem BareissPrefixInv.terminal_iff {d : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet)
    (hdiag0 : ∀ i : Fin d, used i = false → T i i = 0) :
    bareissUnpivotedZero T used = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef :=
  hInv.elim fun w => by
    have hb0 (i : Fin d) (hi : ∀ a, w.S a ≠ i) : Matrix.bareissMatrix A w.S w.S i i = 0 := by
      have hui : used i = false := Bool.eq_false_iff.mpr fun ht =>
        let ⟨a, ha⟩ := (w.hused i).mp ht
        hi a ha
      exact (w.hT i i hui hui).symm.trans (hdiag0 i hui)
    rw [bareissUnpivotedZero_iff w.hused w.hT]
    refine ⟨fun h0 => ?_, fun hPSD i j hi hj => by_contra fun hne =>
      zero_diag_nonzero_off_not_posSemidef w.hAsym w.hSinj w.hB_pd (w.hpDet ▸ w.hpDet_pos)
        hb0 hi hj hne hPSD⟩
    rw [posSemidef_iff_schurComp (int_map_sym w.hAsym) w.hSinj (submatrix_int_pd w.hB_pd)]
    have hS0 : schurComp (A.map (Int.cast : ℤ → ℝ)) w.S = 0 := Matrix.ext fun ⟨i, hi⟩ ⟨j, hj⟩ => by
      have heq := schurComp_eq_bareiss_div w.hB_pd hi hj
      rw [h0 i j hi hj, Int.cast_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left (Int.cast_ne_zero.mpr (w.hpDet ▸ w.hpDet_pos).ne')
    simpa [hS0] using Matrix.PosSemidef.zero

private theorem bareissInv_step {d rem : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : bareissInv A T used pDet (rem + 1)) {p : Fin d}
    (hp_used : used p = false) (hp_pos : 0 < T p p) :
    bareissInv A (bareissStep T used p pDet) (Function.update used p true) (T p p) rem := by
  refine ⟨hInv.1.step hp_used hp_pos, ?_⟩
  have hfil : (Finset.univ.filter fun i => Function.update used p true i = false) =
      (Finset.univ.filter fun i => used i = false).erase p := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    by_cases hip : i = p <;> simp [hip, Function.update_of_ne]
  have hrem := hInv.2
  have hcard := Finset.card_erase_of_mem (s := Finset.univ.filter fun i : Fin d => used i = false)
    (mem_filter.mpr ⟨mem_univ _, hp_used⟩)
  rw [hfil]
  omega

private theorem bareissLoop_iff_posSemidef {d : ℕ} :
    ∀ (rem : ℕ) (A T : Matrix (Fin d) (Fin d) ℤ) (used : Fin d → Bool) (pDet : ℤ),
      bareissInv A T used pDet rem →
      (bareissLoop T used pDet rem = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef)
  | 0, A, T, used, pDet, hInv => by
    have hall : ∀ i : Fin d, used i = true := fun i => Bool.eq_true_of_not_eq_false fun hf => by
      have hc : 0 < (Finset.univ.filter fun j : Fin d => used j = false).card :=
        Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hf⟩⟩
      have := hInv.2
      omega
    have hloop : bareissLoop T used pDet 0 = true := by
      simp [bareissLoop, bareissUnpivotedZero, hall]
    simp only [hloop, true_iff]
    exact (hInv.1.terminal_iff fun i hi => by simp [hall i] at hi).mp
      (by simp [bareissUnpivotedZero, hall])
  | rem + 1, A, T, used, pDet, hInv => by
    dsimp only [bareissLoop]
    by_cases hneg : (List.finRange d).any (fun i => !used i && decide (T i i < 0)) = true
    · rw [ite_eq_left hneg, Bool.false_eq_true, false_iff]
      obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hneg
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hi
      exact hInv.1.neg_diag hi.1 hi.2
    · rw [ite_eq_right hneg]
      cases hfind : (List.finRange d).find? (fun p => !used p && decide (0 < T p p)) with
      | none =>
        exact hInv.1.terminal_iff fun i hui => le_antisymm
          (not_lt.mp fun hpos => by
            simpa [hui, hpos] using List.find?_eq_none.mp hfind i (List.mem_finRange i))
          (not_lt.mp fun hlt => hneg
            (List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hui, hlt]⟩))
      | some p =>
        have hp_spec := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp_spec
        exact bareissLoop_iff_posSemidef rem A (bareissStep T used p pDet)
          (Function.update used p true) (T p p) (bareissInv_step hInv hp_spec.1 hp_spec.2)

/-- **Bareiss PSD exact soundness and completeness**: `bareissIsPSD A = true` iff
`A.map Int.cast` is real positive semidefinite. -/
theorem bareissIsPSD_iff_posSemidef {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) :
    bareissIsPSD A = true ↔ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := by
  by_cases hAsym : Aᵀ = A
  · rw [bareissIsPSD, Bool.and_eq_true, decide_eq_true_eq, and_iff_right hAsym]
    exact bareissLoop_iff_posSemidef d A A (fun _ => false) 1 ⟨.init hAsym, by simp⟩
  · have hno : ¬ (A.map (Int.cast : ℤ → ℝ)).PosSemidef := fun hPSD => hAsym <| Matrix.ext fun i j =>
      Int.cast_injective (α := ℝ) <| by
        simpa [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply] using
          congrFun (congrFun hPSD.isHermitian.eq i) j
    simp [bareissIsPSD, hAsym, hno]

end BareissSoundnessAndCompleteness

section BareissEntryBounds

/-- Every entry of `T` and pivot determinant `pDet` satisfying `BareissPrefixInv` obeys the
Hadamard magnitude bound `bareissEntryBound d K`. -/
theorem BareissPrefixInv.entry_le {d K : ℕ} {A T : Matrix (Fin d) (Fin d) ℤ} {used : Fin d → Bool}
    {pDet : ℤ} (hInv : BareissPrefixInv A T used pDet) (hK : ∀ i j : Fin d, |A i j| ≤ K) :
    (∀ i j : Fin d, (T i j).natAbs ≤ bareissEntryBound d K) ∧
      pDet.natAbs ≤ bareissEntryBound d K :=
  hInv.elim fun w => by
    have hkd : w.k ≤ d := by simpa using Fintype.card_le_of_injective w.S w.hSinj
    refine ⟨fun i j => ?_, ?_⟩
    · by_cases hij : used i = false ∧ used j = false
      · have hk_lt : w.k < d := by
          simpa using Fintype.card_lt_of_injective_of_notMem w.S w.hSinj (b := i)
            fun ⟨a, ha⟩ => w.unpivoted hij.1 a ha
        rw [w.hT i j hij.1 hij.2]
        exact Int.ofNat_le.mp <| (Int.natCast_natAbs _).symm ▸
          (Matrix.abs_bareissMatrix_le A hK w.hSinj w.S i j).trans <| by
            exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hk_lt)
              (Nat.pow_le_pow_right (Nat.succ_pos K) hk_lt)
      · rw [w.hZ i j (by cases hi : used i <;> cases hj : used j <;> simp_all), Int.natAbs_zero]
        exact Nat.zero_le _
    · rw [w.hpDet]
      exact Int.ofNat_le.mp <| (Int.natCast_natAbs _).symm ▸
        (Matrix.abs_pivotDet_le A hK w.S w.S).trans <| by
          exact_mod_cast Nat.mul_le_mul (Nat.factorial_le hkd)
            ((Nat.pow_le_pow_left (Nat.le_succ K) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos K) hkd))

private theorem bareissMaxEntry_le_of_inv {d K : ℕ} {A : Matrix (Fin d) (Fin d) ℤ}
    (hK : ∀ i j : Fin d, |A i j| ≤ K) (rem : ℕ) (T : Matrix (Fin d) (Fin d) ℤ)
    (used : Fin d → Bool) (pDet : ℤ) (hInv : bareissInv A T used pDet rem) :
    bareissMaxEntry T used pDet rem ≤ bareissEntryBound d K := by
  have hb := hInv.1.entry_le hK
  have hcur : max pDet.natAbs (Finset.univ.sup fun ij : Fin d × Fin d =>
      if !used ij.1 && !used ij.2 then (T ij.1 ij.2).natAbs else 0) ≤
      bareissEntryBound d K := max_le hb.2 <| Finset.sup_le fun ij _ => by
    split_ifs <;> [exact hb.1 ij.1 ij.2; exact Nat.zero_le _]
  cases rem with
  | zero => exact hcur
  | succ rem =>
    dsimp only [bareissMaxEntry]
    split_ifs
    · exact hcur
    · cases hfind : (List.finRange d).find? fun p => !used p && decide (0 < T p p) with
      | none => exact hcur
      | some p =>
        have hp_spec := List.find?_some hfind
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hp_spec
        exact max_le hcur (bareissMaxEntry_le_of_inv hK rem _ _ _
          (bareissInv_step hInv hp_spec.1 hp_spec.2))

/-- All intermediate table entries and pivot determinants visited by `bareissIsPSD A` are bounded
by `bareissEntryBound d K = d! * (K + 1) ^ d`. -/
theorem bareissMaxEntry_le {d K : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} (hAsym : Aᵀ = A)
    (hK : ∀ i j : Fin d, |A i j| ≤ K) :
    bareissMaxEntry A (fun _ => false) 1 d ≤ bareissEntryBound d K :=
  bareissMaxEntry_le_of_inv hK d A (fun _ => false) 1 ⟨.init hAsym, by simp⟩

/-- Polynomial bit-length bound for `bareissEntryBound d K = d! * (K + 1) ^ d`. -/
theorem bareissEntryBound_size_le (d K : ℕ) :
    (bareissEntryBound d K).size ≤ d * (d.size + (K + 1).size) + 2 := by
  have h1 := Nat.size_mul_le d.factorial ((K + 1) ^ d)
  have h2 := Nat.size_factorial_le d
  have h3 := Nat.size_pow_le (K + 1) d
  rw [bareissEntryBound, Nat.mul_add]
  omega

end BareissEntryBounds
end Cslib.Matrix
