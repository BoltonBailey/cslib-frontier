/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryEvaluator
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Canonical binary guesses for Cartier entries

A branch computing one Cartier matrix entry guesses a torus point over the auxiliary field and
a final comparison digit. To run on a machine, the branch guesses each torus coordinate, a unit
of the auxiliary field, as its coordinates in a prime-field basis, one fixed-width binary word
per coordinate. The checks that every word is a reduced residue and that some word is nonzero
leave exactly one accepted encoding of each unit. So the binary guesses count the same accepted
branches as the field-valued guesses.

## Main definitions

* `UnitCoordinateWords`: the coordinate words of a unit that pass both checks.
* `unitCoordinateWordsEquiv`: encoding a unit by its coordinate words in a prime-field basis.
* `BinaryPolynomialEntryChoices`: the accepted branches with binary torus and comparison words.
* `binaryPolynomialEntryChoicesEquiv`: these branches correspond to the matrix-entry choices.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 18][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open Cslib.ForMathlib.FiniteField.Laurent

section Units

variable {p b : ℕ}

/-- Fixed-width binary words for the coordinates of a field unit. Each word
must be a canonical prime residue, and at least one coordinate must be nonzero. -/
abbrev UnitCoordinateWords (p b : ℕ) :=
  {bits : Fin b → BitString (Nat.clog 2 p) //
    (∀ i, (BitString.equivFin _ (bits i)).val < p) ∧
      ∃ i, (BitString.equivFin _ (bits i)).val ≠ 0}

@[simp] private theorem val_equivFin_indexBits {n : ℕ} (i : Fin n) :
    (BitString.equivFin _ (BitString.indexBits i)).val = i.val := by
  simp [BitString.indexBits]

variable [NeZero p]

/-- Encoding a unit by its coordinate words in a prime-field basis; the inverse decodes. The
encoding is a bijection onto the words passing the residue and nonzero checks. -/
noncomputable def unitCoordinateWordsEquiv {F : Type*} [DivisionRing F] [Module (ZMod p) F]
    (B : Module.Basis (Fin b) (ZMod p) F) : Fˣ ≃ UnitCoordinateWords p b where
  toFun a := ⟨fun i => BitString.indexBits ⟨_, (B.equivFun (a : F) i).val_lt⟩, by
    simp only [val_equivFin_indexBits]
    refine ⟨fun i => ZMod.val_lt _, ?_⟩
    by_contra! h
    apply Units.ne_zero a
    apply B.equivFun.injective
    rw [map_zero]
    funext i
    exact ZMod.val_injective p (by simpa only [Pi.zero_apply, ZMod.val_zero] using h i)⟩
  invFun w := Units.mk0
    (B.equivFun.symm (fun i => (((BitString.equivFin _ (w.val i)).val : ℕ) : ZMod p))) (by
      intro h
      obtain ⟨i, hi⟩ := w.property.2
      apply hi
      have hv := congrFun (congrArg B.equivFun h) i
      rw [LinearEquiv.apply_symm_apply, map_zero] at hv
      have hzero := congrArg ZMod.val hv
      simpa only [Pi.zero_apply, ZMod.val_zero, ZMod.val_natCast_of_lt (w.property.1 i)]
        using hzero)
  left_inv a := by
    apply Units.ext
    change B.equivFun.symm (fun i => (((BitString.equivFin _
      (BitString.indexBits ⟨_, (B.equivFun (a : F) i).val_lt⟩)).val : ℕ) : ZMod p)) = ↑a
    simp only [val_equivFin_indexBits, ZMod.natCast_zmod_val, LinearEquiv.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    funext i
    apply (BitString.equivFin _).injective
    apply Fin.ext
    change (BitString.equivFin _ (BitString.indexBits ⟨_, (B.equivFun (B.equivFun.symm
      (fun i => (((BitString.equivFin _ (w.val i)).val : ℕ) : ZMod p))) i).val_lt⟩)).val = _
    simp only [LinearEquiv.apply_symm_apply, val_equivFin_indexBits,
      ZMod.val_natCast_of_lt (w.property.1 i)]

/-- Decoding a canonical unit guess preserves every prime coordinate word. -/
theorem unitCoordinateWordsEquiv_symm_coordinate {F : Type*} [DivisionRing F]
    [Module (ZMod p) F] (B : Module.Basis (Fin b) (ZMod p) F) (w : UnitCoordinateWords p b)
    (i : Fin b) :
    (B.equivFun ((unitCoordinateWordsEquiv B).symm w : F) i).val =
      (BitString.equivFin _ (w.val i)).val := by
  change (B.equivFun (B.equivFun.symm (fun j =>
    (((BitString.equivFin _ (w.val j)).val : ℕ) : ZMod p))) i).val = _
  rw [LinearEquiv.apply_symm_apply, ZMod.val_natCast_of_lt (w.property.1 i)]

end Units

variable {p b : ℕ} [Fact p.Prime]
variable {k ι β : Type*} [Field k] [Finite k] [CharP k p] [Algebra (ZMod p) k]
  [Fintype ι] [DecidableEq ι]

/-- Accepting branches using canonical binary auxiliary-field words and a final
comparison word. The evaluator receives the unit coordinates decoded in its
specified prime-field basis. -/
abbrev BinaryPolynomialEntryChoices
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :=
  Σ points : Option ι → UnitCoordinateWords p b,
    {r : BitString (Nat.clog 2 p) // (BitString.equivFin _ r).val <
      polynomialEntryThreshold B u S H g μ i j
        (fun i => (unitCoordinateWordsEquiv V).symm (points i))}

/-- All accepted choices of the Cartier matrix entry are preserved by the
canonical binary guesses and ordinary-equation evaluator. -/
noncomputable def binaryPolynomialEntryChoicesEquiv
    (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (g : ι → MvPolynomial (Option ι) k) (μ : Option ι → ℤ) (i j : Index ι β H) :
    MatrixEntryChoices B u S H (polynomialAmbient (∏ l, g l)) μ i j ≃
      BinaryPolynomialEntryChoices B u S H V g μ i j :=
  (polynomialEntryChoicesEquiv B u S H g μ i j).trans <|
    (Equiv.sigmaCongrLeft' (Equiv.piCongrRight fun _ => unitCoordinateWordsEquiv V)).trans <|
      Equiv.sigmaCongrRight fun _ => (BitString.equivFin _).symm.subtypeEquiv fun _ => by
        rw [Equiv.apply_symm_apply]
        rfl

end Cslib.CartierRow
