/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshRawIndex
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGuessTape

/-!
# Decoding a shrinking tape followed by its dependent refresh indices

A raw refresh array is accepted exactly when each block passes its own legality test.
Pairing this decoder with a shrinking prefix selects the correct test for the suffix.
For finite tapes the accepted indices can be summed by giving rejected tapes weight zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open PortRefresh RotationMap

namespace SelectionDecoder

/-- Summing over all candidate tapes counts each index once when rejected tapes contribute zero. -/
theorem sum_read {W I K : Type*} [AddCommMonoid K] [Fintype I] [Fintype W]
    (a : SelectionDecoder W I) (f : I → K) : ∑ i, f i = ∑ w, (a.read w).elim 0 f := by
  apply Fintype.sum_of_injective a.write a.correct.injective f
  · intro w hw
    cases h : a.read w with
    | none => rfl
    | some i => exact (hw ⟨i, (a.correct i w).mp h⟩).elim
  · intro i
    rw [a.correct.eq]
    rfl

/-- A decoded pair identifies both the shrinking history and its own refresh index. -/
theorem pair_read_some {W V I : Type*} {J : I → Type*} (a : SelectionDecoder W I)
    (b : ∀ i, SelectionDecoder V (J i)) (x : W) (y : V) (v : Sigma J) :
    (a.pair b).read (x, y) = some v ↔ a.read x = some v.1 ∧ (b v.1).read y = some v.2 := by
  rw [(a.pair b).correct, a.correct, (b v.1).correct]
  exact Prod.mk.injEq .. ▸ Iff.rfl

variable {X K I : Type*} {D : Type} [Fintype D] {n B s d₀ C : ℕ} {rate : ℚ}
    {G : RotationMap (Fin n) D} {P : BundlePlan X n}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    (idx : P.RawIndex S d₀ rate C I)

/-- Decode the raw rows by inverting the given enumeration of legal refresh arrays. -/
@[expose] noncomputable def refresh : SelectionDecoder (X → Fin n × D → ℕ) I where
  write i x := (idx.rows i x).val
  read := Function.partialInv (fun i x => (idx.rows i x).val)
  correct := Function.Injective.isPartialInv fun _ _ h =>
    idx.rows.injective (funext fun x => Subtype.ext (congrFun h x))

/-- Acceptance checks each block at the direction fixed by the incoming widths. -/
theorem refresh_read_isSome (raw : X → Fin n × D → ℕ) :
    ((refresh idx).read raw).isSome ↔ ∀ x,
      BundlePlan.LegalRaw (P.blockWidth x) d₀ rate C
        (WireEnergyGrid.copies (Finset.univ.sup (P.blockWidth x)) B s) s
        (S (idx.direction x)).bound (raw x) := by
  rw [idx.legal_iff_existsUnique, Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, congrFun (((refresh idx).correct _ _).mp hi), fun j hj =>
      (refresh idx).correct.injective ((funext hj).trans (((refresh idx).correct _ _).mp hi).symm)⟩
  · rintro ⟨i, hi, _⟩
    exact ⟨i, ((refresh idx).correct _ _).mpr (funext hi)⟩

end SelectionDecoder

end Cslib.Circuits.Frontier.ShrinkPacking
