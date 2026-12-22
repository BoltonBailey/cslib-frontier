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

`refresh_read_comp` transports accepted arrays and decoded rows along
a region map that preserves block widths.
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

/-- Pull an accepted array back along any map preserving the incoming block widths.
Each decoded row agrees with the source row, even if the map repeats or omits regions. -/
theorem refresh_read_comp {X' I' : Type*} {P' : BundlePlan X' n}
    (idx' : P'.RawIndex S d₀ rate C I') (σ : X' → X)
    (hblock : ∀ y, P'.blockWidth y = P.blockWidth (σ y)) {w : X → Fin n × D → ℕ} {k : I}
    (h : (refresh idx).read w = some k) :
    ∃ k', (refresh idx').read (w ∘ σ) = some k' ∧
      ∀ y, (idx'.rows k' y).val = (idx.rows k (σ y)).val := by
  have accepted := (refresh_read_isSome idx w).mp (Option.isSome_iff_exists.mpr ⟨k, h⟩)
  have valid : ((refresh idx').read (w ∘ σ)).isSome := by
    rw [refresh_read_isSome]
    intro y
    have dir : idx'.direction y = idx.direction (σ y) := by
      funext a
      apply Fin.ext
      rw [idx'.direction_eq, idx.direction_eq, hblock]
    rw [dir, hblock]
    exact accepted (σ y)
  obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp valid
  refine ⟨k', hk', fun y => ?_⟩
  exact (congrFun (((refresh idx').correct _ _).mp hk') y).trans
    (congrFun (((refresh idx).correct _ _).mp h) (σ y)).symm

end SelectionDecoder

end Cslib.Circuits.Frontier.ShrinkPacking
