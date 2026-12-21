/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRecordAddresses
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedContraction

/-!
# Tracking original half-ports through prepared contractions

Each original slot has a physical key whose stored word agrees with the corresponding
dart in the reconstructed assignment. Composing a contraction transports the keys
through the record transfer, without any disjointness assumption on the slots.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

/-- An outgoing slot reads its dart and an incoming slot reads its inverse-routed dart. -/
def Level.halfArc {n degree bits : ℕ} (A : Level n degree bits)
    (v : NumberedPosition n bits) (slot : Fin degree ⊕ Fin degree) : Arc n degree bits :=
  slot.elim (fun i => ((v.1, i), v.2)) (fun i => A.route.symm ((v.1, i), v.2))

variable {n degree bits : ℕ} {K W F : Type} [CommSemiring K]
  {A : Level n degree bits} {N : A.Network K}
  {src dst : F → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition n bits → W} {Address : W → Type}

/-- A departure starts at the specified position. -/
theorem Level.site_halfArc_inl (L : Level n degree bits) (v : NumberedPosition n bits)
    (i : Fin degree) : site (L.halfArc v (.inl i)) = v := rfl

/-- An arrival routes to the specified position. -/
theorem Level.site_route_halfArc_inr (L : Level n degree bits) (v : NumberedPosition n bits)
    (i : Fin degree) : site (L.route (L.halfArc v (.inr i))) = v := by
  simp [halfArc, site]

/-- A departure and an arrival at the same position cannot be the same dart. -/
theorem Level.halfArc_inl_ne_inr (L : Level n degree bits) (v : NumberedPosition n bits)
    (i j : Fin degree) : L.halfArc v (.inl i) ≠ L.halfArc v (.inr j) := by
  intro h
  have loop := L.site_route_halfArc_inr v j
  rw [← h] at loop
  have same := congrArg Prod.fst loop
  exact L.loopless (v.1, i) same

/-- One physical prepared key for each original half-port, carrying the
exact width and word read by that original occurrence. -/
structure OriginalPortRecords
    (eval : PreparedContraction N M place Address) where
  /-- The terminal key of this original outgoing or incoming slot. -/
  key : ∀ v, {u // place u = v} → Fin degree ⊕ Fin degree → Address v
  /-- The key reads the corresponding word of the same callback on every hidden choice. -/
  read_at : ∀ v h edgeBits u i,
    eval.prepare v h edgeBits (key v u i) =
      some ⟨N.width (A.halfArc u.val i), eval.oldAssignment v h edgeBits u (A.halfArc u.val i)⟩

namespace OriginalPortRecords

/-- Transport the selected records along equality of the numbered output network. -/
def castNetwork {a : PreparedContraction N M place Address}
    (ports : OriginalPortRecords a) {M' : WidthNetwork src dst K} (eq : M = M') :
    OriginalPortRecords (eq ▸ a : PreparedContraction N M' place Address) :=
  match M', eq with
  | _, rfl => ports

variable {U H : Type} [Finite W] {outSrc outDst : H → U} {T : WidthNetwork outSrc outDst K}
  {last : W → U} {records : RecordFamily W} {final : RecordFamily U}

/-- Lift every original key through the actual record transfer, keeping the
word read by the composed callback. -/
def append
    {a : PreparedContraction N M place records.Address}
    (initial : OriginalPortRecords a)
    (b : PreparedContraction M T last final.Address)
    (transfer : RecordTransfer records final last) :
    OriginalPortRecords (a.append b transfer.embedAt transfer.recover) where
  key v u i :=
    let owned := PreparedContraction.composeFiber place last v u
    transfer.embedAt v owned.1 (initial.key owned.1.val owned.2 i)
  read_at v h edgeBits u i := by
    simp only [PreparedContraction.append]
    rw [transfer.recover_embedAt]
    let owned := PreparedContraction.composeFiber place last v u
    exact initial.read_at owned.1.val (h.2 owned.1)
      (b.oldAssignment v h.1 edgeBits owned.1) owned.2 i

-- A two-vertex cycle with one bit per dart. Store both slots and carry them
-- through an identity stage that supplies no new words of its own.
private example :
    let L : Level 2 1 0 := ⟨(Equiv.swap 0 1).prodCongr (Equiv.refl _), by decide, fun _ => 0⟩
    let net : L.Network ℕ := ⟨fun _ => 1, fun _ _ => 1, fun _ _ _ _ => rfl⟩
    let keys : RecordFamily (NumberedPosition 2 0) :=
      ⟨fun _ => Fin 1 ⊕ Fin 1, fun _ => inferInstance⟩
    let next := PreparedContraction.identity net keys.Address
    let start : PreparedContraction net net id keys.Address :=
      { next with prepare := fun v _ b i => some ⟨_, b (L.halfArc v i)⟩ }
    let t := RecordTransfer.identity keys
    Nonempty (OriginalPortRecords (start.append next t.embedAt t.recover)) := by
  intro L net keys next start t
  have ports : OriginalPortRecords start := {
    key := fun _ _ i => i
    read_at := by
      rintro v h b ⟨u, rfl⟩ i
      rfl }
  exact ⟨ports.append next t⟩

end OriginalPortRecords

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
