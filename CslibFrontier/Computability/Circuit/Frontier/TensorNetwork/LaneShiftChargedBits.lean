/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits

/-!
# Lane translations of charged binary inputs

A permutation of the words visited by a block moves whole fields of bits.
Given the visit permutations for lane translations, the terminal lane determines
one permutation of the entire charged interval, independent of its contents.

## Main definitions

* `bitShift` combines the field permutations along the public schedule.

## Main results

* `iterationBits_symm_bitShift` identifies the decoded tape after reindexing the bits.
* `chargedDecoder_read_bitShift` relates successful choices and preserves rejection.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D)
  (perm : ∀ r n, BitString r → Equiv.Perm (Fin (headWords T r n))) (growth : ℕ)

/-- Move the bit fields of each visit by its word permutation, leaving the
order within each field unchanged. -/
@[expose] def bitShift {r : ℕ} (s : BitString r) :
    (k n W : ℕ) → Equiv.Perm (Fin (guessBitCharge T growth r k n W))
  | 0, _, _ => Equiv.refl _
  | k + 1, n, W =>
    let words := perm _ n (T.iterationLaneEmbed r k s)
    let head := finProdFinEquiv.permCongr (words.prodCongr (Equiv.refl (Fin (stageBits growth W))))
    let rest := bitShift s k (T.nextBases n) (growth * (W + 1))
    finSumFinEquiv.permCongr (Equiv.sumCongr head rest)

variable (e : D ≃ Fin (Fintype.card D))
  (moves : ∀ r n (t : BitString r) (a : T.SelectionTape n r),
    visitOrder T e r n (T.selectionShift t a) = visitOrder T e r n a ∘ perm r n t)

private theorem read_field {r n W : ℕ} (c : BitString (headWords T r n * stageBits growth W))
    (i : Fin (headWords T r n)) :
    visitOrder T e r n ((blockBits T e growth r n W).symm c).val i =
      (BitString.equivFin _ (BitString.block c i)).val := by
  simp [blockBits, Equiv.subtypeEquivOfSubtype]

include moves in
/-- The same address permutation works on every binary candidate, prior to admission. -/
theorem iterationBits_symm_bitShift {r : ℕ} (s : BitString r) (k n W : ℕ)
    (c : BitString (guessBitCharge T growth r k n W)) :
    ((iterationBits T e growth r k n W).symm (c ∘ bitShift T perm growth s k n W)).val =
      T.tapeShift s k n ((iterationBits T e growth r k n W).symm c).val := by
  induction k generalizing n W with
  | zero => rfl
  | succ k ih =>
    let u := T.inputLanes r k
    let t := T.iterationLaneEmbed r k s
    let enc := blockBits T e growth u n W
    let rest := iterationBits T e growth r k (T.nextBases n) (growth * (W + 1))
    let moved := fun i => c (bitShift T perm growth s (k + 1) n W i)
    refine Prod.ext ?_ ?_
    · change (enc.symm (fun i => moved (Fin.castAdd _ i))).val =
        T.selectionShift t (enc.symm (fun i => c (Fin.castAdd _ i))).val
      apply (visitOrder T e u n).injective
      funext i
      unfold enc
      rw [moves, Function.comp_apply, read_field, read_field]
      congr 2
      funext j
      dsimp only [moved, BitString.block]
      erw [bitShift, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
      erw [Equiv.sumCongr_apply, Sum.map_inl, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      rfl
    · change (rest.symm (fun i => moved (Fin.natAdd _ i))).val =
        T.tapeShift s k _ (rest.symm (fun i => c (Fin.natAdd _ i))).val
      refine Eq.trans ?_ (ih _ _ (fun i => c (Fin.natAdd _ i)))
      apply congrArg (fun z => (rest.symm z).val)
      funext i
      dsimp only [moved]
      erw [bitShift, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
      erw [Equiv.sumCongr_apply, Sum.map_inr]
      rfl

include moves in
/-- If translation sends each written tape to a related choice, then
the charged decoder relates the results on every bit string. Rejection
is preserved because the structured translation is involutive. -/
theorem chargedDecoder_read_bitShift {r k n W : ℕ} {I : Type*} (s : BitString r)
    (a : SelectionDecoder (T.IterationTape r k n) I)
    (bound : ∀ i, TapeFits T e growth r k n W (a.write i))
    (R : I → I → Prop)
    (transport : ∀ i, ∃ j, a.read (T.tapeShift s k n (a.write i)) = some j ∧ R i j)
    (c : BitString (guessBitCharge T growth r k n W)) :
    let dec := chargedDecoder T e growth a bound
    Option.Rel (fun i j => R i j ∧ a.write i = T.tapeShift s k n (a.write j))
      (dec.read c) (dec.read (c ∘ bitShift T perm growth s k n W)) := by
  dsimp only [chargedDecoder]
  rw [iterationBits_symm_bitShift T perm growth e moves]
  generalize ((iterationBits T e growth r k n W).symm c).val = t
  cases h : a.read t with
  | some i =>
    obtain ⟨j, read, rel⟩ := transport i
    rw [← (a.correct _ _).mp h, read]
    exact .some ⟨rel, by rw [(a.correct _ _).mp read, T.tapeShift_involutive]⟩
  | none =>
    cases h' : a.read (T.tapeShift s k n t) with
    | none => exact .none
    | some j =>
      obtain ⟨i, read, _⟩ := transport j
      rw [(a.correct _ _).mp h', T.tapeShift_involutive, h] at read
      contradiction

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
