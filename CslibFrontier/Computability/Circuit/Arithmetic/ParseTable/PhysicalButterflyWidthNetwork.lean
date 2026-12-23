/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyNumbering

/-!
# The butterfly network on the padded numbered level

The closed tensor network of a cyclic butterfly (`Butterfly.network`) carries on every arc one
word of slot bits. Number the slots by an equivalence with `Fin m`. This file moves the network
onto the padded numbered level of PhysicalButterflyNumbering as a variable-width network. The
two butterfly slots carry the full port word of `m` bits, and every padding slot has width zero,
so it carries only the empty word. Reading the port words off a padded assignment is therefore
a bijection onto the assignments of the butterfly network. Each local tensor reads the
butterfly tensor at the same position, so the padded network has the same value as the
butterfly contraction. The physical clock of the proof, `Butterfly.Clock.physicalNetwork`, is
such a butterfly network.

## Main definitions

* `BinaryLane.paddedButterflyWidth`: the port width on the two butterfly slots, zero on padding.
* `BinaryLane.readPaddedButterflyBits`: the slot bits of the butterfly arcs in a padded
  assignment.
* `BinaryLane.paddedButterflyNetwork`: the butterfly network on the padded level.

## Main results

* `BinaryLane.paddedButterflyNetwork_tensor`: each padded tensor is the butterfly tensor of the
  same position.
* `BinaryLane.paddedButterflyNetwork_value`: the padded network has the value of the butterfly
  contraction.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM.RegisterTrace.Compiler

/-- The two butterfly slots carry the full port word, and every padding slot has width
zero. -/
@[expose] def paddedButterflyWidth {h d : ℕ} (portWidth : ℕ) : Arc h d h → ℕ
  | ((_, slot), _) => if slot.val < 2 then portWidth else 0

/-- No padded arc is wider than the port. -/
theorem paddedButterflyWidth_le {h d : ℕ} (portWidth : ℕ) (a : Arc h d h) :
    paddedButterflyWidth portWidth a ≤ portWidth := by
  change (if a.slot.val < 2 then portWidth else 0) ≤ portWidth
  split <;> simp

/-- An embedded butterfly arc has the full port width. -/
@[simp] theorem paddedButterflyWidth_numbered {h d : ℕ} (hd : 2 ≤ d) (portWidth : ℕ)
    (a : Butterfly.Arc h) :
    paddedButterflyWidth portWidth (numberedButterflyArc hd a) = portWidth := by
  obtain ⟨⟨cursor, lane⟩, side⟩ := a
  exact ite_eq_left (Bool.toNat_lt side)

/-- A padding slot carries only the empty word. -/
private theorem subsingleton_padding {h d portWidth : ℕ} {cursor : Fin h} {slot : Fin d}
    {lane : BitString h} (hSlot : 2 ≤ slot.val) :
    Subsingleton (BitString (paddedButterflyWidth portWidth ((cursor, slot), lane))) := by
  rw [paddedButterflyWidth, ite_eq_right (Nat.not_lt_of_ge hSlot)]
  infer_instance

/-- The butterfly arc of a numbered arc on one of the two butterfly slots. -/
private def projectedButterflyArc {h d : ℕ} : Arc h d h → Butterfly.Arc h
  | ((cursor, slot), lane) => ((cursor, BitString.equivFin h lane), decide (slot.val = 1))

private theorem projected_numberedArc {h d : ℕ} (hd : 2 ≤ d) (a : Butterfly.Arc h) :
    projectedButterflyArc (numberedButterflyArc hd a) = a := by
  obtain ⟨⟨cursor, lane⟩, side⟩ := a
  cases side <;>
    exact congrArg (fun x => ((cursor, x), _)) (Equiv.apply_symm_apply _ lane)

private theorem numbered_projectedArc {h d : ℕ} (hd : 2 ≤ d)
    (cursor : Fin h) (slot : Fin d) (lane : BitString h) (live : slot.val < 2) :
    numberedButterflyArc hd (projectedButterflyArc ((cursor, slot), lane)) =
      ((cursor, slot), lane) := by
  have slotEq : butterflyPortSlot hd (decide (slot.val = 1)) = slot := by
    apply Fin.ext
    change (decide (slot.val = 1)).toNat = _
    by_cases he : slot.val = 1
    · simp only [he, decide_true, Bool.toNat_true]
    · have hz : slot.val = 0 := by omega
      simp only [hz, Nat.zero_ne_one, decide_false, Bool.toNat_false]
  change ((cursor, butterflyPortSlot hd (decide (slot.val = 1))),
      (BitString.equivFin h).symm (BitString.equivFin h lane)) = _
  rw [slotEq, Equiv.symm_apply_apply]

/-- The port word of a butterfly arc in a padded assignment. -/
@[expose] def readPaddedButterflyWord {h d portWidth : ℕ} (hd : 2 ≤ d)
    (words : (a : Arc h d h) → BitString (paddedButterflyWidth portWidth a))
    (a : Butterfly.Arc h) : BitString portWidth :=
  paddedButterflyWidth_numbered hd portWidth a ▸ words (numberedButterflyArc hd a)

/-- The port words of the butterfly arcs determine a padded assignment, and every family of
port words occurs. -/
private theorem readPaddedButterflyWord_bijective {h d portWidth : ℕ} (hd : 2 ≤ d) :
    Function.Bijective (readPaddedButterflyWord (h := h) (portWidth := portWidth) hd) := by
  constructor
  · intro x y eq
    funext a
    obtain ⟨⟨cursor, slot⟩, lane⟩ := a
    by_cases live : slot.val < 2
    · rw [← numbered_projectedArc hd cursor slot lane live]
      simpa only [readPaddedButterflyWord, eq_rec_inj] using
        congrFun eq (projectedButterflyArc ((cursor, slot), lane))
    · have := subsingleton_padding (portWidth := portWidth) (cursor := cursor) (lane := lane)
        (Nat.le_of_not_gt live)
      exact Subsingleton.elim _ _
  · intro words
    let fill (a : Arc h d h) : BitString (paddedButterflyWidth portWidth a) :=
      if live : a.slot.val < 2 then
        (show paddedButterflyWidth portWidth a = portWidth
          from ite_eq_left live).symm ▸ words (projectedButterflyArc a)
      else fun _ => false
    refine ⟨fill, funext fun a => ?_⟩
    have hl : (numberedButterflyArc hd a).slot.val < 2 := Bool.toNat_lt a.2
    simp only [readPaddedButterflyWord, fill, hl, dite_true, projected_numberedArc]
    exact eq_of_heq ((eqRec_heq _ _).trans (eqRec_heq _ _))

/-- Discarding the padding slots identifies padded assignments with families of port
words. -/
private noncomputable def paddedButterflyWordsEquiv {h d portWidth : ℕ} (hd : 2 ≤ d) :
    ((a : Arc h d h) → BitString (paddedButterflyWidth portWidth a)) ≃
      (Butterfly.Arc h → BitString portWidth) :=
  Equiv.ofBijective (readPaddedButterflyWord hd) (readPaddedButterflyWord_bijective hd)

/-- The port words of a padded assignment, read as the slot bits of the butterfly arcs. -/
@[expose] def readPaddedButterflyBits {h d m : ℕ} {S : Type*} (hd : 2 ≤ d) (e : S ≃ Fin m)
    (words : (a : Arc h d h) → BitString (paddedButterflyWidth m a)) :
    Butterfly.Arc h → S → Bool :=
  fun a s => readPaddedButterflyWord hd words a (e s)

/-- Padded assignments are assignments of the butterfly network. -/
private noncomputable def paddedButterflyBitsEquiv {h d m : ℕ} {S : Type*} (hd : 2 ≤ d)
    (e : S ≃ Fin m) :
    ((a : Arc h d h) → BitString (paddedButterflyWidth m a)) ≃
      (Butterfly.Arc h → S → Bool) :=
  (paddedButterflyWordsEquiv hd).trans
    (Equiv.piCongrRight fun _ => (e.arrowCongr (Equiv.refl Bool)).symm)

/-- The butterfly network on the padded numbered level, with slots numbered by `e`. Each local
tensor is the butterfly tensor of the same position, applied to the port words of the padded
assignment. -/
@[expose] noncomputable def paddedButterflyNetwork {h d m : ℕ} {S R : Type*} [Zero R] [One R]
    (hh : 2 ≤ h) (hd : 2 ≤ d) (e : S ≃ Fin m) (mask : S → Fin (2 ^ h))
    (occupied : Fin (2 ^ h) → S → Bool)
    (factor : Fin (2 ^ h) → (S → Bool) → (S → Bool) → R) :
    (paddedButterflyLevel hh d).Network R where
  width := paddedButterflyWidth m
  tensor v words := (Butterfly.network mask occupied factor).tensor
    ((numberedButterflyPosition h).symm v) (readPaddedButterflyBits hd e words)
  local_eq v x y agrees := by
    apply TensorNetwork.tensor_congr
    intro a ha
    simp only [Butterfly.network_src, Butterfly.network_tgt] at ha
    obtain ⟨origin, side⟩ := a
    have slotAgree : site (numberedButterflyArc hd (origin, side)) = v ∨
        site ((paddedButterflyLevel hh d).route
          (numberedButterflyArc hd (origin, side))) = v := by
      rcases ha with source | target
      · left
        exact (congrArg (numberedButterflyPosition h) source).trans (Equiv.apply_symm_apply _ _)
      · right
        rw [paddedButterfly_route_arc]
        exact (congrArg (numberedButterflyPosition h) target).trans (Equiv.apply_symm_apply _ _)
    have same := agrees _ slotAgree
    exact congrArg (fun z =>
      (fun s => (paddedButterflyWidth_numbered hd m (origin, side) ▸
        z : BitString m) (e s))) same

/-- The padded tensor at a numbered butterfly position is the butterfly tensor at that
position. -/
theorem paddedButterflyNetwork_tensor {h d m : ℕ} {S R : Type*} [Zero R] [One R]
    (hh : 2 ≤ h) (hd : 2 ≤ d) (e : S ≃ Fin m) (mask : S → Fin (2 ^ h))
    (occupied : Fin (2 ^ h) → S → Bool)
    (factor : Fin (2 ^ h) → (S → Bool) → (S → Bool) → R)
    (v : Butterfly.Position h)
    (words : (a : Arc h d h) → BitString (paddedButterflyWidth m a)) :
    (paddedButterflyNetwork hh hd e mask occupied factor).tensor
        (numberedButterflyPosition h v) words =
      (Butterfly.network mask occupied factor).tensor v
        (readPaddedButterflyBits hd e words) := by
  change (Butterfly.network mask occupied factor).tensor
    ((numberedButterflyPosition h).symm (numberedButterflyPosition h v)) _ = _
  rw [Equiv.symm_apply_apply]

/-- **The padded butterfly network has the butterfly's value.** Zero-width padding slots add no
assignments, so the padded network on the numbered level contracts to the butterfly
contraction. -/
theorem paddedButterflyNetwork_value {h d m : ℕ} {S R : Type*} [Fintype S] [DecidableEq S]
    [CommSemiring R] (hh : 2 ≤ h) (hd : 2 ≤ d) (e : S ≃ Fin m) (mask : S → Fin (2 ^ h))
    (occupied : Fin (2 ^ h) → S → Bool)
    (factor : Fin (2 ^ h) → (S → Bool) → (S → Bool) → R) :
    (paddedButterflyNetwork hh hd e mask occupied factor).value =
      (Butterfly.network mask occupied factor).contraction := by
  classical
  let old := Butterfly.network mask occupied factor
  rw [WidthNetwork.value_eq_evaluate, WidthNetwork.evaluate, TensorNetwork.contraction]
  let equiv := paddedButterflyBitsEquiv (h := h) hd e
  change (∑ words, ∏ v : NumberedPosition h h, old.tensor ((numberedButterflyPosition h).symm v)
    (readPaddedButterflyBits hd e words)) =
      ∑ bits : Butterfly.Arc h → S → Bool, ∏ v, old.tensor v bits
  calc
    _ = ∑ words, ∏ v, old.tensor v (equiv words) :=
      Finset.sum_congr rfl fun words _ => (numberedButterflyPosition h).symm.prod_comp
        (fun v => old.tensor v (readPaddedButterflyBits hd e words))
    _ = _ := equiv.sum_comp (fun bits => ∏ v, old.tensor v bits)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
