/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OT.Tetrahedral

/-!
# Chosen-input oblivious transfer from a tetrahedral shuffle

[Beaver2027], Section 2 and Theorem 4.1 (PDF pp. 2–3), invokes a unit-cost
random-OT to chosen-OT conversion. Here that conversion is explicit: Bob sends
his random selection XOR his desired selection, and Alice sends two masked bits.
The conversion has two messages carrying three public bits in total, in addition
to the original trit. Those messages are separate from the source's single forward announcement.

The complete views retain the underlying hand and original announcement, as
well as all conversion messages. `chosen_correctness` holds pointwise for every
input and shuffle. `chosen_alice_privacy` gives identical view laws for either
receiver choice; `chosen_bob_privacy` gives identical view laws for any sender
input pairs agreeing at the selected position. These exact counting identities
establish perfect passive privacy of this isolated protocol. The typed protocol
composition and MPC corollary are tracked in
the submission 1234 row in [#2527](https://github.com/cslib-community/cslib-frontier/issues/2527)
([extraction record #2529](https://github.com/cslib-community/cslib-frontier/pull/2529)).

## Main definitions

* `choiceOffset`, `chosenMasks`, and `chosenOutput` implement the conversion messages and output.
* `chosenAliceView` and `chosenBobView` record the complete views.

## Main results

* `chosen_correctness` proves pointwise selected-bit recovery.
* `chosen_alice_privacy` and `chosen_bob_privacy` prove equality of finite view counts.

## References

* [D. Beaver, *Correlated Group Interactions*][Beaver2027], Section 2 and Theorem 4.1.
-/

public section

namespace Cslib.Crypto.Protocols.OT.Tetrahedral

open Cslib.Crypto.Protocols.OT (otSelect)

/-- Bob's one-bit announcement aligns his random selection with his chosen input. -/
@[expose] def choiceOffset (k : Fin 24) (choice : Bool) : Bool :=
  (receiverOutput k).1 ^^ choice

/-- Alice's two public one-time-pad ciphertexts, using the forward sender bits as pads. -/
@[expose] def chosenMasks (pads bits : Bool × Bool) (offset : Bool) : Bool × Bool :=
  (bits.1 ^^ otSelect pads offset, bits.2 ^^ otSelect pads (!offset))

/-- Bob's recovered chosen bit. -/
@[expose] def chosenOutput (k : Fin 24) (bits : Bool × Bool) (choice : Bool) : Bool :=
  otSelect (chosenMasks (senderOutput k) bits (choiceOffset k choice)) choice ^^
    (receiverOutput k).2

/-- A party's view after converting the original random OT to chosen OT. -/
structure ChosenView (View : Type) where
  /-- The party's complete view of the forward deal. -/
  forward : View
  /-- Bob's public bit aligning the two selections. -/
  offset : Bool
  /-- Alice's two public masked bits. -/
  masks : Bool × Bool
  deriving DecidableEq

/-- Alice's complete view, with her fixed input pair supplied separately. -/
@[expose] def chosenAliceView (k : Fin 24) (bits : Bool × Bool) (choice : Bool) :
    ChosenView AliceView where
  forward := aliceView k
  offset := choiceOffset k choice
  masks := chosenMasks (senderOutput k) bits (choiceOffset k choice)

/-- Bob's complete view, with his fixed selection supplied separately. -/
@[expose] def chosenBobView (k : Fin 24) (bits : Bool × Bool) (choice : Bool) :
    ChosenView BobView where
  forward := bobView k
  offset := choiceOffset k choice
  masks := chosenMasks (senderOutput k) bits (choiceOffset k choice)

private theorem xor_eq_right (a b c : Bool) : (a ^^ b) = c ↔ b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem select_masks (pads bits : Bool × Bool) (offset choice : Bool) :
    otSelect (chosenMasks pads bits offset) choice =
      (otSelect bits choice ^^ otSelect pads (offset ^^ choice)) := by
  cases offset <;> cases choice <;> rfl

private theorem pair_eq_of_select (a b : Bool × Bool) (c : Bool)
    (h : otSelect a c = otSelect b c) (h' : otSelect a (!c) = otSelect b (!c)) :
    a = b := by
  cases c
  · exact Prod.ext h h'
  · exact Prod.ext h' h

/-- Correctness for every input pair, desired selection and actual shuffle. -/
theorem chosen_correctness : ∀ (bits : Bool × Bool) (choice : Bool) (k : Fin 24),
    chosenOutput k bits choice = otSelect bits choice := by
  intro bits choice k
  simp only [chosenOutput, select_masks, choiceOffset, Bool.xor_assoc, Bool.xor_self,
    Bool.xor_false, correctness]

private theorem alice_fiber (bits : Bool × Bool) (choice : Bool) (v : ChosenView AliceView)
    (k : Fin 24) :
    chosenAliceView k bits choice = v ↔
      (aliceView k = v.forward ∧ (receiverOutput k).1 = (v.offset ^^ choice)) ∧
        chosenMasks v.forward.outputs bits v.offset = v.masks := by
  constructor
  · intro h
    have hf := congrArg ChosenView.forward h
    have ho : choiceOffset k choice = v.offset := congrArg ChosenView.offset h
    have hm : chosenMasks (senderOutput k) bits (choiceOffset k choice) = v.masks :=
      congrArg ChosenView.masks h
    refine ⟨⟨hf, ?_⟩, ?_⟩
    · simp only [← ho, choiceOffset, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · have hp : senderOutput k = v.forward.outputs := congrArg AliceView.outputs hf
      simpa only [hp, ho] using hm
  · rintro ⟨⟨hf, hs⟩, hm⟩
    have ho : choiceOffset k choice = v.offset := by
      simp only [choiceOffset, hs, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have hp : senderOutput k = v.forward.outputs := congrArg AliceView.outputs hf
    have hm' : chosenMasks (senderOutput k) bits (choiceOffset k choice) = v.masks := by
      rwa [hp, ho]
    cases v
    exact (ChosenView.mk.injEq ..).mpr ⟨hf, ho, hm'⟩

/-- Alice's entire view distribution is independent of Bob's chosen selection. -/
theorem chosen_alice_privacy (bits : Bool × Bool) (choice choice' : Bool)
    (v : ChosenView AliceView) :
    (Finset.univ.filter fun k => chosenAliceView k bits choice = v).card =
      (Finset.univ.filter fun k => chosenAliceView k bits choice' = v).card := by
  simp_rw [alice_fiber]
  by_cases hm : chosenMasks v.forward.outputs bits v.offset = v.masks
  · simp only [hm, and_true]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      ((alice_privacy v.forward (v.offset ^^ choice)).trans
        (alice_privacy v.forward (v.offset ^^ choice')).symm)
  · simp [hm]

private theorem bob_fiber (bits : Bool × Bool) (choice : Bool) (v : ChosenView BobView)
    (k : Fin 24) :
    chosenBobView k bits choice = v ↔
      (bobView k = v.forward ∧ otSelect (senderOutput k) (!(receiverOutput k).1) =
        (otSelect bits (!choice) ^^ otSelect v.masks (!choice))) ∧
      (v.offset = (v.forward.selection ^^ choice) ∧
        otSelect v.masks choice = (otSelect bits choice ^^ v.forward.received)) := by
  have selected :
      otSelect (chosenMasks (senderOutput k) bits (choiceOffset k choice)) choice =
        (otSelect bits choice ^^ (receiverOutput k).2) := by
    simp only [select_masks, choiceOffset, Bool.xor_assoc, Bool.xor_self, Bool.xor_false,
      correctness]
  have other :
      otSelect (chosenMasks (senderOutput k) bits (choiceOffset k choice)) (!choice) =
        (otSelect bits (!choice) ^^ otSelect (senderOutput k) (!(receiverOutput k).1)) := by
    simp only [select_masks, choiceOffset, Bool.xor_assoc, Bool.xor_not_self, Bool.xor_true]
  constructor
  · intro h
    have hf := congrArg ChosenView.forward h
    have ho : choiceOffset k choice = v.offset := congrArg ChosenView.offset h
    have hm : chosenMasks (senderOutput k) bits (choiceOffset k choice) = v.masks :=
      congrArg ChosenView.masks h
    have hs : (receiverOutput k).1 = v.forward.selection := congrArg BobView.selection hf
    have hr : (receiverOutput k).2 = v.forward.received := congrArg BobView.received hf
    rw [hm, hr] at selected
    rw [hm] at other
    exact ⟨⟨hf, xor_eq_right _ _ _ |>.mp other.symm⟩,
      ⟨ho.symm.trans (congrArg (· ^^ choice) hs), selected⟩⟩
  · rintro ⟨⟨hf, hOther⟩, hOffset, hSelected⟩
    have hs : (receiverOutput k).1 = v.forward.selection := congrArg BobView.selection hf
    have hr : (receiverOutput k).2 = v.forward.received := congrArg BobView.received hf
    have ho : choiceOffset k choice = v.offset := by rw [choiceOffset, hs, ← hOffset]
    have hm := pair_eq_of_select _ _ choice (selected.trans (by rw [hr, ← hSelected]))
      (other.trans ((xor_eq_right _ _ _).mpr hOther))
    cases v
    exact (ChosenView.mk.injEq ..).mpr ⟨hf, ho, hm⟩

/-- Bob's entire view distribution depends on Alice's inputs only through the
chosen bit. This includes the original local card and original public trit. -/
theorem chosen_bob_privacy (bits bits' : Bool × Bool) (choice : Bool)
    (v : ChosenView BobView) (he : otSelect bits choice = otSelect bits' choice) :
    (Finset.univ.filter fun k => chosenBobView k bits choice = v).card =
      (Finset.univ.filter fun k => chosenBobView k bits' choice = v).card := by
  simp_rw [bob_fiber, ← he]
  by_cases hv : v.offset = (v.forward.selection ^^ choice) ∧
      otSelect v.masks choice = (otSelect bits choice ^^ v.forward.received)
  · simp only [hv, and_true]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      ((bob_privacy v.forward (otSelect bits (!choice) ^^ otSelect v.masks (!choice))).trans
        (bob_privacy v.forward (otSelect bits' (!choice) ^^ otSelect v.masks (!choice))).symm)
  · simp [hv]

end Cslib.Crypto.Protocols.OT.Tetrahedral
