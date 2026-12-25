/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Guess

/-!
# Native Boolean work words and stack transfers

The counting auxiliary pushdown automaton can push a local work-tape word in reverse order,
or pop a top-first word into nonblank work cells. Each transfer scans to the first blank and
uses exactly one transition per bit, plus a halting transition. The supplied tape interval
bounds the visited positions of the moving work head. The same marked interval can be
filled nondeterministically with one occurrence trace per bit word while preserving the stack.
-/

@[expose] public section

namespace Turing.CountingAuxPDA

variable {k : ℕ}

/-! ### Transferring words between a work tape and the stack -/

/-- Scan the designated work tape to the right up to its first blank, pushing each encountered
bit onto the stack. Each configuration has at most one transition occurrence. The input head,
work-tape contents and output are preserved. -/
def pushWorkWord (tape : Fin k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work _ :=
    match work tape with
    | none => [⟨⟨0, fun _ => (none, 0), none, none⟩, .stay⟩]
    | some bit => [⟨⟨0, fun i => (none, if i = tape then 1 else 0), none, some ()⟩, .push bit⟩]

private theorem pushWorkWord_step_bit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = some bit) :
    (pushWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with
        state := some ()
        workTapePos := Function.update cfg.tapes.workTapePos tape (cfg.tapes.workTapePos tape + 1)},
        bit :: cfg.stack⟩ := by
  simp only [step?, actions, hstate, pushWorkWord, hs, List.getElem?_cons_zero, Option.bind_some,
    AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_push, Option.map_some, Option.toList_none,
    List.append_nil, Turing.Action.apply, moveInputPos_zero]
  congr 3
  funext i
  by_cases hi : i = tape <;> simp [hi, Function.update]

private theorem pushWorkWord_step_blank {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) :
    (pushWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  simp [step?, actions, hstate, pushWorkWord, hs, AuxPDA.Action.apply?, Turing.Action.apply]

/-- A blank-terminated word of length `n` is pushed in exactly `n + 1` transitions, including
the final read of the blank. The top of the stack receives the last bit read, and only the
designated work head moves. -/
theorem pushWorkWord_runBranch {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word : List Bool)
    (hstate : cfg.tapes.state = some ())
    (hword : ∀ j ≤ word.length,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]?) :
    (pushWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some ⟨{cfg.tapes with
        state := none
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (word.length : ℤ))}, word.reverse ++ cfg.stack⟩ := by
  induction word generalizing cfg with
  | nil =>
    simp [runBranch_cons, pushWorkWord_step_blank tape cfg hstate
      (by simpa [Turing.Cfg.workTapeSymbols] using hword 0 (Nat.zero_le _))]
  | cons bit rest ih =>
    have hs : cfg.tapes.workTapeSymbols tape = some bit := by
      simpa [Turing.Cfg.workTapeSymbols] using hword 0 (Nat.zero_le _)
    rw [List.length_cons, List.replicate_succ, runBranch_cons,
      pushWorkWord_step_bit tape bit cfg hstate hs, Option.bind_some, ih _ rfl (fun j hj => by
        simpa [Int.add_assoc, Int.add_comm (1 : ℤ)] using hword (j + 1) (Nat.succ_le_succ hj))]
    simp [Function.update, List.reverse_cons, List.append_assoc, Int.add_assoc,
      Int.add_comm (1 : ℤ)]

/-- A native push offers at most one transition occurrence. -/
theorem pushWorkWord_actions_length_le_one {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) : ((pushWorkWord tape).actions cfg).length ≤ 1 := by
  cases hc : cfg.tapes.state <;> cases hw : cfg.tapes.workTapeSymbols tape <;>
    simp [actions, pushWorkWord, hc, hw]

/-- Every push branch halts within the word length plus the closing blank test. -/
theorem pushWorkWord_haltsWithin {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word : List Bool)
    (hstate : cfg.tapes.state = some ())
    (hword : ∀ j ≤ word.length,
      cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ)) = word[j]?) :
    (pushWorkWord tape).HaltsWithin (word.length + 1) cfg := by
  rw [← List.length_replicate (a := (0 : ℕ)) (n := word.length + 1)]
  exact (pushWorkWord tape).haltsWithin_of_runBranch_of_actions_length_le_one
    (pushWorkWord_actions_length_le_one tape)
    (pushWorkWord_runBranch tape cfg word hstate hword) rfl

private def writeWorkBitAction (tape : Fin k) (bit : Bool) : Turing.Action k Bool Unit :=
  ⟨0, fun i => if i = tape then (some (some bit), 1) else (none, 0), none, some ()⟩

/-- Pop a bit into every nonblank cell encountered on the designated work tape, moving right.
The first blank terminates the transfer. If the stack runs out first, the machine halts
with a false output instead of attempting to pop an empty stack. -/
@[no_expose]
def popWorkWord (tape : Fin k) : CountingAuxPDA k Bool Bool Unit where
  q₀ := ()
  tr _ _ work top :=
    match work tape, top with
    | none, _ => [⟨⟨0, fun _ => (none, 0), none, none⟩, .stay⟩]
    | some _, none => [⟨⟨0, fun _ => (none, 0), some false, none⟩, .stay⟩]
    | some _, some bit => [⟨writeWorkBitAction tape bit, .pop⟩]

private def writeWorkBit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : Turing.Cfg k Bool Unit wordIn) : Turing.Cfg k Bool Unit wordIn :=
  { cfg with
    state := some ()
    workTapes := Function.update cfg.workTapes tape
      (Function.update (cfg.workTapes tape) (cfg.workTapePos tape) (some bit))
    workTapePos := Function.update cfg.workTapePos tape (cfg.workTapePos tape + 1) }

private theorem writeWorkBitAction_apply {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : Turing.Cfg k Bool Unit wordIn) :
    (writeWorkBitAction tape bit).apply cfg = writeWorkBit tape bit cfg :=
  Cfg.ext rfl (moveInputPos_zero _)
    (funext fun i => by by_cases hi : i = tape <;> simp [Turing.Action.apply, writeWorkBitAction,
      writeWorkBit, hi])
    (funext fun i => by by_cases hi : i = tape <;> simp [Turing.Action.apply, writeWorkBitAction,
      writeWorkBit, hi]) (List.append_nil _)

private theorem writeWorkBit_read_ahead {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : Turing.Cfg k Bool Unit wordIn) (j : ℕ) :
    let pos := cfg.workTapePos tape
    (writeWorkBit tape bit cfg).workTapes tape
        ((writeWorkBit tape bit cfg).workTapePos tape + (j : ℤ)) =
      cfg.workTapes tape (pos + ((j + 1 : ℕ) : ℤ)) := by
  simp only [writeWorkBit, Function.update_self, Function.update_of_ne (by omega :
    cfg.workTapePos tape + 1 + (j : ℤ) ≠ cfg.workTapePos tape)]
  congr 1
  omega

private theorem writeWorkBit_marked_suffix {wordIn : List Bool} {n : ℕ} (tape : Fin k)
    (cfg : Turing.Cfg k Bool Unit wordIn) (bit : Bool)
    (hmarks : ∀ j < n + 1,
      (cfg.workTapes tape (cfg.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.workTapes tape (cfg.workTapePos tape + ((n + 1 : ℕ) : ℤ)) = none) :
    let next := writeWorkBit tape bit cfg
    (∀ j < n, (next.workTapes tape (next.workTapePos tape + (j : ℤ))).isSome) ∧
      next.workTapes tape (next.workTapePos tape + (n : ℤ)) = none :=
  ⟨fun j hj => (writeWorkBit_read_ahead tape bit cfg j).symm ▸ hmarks (j + 1) (Nat.succ_lt_succ hj),
    (writeWorkBit_read_ahead tape bit cfg n).trans hblank⟩

private theorem popWorkWord_step_bit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (stack : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = bit :: stack)
    (hmark : (cfg.tapes.workTapeSymbols tape).isSome) :
    (popWorkWord tape).step? cfg 0 =
      some ⟨writeWorkBit tape bit cfg.tapes, stack⟩ := by
  cases hs : cfg.tapes.workTapeSymbols tape with
  | none => simp [hs] at hmark
  | some mark =>
    simp only [step?, actions, hstate, popWorkWord, hs, AuxPDA.Cfg.topSym, hstack, List.head?_cons,
      List.getElem?_cons_zero, Option.bind_some, AuxPDA.Action.apply?,
      AuxPDA.StackOp.apply?_pop_cons, Option.map_some, writeWorkBitAction_apply]

private theorem popWorkWord_step_blank {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) :
    (popWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  simp [step?, actions, hstate, popWorkWord, hs, AuxPDA.Action.apply?, Turing.Action.apply]

open MultiTapeTM.CopyBlock in
private theorem writeWordBlock_cons (initial : ℤ → Option Bool) (pos : ℤ) (bit : Bool)
    (word : List Bool) :
    writeBlock (Function.update initial pos (some bit)) (pos + 1)
        (fun j => word[j.toNat]?) word.length =
      writeBlock initial pos (fun j => (bit :: word)[j.toNat]?) (word.length + 1) := by
  funext z
  by_cases hz : z = pos
  · subst z
    simp [writeBlock, Function.update]
  · simp only [writeBlock, show pos + 1 ≤ z ∧ z < pos + 1 + (word.length : ℤ) ↔
        pos ≤ z ∧ z < pos + ((word.length + 1 : ℕ) : ℤ) by omega]
    split
    · rw [show (z - pos).toNat = (z - (pos + 1)).toNat + 1 by omega, List.getElem?_cons_succ]
    · exact Function.update_of_ne hz _ _

open MultiTapeTM.CopyBlock in
/-- Replay a marked write scan. The stack at each step depends on the remaining suffix:
a pop keeps that suffix above its original tail, while a guess keeps the whole stack. -/
private theorem runBranch_writeMarkedWord {wordIn : List Bool} {σ : Type*} (tape : Fin k)
    (M : CountingAuxPDA k Bool σ Unit) (occurrence : Bool → ℕ) (stack : List Bool → List σ)
    (stepBit : ∀ (cfg : Turing.Cfg k Bool Unit wordIn) bit suffix,
      cfg.state = some () → (cfg.workTapeSymbols tape).isSome →
      M.step? ⟨cfg, stack (bit :: suffix)⟩ (occurrence bit) =
        some ⟨writeWorkBit tape bit cfg, stack suffix⟩)
    (stepBlank : ∀ (cfg : Turing.Cfg k Bool Unit wordIn),
      cfg.state = some () → cfg.workTapeSymbols tape = none →
      M.step? ⟨cfg, stack []⟩ 0 = some ⟨{ cfg with state := none }, stack []⟩)
    (cfg : Turing.Cfg k Bool Unit wordIn) (word : List Bool) (hstate : cfg.state = some ())
    (hmarks : ∀ j < word.length, (cfg.workTapes tape (cfg.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.workTapes tape (cfg.workTapePos tape + (word.length : ℤ)) = none) :
    M.runBranch ⟨cfg, stack word⟩ (word.map occurrence ++ [0]) =
      some ⟨{cfg with
        state := none
        workTapes := Function.update cfg.workTapes tape
          (writeBlock (cfg.workTapes tape) (cfg.workTapePos tape)
            (fun j => word[j.toNat]?) word.length)
        workTapePos := Function.update cfg.workTapePos tape
          (cfg.workTapePos tape + (word.length : ℤ))}, stack []⟩ := by
  induction word generalizing cfg with
  | nil =>
    have hs : cfg.workTapeSymbols tape = none := by
      simpa [Turing.Cfg.workTapeSymbols] using hblank
    simp [runBranch_cons, stepBlank cfg hstate hs]
  | cons bit word ih =>
    have hm : (cfg.workTapeSymbols tape).isSome := by
      simpa [Turing.Cfg.workTapeSymbols] using hmarks 0 (by simp)
    obtain ⟨hmarks', hblank'⟩ := writeWorkBit_marked_suffix tape cfg bit hmarks hblank
    simp only [List.map_cons, List.cons_append, runBranch_cons, stepBit cfg bit word hstate hm,
      Option.bind_some]
    rw [ih _ rfl hmarks' hblank']
    simp [writeWorkBit, Function.update, writeWordBlock_cons, Int.add_assoc, Int.add_comm (1 : ℤ)]

open MultiTapeTM.CopyBlock in
/-- With one nonblank work cell per bit, followed by a blank, the native transfer pops the
specified top-first word. It writes the word into those same cells and stops at the blank. -/
theorem popWorkWord_runBranch {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word rest : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = word ++ rest)
    (hmarks : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none) :
    (popWorkWord tape).runBranch cfg (List.replicate (word.length + 1) 0) =
      some ⟨{cfg.tapes with
        state := none
        workTapes := Function.update cfg.tapes.workTapes tape
          (writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape)
            (fun j => word[j.toNat]?) word.length)
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (word.length : ℤ))}, rest⟩ := by
  rcases cfg with ⟨tapes, stack⟩
  change stack = word ++ rest at hstack
  subst stack
  simpa only [List.map_const', ← List.replicate_succ', List.nil_append] using
    runBranch_writeMarkedWord tape (popWorkWord tape) (fun _ => 0) (· ++ rest)
      (fun c bit suffix hs hm => popWorkWord_step_bit tape bit ⟨c, bit :: suffix ++ rest⟩
        (suffix ++ rest) hs rfl hm)
      (fun c => popWorkWord_step_blank tape ⟨c, rest⟩) tapes word hstate hmarks hblank

/-- A native pop offers at most one transition occurrence. -/
theorem popWorkWord_actions_length_le_one {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) : ((popWorkWord tape).actions cfg).length ≤ 1 := by
  cases hc : cfg.tapes.state <;> cases hw : cfg.tapes.workTapeSymbols tape <;>
    cases ht : cfg.topSym <;> simp [actions, popWorkWord, hc, hw, ht]

/-- Every pop branch for the marked word halts within its length plus the closing blank test. -/
theorem popWorkWord_haltsWithin {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool Bool Unit wordIn) (word rest : List Bool)
    (hstate : cfg.tapes.state = some ()) (hstack : cfg.stack = word ++ rest)
    (hmarks : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none) :
    (popWorkWord tape).HaltsWithin (word.length + 1) cfg := by
  rw [← List.length_replicate (a := (0 : ℕ)) (n := word.length + 1)]
  exact (popWorkWord tape).haltsWithin_of_runBranch_of_actions_length_le_one
    (popWorkWord_actions_length_le_one tape)
    (popWorkWord_runBranch tape cfg word rest hstate hstack hmarks hblank) rfl

/-! ### Guessing a word into a marked interval -/

variable {StackSym : Type*}

/-- Guess one bit per nonblank cell on a selected work tape, in left-to-right order. The first
blank terminates the phase. The transition indices are the guessed bits, with a singleton halt. -/
@[no_expose]
def guessWorkWord (tape : Fin k) : CountingAuxPDA k Bool StackSym Unit :=
  ofMultiTapeCTM
    { initial := ()
      tr := fun _ _ work _ =>
        (if (work tape).isSome then
          [false, true].map (writeWorkBitAction tape)
        else [⟨0, fun _ => (none, 0), none, none⟩]).map
          MultiTapeMachine.Action.emptyOracleEquiv.symm }

private theorem guessWorkWord_step_bit {wordIn : List Bool} (tape : Fin k) (bit : Bool)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hmark : (cfg.tapes.workTapeSymbols tape).isSome) :
    (guessWorkWord tape).step? cfg bit.toNat =
      some ⟨writeWorkBit tape bit cfg.tapes, cfg.stack⟩ := by
  cases bit <;>
    simp only [step?, actions, hstate, guessWorkWord, ofMultiTapeCTM, hmark, ite_true,
      List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Bool.toNat_false, Bool.toNat_true, Equiv.apply_symm_apply, Option.bind_some,
      AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some, writeWorkBitAction_apply]

private theorem guessWorkWord_step_blank {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) :
    (guessWorkWord tape).step? cfg 0 =
      some ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  simp [step?, actions, hstate, guessWorkWord, ofMultiTapeCTM, hs, AuxPDA.Action.apply?,
    Turing.Action.apply]

open MultiTapeTM.CopyBlock MultiTapeCTM.GuessMachine in
/-- Every bit word has its canonical occurrence trace on a marked interval of the same length.
The guess overwrites exactly that interval, and preserves the input head, output and stack. -/
theorem guessWorkWord_runBranch {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (word : List Bool)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < word.length,
      (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (word.length : ℤ)) = none) :
    (guessWorkWord tape).runBranch cfg (trace word) =
      some ⟨{cfg.tapes with
        state := none
        workTapes := Function.update cfg.tapes.workTapes tape
          (writeBlock (cfg.tapes.workTapes tape) (cfg.tapes.workTapePos tape)
            (fun j => word[j.toNat]?) word.length)
        workTapePos := Function.update cfg.tapes.workTapePos tape
          (cfg.tapes.workTapePos tape + (word.length : ℤ))}, cfg.stack⟩ := by
  exact runBranch_writeMarkedWord tape (guessWorkWord tape) Bool.toNat (fun _ => cfg.stack)
    (fun c bit _ => guessWorkWord_step_bit tape bit ⟨c, cfg.stack⟩)
    (fun c => guessWorkWord_step_blank tape ⟨c, cfg.stack⟩) cfg.tapes word hstate hmarks hblank

private theorem guessWorkWord_actions_length {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (hstate : cfg.tapes.state = some ()) :
    ((guessWorkWord tape).actions cfg).length =
      if (cfg.tapes.workTapeSymbols tape).isSome then 2 else 1 := by
  cases hs : cfg.tapes.workTapeSymbols tape <;>
    simp [actions, guessWorkWord, ofMultiTapeCTM, hstate, hs]

private theorem guessWorkWord_step?_blank_iff {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hs : cfg.tapes.workTapeSymbols tape = none) (idx : ℕ)
    (next : AuxPDA.Cfg k Bool StackSym Unit wordIn) :
    (guessWorkWord tape).step? cfg idx = some next ↔
      idx = 0 ∧ next = ⟨{cfg.tapes with state := none}, cfg.stack⟩ := by
  constructor
  · intro h
    have hlt := ((guessWorkWord tape).step?_eq_some_iff _ _ _).mp h
    simp only [guessWorkWord_actions_length tape cfg hstate, hs, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hlt
    have h0 : idx = 0 := by
      have := hlt.1
      omega
    exact ⟨h0, Option.some.inj ((h0 ▸ h).symm.trans (guessWorkWord_step_blank tape cfg hstate hs))⟩
  · rintro ⟨rfl, rfl⟩
    exact guessWorkWord_step_blank tape cfg hstate hs

private theorem guessWorkWord_step?_bit_iff {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (hstate : cfg.tapes.state = some ())
    (hmark : (cfg.tapes.workTapeSymbols tape).isSome) (idx : ℕ)
    (next : AuxPDA.Cfg k Bool StackSym Unit wordIn) :
    (guessWorkWord tape).step? cfg idx = some next ↔
      idx < 2 ∧ next = ⟨writeWorkBit tape (idx == 1) cfg.tapes, cfg.stack⟩ := by
  have hbit (hlt : idx < 2) : (idx == 1).toNat = idx := by
    rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;> rfl
  have hstep (hlt : idx < 2) :
      (guessWorkWord tape).step? cfg idx =
        some ⟨writeWorkBit tape (idx == 1) cfg.tapes, cfg.stack⟩ := by
    have h := guessWorkWord_step_bit tape (idx == 1) cfg hstate hmark
    rwa [hbit hlt] at h
  constructor
  · intro h
    have hlt := ((guessWorkWord tape).step?_eq_some_iff _ _ _).mp h
    simp only [guessWorkWord_actions_length tape cfg hstate, hmark, ↓reduceIte] at hlt
    exact ⟨hlt.1, Option.some.inj (h.symm.trans (hstep hlt.1))⟩
  · rintro ⟨hlt, rfl⟩
    exact hstep hlt

/-- Guessing on a marked interval of length `n` has an all-branches clock of `n + 1`. -/
theorem guessWorkWord_haltsWithin {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (n : ℕ)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < n, (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (n : ℤ)) = none) :
    (guessWorkWord tape).HaltsWithin (n + 1) cfg := by
  induction n generalizing cfg with
  | zero =>
    have hs : cfg.tapes.workTapeSymbols tape = none := by
      simpa [Turing.Cfg.workTapeSymbols] using hblank
    have hlen : ((guessWorkWord tape).actions cfg).length = 1 := by
      simp [guessWorkWord_actions_length tape cfg hstate, hs]
    have happly (i : Fin ((guessWorkWord tape).actions cfg).length) :
        ((guessWorkWord tape).actions cfg)[i.val].apply? cfg =
          some ⟨{cfg.tapes with state := none}, cfg.stack⟩ :=
      (((guessWorkWord tape).step?_eq_some_iff _ _ _).mp
        ((guessWorkWord_step?_blank_iff tape cfg hstate hs i.val _).mpr
          ⟨Nat.lt_one_iff.mp (hlen ▸ i.isLt), rfl⟩)).2
    exact .step (List.ne_nil_of_length_pos (by omega)) (fun i => by simp [happly i]) fun i _ ht =>
      (Option.some.inj ((happly i).symm.trans ht)) ▸ .halt rfl
  | succ n ih =>
    have hm : (cfg.tapes.workTapeSymbols tape).isSome := by
      simpa [Turing.Cfg.workTapeSymbols] using hmarks 0 (Nat.succ_pos _)
    have hlen : ((guessWorkWord tape).actions cfg).length = 2 := by
      simp [guessWorkWord_actions_length tape cfg hstate, hm]
    have happly (i : Fin ((guessWorkWord tape).actions cfg).length) :
        ((guessWorkWord tape).actions cfg)[i.val].apply? cfg =
          some ⟨writeWorkBit tape (i.val == 1) cfg.tapes, cfg.stack⟩ :=
      (((guessWorkWord tape).step?_eq_some_iff _ _ _).mp
        ((guessWorkWord_step?_bit_iff tape cfg hstate hm i.val _).mpr ⟨hlen ▸ i.isLt, rfl⟩)).2
    refine .step (List.ne_nil_of_length_pos (by omega)) (fun i => by simp [happly i])
      fun i target ht => ?_
    obtain rfl := Option.some.inj ((happly i).symm.trans ht)
    obtain ⟨hm', hb'⟩ := writeWorkBit_marked_suffix tape cfg.tapes (i.val == 1) hmarks hblank
    exact ih _ rfl hm' hb'

open MultiTapeCTM.GuessMachine in
/-- The halting branches of a marked guess are exactly the canonical traces of the words
of that width. The inherited trace injection therefore gives one branch per word. -/
theorem guessWorkWord_mem_branches {wordIn : List Bool} (tape : Fin k)
    (cfg : AuxPDA.Cfg k Bool StackSym Unit wordIn) (n : ℕ)
    (hstate : cfg.tapes.state = some ())
    (hmarks : ∀ j < n, (cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (j : ℤ))).isSome)
    (hblank : cfg.tapes.workTapes tape (cfg.tapes.workTapePos tape + (n : ℤ)) = none)
    (indices : List ℕ) :
    indices ∈ (guessWorkWord tape).branches (n + 1) cfg ↔
      ∃ word : List Bool, word.length = n ∧ indices = trace word := by
  constructor
  · intro hm
    induction n generalizing cfg indices with
    | zero =>
      cases indices with
      | nil =>
        have := (nil_mem_branches _ _ _).mp hm
        simp [AuxPDA.Cfg.Halted, Cfg.Halted, hstate] at this
      | cons idx rest =>
        obtain ⟨next, hstep, hrest⟩ := (cons_mem_branches _ _ _ _ _).mp hm
        have hs : cfg.tapes.workTapeSymbols tape = none := by
          simpa [Turing.Cfg.workTapeSymbols] using hblank
        obtain ⟨rfl, rfl⟩ := (guessWorkWord_step?_blank_iff tape cfg hstate hs idx next).mp hstep
        rw [branches_of_halted _ rfl] at hrest
        exact ⟨[], rfl, by simpa using hrest⟩
    | succ n ih =>
      cases indices with
      | nil =>
        have := (nil_mem_branches _ _ _).mp hm
        simp [AuxPDA.Cfg.Halted, Cfg.Halted, hstate] at this
      | cons idx rest =>
        obtain ⟨next, hstep, hrest⟩ := (cons_mem_branches _ _ _ _ _).mp hm
        have hm0 : (cfg.tapes.workTapeSymbols tape).isSome := by
          simpa [Turing.Cfg.workTapeSymbols] using hmarks 0 (Nat.succ_pos _)
        obtain ⟨hidx, rfl⟩ := (guessWorkWord_step?_bit_iff tape cfg hstate hm0 idx next).mp hstep
        obtain ⟨hm', hb'⟩ := writeWorkBit_marked_suffix tape cfg.tapes (idx == 1) hmarks hblank
        obtain ⟨word, hword, hr⟩ := ih _ rfl hm' hb' _ hrest
        have hbit : (idx == 1).toNat = idx := by
          rcases (by omega : idx = 0 ∨ idx = 1) with rfl | rfl <;> rfl
        exact ⟨(idx == 1) :: word, by simp [hword], by rw [trace_cons, hbit, ← hr]⟩
  · rintro ⟨word, rfl, rfl⟩
    exact (mem_branches_iff _ _ _ _).mpr
      ⟨by simp, _, guessWorkWord_runBranch tape cfg word hstate hmarks hblank, rfl⟩

end Turing.CountingAuxPDA
