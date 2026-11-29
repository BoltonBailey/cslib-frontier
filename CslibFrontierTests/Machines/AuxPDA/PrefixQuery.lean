/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery

/-! # Prefix queries starting with an unframed register -/

set_option linter.privateModule false

namespace CslibFrontierTests.PrefixQuery

open Turing Turing.CountingAuxPDA Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private abbrev request : (List Bool × List Bool) × List Bool :=
  (([true, false], [false, true]), [false])

private abbrev encRegisters := encPair encBits encBits

private abbrev budget (p : (List Bool × List Bool) × List Bool) :=
  (encRegisters p.1).length + Nat.log2 (encBits p.2).length

private abbrev packingTapes (k : ℕ) : Fin 4 ↪ Fin (k + 1 + 4) := Fin.natAddEmb (k + 1)

private abbrev queryTapes (k : ℕ) : Fin (k + 1 + 1) ↪ Fin (k + 1 + 4) := Fin.castAddEmb 3

-- Read the physical suffix length after packing two live words, with a nonempty stack.
example :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let layout := queryTapes k
      let e := packingTapes k
      let query := packedPrefixQuery tm layout e ℕ
      let before := FreezeInput.atPos (input := encBits request.2) 0
        (tapesCfg [] ![[], request.1.1, [], request.1.2] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
      let cfg := ⟨(embed e before (fun _ _ => none) (fun _ => 0)).withState (some query.q₀), [3, 7]⟩
      ∃ t trace out, query.HaltsWithin t cfg ∧ query.runBranch cfg trace = some out ∧
        out.Halted ∧ out.stack = [3, 7] ∧ out.tapes.workTapePos (layout (Fin.last k).castSucc) = 0 ∧
        out.tapes.workTapes (layout (Fin.last k).castSucc) = tapeOfList (encNat 1) := by
  have hctx : CoversContext encRegisters encBits budget := .refl _
  obtain ⟨k, Q, _, tm, _, _, _, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = request) (budget request)
      (budget_inputLength hctx) hctx (fun p hp => hp ▸ by
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let e := packingTapes k
  let layout := queryTapes k
  let ready := packedPrefixQueryReady (input := encBits request.2) e request.1.1 request.1.2
    (fun _ _ => none) (fun _ => 0)
  obtain ⟨_, _, h⟩ := hquery request rfl
  obtain ⟨_, ⟨_, ⟨_, hrun⟩, _⟩⟩ :=
    (h layout ready.workTapes ready.workTapePos).2 ([3, 7] : List Nat)
  have hsep (i : Fin (k + 1)) : layout i.castSucc ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + j.val = i.val at he
    omega
  let pre := frame (encRegisters request.1)
  let finish := wordsCfg (pre ++ encBits request.2) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) (encNat 1)) []
  let done := embed layout (InputPrefix.config pre finish) ready.workTapes ready.workTapePos
  have hhalt : done.Halted := (InputPrefix.config_halted_iff pre finish).mpr rfl
  obtain ⟨hc, trace, ⟨out, hout, hh, ht, hp, hs⟩, _⟩ :=
    packedPrefixQuery_runBranch tm layout e rfl hsep request.1.1 request.1.2
      (fun _ _ => none) (fun _ => 0) (fun _ => rfl) (fun _ => rfl) ([3, 7] : List Nat) hrun hhalt
  refine ⟨k, Q, tm, _, trace, out, hc, hout, hh, hs, ?_, ?_⟩
  · rw [hp]
    change done.workTapePos (layout (Fin.last k).castSucc) = 0
    rw [embed_workTapePos_embed, InputPrefix.config_workTapePos]
    rfl
  · rw [ht]
    change done.workTapes (layout (Fin.last k).castSucc) = _
    rw [embed_workTapes_embed, InputPrefix.config_workTapes]
    simp only [finish, wordsCfg, Function.update_self]

-- Packing preserves a live stack and leaves two distinct words in their encoded order.
example :
    let parent := [true, false]
    let child := [false, true]
    let origins : Fin 4 → ℤ := ![2, -3, 0, 1]
    let pos : Fin ([false] : List Bool).length.succ.succ := 0
    let tm := packWorkPair
    let machine := ofMultiTapeCTM (StackSym := ℕ) (MultiTapeCTM.ofDeterministic tm)
    let cfg := FreezeInput.atPos pos (tapesCfg [] ![[], parent, [], child] origins origins [])
    ∃ trace out, machine.runBranch ⟨cfg.withState (some tm.q₀), [3, 7]⟩ trace = some out ∧
      out.Halted ∧ out.stack = [3, 7] ∧ out.tapes.inputPos = pos ∧
        out.tapes.workTapePos 3 < 0 ∧
        (∀ j : ℕ, out.tapes.workTapes 3 (out.tapes.workTapePos 3 + (j : ℤ)) =
          (encPair encBits encBits (parent, child))[j]?) ∧
        out.tapes.workTapes 1 = fun z => tapeOfList parent (z + 3) := by
  let parent := [true, false]
  let child := [false, true]
  let origins : Fin 4 → ℤ := ![2, -3, 0, 1]
  let pos : Fin ([false] : List Bool).length.succ.succ := 0
  let cfg := FreezeInput.atPos pos (tapesCfg [] ![[], parent, [], child] origins origins [])
  obtain ⟨hrun, _⟩ := runsBetween_packWorkPair pos parent child origins []
  let n := 6 * parent.length + 15 + ((frame parent).length + 1 + ((frame parent).length + 2))
  have hhalt : (packWorkPair.runFrom (cfg.withState (some packWorkPair.q₀)) n).Halted := by
    rw [hrun]
    rfl
  obtain ⟨trace, ⟨_, htrace⟩, _⟩ := existsUnique_runBranch_ofDeterministic packWorkPair
    (⟨cfg.withState (some packWorkPair.q₀), [3, 7]⟩ : AuxPDA.Cfg 4 Bool ℕ _ [false]) n hhalt
  rw [hrun] at htrace
  refine ⟨trace, _, htrace, rfl, rfl, rfl, by decide, ?_, rfl⟩
  intro j
  change tapeOfList (encPair encBits encBits (parent, child))
      ((1 - (frame parent).length + (j : ℤ)) - (1 - (frame parent).length)) = _
  rw [add_sub_cancel_left, tapeOfList_ofNat]

end CslibFrontierTests.PrefixQuery
