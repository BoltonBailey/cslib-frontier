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
      ∃ t radius trace out, query.HaltsWithin t cfg ∧
        (∀ steps final, query.runBranch cfg steps = some final → ∀ i,
          |final.tapes.workTapePos i| ≤ (radius : ℤ)) ∧
        query.runBranch cfg trace = some out ∧ out.Halted ∧ out.stack = [3, 7] ∧
        out.tapes.workTapePos (layout (Fin.last k).castSucc) = 0 ∧
        out.tapes.workTapes (layout (Fin.last k).castSucc) = tapeOfList (encNat 1) := by
  have hctx : CoversContext encRegisters encBits budget := .refl _
  obtain ⟨k, Q, _, tm, _, _, W, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = request) (budget request)
      (budget_inputLength hctx) hctx (fun p hp => hp ▸ by
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let e := packingTapes k
  let layout := queryTapes k
  let ready := packedPrefixQueryReady (input := encBits request.2) e request.1.1 request.1.2
    (fun _ _ => none) (fun _ => 0)
  obtain ⟨steps, _, h⟩ := hquery request rfl
  obtain ⟨hspace, hnative⟩ := h layout ready.workTapes ready.workTapePos
  obtain ⟨hclock, ⟨_, ⟨_, hrun⟩, _⟩⟩ := hnative ([3, 7] : List Nat)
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
  obtain ⟨hc, ⟨trace, ⟨out, hout, hh, ht, hp, hs, _, _⟩, _⟩, hprefix⟩ :=
    packedPrefixQuery_runBranch tm layout e rfl hsep request.1.1 request.1.2
      (fun _ _ => none) (fun _ => 0) (fun _ => rfl) (fun _ => rfl) ([3, 7] : List Nat) hrun hhalt
  let inner := prefixQuery (StackSym := Nat) tm layout
  let preEntry : AuxPDA.Cfg (k + 1 + 4) Bool Nat _ (encBits request.2) :=
    ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ encBits request.2)))
      ready.workTapes ready.workTapePos, [3, 7]⟩
  let outer := packedPrefixQuery tm layout e ℕ
  let before := FreezeInput.atPos (input := encBits request.2) 0
    (tapesCfg [] ![[], request.1.1, [], request.1.2] ![1, 0, 0, 0] ![1, 0, 0, 0] [])
  let cfg : AuxPDA.Cfg (k + 1 + 4) Bool Nat _ (encBits request.2) :=
    ⟨(embed e before (fun _ _ => none) (fun _ => 0)).withState (some outer.q₀), [3, 7]⟩
  let queryEntryRadius := Finset.univ.sup fun i => (preEntry.tapes.workTapePos i).natAbs
  let entryRadius := Finset.univ.sup fun i => (cfg.tapes.workTapePos i).natAbs
  let space := W * (Nat.log2 (encBits request.2).length + 1) + ((k + 1 + 4) - (k + 1 + 1))
  have hentry (i : Fin (k + 1 + 4)) : |cfg.tapes.workTapePos i| ≤ (entryRadius : ℤ) := by
    rw [← Int.natCast_natAbs, Int.ofNat_le]
    exact Finset.le_sup (f := fun j => (cfg.tapes.workTapePos j).natAbs) (Finset.mem_univ i)
  have hqueryBound (indices final) (hr : inner.runBranch preEntry indices = some final) (i) :
      |final.tapes.workTapePos i| ≤ (queryEntryRadius + space : ℕ) := by
    have hi : |preEntry.tapes.workTapePos i| ≤ (queryEntryRadius : ℤ) := by
      rw [← Int.natCast_natAbs, Int.ofNat_le]
      exact Finset.le_sup (f := fun j => (preEntry.tapes.workTapePos j).natAbs) (Finset.mem_univ i)
    exact prefixQuery_abs_workTapePos_le_of_space tm layout hclock hspace hr i hi
  refine ⟨k, Q, tm, _, _, trace, out, hc, hprefix hentry hqueryBound, hout, hh, hs, ?_, ?_⟩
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

-- Empty physical input still has two sentinels. The writer returns to the left one and
-- preserves both an existing output and a live stack.
example :
    ∃ (scratch : ℕ) (Q : Type) (writer : CountingAuxPDA (scratch + 1) Bool ℕ Q),
      let start : AuxPDA.Cfg (scratch + 1) Bool ℕ Q [] :=
        ⟨wordsCfgAt [] 0 (some writer.q₀) (fun _ => []) [false], [3, 7]⟩
      ∃ trace done, writer.runBranch start trace = some done ∧ done.Halted ∧
        done.stack = [3, 7] ∧ done.tapes.output = [false] ∧ done.tapes.inputPos = 0 ∧
        (∀ i, done.tapes.workTapePos i = 0) ∧
        done.tapes.workTapes (Fin.last scratch) = tapeOfList [true] := by
  have h : ComputableInSpace (fun _ : List Bool => [true]) encBits encBits
      (fun w => (encBits w).length.log2) := budget_const _
  obtain ⟨scratch, Q, writer, _, _, _, _, _, hw⟩ := exists_logspaceWordWriter (Stack := ℕ) h
  obtain ⟨_, ⟨trace, hTrace⟩, _⟩ := hw [] [3, 7] [false]
  refine ⟨scratch, Q, writer, trace, _, hTrace, rfl, rfl, rfl, rfl, fun _ => rfl, ?_⟩
  change tapeOfList (Function.update (fun _ => []) (Fin.last scratch) [true] (Fin.last scratch)) =
    tapeOfList [true]
  rw [Function.update_self]

end CslibFrontierTests.PrefixQuery
