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

private abbrev request : List Bool × List Bool := ([true, false], [false])

private abbrev budget (p : List Bool × List Bool) :=
  (encBits p.1).length + Nat.log2 (encBits p.2).length

private abbrev framingTapes (k : ℕ) : Fin 3 ↪ Fin (k + 1 + 3) := Fin.natAddEmb (k + 1)

private abbrev queryTapes (k : ℕ) : Fin (k + 1 + 1) ↪ Fin (k + 1 + 3) := Fin.castAddEmb 2

-- The query returns the physical suffix length. Its answer is ready to read at cell zero,
-- and the raw register and a stack over a different alphabet survive the composed run.
example :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let layout := queryTapes k
      let e := framingTapes k
      let prep := ofMultiTapeCTM (StackSym := ℕ)
        (MultiTapeCTM.ofDeterministic (frameWorkWord.extendTapes e))
      let query := prefixQuery tm layout
      let before := (wordsCfgAt (encBits request.2) 0 (some ())
        ![[], encBits request.1, []] []).shift ![1, 0, 0]
      let cfg := Sequential.left query
        ⟨(embed e before (fun _ _ => none) (fun _ => 0)).withState (some prep.q₀), [3, 7]⟩
      ∃ t out, (prep.seq query).HaltsWithin t cfg ∧
        (∃! indices, (prep.seq query).runBranch cfg indices = some out) ∧ out.Halted ∧
        out.stack = [3, 7] ∧ out.tapes.workTapePos (layout (Fin.last k).castSucc) = 0 ∧
        out.tapes.workTapes (layout (Fin.last k).castSucc) = tapeOfList (encNat 1) ∧
        out.tapes.workTapes (e 1) = tapeOfList (encBits request.1) := by
  have hctx : CoversContext encBits encBits budget := .refl _
  obtain ⟨k, Q, _, tm, _, _, _, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = request) (budget request)
      (budget_inputLength hctx) hctx (fun p hp => hp ▸ by
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨_, _, h⟩ := hquery request rfl
  let layout := queryTapes k
  let e := framingTapes k
  let after := (wordsCfgAt (encBits request.2) 0 (some ())
    ![frame (encBits request.1), encBits request.1, []] []).shift ![1, 0, 0]
  let ready := embed e after (fun _ _ => none) (fun _ => 0)
  obtain ⟨_, ⟨indices, ⟨_, hrun⟩, _⟩⟩ :=
    (h layout ready.workTapes ready.workTapePos).2 ([3, 7] : List Nat)
  have hsep (i : Fin (k + 1)) : layout i.castSucc ∉ Set.range e := by
    rintro ⟨j, hj⟩
    have he := congrArg Fin.val hj
    change k + 1 + j.val = i.val at he
    omega
  let finish := wordsCfg (frame (encBits request.1) ++ encBits request.2) (none : Option Q)
    (Function.update (fun _ => []) (Fin.last k) (encNat 1)) []
  let done := embed layout (InputPrefix.config (frame (encBits request.1)) finish)
    ready.workTapes ready.workTapePos
  have hhalt : done.Halted :=
    (InputPrefix.config_halted_iff (frame (encBits request.1)) finish).mpr rfl
  obtain ⟨hc, hu⟩ := frameWorkWord_prefixQuery_runBranch tm layout e rfl hsep
    (encBits request.1) (fun _ _ => none) (fun _ => 0) (fun _ => rfl) (fun _ => rfl)
    ([3, 7] : List Nat) hrun hhalt
  refine ⟨k, Q, tm, _, _, hc, hu, Option.map_eq_none_iff.mpr hhalt, rfl, ?_, ?_, ?_⟩
  · change done.workTapePos (layout (Fin.last k).castSucc) = 0
    rw [embed_workTapePos_embed, InputPrefix.config_workTapePos]
    rfl
  · change done.workTapes (layout (Fin.last k).castSucc) = _
    rw [embed_workTapes_embed, InputPrefix.config_workTapes]
    simp only [finish, wordsCfg, Function.update_self]
  · change done.workTapes (e 1) = _
    have he : e 1 ∉ Set.range layout := by
      rintro ⟨i, hi⟩
      have hv := congrArg Fin.val hi
      change i.val = k + 1 + 1 at hv
      omega
    rw [embed_workTapes_of_notMem_range _ _ _ _ he, embed_workTapes_embed]
    simp [after, Cfg.shift, wordsCfgAt]

end CslibFrontierTests.PrefixQuery
