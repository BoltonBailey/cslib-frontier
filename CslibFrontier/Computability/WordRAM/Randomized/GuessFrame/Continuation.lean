/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.Loop

/-!
# Observation law for a deterministic test of a guess frame

A deterministic test can overwrite the frame it inspects. To identify the
output law, it suffices to prove the test on each possible installed frame.
The input guesses can be recovered from that frame even when other words
of the frame are copied from memory.

## Main results

* `law_and_depth_seq` gives the output distribution of the test and the
  exact number of random choices in the combined program.
-/

public section

namespace Cslib.WordRAM.GuessFrame.Header

open Cslib.Probability RegisterTrace.BinaryChoice

/-- Evaluate a deterministic continuation on the installed guesses. Read pins may
refer to cells on either side of the frame. Only the configuration pointer and
the memory image are specified at the start of the continuation. -/
theorem law_and_depth_seq {n w addr off dst table T : ℕ} {α : Type}
    (bank : Fin 11 ↪ Fin n) (pins : List Pin) (x : Data (2 + n))
    (hp : x.regs (FrameHeader.ptr n) = addr)
    (header : Block.HoldsList (addr + off) [dst, table, pins.length] x.mem)
    (hf : Fits w (addr + off + 2)) (room : Fits w (dst + 1 + pins.length))
    (sep : table + 2 * pins.length ≤ dst) (ht : Loop.Table x.mem table pins)
    (read : ∀ a, Pin.read a ∈ pins → a < dst ∨ dst + pins.length < a)
    (test : Code .exact (2 + n)) (post : Data (2 + n) → Prop) (observe : Data (2 + n) → α)
    (result : (Fin (choiceCount pins) → Fin 2) → α) :
    let frame := fun bits : Fin (choiceCount pins) → Fin 2 =>
      ScratchInput.installPrefix x.mem
        ((Data.init (wordsOfPins pins (List.ofFn bits) x.mem) : Data (2 + n)).mem)
        dst (pins.length + 1)
    (∀ bits y, y.regs (FrameHeader.ptr n) = addr → y.mem = frame bits →
      ∃ z, ExecWithin w test y z T ∧ post z ∧ observe z = result bits) →
    ExecRandLaw w ((code off bank).seq test) x post (14 * pins.length + 17 + T)
      (choiceCount pins) observe
        ((PMF.uniformOfFintype (Fin (choiceCount pins) → Fin 2)).map result) ∧
    AtDepth (choiceCount pins) (codeComp w ((code off bank).seq test) x) := by
  intro frame run
  obtain ⟨law, depth⟩ := law_and_depth bank pins x hp header hf room sep ht
  rw [memoryLaw_eq_map_installPrefix (2 + n) pins x.mem dst read] at law
  let μ := PMF.uniformOfFintype (Fin (choiceCount pins) → Fin 2)
  have : Nonempty α := ⟨result (fun _ => 0)⟩
  obtain ⟨decode, eq⟩ := (Function.factorsThrough_iff _).mp
    ((install_injective (2 + n) pins x.mem dst).factorsThrough result)
  have step (y : Data (2 + n))
      (hy : y.regs (FrameHeader.ptr n) = addr ∧ y.mem ∈ (μ.map frame).support) :
      ExecRandLaw w test y post T 0 observe (PMF.pure (decode y.mem)) := by
    obtain ⟨bits, _, image⟩ := (PMF.mem_support_map_iff _ _ _).mp hy.2
    obtain ⟨z, hz, hzPost, hzObs⟩ := run bits y hy.1 image.symm
    refine (ExecRandLaw.of_execWithin hz hzPost).congr_law (congrArg PMF.pure ?_)
    rw [hzObs, ← image]
    exact congrFun eq bits
  refine ⟨(law.withSupport.seq (κ := fun mem => PMF.pure (decode mem)) step).congr_law ?_, ?_⟩
  · rw [PMF.bind_map]
    exact congrArg μ.map eq.symm
  · exact law.withSupport.execRandWithin.atDepth_seq depth
      (fun y hy => (step y hy).execRandWithin)
      (fun y hy => (step y hy).execRandWithin.atDepth_zero)

end Cslib.WordRAM.GuessFrame.Header
