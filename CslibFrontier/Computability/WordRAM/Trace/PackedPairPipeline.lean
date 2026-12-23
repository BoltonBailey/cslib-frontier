/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.WordRAM.Trace.PackedPairOutput
import Cslib.Foundations.Data.Fin.Tuple

/-!
# One fixed native circuit graph program writes the packed pair tape

The initialized raw pair sweep and the physical coordinate output loop run in
separate register banks. They share memory and together turn the ordered literal
circuit argument and output rows into the packed checkers' actual matching.

## Main definitions

* `rawBank` and `packedBank` embed the two machines into 31 registers.
* `pipelineInitial` initializes the memory and registers of `pipeline`.

## Main results

* `pipeline_circuit_terminal` gives the terminal state and packed coordinates.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PackedPairOutput

open PairSweep Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The initialized argument sweep has its own private register bank. -/
abbrev rawBank : Fin 16 ↪ Fin 31 := Fin.castAddEmb 15

/-- The coordinate writer keeps separate cursors and its fixed packing parameters. -/
abbrev packedBank : Fin 15 ↪ Fin 31 := Fin.natAddEmb 16

/-- One fixed program generates the graph pairs and writes their physical packed addresses. -/
def pipeline : Code .exact 31 :=
  .seq (initializedCode.rename rawBank) (code.rename packedBank)

/-- Set the two phases' registers from the layout and the fixed checker header. -/
@[expose] def pipelineInitial (L : Layout) (n head target : ℕ) (m : ℕ → ℕ) : Data 31 :=
  ⟨Fin.append (initializedData L m).regs (initial n head L.pairBase target (4 * L.count) m).regs,
    m⟩

private theorem initial_raw (L : Layout) (n head target : ℕ) (m : ℕ → ℕ) :
    (pipelineInitial L n head target m).comap rawBank = initializedData L m := by
  ext i : 2
  · simp [pipelineInitial, rawBank, Fin.castAddEmb]
  · simp [pipelineInitial]

private theorem initial_packed (L : Layout) (n head target : ℕ) (m : ℕ → ℕ) :
    (pipelineInitial L n head target m).comap packedBank =
      initial n head L.pairBase target (4 * L.count) m := by
  ext i : 2
  · exact Fin.append_right _ _ i
  · rfl

/-- The fixed native pipeline emits both packed processor coordinates of every pair of the
actual circuit. The instruction bound is linear in the input, gate and output counts
when the layout fits. -/
theorem pipeline_circuit_terminal (w : ℕ) {inputs outputs : ℕ}
    (c : Circuit signature inputs outputs)
    (L : Layout) (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (hW : L.wireCount = inputs + c.size + outputs) (hs : L.Separated) (program : Desc)
    (n target : ℕ) (hn : 24 ≤ n) (hword : Fits w n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (hp : L.pairBase + 4 * L.count ≤ target)
    (hspace : Fits w (max (L.endBound + 2) (target + 8 * L.count))) :
    let m := circuitConsumerMemory c L order rest
    let htab := circuitConsumerMemory_valid c L order rest hW.symm.le
    ∃ result : Data 31,
      ExecWithin w pipeline (pipelineInitial L n (delimit (eDesc program)).length target m) result
        (6 * (inputs + c.size + outputs) + 89 * (2 * c.size + outputs) + 6) ∧
      (∀ a < L.tableBase, result.mem a = m a) ∧
      TerminalTable L m result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let p := matchedPackedPorts L m htab program n hn hhead (i, j)
        result.mem (target + 8 * i.val + 2 * j.val) = p.1.val ∧
          result.mem (target + 8 * i.val + 2 * j.val + 1) = p.2.val := by
  let head := (delimit (eDesc program)).length
  let m := circuitConsumerMemory c L order rest
  let x := pipelineInitial L n head target m
  obtain ⟨raw, hraw, hrawFrame, htape, hv⟩ :=
    initializedCode_circuit_terminal c w L order rest hW hs (hspace.of_le (le_max_left ..))
      program n hn hhead
  let y := raw.extend rawBank x
  have hy : y.comap packedBank = initial n head L.pairBase target (4 * L.count) raw.mem := by
    ext j : 2
    · rw [Data.comap_regs]
      change Function.extend rawBank raw.regs x.regs (packedBank j) = _
      rw [Function.extend_apply' _ _ _ (by
        rintro ⟨i, hi⟩
        exact Fin.castAdd_ne_natAdd i j hi)]
      exact congrArg (fun a : Data 15 => a.regs j) (initial_packed L n head target m)
    · rfl
  obtain ⟨res, hexec, hpackedFrame, hcoord⟩ :=
    code_records w n head L.pairBase target L.count raw.mem hn hword hhead hp
      (hspace.of_le (le_max_right ..)) (fun i j => (hv i j).1)
  have hc1 := ExecWithin.rename rawBank.injective (initial_raw L n head target m ▸ hraw)
  have hc2 := ExecWithin.rename packedBank.injective (hy.symm ▸ hexec)
  have hcount : L.count ≤ 2 * c.size + outputs := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr order).trans_le (card_circuitConsumer_le c)
  refine ⟨res.extend packedBank y, (hc1.seq hc2).mono (by omega),
    fun a ha => (hpackedFrame a (by grind)).trans (hrawFrame a ha),
    fun i => (hpackedFrame (L.tableBase + i.val) (by grind)).trans (htape i), fun i j => ?_⟩
  have h := (hv i j).2
  exact ⟨(hcoord i j).1.trans (congrArg Prod.fst h), (hcoord i j).2.trans (congrArg Prod.snd h)⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PackedPairOutput
