/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedOutputCount
public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
public import CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
import CslibFrontier.Computability.WordRAM.Trace.ObservedCount

/-!
# Packed contraction of the augmented public graph

The augmented public graph checks a public clock witness, a writer clock witness and proposed
stream bits, and exposes the stream bits at fixed read pins. Its packed checker contraction
weights each accepted witness by a function of its exterior outputs. This file takes that weight
to be the product of signed private processor counts over the reserved chunks of the stream.
Summed over the public witnesses, the contraction is then the native count of completed paths:
every path that halts with output one is weighted by the private completions of its jobs.

## Main definitions

* `exteriorWeight`: the weight of one exterior output assignment of the augmented graph. It
  applies a stream weight to the read pins when both clocks pass their checks, halt with word one
  and the memory verdict holds, and is zero otherwise.
* `packedAugmentedOutputCount`: the packed checker contraction of the augmented graph with this
  weight, summed over the writer witnesses and the stream bits.
* `streamProcessorWeight`: the product of signed processor counts over the reserved chunks of a
  stream.

## Main results

* `exists_packedAugmented_with_processor`: one fixed signed checker, and for each private
  machine one fixed signed processor that counts each reserved chunk's completions exactly, make
  the summed packed contraction equal to the native count of paths that halt with output one,
  each weighted by the private completions of its jobs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Turing.SignedReplay.PrivateBatch (privateWeight)

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits.Boolean Jobs Jobs.Writer BinaryChoice RowAdjacency OutputBuses PublicBuses
open PublicWiring EventOutput PairSweep Turing.MultiTapeTM Turing.MultiTapeTM.Universal

open Classical in
/-- Weight an exterior output assignment of the augmented graph. The public clock's outputs must
decode by `exteriorPath` to a path that halts with word one, the writer clock's checks must pass,
its last row, run from the writer's initial registers, must halt with word one, and the overall
memory verdict must hold. The weight is then `f` at the read pins, and zero otherwise. -/
@[expose] noncomputable def exteriorWeight {r w n t : ℕ} (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (ys : WriterRows w n t) (f : BitString (StreamPipeline.bitCount w n t) → ℤ)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth w + 1) +
      (writerTicks w n t * ((40 + 2) * 1) + writerTicks w n t * outputWidth w)) +
        StreamPipeline.bitCount w n t + 1)) : ℤ :=
  let start := writerInitial r w n t
  let u := writerTicks w n t
  let k := busWidth 40 w 0 u
  let clocks := out ∘ Fin.castSucc ∘ Fin.castAdd (StreamPipeline.bitCount w n t)
  let main := clocks ∘ Fin.castAdd (u * ((40 + 2) * 1) + u * outputWidth w)
  let aux := clocks ∘ Fin.natAdd (t * ((r + 2) * 1) + t * outputWidth w + 1)
  let checks := aux ∘ Fin.castAdd (u * outputWidth w)
  if (∃ z, exteriorPath w t s y main = some z ∧ z.result = .halt 1) ∧
      (∀ (j : Fin u) (i : Fin (40 + 2)),
        BitString.block (BitString.block checks j) i 0 = true) ∧
      readRow (terminalRow (initialRow k start) (rowBits 40 k u ys)) = some (.halt 1) ∧
      out (Fin.last _) = true then f (out ∘ augmentedReadOutputIndex r w n t)
  else 0

/-- The packed checker contraction of the augmented graph, weighted by `exteriorWeight` and
summed over the writer clock's slots and rows and the proposed stream bits. -/
@[expose] noncomputable def packedAugmentedOutputCount
    (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base : ℕ) (rest : ℕ → ℕ)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) : ℤ :=
  let W := w + 1
  let start := writerInitial r W n t
  ∑ slots : Fin (writerTicks W n t) → Slot W, ∑ ys : WriterRows W n t,
    ∑ bs : BitString (StreamPipeline.bitCount W n t),
      packedGraphContraction (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
        dst h) program width base rest
        (Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs)
        (exteriorWeight s y ys f)

open Classical in
/-- On the outputs of the augmented graph, the exterior weight tests the public path's halt and
the writer's acceptance, and reads `f` at the read pins. -/
private theorem exteriorWeight_eval (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (xs : Fin t → Slot (w + 1)) (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ)
    (slots : Fin (writerTicks (w + 1) n t) → Slot (w + 1)) (ys : WriterRows (w + 1) n t)
    (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
    let W := w + 1
    let start := writerInitial r W n t
    let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let x := Fin.append (Fin.append (graphInput s xs y) (graphInput start slots ys)) bs
    exteriorWeight s y ys f (G.eval interpretation x) =
      if (∃ z, observed emit addr sel cmp family alu W p t s advice xs y = some z ∧
          z.result = .halt 1) ∧
        WriterAccepts emit addr sel cmp family alu w n t p s advice dst h xs y slots ys bs then
        f fun i => G.eval interpretation x (augmentedReadOutputIndex r W n t i)
      else 0 := by
  intro W start G x
  have hkeep : G.eval interpretation x ∘ Fin.castSucc = _ :=
    eval_attachWriter_outputs _ _ _ _ _ _ _ _ bs
  have hclock := eval_circuitry_checks emit addr sel cmp family alu (word_le_busWidth ..)
    (writerInstructions dst) (graphInput start slots ys)
  unfold exteriorWeight
  dsimp only
  refine if_congr ?_ rfl rfl
  rw [← Function.comp_assoc, hkeep, Fin.append_comp_castAdd, Fin.append_comp_castAdd,
    Fin.append_comp_natAdd, writerClock, hclock]
  exact Iff.rfl

/-- Weighting each accepted job list by the product of processor counts over its reserved
chunks gives the private weight of each accepting native path, provided each processor counts
the completions of its chunk. -/
private theorem sum_observed_chunks (d : Desc) (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w : ℕ)
    (p : List (Instruction .exact r))
    (hp : ∀ pc : ℕ, let f := fields p[pc]?; Fits w f.first ∧ Fits w f.second ∧ Fits w f.third)
    (t : ℕ) (s : Registers r) (hs : ∀ i, Fits w (s.regs i))
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (hblank : Probe.adviceMemory advice (2 ^ w) = 0) {n : ℕ} (hn : 4096 ≤ n)
    (hw : n.sqrt < 2 ^ w) (count : List Bool → ℤ)
    (correct : ∀ bits : List Bool, bits.length = n / 8 → count bits = chunkCount n d bits) :
    (∑ xs : Fin t → Slot w, ∑ y : BitString (t * rowWidth r (busWidth r w s.pc t)),
      (observed emit addr sel cmp family alu w p t s advice xs y).elim 0 fun z =>
        (z.accepted n.sqrt).elim 0 fun js =>
          (((List.replicate (processorCount w n t) (n / 8)).splitLengths
            (List.ofFn (writer w n t js))).map count).prod) =
    ((OracleComp.interpret (spec := unifSpec) answers
      (nativeJobs w p t (.running (s.attach (Probe.adviceMemory advice))))).map
        (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  let weight (z : JobPath r) := (z.accepted n.sqrt).elim 0 (privateWeight n d)
  refine Eq.trans ?_ ((sum_observed emit addr sel cmp family alu w p hp t s hs advice hblank
    weight).trans ?_)
  · refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
    cases ho : observed emit addr sel cmp family alu w p t s advice xs y with
    | none => rfl
    | some z =>
      have hz := observed_commands_le emit addr sel cmp family alu w p t s advice xs y z ho
      simp only [Option.elim_some, weight]
      cases hj : z.accepted n.sqrt with
      | none => rfl
      | some js =>
        obtain ⟨hcost, hlen⟩ := JobPath.accepted_cost n.sqrt z js hj
        obtain ⟨hshape, hbits⟩ := reserved_shape_of_cost w n t hn hw js hlen
          (Nat.le_of_add_right_le (hcost.le.trans hz))
        rw [Option.elim_some, Option.elim_some, writer_blocks w n t js hshape hbits,
          List.map_congr_left fun bits hb => correct bits (hbits bits hb)]
        exact reserved_count_of_lengths w n t hn js hlen d
  · congr 1
    exact List.map_congr_left fun o _ => by cases o <;> rfl

/-- The product of signed processor counts over the reserved chunks of a stream, each chunk
read as a processor word. -/
@[expose] def streamProcessorWeight (processor : Desc) (w n t : ℕ)
    (bits : BitString (StreamPipeline.bitCount w n t)) : ℤ :=
  (((List.replicate (processorCount w n t) (n / 8)).splitLengths (List.ofFn bits)).map
    (Signed.universalCount ∘ processorWord processor n)).prod

/-- **The packed augmented count.** One fixed valid signed checker serves every private
machine `d`. For each `d`, one fixed valid signed processor, which counts the completions of
every reserved chunk from a threshold on, serves every augmented public graph with
`threshold ≤ n`. Summed over the public witnesses, the packed checker contraction of the
augmented graph, weighted by the processor counts of the stream's chunks, is the native count of
paths that halt with output one, each weighted by the private completions of its jobs. -/
theorem exists_packedAugmented_with_processor :
    ∃ checker : Desc, Signed.valid checker ∧ ∀ d : Desc,
    ∃ (processor : Desc) (threshold : ℕ), Signed.valid processor ∧
      (∀ n, threshold ≤ n → ∀ bits : List Bool, bits.length = n / 8 →
        Signed.universalCount (processorWord processor n bits) = chunkCount n d bits) ∧
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t),
        threshold ≤ n →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → Probe.adviceMemory advice (2 ^ (w + 1)) = 0 →
        ∀ (base : ℕ) (rest : ℕ → ℕ),
        (∑ xs : Fin t → Slot (w + 1),
          ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
            packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
              checker n base rest xs y (streamProcessorWeight processor (w + 1) n t)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, hc, hgraph⟩ := exists_packedGraphContraction
  refine ⟨checker, hc, fun d => ?_⟩
  obtain ⟨processor, P, hp, hprivate⟩ := exists_processorWord_count d
  obtain ⟨T, hT⟩ : ∃ T, T =
    max (max 4096 (8 * writerOperandBound)) (max (2 * ((delimit (eDesc checker)).length + 1)) P) :=
    ⟨_, rfl⟩
  have hcount (n : ℕ) (hn : T ≤ n) (bits : List Bool) (hb : bits.length = n / 8) :
      Signed.universalCount (processorWord processor n bits) = chunkCount n d bits :=
    (hprivate n (by omega) bits hb).2
  refine ⟨processor, T, hp, hcount, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h hn hpf hs hblank base rest
  have hn' : 4096 ≤ n := by omega
  have hop : Fits (w + 1) writerOperandBound := by
    unfold WriterFits at h
    fits
  refine Eq.trans ?_ (sum_observed_chunks d emit addr sel cmp family alu (w + 1) p hpf t s hs
    advice hblank hn' (show Fits (w + 1) n.sqrt from writer_initial_fit h 26)
    (Signed.universalCount ∘ processorWord processor n) (hcount n hn))
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ => ?_
  refine Eq.trans ?_ (augmentedOutputCount_eq emit addr sel cmp family alu w n t p s advice dst h
    (writer_fields_fit dst hop) xs y (streamProcessorWeight processor (w + 1) n t) hn')
  unfold packedAugmentedOutputCount augmentedOutputCount
  dsimp only
  simp only [hgraph _ n _ _ _ _ (by omega), exteriorWeight_eval, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero]

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
