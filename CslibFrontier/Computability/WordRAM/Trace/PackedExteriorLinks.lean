/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor

/-!
# Exterior connections from packed checker outputs to private chunks

Each bit of a flat private stream selects an output copy port on the checker side and a
chunk payload slot on the private side. The two processor ranges are disjoint.

## Main definitions

* `outputVertex` locates a designated output in the canonical graph.
* `finalStreamLink` gives the four physical coordinates of an `ExteriorLink`.

## Main results

* `finalStreamLink_bounds` bounds the processor indices and the slots within each word.
* `finalStreamLink_sources_injective` separates links whose output pins are distinct.
* `finalStreamLink_targets_injective` separates the private destinations.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Jobs.CheckerPins
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal

variable {n o : ℕ} (c : Circuit signature n o)

/-- Vertex of a designated output after the input and gate vertices. -/
@[expose] def outputVertex (j : Fin o) : Fin (checkerVertexCount c) :=
  ⟨n + c.size + j.val, by unfold checkerVertexCount; omega⟩

/-- The literal endpoints of one link between checker and private processor words. -/
structure ExteriorLink where
  /-- Ordinal of the checker processor. -/
  sourceProcessor : ℕ
  /-- Bit slot of the checker exterior copy. -/
  sourceSlot : ℕ
  /-- Ordinal of the private processor in the full processor array. -/
  privateProcessor : ℕ
  /-- Bit slot of the private raw payload. -/
  privateSlot : ℕ

/-- Each flat stream position determines its private chunk and its bit within that chunk. -/
@[expose] def finalStreamLink (checker processor : Desc) (width count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8))) : ExteriorLink :=
  let p := finProdFinEquiv.symm i
  let src := packedIncidenceSlot checker width (checkerVertexCount c) hn hh
    (outputVertex c (pins i), 1)
  ⟨src.1.val, src.2.val, checkerWordCount c width + p.1.val,
    processorSlotAddress processor width p.2⟩

/-- Each link starts in the checker region and ends in the following private region.
The two slot offsets lie within the respective words. -/
theorem finalStreamLink_bounds (checker processor : Desc) (width count : ℕ)
    (hn : 4096 ≤ width) (hc : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (hp : 16 * (eDesc processor).length + 64 ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (i : Fin (count * (width / 8))) :
    let link := finalStreamLink c checker processor width count (by omega) hc pins i
    link.sourceProcessor < checkerWordCount c width ∧
      checkerWordCount c width ≤ link.privateProcessor ∧
      link.privateProcessor < checkerWordCount c width + count ∧ link.sourceSlot < width ∧
      link.privateSlot < width := by
  let slot := packedIncidenceSlot checker width (checkerVertexCount c) (by omega) hc
    (outputVertex c (pins i), 1)
  let p := finProdFinEquiv.symm i
  exact ⟨slot.1.isLt, Nat.le_add_right .., Nat.add_lt_add_left p.1.isLt _, slot.2.isLt,
    processorSlotAddress_lt processor width hn hp p.2⟩

/-- Distinct reserved output pins use distinct physical source slots. -/
theorem finalStreamLink_sources_injective (checker processor : Desc) (width count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) (hp : Function.Injective pins) :
    Function.Injective fun i =>
      let e := finalStreamLink c checker processor width count hn hh pins i
      (e.sourceProcessor, e.sourceSlot) := by
  let V := checkerVertexCount c
  let place := packedIncidenceSlot checker width V hn hh
  intro i j h
  have he :
      place (outputVertex c (pins i), 1) = place (outputVertex c (pins j), 1) :=
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have hv := congrArg Prod.fst (place.injective he)
  apply hp
  apply Fin.ext
  have hface := congrArg Fin.val hv
  change n + c.size + (pins i).val = n + c.size + (pins j).val at hface
  omega

/-- Different flat positions use different private chunk slots. -/
theorem finalStreamLink_targets_injective (checker processor : Desc) (width count : ℕ)
    (hn : 24 ≤ width) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ width)
    (pins : Fin (count * (width / 8)) → Fin o) :
    Function.Injective fun i =>
      let e := finalStreamLink c checker processor width count hn hh pins i
      (e.privateProcessor, e.privateSlot) := by
  intro i j h
  apply finProdFinEquiv.symm.injective
  have hproc := congrArg Prod.fst h
  have hslot := congrArg Prod.snd h
  exact Prod.ext (Fin.ext (Nat.add_left_cancel hproc))
    (processorSlotAddress_injective processor width hslot)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
