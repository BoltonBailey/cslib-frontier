/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords
public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching

/-!
# From packed sweep ports to linker records

Each consumer contributes four packed ports. Grouping them into two pairs
gives the two records per consumer expected by the linker.

## Main definitions

* `PairSweep.rawCoordinates` at arity two splits a link index into a consumer and a pair number.
* `endpointOrder` flattens the pair number and side into a port number.
* `packedDiagram` wires the matched ports in that order.

## Main results

* `endpointOrder_address` preserves the word offset for two words per endpoint.
* `packedDiagram_endpoint` identifies the physical slot on either side of each pair.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open PairSweep
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open scoped Nat

/-- Index the four sweep ports by link and side. -/
def endpointOrder (count : ℕ) : Fin (2 * count) × Fin 2 ≃ Fin count × Fin 4 :=
  ((Equiv.prodCongr (rawCoordinates 2 count) (Equiv.refl (Fin 2))).trans
    (Equiv.prodAssoc (Fin count) (Fin 2) (Fin 2))).trans
    (Equiv.prodCongr (Equiv.refl (Fin count)) finProdFinEquiv)

/-- Two words per endpoint give the same address in consumer and linker order. -/
theorem endpointOrder_address (count : ℕ) (u : Fin (2 * count) × Fin 2) :
    8 * (endpointOrder count u).1.val + 2 * (endpointOrder count u).2.val =
      4 * u.1.val + 2 * u.2.val := by
  have hi := rawCoordinates_val 2 count u.1
  change 8 * (rawCoordinates 2 count u.1).1.val +
      2 * (finProdFinEquiv ((rawCoordinates 2 count u.1).2, u.2)).val = _
  rw [finProdFinEquiv_apply_val]
  change 8 * (rawCoordinates 2 count u.1).1.val +
      2 * (u.2.val + 2 * (rawCoordinates 2 count u.1).2.val) = _
  omega

/-- The linker diagram of the matched packed ports with the supplied literal bits. -/
@[expose] def packedDiagram (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool) :
    Diagram ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n (2 * L.count) where
  endpoint := (endpointOrder L.count).toEmbedding.trans
    (matchedPackedPorts L m h program n hn hhead)
  literal := literal

/-- The two sides of each link read consecutive packed ports of one consumer. -/
theorem packedDiagram_endpoint (L : PairSweep.Layout) (m : ℕ → ℕ) (h : ConsumerTable L m)
    (program : Desc) (n : ℕ) (hn : 24 ≤ n)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ n)
    (literal : Slot ((L.wireCount + L.count) ⌈/⌉ (n / 24)) n → Bool)
    (i : Fin L.count) (pair side : Fin 2) :
    (packedDiagram L m h program n hn hhead literal).endpoint
        ((rawCoordinates 2 L.count).symm (i, pair), side) =
      matchedPackedPorts L m h program n hn hhead (i, finProdFinEquiv (pair, side)) := by
  simp [packedDiagram, endpointOrder]

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
