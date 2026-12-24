/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time helpers for circuit DAGs

A circuit DAG stores raw gate lists. This module shows that the basic maps on them are
polynomial-time, with gate and wire indices in binary and the arity in unary. The interval
operations of the support intervals of wire expressions are in
`CslibFrontier.Computability.Circuit.Boolean.WireExprSupportPolyTime`.

## Main results

* `Cslib.Circuits.Boolean.argWires_polyTime`: the flat argument wires of a raw circuit code.
* `Cslib.Circuits.Boolean.dagArity_unary_polyTime`, `Cslib.Circuits.Boolean.argSlots_polyTime`:
  the arity, in unary, and the argument slots of a gate list.
-/

public section

namespace Cslib.Circuits.Boolean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-! ### Gate lists -/

/-- The flat argument wires of a raw circuit code are polynomial-time. -/
theorem argWires_polyTime {c : γ → List (Op × List ℕ) × List ℕ}
    (hc : ComputableInPolyTime c encIn encCode) :
    ComputableInPolyTime (fun x => argWires (c x)) encIn (encList encNat) := by
  polytime [argWires]

/-- The arity of a gate list is polynomial-time in unary, since it is at most the code size. -/
theorem dagArity_unary_polyTime {l : γ → List (Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => dagArity (l x)) encIn encUnary := by
  polytime [dagArity]

/-- The argument slots `(g, a)` of a gate list are polynomial-time, as binary pairs. -/
theorem argSlots_polyTime {l : γ → List (Op × List ℕ)}
    (hl : ComputableInPolyTime l encIn (encList encGate)) :
    ComputableInPolyTime (fun x => Circuit.argSlots (l x)) encIn
      (encList (encProd encNat encNat)) := by
  have hflat : ComputableInPolyTime
      (fun x => (l x).zipIdx.flatMap fun p =>
        (List.range p.1.2.length).map fun a => (p.2, a))
      encIn (encList (encProd encNat encNat)) := by
    polytime
  have heq (xs : List (Op × List ℕ)) : ∀ off : ℕ,
      (xs.zipIdx off).flatMap (fun p => (List.range p.1.2.length).map fun a => (p.2, a)) =
        (Circuit.argSlots xs).map (dagSlotShift off) := by
    induction xs with
    | nil => simp [Circuit.argSlots]
    | cons x xs ih =>
      intro off
      simp only [List.zipIdx_cons, List.flatMap_cons, Circuit.argSlots, List.map_append,
        List.map_map, ih (off + 1)]
      congr 1
      · exact List.map_congr_left fun a _ => by simp [dagSlotShift]
      · refine List.map_congr_left fun ⟨i, j⟩ _ => ?_
        change (i + (off + 1), j) = (i + 1 + off, j)
        rw [show i + (off + 1) = i + 1 + off by omega]
  refine hflat.of_enc_eq fun x => congrArg (encList (encProd encNat encNat)) ?_
  have hmap : (Circuit.argSlots (l x)).map (dagSlotShift 0) = Circuit.argSlots (l x) := by
    rw [show dagSlotShift 0 = _root_.id from rfl, List.map_id]
  exact ((heq (l x) 0).trans hmap).symm

end Cslib.Circuits.Boolean
