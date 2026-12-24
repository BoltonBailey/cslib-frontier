/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Circuits.Basic
public import CslibFrontier.Computability.Circuit.Monotone.Basic
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# Library circuits as gate graphs

The lifting argument of the note walks through a monotone circuit given as a graph of gates
(`MonotoneMatching.MonotoneCircuit`). Every circuit of the library over the monotone basis
`Cslib.Circuits.Monotone.signature` gives such a graph, with one node for each input and each
gate. A node fires on a set of variables exactly when its wire carries `true` on the indicator
of that set, so the graph accepts what the circuit computes.

## Main definitions

* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.ofCircuit`: the gate graph of a library
  circuit whose input `i` reads the variable `var i`.

## Main results

* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.accepts_ofCircuit`: the graph accepts a set
  exactly when the circuit outputs `true` on its indicator.
* `Cslib.CryptoNotes.MonotoneMatching.MonotoneCircuit.size_ofCircuit`: the graph has one node for
  each input and each gate.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching

open Cslib.Circuits

variable {ι : Type} {m s : ℕ}

/-- The node of a line: AND and OR of the nodes of its wires, and the constants as the empty
conjunction (true) and the empty disjunction (false). -/
private def lineGate (l : Line Monotone.signature m s) : Gate ι (Fin (m + s)) :=
  match l with
  | ⟨.const true, _⟩ => .and ∅
  | ⟨.const false, _⟩ => .or ∅
  | ⟨.and, w⟩ => .and (Set.range fun j => Wire.equivFin m s (w j))
  | ⟨.or, w⟩ => .or (Set.range fun j => Wire.equivFin m s (w j))

/-- The children of a line's node are the nodes of its wires. -/
private theorem mem_children_lineGate {l : Line Monotone.signature m s} {p : Fin (m + s)}
    (h : p ∈ (lineGate l : Gate ι (Fin (m + s))).children) :
    ∃ j, Wire.equivFin m s (l.wires j) = p := by
  rcases l with ⟨(_ | _) | _ | _, w⟩ <;> simp_all [lineGate, Gate.children]

/-- A line's node fires, given the values of the nodes it reads, exactly when the line computes
`true` from the corresponding wire values. -/
private theorem lineGate_iff (l : Line Monotone.signature m s) (P : Fin (m + s) → Prop)
    (v : Wire m s → Bool) (hP : ∀ w, P (Wire.equivFin m s w) ↔ v w = true) :
    (match (lineGate l : Gate ι (Fin (m + s))) with
      | .input _ => False
      | .and c => ∀ p ∈ c, P p
      | .or c => ∃ p ∈ c, P p) ↔
      Monotone.interpretation l.op (v ∘ l.wires) = true := by
  rcases l with ⟨(_ | _) | _ | _, w⟩
  · simp [lineGate]
  · simp [lineGate]
  · simp only [lineGate, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff, hP,
      Monotone.interpretation_and, Function.comp_apply, Bool.and_eq_true]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  · simp only [lineGate, Set.mem_range, exists_exists_eq_and, hP, Monotone.interpretation_or,
      Function.comp_apply, Bool.or_eq_true]
    exact ⟨fun ⟨j, hj⟩ => by fin_cases j; exacts [.inl hj, .inr hj],
      fun h => h.elim (fun h0 => ⟨0, h0⟩) fun h1 => ⟨1, h1⟩⟩

namespace MonotoneCircuit

/-- The gate graph of a library circuit whose input `i` reads the variable `var i`. Its nodes are
the inputs followed by the gates, and its output is the node of the output wire. -/
def ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) :
    MonotoneCircuit ι where
  size := m + C.size
  gate := Fin.addCases (fun i => .input (var i)) fun k => lineGate (C.program.lines k)
  acyclic g := by
    induction g using Fin.addCases with
    | left i => simp [Gate.children]
    | right k =>
      intro p hp
      rw [Fin.addCases_right] at hp
      obtain ⟨j, rfl⟩ := mem_children_lineGate hp
      cases hw : (C.program.lines k).wires j with
      | input i => exact Fin.lt_def.2 (by simp; omega)
      | gate j' =>
        have := C.program.lt_of_lines_wires_eq_gate k j j' hw
        exact Fin.lt_def.2 (by simp; omega)
  output := Wire.equivFin m C.size (C.outputs 0)

/-- The gate graph has one node for each input and each gate. -/
@[simp] theorem size_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) :
    (ofCircuit C var).size = m + C.size := by
  simp only [ofCircuit]

/-- A node of the gate graph fires exactly when its wire carries `true`. -/
private theorem fires_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) (X : Set ι)
    [DecidablePred (· ∈ X)] (w : Wire m C.size) :
    (ofCircuit C var).Fires X (Wire.equivFin m C.size w) ↔
      C.program.trace Monotone.interpretation (fun i => decide (var i ∈ X)) w = true := by
  set x : Fin m → Bool := fun i => decide (var i ∈ X)
  suffices ∀ p, (ofCircuit C var).Fires X p ↔
      C.program.trace Monotone.interpretation x ((Wire.equivFin m C.size).symm p) = true by
    simpa using this (Wire.equivFin m C.size w)
  -- The node of gate `k` fires, given the values of its children, exactly when the gate's wire
  -- carries `true`.
  have line (k : Fin C.size) :=
    (lineGate_iff (ι := ι) (C.program.lines k)
      (fun p => C.program.trace Monotone.interpretation x ((Wire.equivFin m C.size).symm p) = true)
      (C.program.trace Monotone.interpretation x) (by simp)).trans
    (show _ ↔ C.program.trace Monotone.interpretation x
        ((Wire.equivFin m C.size).symm (Fin.natAdd m k)) = true by
      rw [show (Wire.equivFin m C.size).symm (Fin.natAdd m k) = .gate k from
        (Wire.equivFin _ _).symm_apply_eq.2 rfl]
      simp only [Program.trace_gateWire, Program.gateFunction]
      rw [← Program.lines_eval]
      rfl)
  intro p
  induction p using (ofCircuit C var).gate_induction with
  | input g i h =>
    rw [fires_input h]
    induction g using Fin.addCases with
    | left i' =>
      simp only [ofCircuit, Fin.addCases_left, Gate.input.injEq] at h
      rw [show (Wire.equivFin m C.size).symm (Fin.castAdd C.size i') = .input i' from
        (Wire.equivFin _ _).symm_apply_eq.2 rfl]
      simp [x, h]
    | right k =>
      exfalso
      simp only [ofCircuit, Fin.addCases_right] at h
      rcases hl : C.program.lines k with ⟨(_ | _) | _ | _, w⟩ <;> simp [hl, lineGate] at h
  | and g c h ih =>
    rw [fires_and h]
    induction g using Fin.addCases with
    | left i' => simp [ofCircuit] at h
    | right k =>
      simp only [ofCircuit, Fin.addCases_right] at h
      have key := line k
      rw [h] at key
      exact (forall₂_congr ih).trans key
  | or g c h ih =>
    rw [fires_or h]
    induction g using Fin.addCases with
    | left i' => simp [ofCircuit] at h
    | right k =>
      simp only [ofCircuit, Fin.addCases_right] at h
      have key := line k
      rw [h] at key
      exact (exists_congr fun g' => and_congr_right fun hg' => ih g' hg').trans key

/-- The gate graph accepts a set of variables exactly when the circuit outputs `true` on the
indicator of that set. -/
theorem accepts_ofCircuit (C : Circuit Monotone.signature m 1) (var : Fin m → ι) (X : Set ι)
    [DecidablePred (· ∈ X)] :
    (ofCircuit C var).Accepts X ↔
      C.eval Monotone.interpretation (fun i => decide (var i ∈ X)) 0 = true :=
  fires_ofCircuit C var X (C.outputs 0)

end MonotoneCircuit

end MonotoneMatching

end Cslib.CryptoNotes
