/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PathNetwork
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ExplicitTablesPolyTime
public import CslibFrontier.Computability.Circuit.Quantum.Uniform
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.DirectContraction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.LastOccurrence
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# The network of a circuit in polynomial time

The network of a list of gate codes (`Cslib.Quantum.PathNetwork.network`) is computable in
polynomial time from the gate codes, the measured qubits, the input register and the Hadamard sign,
with its number of rows in binary and the network in the encoding of the contraction algorithm
(`ExplicitTensorNetwork.encExplicitNetwork`). Every port and last occurrence is a search or a map
over the occurrences of qubits, written in unary, and every table is a map over the first `2 ^ 6`
numbers, a constant list.

## Main results

* `Cslib.Quantum.PathNetwork.computableInPolyTime_network`: the network is polynomial-time.
-/

public section

namespace Cslib.Quantum.PathNetwork

open GateCode (qubits)
open Cslib.ForMathlib.List (filterMap_eq_map_filter lastOcc)

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Circuits.Frontier ExplicitTensorNetwork

variable {α : Type} {inp : α ↪ List Bool}

/-! ### Reformulations for the polynomial-time combinators -/

private theorem gatePorts_eq (gs : List GateCode) (c i : ℕ) :
    gatePorts gs c i =
      (List.range (qubits (gs.getD i default)).length).map
          (fun k => 2 * (c * (occurrences gs).length + base gs i + k)) ++
        ((qubits (gs.getD i default)).filter
            fun j => (lastOcc (occurrences gs) j (base gs i)).isSome).map
          fun j => 2 * (c * (occurrences gs).length +
            (lastOcc (occurrences gs) j (base gs i)).getD 0) + 1 := by
  rw [gatePorts, filterMap_eq_map_filter _ _ 0]
  congr 1
  simp only [inPort, Option.isSome_map]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hj).2
  rw [hw]
  rfl

private theorem scalarVertex_eq (S : List ℕ) (X : List Bool) (gs : List GateCode) :
    (scalarVertex S X gs : List ℕ × List ℕ) =
      ([], [if (S.all fun j => decide (j ∈ occurrences gs) || X.getD j false) then 1
        else 0]) := by
  simp only [scalarVertex, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-! ### Occurrences -/

section Data

variable {gs : α → List GateCode} (hgs : ComputableInPolyTime gs inp (encList encGateCode))
include hgs

theorem computableInPolyTime_qubits_getD {i : α → ℕ} (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => qubits ((gs a).getD (i a) default)) inp
      (encList encUnary) := by
  polytime [qubits]

theorem computableInPolyTime_occurrences :
    ComputableInPolyTime (fun a => occurrences (gs a)) inp (encList encUnary) := by
  polytime [occurrences, qubits]

attribute [local fun_prop] computableInPolyTime_occurrences

theorem computableInPolyTime_base {i : α → ℕ} (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => base (gs a) (i a)) inp encUnary := by
  polytime [base]

end Data

attribute [local fun_prop] computableInPolyTime_qubits_getD computableInPolyTime_occurrences
  computableInPolyTime_base

attribute [local fun_prop] Cslib.ForMathlib.List.computableInPolyTime_lastOcc

/-! ### Vertices -/

section Vertices

variable {gs : α → List GateCode} (hgs : ComputableInPolyTime gs inp (encList encGateCode))
include hgs

/-- The ports of a gate vertex, in unary. -/
theorem computableInPolyTime_gatePorts {c i : α → ℕ} (hc : ComputableInPolyTime c inp encUnary)
    (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => gatePorts (gs a) (c a) (i a)) inp (encList encUnary) := by
  simp only [gatePorts_eq]
  polytime

attribute [local fun_prop] computableInPolyTime_gatePorts

/-- **Gate vertices are polynomial-time.** -/
theorem computableInPolyTime_gateVertex {neg : α → ℕ} {X : α → List Bool} {c i : α → ℕ}
    (hneg : ComputableInPolyTime neg inp encNat) (hX : ComputableInPolyTime X inp encBits)
    (hc : ComputableInPolyTime c inp encUnary) (hi : ComputableInPolyTime i inp encUnary) :
    ComputableInPolyTime (fun a => gateVertex (neg a) (X a) (gs a) (c a) (i a)) inp encVertex := by
  have hps := computableInPolyTime_gatePorts hgs hc hi
  refine (hps.reencodeList .unary_to_binary).prod
    (computableInPolyTime_boundedTable 6 ((length_list _).comp hps) fun idx => ?_)
  have hins : ComputableInPolyTime (fun a => (qubits ((gs a).getD (i a) default)).map
      (inBit (X a) (gs a) (c a) (i a) idx)) inp (encList encBool) := by
    unfold inBit inPort
    option_match_to_elim
    simp only [Option.elim_map]
    polytime
  have houts : ComputableInPolyTime (fun a => (List.range (qubits ((gs a).getD (i a)
      default)).length).map idx.testBit) inp (encList encBool) := by polytime
  have _ := (tail (encA := encBool)).comp hins
  polytime [gateEntry]

/-- **Glue vertices are polynomial-time.** -/
theorem computableInPolyTime_glueVertex {S : α → List ℕ}
    (hS : ComputableInPolyTime S inp (encList encUnary)) {w : α → ℕ}
    (hw : ComputableInPolyTime w inp encUnary) :
    ComputableInPolyTime (fun a => (glueVertex (S a) (gs a) (w a) : List ℕ × List ℕ)) inp
      encVertex := by
  polytime [glueVertex]

end Vertices

/-- **The scalar vertex is polynomial-time.** -/
theorem computableInPolyTime_scalarVertex {S : α → List ℕ} {X : α → List Bool}
    {gs : α → List GateCode} (hS : ComputableInPolyTime S inp (encList encUnary))
    (hX : ComputableInPolyTime X inp encBits)
    (hgs : ComputableInPolyTime gs inp (encList encGateCode)) :
    ComputableInPolyTime (fun a => (scalarVertex (S a) (X a) (gs a) : List ℕ × List ℕ)) inp
      encVertex := by
  simp only [scalarVertex_eq]
  polytime

attribute [local fun_prop] computableInPolyTime_gateVertex computableInPolyTime_glueVertex
  computableInPolyTime_scalarVertex

/-- **The network of a circuit is polynomial-time** in the gate codes, the measured qubits, the
input register and the Hadamard sign, with its number of rows in binary. -/
theorem computableInPolyTime_network {neg : α → ℕ} {S : α → List ℕ} {X : α → List Bool}
    {gs : α → List GateCode} (hneg : ComputableInPolyTime neg inp encNat)
    (hS : ComputableInPolyTime S inp (encList encUnary)) (hX : ComputableInPolyTime X inp encBits)
    (hgs : ComputableInPolyTime gs inp (encList encGateCode)) :
    ComputableInPolyTime (fun a => network (neg a) (S a) (X a) (gs a)) inp
      (encProd encNat ExplicitTensorNetwork.encExplicitNetwork) := by
  exact (by polytime [network] : ComputableInPolyTime
    (fun a => ((network (neg a) (S a) (X a) (gs a)).1,
      ((network (neg a) (S a) (X a) (gs a)).2.numEdges,
        (network (neg a) (S a) (X a) (gs a)).2.vertices)))
    inp (encProd encNat (encProd encUnary (encList encVertex)))).of_enc_eq fun _ => rfl

end Cslib.Quantum.PathNetwork
