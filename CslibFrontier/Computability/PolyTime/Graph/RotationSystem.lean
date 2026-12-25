/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.PolyTime.PermutationTable
import CslibFrontier.Tactic.PolyTime

/-!
# Native polynomial-time rotation-certificate verification

Binary table lookup uses the existing saturating binary-index implementation. Orbit clocks
are unary and computed from the edge-list length. Every intermediate iterate is a table entry
or zero, whose encoded length is bounded by the encoded table; this remains true on malformed
input. No certificate validity premise appears in the native resource theorem.

## Main results

* `Cslib.Complexity.Graph.RotationCertificate.computableInPolyTime_verifyRotation`: native
  permutation and endpoint-fiber verification.
* `Cslib.Complexity.Graph.RotationCertificate.computableInPolyTime_verifyGenusZero`: native
  verification including each component's numerical Euler equation.
-/

public section

namespace Cslib.Complexity.Graph.RotationCertificate

open Turing.MultiTapeTM Cslib.PermutationTable

attribute [fun_prop] encRotationCertificate_successor_polyTime encRotationCertificate_mk_polyTime

/-- Reading the supplied binary successor table is a projection of its structure encoding. -/
@[fun_prop] theorem computableInPolyTime_successor :
    ComputableInPolyTime RotationCertificate.successor encRotationCertificate (encList encNat) :=
  encRotationCertificate_successor_deg.computableInPolyTime

/-- Enumerating listed endpoint occurrences is native polynomial-time on every raw graph. -/
theorem incidenceVertices_polyTime :
    ComputableInPolyTime incidenceVertices encGraph (encList encNat) := by
  unfold incidenceVertices encGraph
  fun_prop

/-- Enumerating listed endpoint occurrences of a computed graph is native polynomial-time. -/
@[fun_prop] theorem incidenceVertices_polyTime' {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} (hG : ComputableInPolyTime G enc encGraph) :
    ComputableInPolyTime (fun x => (G x).incidenceVertices) enc (encList encNat) := by
  simpa only [Function.comp_def] using incidenceVertices_polyTime.comp hG

attribute [local fun_prop] orbitBool_polyTime
attribute [local fun_prop] ComputableInPolyTime.range_binary'

/-- Every part of rotation validation runs natively in polynomial time in the graph and table
encodings, without an assumed checker, recognizer, or well-formedness hypothesis. -/
@[fun_prop] theorem computableInPolyTime_verifyRotation :
    ComputableInPolyTime (fun x : Graph × RotationCertificate => verifyRotation x.1 x.2)
      encGraphRotationCertificate encBool := by
  polytime [verifyRotation, encGraphRotationCertificate]

private theorem componentStep_polyTime :
    ComputableInPolyTime (fun p : Graph × List ℕ => componentStep p.1 p.2)
      (encProd encGraph (encList encNat)) (encList encNat) := by
  polytime [componentStep, encGraph]

/-- Breadth-first expansion is native polynomial-time; the accumulated list grows by at most
one copy of the declared vertex list per iteration, including on malformed graphs. -/
theorem computableInPolyTime_componentVertices :
    ComputableInPolyTime (fun p : Graph × ℕ => componentVertices p.1 p.2)
      (encProd encGraph encNat) (encList encNat) := by
  have hv : ComputableInPolyTime (fun p : Graph × ℕ => p.1.vertices)
      (encProd encGraph encNat) (encList encNat) := by fun_prop
  unfold componentVertices
  refine ComputableInPolyTime.iterateWith_of_bounded_growth
    (par := fun p : Graph × ℕ => p.1) (count := fun p => p.1.vertices.length)
    (init := fun p => [p.2]) (step := componentStep)
    (by fun_prop) (by fun_prop) (by fun_prop)
    componentStep_polyTime hv.polyBounded_length fun p state => ?_
  simp only [componentStep, encList_append, List.length_append, length_encList]
  exact Nat.add_le_add_left
    ((List.filter_sublist.map (fun n : ℕ => 2 * (encNat n).length + 1)).sum_le_sum (by simp)) _

private theorem componentBool_polyTime {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {root v : α → ℕ} (hG : ComputableInPolyTime G enc encGraph)
    (hr : ComputableInPolyTime root enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => componentBool (G x) (root x) (v x)) enc encBool := by
  have := computableInPolyTime_componentVertices
  polytime [componentBool]

attribute [local fun_prop] componentBool_polyTime

private theorem reverseIndex_polyTime : ComputableInPolyTime reverseIndex encNat encNat := by
  polytime [reverseIndex, ForMathlib.Nat.pairSwap]

attribute [local fun_prop] reverseIndex_polyTime

/-- Construct the inverse-successor face table by bounded scans of actual graph darts.
Runtime is native polynomial time on all raw graphs and certificates, including oversized
binary successors; no validity or endpoint-declaration premise is used. -/
theorem faceTable_polyTime :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => faceTable p.1 p.2)
      encGraphRotationCertificate (encList encNat) := by
  polytime [faceTable, encGraphRotationCertificate]

private theorem faceTable_polyTime_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {c : α → RotationCertificate}
    (hG : ComputableInPolyTime G enc encGraph)
    (hc : ComputableInPolyTime c enc encRotationCertificate) :
    ComputableInPolyTime (fun x => faceTable (G x) (c x)) enc (encList encNat) := by
  simpa only [Function.comp_def] using faceTable_polyTime.comp (hG.prod hc)

private theorem faceRepBool_polyTime :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × ℕ => faceRepBool p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encNat)) encNat) encBool := by
  polytime [faceRepBool]

private theorem faceRepBool_polyTime' {α : Type} {enc : α ↪ List Bool}
    {n i : α → ℕ} {table : α → List ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime table enc (encList encNat))
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => faceRepBool (n x) (table x) (i x)) enc encBool := by
  simpa only [Function.comp_def] using faceRepBool_polyTime.comp ((hn.prod ht).prod hi)

attribute [local fun_prop] faceTable_polyTime_comp faceRepBool_polyTime'

/-- Componentwise Euler verification is native polynomial-time in the actual encoded graph
and successor table. No connectivity, permutation, or index-bound premise is required. -/
@[fun_prop] theorem computableInPolyTime_verifyEuler :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => verifyEuler p.1 p.2)
      encGraphRotationCertificate encBool := by
  polytime [verifyEuler, encGraphRotationCertificate]

/-- The full finite supplied-certificate verifier has a native polynomial-time certificate. -/
@[fun_prop] theorem computableInPolyTime_verifyGenusZero :
    ComputableInPolyTime (fun p : Graph × RotationCertificate => verifyGenusZero p.1 p.2)
      encGraphRotationCertificate encBool := by
  polytime [verifyGenusZero]

/-- Verifying a computed graph against a computed rotation certificate runs in native
polynomial time. -/
@[fun_prop] theorem computableInPolyTime_verifyGenusZero_comp {α : Type} {enc : α ↪ List Bool}
    {G : α → Graph} {c : α → RotationCertificate}
    (hG : ComputableInPolyTime G enc encGraph)
    (hc : ComputableInPolyTime c enc encRotationCertificate) :
    ComputableInPolyTime (fun x => verifyGenusZero (G x) (c x)) enc encBool := by
  simpa only [Function.comp_def] using computableInPolyTime_verifyGenusZero.comp (hG.prod hc)

/-- Having declared endpoints and a numerical genus-zero rotation is in NP.
The witness is the binary successor table for the rotation. -/
theorem numericalGenusZero_mem_NP :
    {G : Graph | (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧
      ∃ r : RotationSystem G, r.NumericalGenusZero} ∈ NP encGraph := by
  let decoder : Decoder encRotationCertificate :=
    Decoder.nat.list.map RotationCertificate.mk RotationCertificate.successor
      (fun _ => rfl) (fun _ => rfl)
  refine mem_NP_of_check (p := 10 * (Polynomial.X + 1) ^ 2) decoder
    computableInPolyTime_verifyGenusZero ?_ ?_
  · intro G c hc
    obtain ⟨rotation, genus⟩ := (verifyGenusZero_eq_true_iff G c).mp hc
    refine ⟨?_, decode G c rotation, genus⟩
    simp only [verifyRotation, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
      decide_eq_true_eq, exists_eq_right, and_assoc] at rotation
    exact rotation.1
  · rintro G ⟨declared, hasRotation⟩
    obtain ⟨c, size, accept⟩ := (exists_bounded_certificate_iff G declared).mp hasRotation
    refine ⟨c, accept, ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X] using size

end Cslib.Complexity.Graph.RotationCertificate
