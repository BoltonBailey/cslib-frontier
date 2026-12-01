/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.ThreeSAT
public import CslibFrontier.Computability.PCP.Encoded.SelectedComposition
public import CslibFrontier.Computability.PCP.Encoded.Amplification.Arithmetic
public import CslibFrontier.Logics.Propositional.CNF.ThreeCNF
import CslibFrontier.Logics.Propositional.CNF.ThreeCNF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# An executable constant-gap reduction from SAT

Split clauses to width three, compact variable names, construct the initial constraint graph,
normalize its alphabet by composition, and apply logarithmically many arithmetic amplification
rounds. Every stage is a functional program. The expander and all finite enumerations are fixed
constructively; the enormous fixed parameters make this an asymptotic construction.

The reduction accepts arbitrary CNF formulas and preserves satisfiability. Unsatisfiable inputs
produce graphs above the fixed positive gap, with all endpoints in the declared vertex range.

## Main definitions

* `Cslib.PCP.Encoded.gapGraph`: the complete functional SAT-to-gap-graph pipeline.

## Main results

* `Cslib.PCP.Encoded.satisfiable_gapGraph_iff`: completeness and qualitative soundness.
* `Cslib.PCP.Encoded.gap_le_unsatVal_gapGraph`: the fixed positive soundness gap.
* `Cslib.PCP.Encoded.isPolyTime_gapGraph`: a uniform certificate for the complete reduction.
* `Cslib.PCP.Encoded.exists_edge_bound_gapGraph`: a polynomial bound in the size of the split CNF.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Chapter 22][AroraBarak09]
-/

@[expose] public section

namespace Cslib.PCP.Encoded

open Cslib.Logic.PL
open Turing.MultiTapeTM
open ConstraintGraph.Amplification.Arithmetic

attribute [local instance] Cslib.PCP.HadamardTester.instFinEnumBool

/-- Split, compact, normalize, and amplify a CNF formula using the concrete arithmetic family. -/
def gapGraph {V : Type} [DecidableEq V] (φ : CNF V) :
    Graph (SelectedAlphabet → SelectedAlphabet → Bool) :=
  (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated.arithmeticAmplify

/-- The number of edges is polynomial in the clause count after width-three splitting.
The constants are independent of the formula and its variable type. -/
theorem exists_edge_bound_gapGraph :
    ∃ C d : ℕ, ∀ {V : Type} [DecidableEq V] (φ : CNF V),
      (gapGraph φ).edges.length ≤ C * (φ.to3CNF.length + 1) ^ d := by
  obtain ⟨C, d, h⟩ := Graph.exists_edge_bound_arithmeticAmplify
  let A := 3 * Nat.card (Fin 5 × HadamardTester.Rand (Fin 3 → Bool)) * 6
  refine ⟨C * (A + 1) ^ d, d, fun {V} _ φ => ?_⟩
  let g := (Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated
  have hg : g.edges.length = A * φ.to3CNF.length := by
    simp only [g, Graph.length_edges_composeSelectedEnumerated,
      Graph.length_edges_ofCompactCNF, Fintype.card_eq_nat_card, A]
    ring
  have hsize : g.edges.length + 1 ≤ (A + 1) * (φ.to3CNF.length + 1) := by
    rw [hg, Nat.add_mul, Nat.mul_add, one_mul]
    omega
  calc (gapGraph φ).edges.length
      ≤ C * (g.edges.length + 1) ^ d := h g
    _ ≤ C * ((A + 1) * (φ.to3CNF.length + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize _)
    _ = C * (A + 1) ^ d * (φ.to3CNF.length + 1) ^ d := by rw [mul_pow, Nat.mul_assoc]

/-- The whole reduction is polynomial-time in any efficiently computed input formula. Variable
names retain their supplied encoding until compaction, including sparse or repeated names. -/
@[fun_prop]
theorem isPolyTime_gapGraph {V Input : Type} [DecidableEq V]
    {enc : V ↪ List Bool} {input : Input ↪ List Bool} {formula : Input → CNF V}
    (hformula : ComputableInPolyTime formula input (encCNFOver enc)) :
    ComputableInPolyTime (fun x => gapGraph (formula x)) input
      (Graph.encoding encConstraintTable) := by
  unfold gapGraph
  apply Graph.isPolyTime_arithmeticAmplify
  · exact Graph.isPolyTime_composeSelectedEnumerated
      (Graph.isPolyTime_ofCompactCNF ((CNF.isPolyTime_to3CNF enc).comp hformula))
  · exact fun x => (Graph.wellFormed_ofCompactCNF (formula x).to3CNF).composeSelectedEnumerated

/-- Every output edge has endpoints in the declared finite vertex range. -/
theorem wellFormed_gapGraph {V : Type} [DecidableEq V] (φ : CNF V) :
    (gapGraph φ).WellFormed :=
  Graph.wellFormed_arithmeticAmplify
    (Graph.wellFormed_ofCompactCNF φ.to3CNF).composeSelectedEnumerated

/-- The complete construction preserves satisfiability for arbitrary clause lengths. -/
theorem satisfiable_gapGraph_iff {V : Type} [DecidableEq V] (φ : CNF V) :
    ((gapGraph φ).toGraph id).Satisfiable ↔ φ.Satisfiable := by
  rw [gapGraph, Graph.satisfiable_arithmeticAmplify_iff,
    Graph.satisfiable_composeSelectedEnumerated_iff, Graph.satisfiable_ofCompactCNF_iff,
    CNF.satisfiable_to3CNF]
  exact fun _ => CNF.length_le_three_of_mem_to3CNF

/-- Every unsatisfiable formula produces a graph above the fixed arithmetic gap. -/
theorem gap_le_unsatVal_gapGraph {V : Type} [DecidableEq V] (φ : CNF V)
    (hφ : ¬ φ.Satisfiable) :
    gap ≤ ((gapGraph φ).toGraph id).unsatVal := by
  apply Graph.gap_le_unsatVal_arithmeticAmplify
  intro h
  exact hφ ((satisfiable_gapGraph_iff φ).mp
    ((Graph.satisfiable_arithmeticAmplify_iff _).mpr h))

end Cslib.PCP.Encoded
