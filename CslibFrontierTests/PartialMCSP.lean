/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Boolean.Hierarchy
import CslibFrontier.Computability.MCSP.HardnessConsequences
import CslibFrontier.Computability.MCSP.PartialETH

/-!
# Tests: Partial-Function MCSP (`MCSP*`) and Bipartite Permutation Independent Set

Concrete tests for `PartialMCSP`, `PartialMCSP.BinaryGate`, `PartialMCSP.MonotoneReadOnce`,
the binary-gate fan-in and threshold-$n-1$ rigidity bridges, `PartialMCSP.verifier` certificates,
`BipartitePermutationIndependentSet` (directed and undirected LMS formulations), and Ilango's
$6n$-variable reduction (`ilangoGamma` Clauses (1)–(7), `ilangoPosFormula`, and `ilangoReduction`),
including the transfer of upper bounds along it for all three models.
-/

namespace CslibFrontierTests.PartialMCSP

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### Partial MCSP and binary-gate rigidity -/

/-- A partial truth table with all `*` (`none`) entries is computed by a 0-gate wire circuit for
`1 ≤ n`. -/
example : (⟨1, fun _ => none, 0⟩ : PartialMCSP.Instance) ∈ PartialMCSP := by
  rw [PartialMCSP.mem_iff_exists_circuit]
  exact ⟨⟨.empty, fun _ => Wire.input 0⟩, le_rfl,
    fun _ _ h => by simp [PartialMCSP.Instance.partialFunction] at h⟩

/-- The all-`none` 1-variable instance also maps to a yes-instance of `SuccinctMCSP`. -/
example : (⟨1, fun _ => none, 0⟩ : PartialMCSP.Instance).toSuccinct ∈ SuccinctMCSP := by
  rw [PartialMCSP.toSuccinct_mem_iff, PartialMCSP.mem_iff_exists_circuit]
  exact ⟨⟨.empty, fun _ => Wire.input 0⟩, le_rfl,
    fun _ _ h => by simp [PartialMCSP.Instance.partialFunction] at h⟩

/-- The 1-variable negation circuit with one `NOT` gate. -/
def notCircuit : Circuit signature 1 1 :=
  ⟨Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩, fun _ => Wire.gate 0⟩

/-- The 2-variable conjunction circuit with one binary `AND` gate. -/
def andCircuit : Circuit signature 2 1 :=
  ⟨Program.empty.gate ⟨Op.and, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩

example :
    notCircuit.program.cost binaryCost = 0 ∧
      andCircuit.program.cost binaryCost = 1 ∧
      (¬∀ k : Fin notCircuit.size, (notCircuit.program.lines k).op.IsBinary) ∧
      (∀ k : Fin andCircuit.size, (andCircuit.program.lines k).op.IsBinary) ∧
      andCircuit.inputSupport.card = 1 + andCircuit.program.cost binaryCost := by
  refine ⟨by decide, by decide, ?_, ?_, by decide⟩
  · rw [← Program.cost_binaryCost_eq_iff_forall_isBinary]
    decide
  · rw [← Program.cost_binaryCost_eq_iff_forall_isBinary]
    decide

/-- Coordinate 0 is essential for the single-variable negation table. -/
example : (⟨1, ![some true, some false], 0⟩ : PartialMCSP.Instance).EssentialAt 0 := by
  refine ⟨![false], ![true], true, false, fun k hk => ?_, rfl, rfl, by decide⟩
  fin_cases k
  contradiction

/-- Under the binary-gate measure, unary gates (like `NOT`) carry zero cost, so single-variable
negation has binary-gate complexity 0. -/
example : (⟨1, ![some true, some false], 0⟩ : PartialMCSP.Instance) ∈ PartialMCSP.BinaryGate := by
  refine ⟨notCircuit, by decide, ?_⟩
  intro y b hy
  have hy_cases : y = ![false] ∨ y = ![true] := by
    cases h : y 0
    · left; ext i; fin_cases i; exact h
    · right; ext i; fin_cases i; exact h
  rcases hy_cases with rfl | rfl <;> cases hy <;> rfl

/-- Under the standard all-gates circuit size measure, single-variable negation requires at least 1
gate, so it cannot be computed at threshold 0. -/
example : (⟨1, ![some true, some false], 0⟩ : PartialMCSP.Instance) ∉ PartialMCSP := by
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := PartialMCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

/-- By `PartialMCSP.ofTotal_mem_iff`, the total MCSP instance for 1-variable negation at threshold 0
is also outside `MCSP`. -/
example : (⟨1, ![true, false], 0⟩ : MCSP.Instance) ∉ MCSP := by
  rw [← PartialMCSP.ofTotal_mem_iff]
  have hEq : PartialMCSP.Instance.ofTotal ⟨1, ![true, false], 0⟩ =
      ⟨1, ![some true, some false], 0⟩ := by
    dsimp [PartialMCSP.Instance.ofTotal]
    congr 1 with i : 1
    fin_cases i <;> rfl
  rw [hEq]
  intro hx
  obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := PartialMCSP.exists_verifier_append hx
  · revert hu; decide
  · have := hV []; revert this; cases b <;> decide
  · simp [certLength, MCSP.budget] at hu

/-- The all-gates and binary-gate cost measures separate on single-variable negation at threshold
zero: `BinaryGate` admits zero-cost unary negations, while `PartialMCSP` charges for every gate. -/
example : ∃ x : PartialMCSP.Instance, x ∈ PartialMCSP.BinaryGate ∧ x ∉ PartialMCSP :=
  ⟨⟨1, ![some true, some false], 0⟩, by
    refine ⟨⟨notCircuit, by decide, ?_⟩, ?_⟩
    · intro y b hy
      have hy_cases : y = ![false] ∨ y = ![true] := by
        cases h : y 0
        · left; ext i; fin_cases i; exact h
        · right; ext i; fin_cases i; exact h
      rcases hy_cases with rfl | rfl <;> cases hy <;> rfl
    · intro hx
      obtain ⟨_ | ⟨b, _ | _⟩, hu, hV⟩ := PartialMCSP.exists_verifier_append hx
      · revert hu; decide
      · have := hV []; revert this; cases b <;> decide
      · simp [certLength, MCSP.budget] at hu⟩

/-- The 2-variable `AND` table at threshold 0 has both variables essential and `0 + 1 < 2`, so it
cannot be computed with 0 binary gates (`not_mem_binaryGate_of_threshold_lt`). -/
example : (⟨2, ![some false, some false, some false, some true], 0⟩ : PartialMCSP.Instance) ∉
    PartialMCSP.BinaryGate := by
  refine PartialMCSP.not_mem_binaryGate_of_threshold_lt (fun i => ?_) (by decide)
  fin_cases i
  · refine ⟨![false, true], ![true, true], false, true, ?_, rfl, rfl, by decide⟩
    intro k hk
    fin_cases k <;> first | contradiction | rfl
  · refine ⟨![true, false], ![true, true], false, true, ?_, rfl, rfl, by decide⟩
    intro k hk
    fin_cases k <;> first | contradiction | rfl

/-! ### NP verifier certificates -/

-- Verifier evaluations for the 0-gate identity, 1-gate NOT, self-reading corrupted gate,
-- 0-gate rejection of NOT, and 1-gate 2-input AND.
example :
    PartialMCSP.verifier (⟨1, ![some false, some true], 0⟩, certificate 1 0 [] 0) = true ∧
      PartialMCSP.verifier
        (⟨1, ![some true, some false], 1⟩, certificate 1 1 [(.not, [0])] 1) = true ∧
      PartialMCSP.verifier
        (⟨1, ![some true, some false], 1⟩, certificate 1 1 [(.not, [1])] 1) = false ∧
      PartialMCSP.verifier
        (⟨1, ![some true, some false], 0⟩, certificate 1 0 [] 0) = false ∧
      PartialMCSP.verifier
        (⟨2, ![some false, some false, some false, some true], 1⟩,
          certificate 2 1 [(.and, [0, 1])] 2) = true := by decide

/-- `PartialMCSP.tableVerifier` rejects every truth-table list whose length is not a power of
two. -/
theorem tableVerifier_eq_false_of_length_ne {T : List (Option Bool)}
    (h : T.length ≠ 2 ^ Nat.log 2 T.length) (s : ℕ) (w : List Bool) :
    PartialMCSP.tableVerifier ((T, s), w) = false := by
  simp only [PartialMCSP.tableVerifier, decide_eq_false h, Bool.false_and]

/-- `PartialMCSP.tableVerifier` rejects the empty truth table for every threshold and
certificate. -/
theorem tableVerifier_nil (s : ℕ) (w : List Bool) :
    PartialMCSP.tableVerifier (([], s), w) = false :=
  tableVerifier_eq_false_of_length_ne (by decide) s w

/-- `MCSP.boundedMCSPSearch` rejects every truth-table list whose length is not a power of two. -/
theorem boundedMCSPSearch_eq_false_of_length_ne {T : List Bool}
    (h : T.length ≠ 2 ^ Nat.log 2 T.length) (S K : ℕ) :
    MCSP.boundedMCSPSearch T S K = false := by
  simp only [MCSP.boundedMCSPSearch, decide_eq_false h, Bool.false_and]

/-- `MCSP.boundedMCSPSearch` rejects the empty truth table for all gate and enumeration budgets. -/
theorem boundedMCSPSearch_nil (S K : ℕ) :
    MCSP.boundedMCSPSearch [] S K = false :=
  boundedMCSPSearch_eq_false_of_length_ne (by decide) S K

-- Concrete positive and negative length-guard evaluations for `PartialMCSP.tableVerifier` and
-- `MCSP.boundedMCSPSearch` on empty, non-power-of-two, and valid power-of-two tables, plus
-- boundary checks showing neither `T.length = 2 ^ m` nor `certLength m S ≤ Nat.log 2 K` can be
-- dropped from `MCSP.boundedMCSPSearch_eq_true_iff`.
example :
    PartialMCSP.tableVerifier (([], 1), certificate 0 1 [(.const false, [])] 0) = false ∧
      PartialMCSP.tableVerifier
        (([some false, some false, some true], 1), certificate 1 1 [(.const false, [])] 1) =
        false ∧
      PartialMCSP.tableVerifier (([none, none, none], 0), certificate 1 0 [] 0) = false ∧
      PartialMCSP.tableVerifier
        (([some false], 1), certificate 0 1 [(.const false, [])] 0) = true ∧
      PartialMCSP.tableVerifier (([some false, some true], 0), certificate 1 0 [] 0) = true ∧
      MCSP.boundedMCSPSearch [] 1 128 = false ∧
      MCSP.boundedMCSPSearch [false, false, true] 1 1024 = false ∧
      MCSP.boundedMCSPSearch [false, true, true] 0 2 = false ∧
      MCSP.boundedMCSPSearch [false] 1 128 = true ∧
      MCSP.boundedMCSPSearch [false, true] 0 2 = true ∧
      certLength 0 1 ≤ Nat.log 2 128 ∧
      ([true, false] : List Bool).length = 2 ^ 1 ∧
      MCSP.boundedMCSPSearch [true, false] 1 1 = false := by decide

/-! ### Bipartite Permutation Independent Set -/

/-- An edgeless $n \times n$ bipartite permutation graph is always satisfiable, whereas a self-loop
on $(0, 0)$ for $n = 1$ (including `bpisOfColoring (⟨[], []⟩, 0)`) is unsatisfiable. -/
example (n : ℕ) :
    (⟨n, []⟩ : BipartitePermutationGraph) ∈ BipartitePermutationIndependentSet ∧
      (⟨1, [((0, 0), (0, 0))]⟩ : BipartitePermutationGraph) ∉
        BipartitePermutationIndependentSet ∧
      (BipartitePermutationIndependentSet.bpisOfColoring (⟨[], []⟩, 0)).n = 1 ∧
      (BipartitePermutationIndependentSet.bpisOfColoring (⟨[], []⟩, 0)).edges =
        [((0, 0), (0, 0))] ∧
      BipartitePermutationIndependentSet.bpisOfColoring (⟨[], []⟩, 0) ∉
        BipartitePermutationIndependentSet := by
  refine ⟨⟨1, 1, fun _ _ _ _ h => by simp at h⟩, ?_, by decide, by decide, ?_⟩
  · rintro ⟨π₁, π₂, h⟩
    exact h 0 0 0 0 (by simp) (by decide) (by decide) (by decide) (by decide)
      (Subsingleton.elim (π₁ 0) 0) (Subsingleton.elim (π₂ 0) 0)
  · have hG : BipartitePermutationIndependentSet.bpisOfColoring (⟨[], []⟩, 0) =
        ⟨1, [((0, 0), (0, 0))]⟩ := by decide
    rw [hG]
    rintro ⟨π₁, π₂, h⟩
    exact h 0 0 0 0 (by simp) (by decide) (by decide) (by decide) (by decide)
      (Subsingleton.elim (π₁ 0) 0) (Subsingleton.elim (π₂ 0) 0)

/-! ### Ilango's $n = 2$ reduction: Clauses (1)–(7) of `ilangoGamma` and `ilangoPosFormula` -/

/-- Concrete $n = 2$ bipartite permutation graph with a single conflict edge $((0, 0), (1, 1))$
forbidding simultaneous assignments $\pi_1(0) = 0$ and $\pi_2(1) = 1$. -/
abbrev bpisG2 : BipartitePermutationGraph := ⟨2, [((0, 0), (1, 1))]⟩

/-- Block-preserving permutation $\pi_{\mathrm{swap}} = (2\;\;3) \in S_4$ that fixes the left
block $\{0, 1\}$ and swaps the right block $\{2, 3\}$. -/
abbrev bpisG2Perm : Equiv.Perm (Fin (2 * bpisG2.n)) :=
  Equiv.swap (2 : Fin 4) (3 : Fin 4)

/-- Evaluates Clauses (1)–(7) and the default `none` branch of `ilangoGamma` on `⟨1, []⟩` and
`bpisG2`, and checks `ilangoPosFormula` on the Clause (7) probe input for $\pi = 1$ and
$\pi_{\mathrm{swap}}$. -/
example :
    PartialMCSP.ilangoGamma ⟨1, []⟩ (fun _ => false) = some false ∧
      PartialMCSP.ilangoGamma ⟨1, []⟩
        (PartialMCSP.packXYZ PartialMCSP.ones2n (fun _ => false) (fun _ => true)) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ PartialMCSP.zeros2n ![true, false, false, false]
          ![true, false, false, false]) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ PartialMCSP.zeros2n ![true, false, false, false]
          ![false, true, false, false]) = some false ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ PartialMCSP.ones2n PartialMCSP.zeros2n
          ![false, false, true, false]) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![false, true, false, false] PartialMCSP.zeros2n
          PartialMCSP.ones2n) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![true, false, false, false] ![false, true, false, false]
          PartialMCSP.zeros2n) = some false ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![false, true, false, false] PartialMCSP.zeros2n
          PartialMCSP.leftHalfOnes) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![false, false, true, false] PartialMCSP.zeros2n
          PartialMCSP.leftHalfOnes) = some false ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![false, false, true, false] PartialMCSP.zeros2n
          PartialMCSP.rightHalfOnes) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ ![true, false, false, false] PartialMCSP.zeros2n
          PartialMCSP.rightHalfOnes) = some false ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ (PartialMCSP.antiUnitPair (n := 2) 0 1) PartialMCSP.zeros2n
          (PartialMCSP.unitPair (n := 2) 0 1)) = some true ∧
      PartialMCSP.ilangoGamma bpisG2
        (PartialMCSP.packXYZ (PartialMCSP.antiUnitPair (n := 2) 0 0) PartialMCSP.zeros2n
          (PartialMCSP.unitPair (n := 2) 0 1)) = none ∧
      (PartialMCSP.ilangoPosFormula (by decide : 0 < bpisG2.n) 1).eval
        (PartialMCSP.packXYZ (PartialMCSP.antiUnitPair (n := 2) 0 1) PartialMCSP.zeros2n
          (PartialMCSP.unitPair (n := 2) 0 1)) = false ∧
      (PartialMCSP.ilangoPosFormula (by decide : 0 < bpisG2.n) bpisG2Perm).eval
        (PartialMCSP.packXYZ (PartialMCSP.antiUnitPair (n := 2) 0 1) PartialMCSP.zeros2n
          (PartialMCSP.unitPair (n := 2) 0 1)) = true := by decide

/-- `bpisG2Perm` is block-preserving and avoids the conflict edge $((0, 0), (1, 1))$ of `bpisG2`. -/
theorem bpisG2_satisfiesUndirected : bpisG2.SatisfiesUndirected bpisG2Perm := by
  refine ⟨fun i => by fin_cases i <;> decide, ?_⟩
  intro u₁ u₂ v₁ v₂ he
  simp only [List.mem_singleton, Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  decide +revert

/-- By `agreesWith_ilangoPosFormula_of_satisfiesUndirected`, the read-once positive formula
`ilangoPosFormula _ bpisG2Perm` of size $6 \cdot 2 - 1 = 11$ agrees with `ilangoInstance bpisG2`
on every defined entry. -/
example : (PartialMCSP.ilangoInstance bpisG2).AgreesWith
    (PartialMCSP.ilangoPosFormula (by decide : 0 < bpisG2.n) bpisG2Perm).eval :=
  PartialMCSP.agreesWith_ilangoPosFormula_of_satisfiesUndirected
    (by decide : 0 < bpisG2.n) bpisG2_satisfiesUndirected

/-- Consequently `bpisG2 ∈ BipartitePermutationIndependentSet` and `ilangoReduction bpisG2` belongs
to `PartialMCSP.MonotoneReadOnce`, `PartialMCSP.BinaryGate`, and `PartialMCSP`. -/
example : PartialMCSP.ilangoReduction bpisG2 ∈ PartialMCSP.MonotoneReadOnce ∧
    PartialMCSP.ilangoReduction bpisG2 ∈ PartialMCSP.BinaryGate ∧
    PartialMCSP.ilangoReduction bpisG2 ∈ PartialMCSP := by
  have hmem : bpisG2 ∈ BipartitePermutationIndependentSet :=
    (BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected bpisG2).mpr
      ⟨bpisG2Perm, bpisG2_satisfiesUndirected⟩
  have hRO :=
    PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_monotoneReadOnce
      bpisG2
  exact ⟨hRO.mp hmem,
    (PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_binaryGate
      bpisG2).mp hmem,
    (PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem
      bpisG2).mp hmem⟩

/-- Unary-to-binary threshold re-encoding is polynomial-time computable. -/
example : ComputableInPolyTime id PartialMCSP.enc PartialMCSP.encBinary :=
  PartialMCSP.computableInPolyTime_id_enc_encBinary

/-! ### Transfer of upper bounds along `ilangoReduction`

The transfer applies to each of the three circuit and formula models, through the correctness
theorem for that model. -/

/-- Composing the two rate-by-rate transfers: if for every $\delta > 0$ `PartialMCSP` is decidable
within time $2^{\delta m \log_2 m}$ times a polynomial, then so is
`BipartitePermutationIndependentSet` in $n \log_2 n$, and hence `ThreeColoring` in $|V|$. The
machine and the polynomial degree may depend on $\delta$. -/
example (h : DecidableInSubexpTime PartialMCSP PartialMCSP.enc
      (fun I => I.arity * Nat.log 2 I.arity)) :
    DecidableInSubexpTime ThreeColoring encGraph fun H => H.vertices.length :=
  (PartialMCSP.decidableInSubexpTime_bpis_of_ilangoReduction
    PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem
    h).threeColoring_of_bipartitePermutationIndependentSet

/-- The same transfer for binary-gate cost. -/
example (h : DecidableInSubexpTime PartialMCSP.BinaryGate PartialMCSP.enc
      (fun I => I.arity * Nat.log 2 I.arity)) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.n * Nat.log 2 G.n :=
  PartialMCSP.decidableInSubexpTime_bpis_of_ilangoReduction
    PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_binaryGate h

/-- The same transfer for monotone read-once formulas. -/
example (h : DecidableInSubexpTime PartialMCSP.MonotoneReadOnce PartialMCSP.enc
      (fun I => I.arity * Nat.log 2 I.arity)) :
    DecidableInSubexpTime BipartitePermutationIndependentSet encBipartitePermutationGraph
      fun G => G.n * Nat.log 2 G.n :=
  PartialMCSP.decidableInSubexpTime_bpis_of_ilangoReduction
    PartialMCSP.mem_BipartitePermutationIndependentSet_iff_ilangoReduction_mem_monotoneReadOnce h

-- `encBipartitePermutationGraph` agrees bit-for-bit with the former tuple encoding.
example (G : BipartitePermutationGraph) :
    encBipartitePermutationGraph G =
      encProd encUnary
        (encList (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)))
        (G.n, G.edges) := rfl

-- `encBipartitePermutationGraphBinary` agrees bit-for-bit with the former tuple encoding.
example (G : BipartitePermutationGraph) :
    encBipartitePermutationGraphBinary G =
      encProd encNat (encList (encProd (encProd encNat encNat) (encProd encNat encNat)))
        (G.n, G.edges) := rfl

end CslibFrontierTests.PartialMCSP
