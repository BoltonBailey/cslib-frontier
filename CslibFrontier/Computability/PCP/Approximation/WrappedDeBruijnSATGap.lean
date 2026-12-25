/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.PCP.WrappedDeBruijnSATClauseGadgets
import CslibFrontier.Computability.PCP.WrappedDeBruijnSATCircuits
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Nearly linear clause reduction from SAT to constant-gap 3SAT

Compile each tape of the wrapped de Bruijn SAT verifier into clauses using shared reply
bits. Its polynomially many tapes have a nearly linear bound in the source clause and
literal count, and each tape contributes only polylogarithmically many clauses. Any
assignment to the assembled formula supplies one fixed proof, so rejected tapes give
violated clauses regardless of the auxiliary bits. The resulting inverse-polylogarithmic
gap supports the arithmetic amplification and final width-three translation.

## Main results

* `Cslib.Complexity.exists_nearLinear_clause_reduction_SAT_GapThreeSAT`: a uniform polynomial-time
  reduction with a nearly linear clause bound and perfect completeness.
-/

public section

namespace Cslib.Complexity

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
open Turing.MultiTapeTM ComputableInPolyTime

attribute [local instance] HadamardTester.instFinEnumBool

private def clauseAndLiteralCount (φ : CNF ℕ) : ℕ := φ.length + φ.vars.length

/-- A polynomial-time reduction from SAT to constant-gap 3SAT with output clause count
bounded by the input clause and literal count times a power of its binary length. -/
theorem exists_nearLinear_clause_reduction_SAT_GapThreeSAT :
    ∃ (f : CNF ℕ → CNF ℕ) (C d : ℕ),
      ComputableInPolyTime f encCNF encCNF ∧
      Set.MapsTo f SAT (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
      Set.MapsTo f SATᶜ (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no ∧
      ∀ φ, (f φ).length ≤ C * (φ.length + φ.vars.length + 1) *
        ((φ.length + φ.vars.length).size + 1) ^ d := by
  obtain ⟨circuit, C, d, hcode, hsize, hsem⟩ := exists_wrappedDeBruijnSATVerifierTapeCircuits
  obtain ⟨T, hT⟩ := two_pow_wrappedDeBruijnSATVerifierTapeLength_le
  let formula := fun φ => wrappedDeBruijnSATGluedCNF φ (circuit φ)
  let graph := fun φ => (Graph.ofCompactCNF (formula φ)).composeSelectedEnumerated
  let A := 8 * (C + 1)
  let B := 380 * 130 ^ 10
  let K := Nat.card (Fin 5 × HadamardTester.Rand (Fin 3 → Bool)) * 6
  have hformula := computableInPolyTime_wrappedDeBruijnSATGluedCNF circuit hcode
  have hgraph := Graph.isPolyTime_composeSelectedEnumerated
    (Graph.isPolyTime_ofCompactCNF hformula)
  have hwidth (φ : CNF ℕ) : ∀ cl ∈ formula φ, cl.length ≤ 3 :=
    fun _ h => length_le_three_of_mem_wrappedDeBruijnSATGluedCNF h
  have hlen (φ : CNF ℕ) :
      (formula φ).length ≤ 2 ^ wrappedDeBruijnSATVerifierTapeLength φ *
        (A * ((clauseAndLiteralCount φ).size + 1) ^ d) := by
    let L := (clauseAndLiteralCount φ).size + 1
    have hL : 1 ≤ L ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hlocal (tape : List Bool)
        (ht : tape ∈ BitString.enumList (wrappedDeBruijnSATVerifierTapeLength φ)) :
        (circuit φ tape).size ≤ C * L ^ d :=
      hsize φ tape (BitString.length_of_mem_enumList ht)
    refine (length_wrappedDeBruijnSATGluedCNF_le φ (circuit φ) _ hlocal).trans
      (Nat.mul_le_mul_left _ ?_)
    change 8 * (C * L ^ d + 1) ≤ 8 * (C + 1) * L ^ d
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    exact Nat.mul_le_mul_left 8 (Nat.add_le_add_left hL _)
  have hsizeInput : ComputableInPolyTime clauseAndLiteralCount encCNF encNat := by
    exact unary_to_binary.comp (unary_add'
      (CNF.computableInPolyTime_length (id' (encIn := encCNF)))
      (CNF.computableInPolyTime_vars_length (id' (encIn := encCNF))))
  refine exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph
    (Q := PromiseProblem.ofSet SAT) (graph := graph) (size := clauseAndLiteralCount)
    (A := T * A * 3 * K) (a := 6 + d) (B := 3 * 840 * (B * A)) (b := 10 + d) hgraph
    (fun φ => (Graph.wellFormed_ofCompactCNF (formula φ)).composeSelectedEnumerated)
    hsizeInput ?_ ?_ ?_
  · intro φ
    let L := (clauseAndLiteralCount φ).size + 1
    let s := clauseAndLiteralCount φ
    have h := Nat.mul_le_mul (hT φ) (le_refl (A * L ^ d))
    calc
      (graph φ).edges.length = (formula φ).length * 3 * K := by
        change (Graph.ofCompactCNF (formula φ)).composeSelectedEnumerated.edges.length = _
        rw [Graph.length_edges_composeSelectedEnumerated, Graph.length_edges_ofCompactCNF]
        simp only [K, Fintype.card_eq_nat_card, mul_assoc]
      _ ≤ ((T * (s + 1) * L ^ 6) * (A * L ^ d)) * 3 * K :=
        Nat.mul_le_mul_right K (Nat.mul_le_mul_right 3 ((hlen φ).trans h))
      _ = (T * A * 3 * K) * (s + 1) * L ^ (6 + d) := by rw [pow_add]; ring
  · intro φ hφ
    exact (Graph.satisfiable_composeSelectedEnumerated_iff _).2
      ((Graph.satisfiable_ofCompactCNF_iff _ (hwidth φ)).2
        (satisfiable_wrappedDeBruijnSATGluedCNF φ _ (hsem φ) hφ))
  · intro φ hφ
    let L := (clauseAndLiteralCount φ).size + 1
    let t := wrappedDeBruijnSATVerifierTapeLength φ
    have hφ' : φ ∉ SAT := hφ
    have hcount (σ : WrappedDeBruijnProofBit ⊕ (List Bool × ℕ) → Bool) :
        2 ^ t ≤ (B * L ^ 10) * (formula φ).countUnsat σ :=
      (two_pow_le_countRejected_wrappedDeBruijnSATVerifier φ hφ'
        (wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) (σ ∘ Sum.inl))).trans
        (Nat.mul_le_mul_left _
          (countRejected_le_countUnsat_wrappedDeBruijnSATGluedCNF φ _ (hsem φ) σ))
    have hpos : 0 < (formula φ).length := by
      have hc := hcount (fun _ => false)
      by_contra! h
      have hz : (formula φ).countUnsat (fun _ => false) = 0 :=
        Nat.eq_zero_of_le_zero (List.countP_le_length.trans h)
      rw [hz, Nat.mul_zero] at hc
      exact (Nat.not_le_of_lt (Nat.pow_pos (by decide))) hc
    have hlocal (σ : WrappedDeBruijnProofBit ⊕ (List Bool × ℕ) → Bool) :
        1 / ((B * A * L ^ (10 + d) : ℕ) : ℝ) ≤
          ((formula φ).countUnsat σ : ℝ) / (formula φ).length := by
      apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hpos)).mpr
      rw [one_mul]
      have h := Nat.mul_le_mul_right (A * L ^ d) (hcount σ)
      have h' := (hlen φ).trans h
      have hb : (B * L ^ 10 * (formula φ).countUnsat σ) * (A * L ^ d) =
          (formula φ).countUnsat σ * (B * A * L ^ (10 + d)) := by rw [pow_add]; ring
      rw [hb] at h'
      exact_mod_cast h'
    have hinit := Graph.le_unsatVal_ofCompactCNF (formula φ) hlocal
    have hsel := Graph.le_unsatVal_composeSelectedEnumerated (Graph.ofCompactCNF (formula φ))
    have hgap := (div_le_div_of_nonneg_right hinit (by norm_num : (0 : ℝ) ≤ 840)).trans hsel
    simp only [div_div] at hgap
    have hprod := (div_le_iff₀ (by positivity)).mp hgap
    change 1 ≤ ((3 * 840 * (B * A) * L ^ (10 + d) : ℕ) : ℝ) *
      ((graph φ).toGraph id).unsatVal
    change 1 ≤ ((graph φ).toGraph id).unsatVal * ((B * A * L ^ (10 + d) : ℕ) * 3 * 840 : ℝ)
      at hprod
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, mul_left_comm, mul_comm] using hprod

end Cslib.Complexity
