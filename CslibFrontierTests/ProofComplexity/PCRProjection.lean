/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

/-!
# Checked witnesses for PCR → PC degree projection and linear PCR Tseitin degree bounds

Non-vacuous finite witnesses exercising all three public theorems in `PCRProjection.lean`:
* `PC.RefutableInDegree.of_pcr` at exact degree `1` on `(x₀) ∧ (¬x₀) ∧ (x₀ ∨ x₁ ∨ x₂)` over
  `ZMod 3` (confirming an unused clause of length `3 > 1` does not inflate the degree);
* a concrete counterexample showing `∀ c ∈ φ, c.Nodup` cannot be dropped for exact degree `1`;
* `Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree` on `K₃` (`minBalancedCut = 2`,
  forcing `1 ≤ d` and ruling out `d = 0`) and on `K₁₀` (`k = 9`, `minBalancedCut = 24 > 2 * 9`,
  forcing `12 ≤ d`) over `ℚ`;
* `CNF.exists_forall_pcr_refutableInDegree_le` at `n = 36001` over `ZMod 3` (forcing `2 ≤ d`).
-/

namespace CslibFrontierTests.ProofComplexity.PCRProjection

open Cslib Cslib.Logic.PL Cslib.Logic.PL.Algebraic Finset MvPolynomial

/-- Any CNF whose `PCR` encoding contains both complementary unit variables `X (v, false)` and
`X (v, true)` has a degree-`1` `PCR` refutation over `ZMod 3`. -/
private theorem pcr_refutableInDegree_one_of_units {V : Type*} [DecidableEq V] [Fintype V]
    {φ : CNF V} {v : V}
    (hq₁ : (X (v, false) : MvPolynomial (Literal V) (ZMod 3)) ∈ φ.toPCRPolys (ZMod 3))
    (hq₂ : (X (v, true) : MvPolynomial (Literal V) (ZMod 3)) ∈ φ.toPCRPolys (ZMod 3)) :
    PC.RefutableInDegree (φ.toPCRPolys (ZMod 3)) 1 := by
  let q₁ : MvPolynomial (Literal V) (ZMod 3) := X (v, false)
  let q₂ : MvPolynomial (Literal V) (ZMod 3) := X (v, true)
  let qc : MvPolynomial (Literal V) (ZMod 3) := PCR.complementAxiom v
  have hqc : qc ∈ φ.toPCRPolys (ZMod 3) :=
    φ.axioms_subset_toPCRPolys (PCR.complementAxiom_mem_axioms v)
  have h1 : PC.IsProof (φ.toPCRPolys (ZMod 3)) [1, q₁ + q₂, qc, q₂, q₁] := by
    have h0 := ((PC.IsProof.nil.mem hq₁).mem hq₂).mem hqc
    have hsum : (C (1 : ZMod 3) * q₁ + C (1 : ZMod 3) * q₂) = q₁ + q₂ := by simp
    have ha : PC.IsProof (φ.toPCRPolys (ZMod 3)) [q₁ + q₂, qc, q₂, q₁] :=
      hsum ▸ h0.linear 1 1 (by simp [q₁]) (by simp [q₂])
    have hone : (C (1 : ZMod 3) * (q₁ + q₂) + C (-1 : ZMod 3) * qc) = 1 := by
      simp only [q₁, q₂, qc, PCR.complementAxiom, map_one, one_mul, map_neg]
      ring
    exact hone ▸ ha.linear 1 (-1) (by simp) (by simp)
  refine ⟨_, h1, by simp, ?_⟩
  rw [PC.degree_le_iff]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp
  · exact (totalDegree_add _ _).trans (max_le
      ((totalDegree_monomial_le _ _).trans (by simp))
      ((totalDegree_monomial_le _ _).trans (by simp)))
  · exact PCR.totalDegree_complementAxiom_le v
  · exact (totalDegree_monomial_le _ _).trans (by simp)
  · exact (totalDegree_monomial_le _ _).trans (by simp)

/-- Unsatisfiable duplicate-free 3-variable formula `(x₀) ∧ (¬x₀) ∧ (x₀ ∨ x₁ ∨ x₂)` containing an
unused clause of width `3 > 1`. -/
private def contraWithLongClauseCNF : CNF (Fin 3) :=
  [[(0, true)], [(0, false)], [(0, true), (1, true), (2, true)]]

/-- Exact degree-`1` witness of `PCR → PC` projection over `ZMod 3`, unaffected by the unused
width-`3` clause. -/
example :
    PC.RefutableInDegree
      (contraWithLongClauseCNF.toBoolPolys (ZMod 3) ++ boolAxioms (Fin 3) (ZMod 3)) 1 := by
  have hq₁ : (X ((0 : Fin 3), false) : MvPolynomial (Literal (Fin 3)) (ZMod 3)) ∈
      contraWithLongClauseCNF.toPCRPolys (ZMod 3) := by
    have : Clause.toPCRPoly [(0, true)] (ZMod 3) = X ((0 : Fin 3), false) := by
      simp [Clause.toPCRPoly_eq_prod, Std.Internal.Sat.Literal.negate]
    exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [contraWithLongClauseCNF])
  have hq₂ : (X ((0 : Fin 3), true) : MvPolynomial (Literal (Fin 3)) (ZMod 3)) ∈
      contraWithLongClauseCNF.toPCRPolys (ZMod 3) := by
    have : Clause.toPCRPoly [(0, false)] (ZMod 3) = X ((0 : Fin 3), true) := by
      simp [Clause.toPCRPoly_eq_prod, Std.Internal.Sat.Literal.negate]
    exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [contraWithLongClauseCNF])
  exact (pcr_refutableInDegree_one_of_units hq₁ hq₂).of_pcr fun c hc => by
    simp only [contraWithLongClauseCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide

/-- Boundary witness that `∀ c ∈ φ, c.Nodup` cannot be dropped for exact degree-`1` projection:
`[(0, false), (0, false)] ∧ [(0, true)]` has a degree-`1` `PCR` refutation (because `toPCRPoly`
deduplicates literals) but no degree-`1` `PC` refutation from `toBoolPolys ++ boolAxioms`. -/
example :
    let φ : CNF (Fin 1) := [[(0, false), (0, false)], [(0, true)]]
    PC.RefutableInDegree (φ.toPCRPolys (ZMod 3)) 1 ∧
      ¬ PC.RefutableInDegree (φ.toBoolPolys (ZMod 3) ++ boolAxioms (Fin 1) (ZMod 3)) 1 := by
  intro φ
  constructor
  · have hq₁ : (X ((0 : Fin 1), false) : MvPolynomial (Literal (Fin 1)) (ZMod 3)) ∈
        φ.toPCRPolys (ZMod 3) := by
      have : Clause.toPCRPoly [(0, true)] (ZMod 3) = X ((0 : Fin 1), false) := by
        simp [Clause.toPCRPoly_eq_prod, Std.Internal.Sat.Literal.negate]
      exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [φ])
    have hq₂ : (X ((0 : Fin 1), true) : MvPolynomial (Literal (Fin 1)) (ZMod 3)) ∈
        φ.toPCRPolys (ZMod 3) := by
      have : Clause.toPCRPoly [(0, false), (0, false)] (ZMod 3) = X ((0 : Fin 1), true) := by
        simp [Clause.toPCRPoly_eq_prod, Std.Internal.Sat.Literal.negate]
      exact this ▸ CNF.toPCRPoly_mem_toPCRPolys (by simp [φ])
    exact pcr_refutableInDegree_one_of_units hq₁ hq₂
  · rintro ⟨ls, hls, h1, hd⟩
    let ev : MvPolynomial (Fin 1) (ZMod 3) →ₐ[ZMod 3] ZMod 3 :=
      aeval (fun _ : Fin 1 => (1 : ZMod 3))
    have hvan : ∀ p ∈ ls, p ∈ LinearMap.ker ev.toLinearMap := by
      refine hls.mem_of_degree_le hd (LinearMap.ker ev.toLinearMap) ?_ ?_
      · intro f hf hfd
        change ev f = 0
        rcases List.mem_append.1 hf with hf | hf
        · simp only [φ, CNF.toBoolPolys, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exfalso
            have hpoly : Clause.toBoolPoly (ZMod 3) [(0, false), (0, false)] =
                (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) ^ 2 := by
              simp [Clause.toBoolPoly_cons, Literal.truthPoly, sq]
            have hdeg2 : (2 : ℕ) ≤
                ((X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) ^ 2).totalDegree := by
              have hmem : Finsupp.single (0 : Fin 1) 2 ∈
                  ((X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod 3)) ^ 2).support := by
                rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial]
                simp
              exact (Finsupp.degree_single (0 : Fin 1) 2).symm.le.trans (le_totalDegree hmem)
            rw [hpoly] at hfd
            omega
          · simp [ev, Clause.toBoolPoly_cons, Literal.truthPoly]
        · obtain ⟨v, rfl⟩ := mem_boolAxioms.1 hf
          simp [ev, boolAxiom]
      · intro v p hp _
        change ev (X v * p) = 0
        have hp0 : ev p = 0 := hp
        simp [hp0]
    have h10 : (1 : ZMod 3) = 0 := by simpa [ev] using hvan 1 h1
    exact one_ne_zero h10

/-- Triangle graph `K₃` with a single charged vertex. -/
private def triangleEnds : Fin 3 → Sym2 (Fin 3)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 0)

private def triangleCharge : Fin 3 → Bool
  | 0 => true
  | _ => false

private theorem triangle_connected : (Multigraph.toSimpleGraph triangleEnds).Connected :=
  (Multigraph.connected_toSimpleGraph_iff triangleEnds).2 ⟨⟨0⟩, by decide⟩

/-- On `K₃`, `minBalancedCut = 2`, so the exact bound `minBalancedCut ≤ 2 * d` forces `1 ≤ d`
(ruling out `d = 0`). -/
example {d : ℕ}
    (hd : PC.RefutableInDegree ((CNF.tseitinFormula triangleEnds triangleCharge).toPCRPolys ℚ) d) :
    1 ≤ d := by
  have hcut : 2 ≤ Multigraph.minBalancedCut triangleEnds :=
    (Multigraph.le_minBalancedCut_iff triangleEnds).2 fun S hne h1 h2 =>
      Nat.cast_le.2 (by
        revert S hne h1 h2
        decide)
  have hle := Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree two_ne_zero
    triangle_connected (by decide) hd
  have hnat : 2 ≤ 2 * d := by
    have h := hcut.trans hle
    exact_mod_cast h
  omega

/-- Complete graph `K₁₀` represented by its 45 non-diagonal unordered vertex pairs. -/
private abbrev K10Edge := {p : Sym2 (Fin 10) // ¬ p.IsDiag}

private def k10Ends : K10Edge → Sym2 (Fin 10) := Subtype.val

private def k10Charge : Fin 10 → Bool := fun v => decide (v = 0)

private theorem k10_connected : (Multigraph.toSimpleGraph k10Ends).Connected :=
  ⟨fun u v => by
    rcases eq_or_ne u v with rfl | huv
    · exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable
        (Multigraph.toSimpleGraph_adj.2
          ⟨huv, ⟨s(u, v), by simp [Sym2.mk_isDiag_iff, huv]⟩, rfl⟩)⟩

/-- Every vertex of `K₁₀` has incidence degree `≤ 9`, while `minBalancedCut k10Ends ≥ 24 > 2 * 9`,
so `minBalancedCut_le_two_mul_of_pcr_refutableInDegree` forces `12 ≤ d` (strictly above `k = 9`). -/
example {d : ℕ}
    (hd : PC.RefutableInDegree ((CNF.tseitinFormula k10Ends k10Charge).toPCRPolys ℚ) d) :
    (∀ v : Fin 10, #(Multigraph.incidence k10Ends v) ≤ 9) ∧ 12 ≤ d := by
  have hdeg : ∀ v : Fin 10, #(Multigraph.incidence k10Ends v) ≤ 9 := by
    intro v
    have hsub : Multigraph.incidence k10Ends v ⊆
        (univ.erase v).attach.image fun w =>
          (⟨s(v, w.val), by simp [Sym2.mk_isDiag_iff, (mem_erase.1 w.property).1.symm]⟩ :
            K10Edge) := by
      intro e he
      obtain ⟨hv, hnd⟩ := Multigraph.mem_incidence.1 he
      dsimp only [k10Ends] at hv hnd
      obtain ⟨a, b, hab⟩ : ∃ a b, e.val = s(a, b) := by
        obtain ⟨a, b⟩ := e.val
        exact ⟨a, b, rfl⟩
      have hne : a ≠ b := by
        rw [hab, Sym2.mk_isDiag_iff] at hnd
        exact hnd
      rw [hab, Sym2.mem_iff] at hv
      rw [mem_image]
      rcases hv with rfl | rfl
      · refine ⟨⟨b, mem_erase.2 ⟨hne.symm, mem_univ b⟩⟩, mem_attach _ _, Subtype.ext ?_⟩
        exact hab.symm
      · refine ⟨⟨a, mem_erase.2 ⟨hne, mem_univ a⟩⟩, mem_attach _ _, Subtype.ext ?_⟩
        exact (hab.trans Sym2.eq_swap).symm
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  have hcut : 24 ≤ Multigraph.minBalancedCut k10Ends := by
    refine (Multigraph.le_minBalancedCut_iff k10Ends).2 fun S _ h1 h2 => ?_
    simp only [Fintype.card_fin] at h1 h2
    let f : Fin 10 × Fin 10 → K10Edge := fun p =>
      if h : p.1 = p.2 then ⟨s(0, 1), by decide⟩
      else ⟨s(p.1, p.2), by simp [Sym2.mk_isDiag_iff, h]⟩
    have hcard : #(S ×ˢ Sᶜ) ≤ #(Multigraph.edgeCut k10Ends S) := by
      refine card_le_card_of_injOn f ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        have hne : p.1 ≠ p.2 := fun h => mem_compl.1 hp2 (h ▸ hp1)
        exact Multigraph.mem_edgeCut.2 ⟨p.1, hp1, p.2, hp2, by simp [f, k10Ends, hne]⟩
      · intro p hp q hq hfpq
        obtain ⟨hp1, hp2⟩ := mem_product.1 hp
        obtain ⟨hq1, hq2⟩ := mem_product.1 hq
        have hpne : p.1 ≠ p.2 := fun h => mem_compl.1 hp2 (h ▸ hp1)
        have hqne : q.1 ≠ q.2 := fun h => mem_compl.1 hq2 (h ▸ hq1)
        have hs : s(p.1, p.2) = s(q.1, q.2) := by
          have := congrArg Subtype.val hfpq
          simpa [f, hpne, hqne] using this
        rcases Sym2.eq_iff.1 hs with ⟨h1', h2'⟩ | ⟨h1', _⟩
        · exact Prod.ext h1' h2'
        · exact absurd (h1' ▸ hp1) (mem_compl.1 hq2)
    have hprod : #(S ×ˢ Sᶜ) = #S * (10 - #S) := by
      rw [card_product, card_compl, Fintype.card_fin]
    have h24 : 24 ≤ #S * (10 - #S) := by
      have : #S = 4 ∨ #S = 5 ∨ #S = 6 := by omega
      rcases this with h | h | h <;> simp [h]
    exact_mod_cast (show 24 ≤ #(Multigraph.edgeCut k10Ends S) by omega)
  have hle := Tseitin.minBalancedCut_le_two_mul_of_pcr_refutableInDegree two_ne_zero
    k10_connected (by decide) hd
  have hnat : 24 ≤ 2 * d := by
    have h := hcut.trans hle
    exact_mod_cast h
  exact ⟨hdeg, by omega⟩

/-- Non-vacuous instantiation of the linear `PCR` degree lower bound at `n = 36001` over
`ZMod 3`, forcing `2 ≤ d`. -/
example : ∃ m ≤ 120 * 36001, ∃ φ : CNF (Fin m), ¬ φ.Satisfiable ∧
    ∀ d, PC.RefutableInDegree (φ.toPCRPolys (ZMod 3)) d → 2 ≤ d := by
  obtain ⟨m, hm, φ, -, -, hunsat, hpcr⟩ :=
    CNF.exists_forall_pcr_refutableInDegree_le.{0} 36001 (by decide)
  refine ⟨m, hm, φ, hunsat, fun d hd => ?_⟩
  have := hpcr (ZMod 3) (by decide) d hd
  omega

end CslibFrontierTests.ProofComplexity.PCRProjection
