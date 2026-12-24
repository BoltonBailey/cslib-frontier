/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Algorithms.Lean.MaxFlow.RealTransport
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map

/-! # Vertex covers and flows in a weighted bipartite graph

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

public section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open _root_.Finset Cslib.Probability

variable {X Y : Type}

/-- **Step 1 of Lemma 3.4**, by Hall's theorem for fractional supplies
(`Cslib.Algorithms.Lean.MaxFlow.exists_transport_of_defect`). If every vertex cover of the edges `F`
has weight at least `γ`, then some law on `F` has marginals of density at most `1 / γ`. -/
theorem exists_law_on_edges [Finite X] [Finite Y] (μ : PMF Y) (ν : PMF X) (F : Y → X → Prop)
    {γ : ℝ} (pos : 0 < γ)
    (covers : ∀ (A₀ : Set X) (B₀ : Set Y), (∀ y x, F y x → x ∈ A₀ ∨ y ∈ B₀) →
      γ ≤ (ν.toOuterMeasure A₀).toReal + (μ.toOuterMeasure B₀).toReal) :
    ∃ Q : PMF (Y × X), (∀ e ∈ Q.support, F e.1 e.2) ∧
      (∀ y, ((Q.map Prod.fst) y).toReal ≤ γ⁻¹ * (μ y).toReal) ∧
        ∀ x, ((Q.map Prod.snd) x).toReal ≤ γ⁻¹ * (ν x).toReal := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let N (y : Y) : Finset X := {x | F y x}
  have mass {Z : Type} [Fintype Z] (ρ : PMF Z) (s : Finset Z) :
      (ρ.toOuterMeasure s).toReal = ∑ z ∈ s, (ρ z).toReal := by
    rw [PMF.toOuterMeasure_apply_toReal]
    simp only [Finset.mem_coe]
    rw [sum_ite_mem, univ_inter]
  -- The complement of a set `S` and the neighbors of `S` form a cover.
  have hall (S : Finset Y) :
      ∑ y ∈ S, (μ y).toReal ≤ ∑ x ∈ S.biUnion N, (ν x).toReal + (1 - γ) := by
    have cover := covers (S.biUnion N : Set X) ((S : Set Y)ᶜ) fun y x edge =>
      (em (y ∈ S)).imp_left fun hy => mem_biUnion.2 ⟨y, hy, by simpa [N] using edge⟩
    rw [PMF.toOuterMeasure_toReal_compl, mass, mass] at cover
    linarith
  obtain ⟨f, nonneg, onEdges, left, right, value⟩ :=
    Cslib.Algorithms.Lean.MaxFlow.exists_transport_of_defect N
      (fun y => ENNReal.toReal_nonneg (a := μ y)) (fun x => ENNReal.toReal_nonneg (a := ν x))
      (a := fun y => (μ y).toReal) (b := fun x => (ν x).toReal) (d := 1 - γ) hall
  rw [PMF.sum_toReal, sub_sub_cancel] at value
  generalize total : ∑ y, ∑ x, f y x = s at value
  have hs := pos.trans_le value
  have scale {a b : ℝ} (hb : 0 ≤ b) (h : a ≤ b) : a / s ≤ γ⁻¹ * b := by
    rw [inv_mul_eq_div]
    gcongr
  let Q : PMF (Y × X) := PMF.ofFintype (fun e => ENNReal.ofReal (f e.1 e.2 / s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => div_nonneg (nonneg _ _) hs.le, ← sum_div,
      Fintype.sum_prod_type, total, div_self hs.ne', ENNReal.ofReal_one])
  have hQ (e : Y × X) : (Q e).toReal = f e.1 e.2 / s := by
    simp only [Q, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (div_nonneg (nonneg _ _) hs.le)
  refine ⟨Q, fun e he => ?_, fun y => ?_, fun x => ?_⟩
  · by_contra no
    refine (PMF.mem_support_iff _ _).1 he ?_
    simp only [Q, PMF.ofFintype_apply, onEdges _ _ (by simpa [N] using no), zero_div,
      ENNReal.ofReal_zero]
  · refine le_of_eq_of_le ?_ (scale ENNReal.toReal_nonneg (left y))
    rw [PMF.map_apply_toReal, Fintype.sum_prod_type, sum_div]
    simp [hQ]
  · refine le_of_eq_of_le ?_ (scale ENNReal.toReal_nonneg (right x))
    rw [PMF.map_apply_toReal, Fintype.sum_prod_type, sum_comm, sum_div]
    simp [hQ]

end MonotoneMatching.Removal

end Cslib.CryptoNotes
