/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AdviceCuts
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphCutCurve
import CslibFrontier.Foundations.RingTheory.MvPolynomial.SectionProjection
import CslibFrontier.Foundations.RingTheory.MvPolynomial.RationalImageFiltration
import CslibFrontier.Foundations.RingTheory.MvPolynomial.AffineSectionDegree

/-!
# Degree growth on each projective graph chart

The pivot clears every parameter ratio and raises the numerator degree of every output
by at most one. The degree filtration of the graph therefore grows at most as fast as
the polynomial ring on the original parameters with its cutoff multiplied by 2n.

## Main results

* `graphChart_finrank_le_choose` bounds the filtered dimension at every degree.
* `graphChart_weighted_components_le` bounds the number of components after weighted cuts.
* `graphChart_projected_fiber_relation` bounds the degree of a polynomial relation on a
  dependent projection of the reduced fiber.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Cslib.ForMathlib.MvPolynomial Module

/-- An all-degrees Hilbert function bound on the concrete graph chart, including charts
whose marked fiber can be supported entirely at parameter infinity. -/
theorem graphChart_finrank_le_choose (k : Type*) [Field k] (m s n : ℕ) (hn : 1 ≤ n)
    (j : Option (Param m s n)) (N : ℕ) :
    let h := Fintype.card (Param m s n)
    finrank k ((restrictTotalDegree _ k N).map (graphChartEval k m s n j).toLinearMap) ≤
      (N * (2 * n) + h).choose h := by
  let A := MvPolynomial (Param m s n) k
  let K := FractionRing A
  let φ := IsScalarTower.toAlgHom k A K
  let u : Option (Param m s n) → A := Option.elim' 1 X
  let w : Option (Param m s n) → K := Option.elim' 1 (fun i => φ (X i))
  have hφ (i : Option (Param m s n)) : φ (u i) = w i := by cases i <;> simp [u, w]
  have hu (i : Option (Param m s n)) : (u i).totalDegree ≤ 1 := by cases i <;> simp [u]
  have hj : w j ≠ 0 := by
    cases j with
    | none => exact one_ne_zero
    | some i => exact (map_ne_zero_iff φ (IsFractionRing.injective A K)).mpr (X_ne_zero i)
  let Y (i : DegreeIndex m n) := MvPolynomial.map (Int.castRingHom k) (coord m s n i.val)
  let x := Sum.elim (fun i => w i / w j) (fun i => φ (Y i))
  let Z := Sum.elim u (fun i => u j * Y i)
  have hx (i) : φ (Z i) = φ (u j) * x i := by
    cases i with
    | inl i =>
      change φ (u i) = φ (u j) * (w i / w j)
      rw [hφ, hφ, mul_comm, div_mul_cancel₀ _ hj]
    | inr i => simp [Z, x]
  have hd (i) : (Z i).totalDegree ≤ 2 * n := by
    cases i with
    | inl i => exact (hu i).trans (by omega)
    | inr i =>
      have hY : (Y i).totalDegree ≤ 2 * n - 1 :=
        (Finset.sup_mono (support_map_subset _ _)).trans (totalDegree_coord_le hn _)
      exact (totalDegree_mul ..).trans ((Nat.add_le_add (hu j) hY).trans (by omega))
  have H := finrank_rational_image_le_choose φ Z (u j) x hx (hφ j ▸ hj)
    ((hu j).trans (by omega : 1 ≤ 2 * n)) hd N
  have he : graphChartEval k m s n j = aeval x := rfl
  rw [he]
  simpa only [Nat.card_eq_fintype_card] using H

private theorem chart_filtration_data (k : Type*) [Field k] (m s n : ℕ)
    (hn : 1 ≤ n) (j : Option (Param m s n)) :
    let G := graphChartEval k m s n j
    let h := Fintype.card (Param m s n)
    let x := G.rangeRestrict ∘ X
    Algebra.adjoin k (Set.range x) = ⊤ ∧ h ≤ Algebra.trdeg k G.range ∧
      ∀ N, finrank k (evalFiltration k x N) ≤ (N * (2 * n) + h).choose h := by
  let G := graphChartEval k m s n j
  let x := G.rangeRestrict ∘ X
  have he : aeval x = G.rangeRestrict := (aeval_unique _).symm
  have hg : Algebra.adjoin k (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, he, AlgHom.range_eq_top]
    exact G.rangeRestrict_surjective
  have hh := (trdeg_graphChart_eq k m s n j).ge
  refine ⟨hg, hh, ?_⟩
  intro N
  let W := evalFiltration k x N
  have hmap : W.map G.range.toSubmodule.subtype =
      (restrictTotalDegree _ k N).map G.toLinearMap := by
    rw [show W = (restrictTotalDegree _ k N).map G.rangeRestrict.toLinearMap by rw [← he],
      ← Submodule.map_comp]
    rfl
  change finrank k W ≤ _
  have h := graphChart_finrank_le_choose k m s n hn j N
  have heq := Submodule.finrank_map_subtype_eq G.range.toSubmodule W
  exact heq.symm.le.trans (hmap ▸ h)

/-- All minimal components on a standard chart cut by any family of affine
linear forms fit within the degree bound (2n)^h. -/
theorem graphChart_component_count_le (k : Type*) [Field k] (m s n : ℕ)
    (hn : 1 ≤ n) (j : Option (Param m s n)) {T : Type*}
    (L : T → MvPolynomial (Option (Param m s n) ⊕ DegreeIndex m n) k)
    (hL : ∀ t, (L t).totalDegree ≤ 1) :
    (Ideal.span (Set.range ((graphChartEval k m s n j).rangeRestrict ∘ L))).minimalPrimes.ncard ≤
      (2 * n) ^ Fintype.card (Param m s n) := by
  let : Finite (DegreeIndex m n) := (Finsupp.finite_of_degree_eq (σ := Fin m) n).to_subtype
  let G := graphChartEval k m s n j
  let x := G.rangeRestrict ∘ X
  obtain ⟨hg, hh, hb⟩ := chart_filtration_data k m s n hn j
  rw [← show aeval x = (graphChartEval k m s n j).rangeRestrict from (aeval_unique _).symm]
  exact ncard_minimalPrimes_linear_section_le x hg hh hb L hL

/-- The component-count premise for the scalar-compressed advice cuts is uniform in all
hyperplanes and scalar choices. Only the size of the parameter grid enters the budget. -/
theorem graphChart_weighted_components_le {E k : Type*} [Field E] [Field k]
    (m s n : ℕ) [Fintype (DegreeIndex m n)] (hn : 1 ≤ n) (j : Option (Param m s n)) (φ : E →+* k)
    (c : DegreeIndex m n → E) {h b l : ℕ} (idx : Fin h → Param m s n)
    (w : Fin b → Fin h → E) (a : Fin l → E) :
    let z := graphChartCoord k m s n j ∘ idx
    let o := graphChartOutput k m s n j
    let D (i : Fin l) := Ideal.weightedCut (adviceForms φ z o c w) cutExponent (φ (a i))
    (Ideal.span (Set.range D)).minimalPrimes.ncard ≤
      (2 * n) ^ Fintype.card (Param m s n) := by
  classical
  intro z o D
  let G := graphChartEval k m s n j
  let W := (restrictTotalDegree _ k 1).map G.rangeRestrict.toLinearMap
  have hx (i) : G.rangeRestrict (X i) ∈ W :=
    ⟨X i, (mem_restrictTotalDegree _ _ _).mpr (by simp), rfl⟩
  have hf (t) : adviceForms φ z o c w t ∈ W := by
    cases t with
    | inl t =>
      apply W.sub_mem (hx (.inr t))
      exact ⟨C (φ (c t)), (mem_restrictTotalDegree _ _ _).mpr (by simp), G.rangeRestrict.commutes _⟩
    | inr t =>
      change sliceForm φ (w t) z ∈ W
      unfold sliceForm
      apply W.sum_mem
      intro i _
      rw [← Algebra.smul_def]
      exact W.smul_mem _ (hx _)
  have hD (t) : D t ∈ W := by
    dsimp only [D, Ideal.weightedCut]
    apply W.sum_mem
    intro i _
    rw [← map_pow, mul_comm, ← Algebra.smul_def]
    exact W.smul_mem _ (hf i)
  choose L hL hDL using hD
  have heq : G.rangeRestrict ∘ L = D := funext hDL
  let := Algebra.FiniteType.isNoetherianRing k G.range
  rw [← heq]
  exact graphChart_component_count_le k m s n hn j L
    (fun i => (mem_restrictTotalDegree _ _ _).mp (hL i))

/-- Relations of dependent projections of the reduced marked graph fiber have degree at
most (2n)^(2h), uniformly over chart, output values and linear projection. -/
theorem graphChart_projected_fiber_relation {E k : Type*} [Field E] [Field k]
    (m s n : ℕ) (hn : 1 ≤ n) (j : Option (Param m s n))
    (φ : E →+* k) (c : DegreeIndex m n → k) {l r : ℕ} (idx : Fin l → Param m s n)
    (w : Fin r → Fin l → E) :
    let z := graphChartCoord k m s n j ∘ idx
    let J := outputFiberIdeal (graphChartOutput k m s n j) c
    let y := fun i => Ideal.Quotient.mk J.radical (sliceForm φ (w i) z)
    ¬AlgebraicIndependent k y → ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧ aeval y P = 0 ∧
      P.totalDegree ≤ ((2 * n) ^ Fintype.card (Param m s n)) ^ 2 := by
  let : Finite (DegreeIndex m n) := (Finsupp.finite_of_degree_eq (σ := Fin m) n).to_subtype
  intro z J y hdep
  let G := graphChartEval k m s n j
  let x := G.rangeRestrict ∘ X
  let L (i : DegreeIndex m n) : MvPolynomial (Option (Param m s n) ⊕ DegreeIndex m n) k :=
    X (.inr i) - C (c i)
  have hL (i) : (L i).totalDegree ≤ 1 := by
    dsimp only [L]
    rw [sub_eq_add_neg, ← map_neg]
    apply (totalDegree_add _ _).trans
    simp
  have he : aeval x = G.rangeRestrict := (aeval_unique _).symm
  have hJ : J = Ideal.span (Set.range (aeval x ∘ L)) := by
    apply congrArg Ideal.span
    apply congrArg Set.range
    funext i
    simp only [Function.comp_apply, L, he, map_sub, graphChartOutput]
    rw [show G.rangeRestrict (C (c i)) = algebraMap k G.range (c i) from G.rangeRestrict.commutes _]
  let y₀ (i : Fin r) := sliceForm φ (w i) z
  have hlin (i) : y₀ i ∈ evalFiltration k x 1 := by
    dsimp only [y₀, sliceForm]
    apply Submodule.sum_mem
    intro a _
    rw [← Algebra.smul_def]
    apply Submodule.smul_mem
    have hx (v) : x v ∈ evalFiltration k x 1 :=
      ⟨X v, (mem_restrictTotalDegree _ _ _).mpr (by simp), aeval_X _ _⟩
    exact hx _
  obtain ⟨hg, hh, hb⟩ := chart_filtration_data k m s n hn j
  change ¬AlgebraicIndependent k (Ideal.Quotient.mk J.radical ∘ y₀) at hdep
  change ∃ P : MvPolynomial (Fin r) k, P ≠ 0 ∧
    aeval (Ideal.Quotient.mk J.radical ∘ y₀) P = 0 ∧ _
  rw [hJ] at hdep ⊢
  exact exists_bounded_relation_on_linear_section x hg hh hb L hL y₀ hlin hdep

end Cslib.Circuits.Arithmetic.ParseTable
