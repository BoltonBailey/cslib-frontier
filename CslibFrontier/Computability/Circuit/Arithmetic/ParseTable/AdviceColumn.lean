/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphColumn
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphDegree

/-!
# A signed binary column from cuts over a prescribed advice field

Given a point above the prescribed coefficients over an algebraically closed field,
choose weighted cuts and a displacement over a finite advice field. The displacement
budget alone covers the projected fiber relations, weighted components and Jacobian.
The center need not be rational over the advice field.

## Main results

* `exists_binary_column_of_marked_graph_cut_budget` is the cut and displacement
  step in the construction of a signed binary column in Section 17.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17, equations for the branch][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open MvPolynomial Cslib.ForMathlib.MvPolynomial Ideal Turing.MultiTapeTM.Universal.Signed

variable {Q β : Type*} [Fintype Q] {n s h b : ℕ}

-- Both avoidance counts fit the same power in the displacement budget.
private theorem avoidance_bounds (hn : 1 ≤ n) (he : Fintype.card (Param (n * 2) s n) = h)
    {q : ℕ} (hq : graphDisplacementFieldBudget (n * 2) s n ≤ q) :
    ((2 * n) ^ h) ^ 2 < q ∧ (2 * n) ^ h * ((n + 1) ^ (n * 2) + h) < q := by
  have hh : n * 2 ≤ h := by
    rw [← he, card_param]
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans (Nat.le_add_right _ _)
  let B := (h * (2 * n + 1) + 2 * n + 2) * (h + 2) + 1
  have hB : (2 * n) ^ 2 ≤ B := by
    rw [sq]
    refine (Nat.mul_le_mul (show 2 * n ≤ h by omega)
      (show 2 * n ≤ 2 * n + 1 by omega)).trans ?_
    unfold B
    have hD := Nat.le_mul_of_pos_right (h * (2 * n + 1) + 2 * n + 2)
      (show 0 < h + 2 by omega)
    omega
  have hp : ((2 * n) ^ h) ^ 2 ≤ B ^ (h + 1) := by
    rw [← pow_mul, mul_comm h, pow_mul]
    exact (Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right (by unfold B; omega) (by omega))
  have hq' : (h + 2) * B ^ (h + 1) < q := by
    simpa only [graphDisplacementFieldBudget, graphRationalDegreeBudget,
      rationalRelationDegreeBound, he, B, Nat.succ_le_iff] using hq
  have hpow : (n + 1) ^ (n * 2) ≤ (2 * n) ^ h :=
    (Nat.pow_le_pow_left (by omega : n + 1 ≤ 2 * n) _).trans
      (Nat.pow_le_pow_right (by omega) hh)
  have hsmall := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hp
  refine ⟨hp.trans_lt (lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hq'), ?_⟩
  apply lt_of_le_of_lt _ hq'
  rw [mul_add, mul_comm _ h, Nat.add_mul, two_mul (B ^ (h + 1))]
  have first := (Nat.mul_le_mul_left ((2 * n) ^ h) hpow).trans ((sq _).symm.le.trans hp)
  have second := Nat.mul_le_mul_left h hsmall
  omega

/-- A marked parse-table graph chart admits a signed binary column over any advice
field meeting the displacement budget. -/
theorem exists_binary_column_of_marked_graph_cut_budget
    {F L : Type*} [Field F] [Finite F] [Field L] [IsAlgClosed L]
    [Fintype (DegreeIndex (n * 2) n)] {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F]
    (ιF : F →+* L) (B : Module.Basis β (ZMod p) F) (eParam : Param (n * 2) s n ≃ Fin h)
    (basisIndex : β ≃ Fin b) (hn : 1 ≤ n) (j : Option (Param (n * 2) s n))
    (P₀ : (graphChartEval L (n * 2) s n j).range →ₐ[L] L)
    (hP₀ : ∀ i, P₀ (graphChartOutput L (n * 2) s n j i) =
      ((rename (wordVariable n) (polynomial n)).coeff i.val : L))
    (hcard : graphDisplacementFieldBudget (n * 2) s n ≤ Nat.card F) :
    ∃ (r : Param (n * 2) s n → GraphCutAdvice (Param (n * 2) s n) F)
      (v : Param (n * 2) s n → F),
      HasSignedBinaryColumn Q B eParam basisIndex
        (fun i => (r i).equation j i (v i)) (2 * n) := by
  classical
  let := Fintype.ofFinite F
  let R := (graphChartEval L (n * 2) s n j).range
  let c (i : DegreeIndex (n * 2) n) := ((rename (wordVariable n) (polynomial n)).coeff i.val : F)
  let z := graphChartCoord L (n * 2) s n j ∘ eParam.symm
  let o := graphChartOutput L (n * 2) s n j
  have hc (i : DegreeIndex (n * 2) n) : ιF (c i) =
      ((rename (wordVariable n) (polynomial n)).coeff i.val : L) := map_intCast ιF _
  have he : Fintype.card (Param (n * 2) s n) = h :=
    (Fintype.card_congr eParam).trans (Fintype.card_fin h)
  obtain ⟨hgrid, hsize⟩ := avoidance_bounds hn he hcard
  have hdim : Algebra.trdeg L R ≤ h :=
    (trdeg_graphChart_eq L (n * 2) s n j).le.trans_eq (by rw [he])
  have hgen : Algebra.adjoin L (Set.range (Sum.elim o z)) = ⊤ := by
    simpa only [Set.Sum.elim_range, z, EquivLike.range_comp, o] using
      adjoin_graphChart_coordinates L (n * 2) s n j
  have hp : outputFiberIdeal o (ιF ∘ c) ≠ ⊤ :=
    outputFiberIdeal_ne_top o (ιF ∘ c) P₀ (fun i => (hP₀ i).trans (hc i).symm)
  obtain ⟨ℓ, _, w, a, P, ho, hw, hfin⟩ :=
    exists_advice_weightedCuts ιF z hdim o c hgen hp (by
      intro r _ w y hdep
      obtain ⟨P, hP, hv, hd⟩ := graphChart_projected_fiber_relation (n * 2) s n hn j ιF
        (ιF ∘ c) eParam.symm w hdep
      refine ⟨P, Finset.univ, hP, hv, ?_⟩
      rw [he] at hd
      simpa only [Finset.card_univ, ← Nat.card_eq_fintype_card] using
        lt_of_le_of_lt hd hgrid) (by
      intro ℓ hℓ w l _ a
      have h := graphChart_weighted_components_le (n * 2) s n hn j ιF c eParam.symm w a
      rw [he] at h
      rw [ENat.card_eq_coe_natCard]
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul h (Nat.add_le_add_left hℓ _)) hsize)
  let r (i : Param (n * 2) s n) :=
    GraphCutAdvice.ofWeightedHyperplanes c (fun l => w l ∘ eParam) (a (eParam i))
  have hD (i : Param (n * 2) s n) : ((r i).map ιF).graphCut j =
      weightedCut (adviceForms ιF z o c w) cutExponent (ιF (a (eParam i))) := by
    dsimp only [r]
    rw [GraphCutAdvice.graphCut_ofWeightedHyperplanes]
    congr 1
    funext l
    cases l with
    | inl l => rfl
    | inr l =>
      change (∑ q, algebraMap L R (ιF (w l (eParam q))) * graphChartCoord L (n * 2) s n j q) =
        ∑ q, algebraMap L R (ιF (w l q)) * (graphChartCoord L (n * 2) s n j (eParam.symm q))
      apply Fintype.sum_equiv eParam
      intro q
      rw [Equiv.symm_apply_apply]
  have hvanish (i : Param (n * 2) s n) : P (((r i).map ιF).graphCut j) = 0 := by
    rw [hD, weightedCut, map_sum]
    apply Finset.sum_eq_zero
    rintro (l | l) _ <;> simp [adviceForms, ho, hw]
  have hfin' : Module.Finite L (R ⧸ span (Set.range (fun i => ((r i).map ιF).graphCut j))) := by
    rw [funext hD]
    change Module.Finite L (R ⧸ span (Set.range ((fun i =>
      weightedCut (adviceForms ιF z o c w) cutExponent (ιF (a i))) ∘ eParam)))
    rwa [eParam.surjective.range_comp _]
  obtain ⟨v, hv⟩ := exists_binary_column_of_advice_rows (Q := Q) ιF B eParam basisIndex hn j P
    (fun v => ((ho _).trans (hc _)).trans (congrArg Int.cast (coeff_rename_signedPolynomial v)))
    r hcard hvanish hfin'
  exact ⟨r, v, hv⟩

end Cslib.Circuits.Arithmetic.ParseTable
