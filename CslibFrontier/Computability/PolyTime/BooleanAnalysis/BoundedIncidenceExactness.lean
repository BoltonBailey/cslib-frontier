/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceExactness.Helpers
import CslibFrontier.Foundations.BooleanAnalysis.SparseHermiteRecovery
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn

/-!
# Exact root-count correctness for the bounded-incidence branch evaluator (Proposition 5.3)

Proves the Stage-2 measurement-fiber Taylor-jet equivalence and Hermite–Cramer modular recovery
theorem `evalBoundedIncidenceBranch_eq_rootCount` for the executable bounded-incidence branch
evaluator `evalBoundedIncidenceBranch` from
`CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics`, formalizing the
semantic correctness half of Proposition 5.3 of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (§§3.4–3.5, §4.6, §§5.3–5.5,
Proposition 5.3, and Appendix B.2–B.3, pp. 24–26, 33–34, 37–39, 48–50). The measurement-fiber
step instantiates the generic decoupled sum–product identity
`Cslib.SharedSummaries.sum_prod_eq_sum_measurement_fibers` on the executable group data.

Exactness holds on feasible prepared inputs (`prepareBranchEvalInput (n', eqs')` when
`checkBranchFeasible N₀_branch (n', eqs') = true`). Invalid raw `BranchEvalInput` records fail
`validBranchEvalParams` or the unary resource-dimension guard `validDesignShape` (which bounds
measurement and group dimensions rather than certifying arbitrary designs) and return `0`.

The formal parity-factor, fiber-invariance, and per-group jet helpers live in
`BoundedIncidenceExactness.Helpers`.

## Main results

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalBoundedIncidenceBranch_eq_rootCount`:
  whenever `checkBranchFeasible N₀_branch (n', eqs') = true`,
  `evalBoundedIncidenceBranch (prepareBranchEvalInput (n', eqs'))` equals
  `HeavyBranchFold.rootCount n' eqs'`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§3.4–3.5, §4.6, §§5.3–5.5,
  Proposition 5.3, and Appendix B.2–B.3.
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.Complexity Cslib.GenericRAM Cslib.LinearAlgebra

/-! ### 1. Two-Pass Measurement Step and Fiber Jet Fold Equivalence -/

section Stage2Exactness

/-- Unclamped per-node `SubsetStepCtx` assembled at node `t` during `evalBoundedIncidenceBranch`. -/
private def nodeSubsetStepCtx (n' Q r J ℓ k' : ℕ) (dDen : ℤ) (eqs' : List (List (List ℕ)))
    (data : ReplacementDesignData) (eqRowTables : List (List (List (List ℤ)))) (t : ℕ) :
    SubsetStepCtx :=
  { numVars := n', numGroups := r, measRows := data.measurementMatrix.length,
    measCount := r * data.measurementMatrix.length, entryCap := r ^ (2 * Q),
    jetOrder := J, precision := ℓ, maxDegree := k',
    node := (t : ℤ) + 1, denom := dDen,
    varGroups := data.varGroups.getD t [],
    groupMeasMatrices := data.groupMeasurementMatrices.getD t [],
    groupEqLists := (List.range r).map fun g =>
      groupEquationsAt eqs' data.factorGroups eqRowTables t g }

/-- At node `t`, the executable measurement fold over all decoded measurement words computes the
sum, over the `indE`-restricted Boolean cube, of the jets at `indU` of the product of formal
cleared parity factors with the design's replacement rows. -/
private theorem toJetTable_measurementFold_eq {n' Q r A₀ R J ℓ k' : ℕ} {τ : ℚ}
    {eqs' : List (List (List ℕ))} {sv ss : List (List ℕ)}
    (hcan : ∀ eq ∈ eqs', IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ eqs', ∀ m ∈ eq, ∀ v ∈ m, v < n')
    {data : ReplacementDesignData}
    (hdata : data = buildReplacementDesignData n' (r ^ (2 * Q)) Q r A₀ R
      (withNeutralScopesList (eqs'.map equationVars) n') sv ss)
    {D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ}
    (href : data.Refines (withNeutralScopesList (eqs'.map equationVars) n') D)
    (t : Fin Q) (indE indU : List Bool) :
    let m_rows := data.measurementMatrix.length
    let node : ℤ := (t.val : ℤ) + 1
    let dDen : ℤ := (commonDenom Q R : ℤ)
    let eqRowTables := buildEqRowTables n' eqs' data
    let grpEqLists := (List.range r).map fun g =>
      groupEquationsAt eqs' data.factorGroups eqRowTables t.val g
    let measCtx : MeasStepCtx :=
      { numVars := n', numGroups := r, measRows := m_rows,
        jetOrder := J, precision := ℓ, maxDegree := k',
        node := node, denom := dDen,
        varGroups := data.varGroups.getD t.val [],
        groupMeasMatrices := data.groupMeasurementMatrices.getD t.val [],
        indE := indE, indU := indU, groupEqLists := grpEqLists }
    CommonCountingAccum.toJetTable J ℓ
        (MeasurementFold.run measurementStepBody ⟨r * m_rows, r ^ (2 * Q)⟩
          (measCtx, zeroJet J ℓ)).2.acc.2 =
      ∑ x ∈ univ.filter (fun x : Fin n' → Bool => ∀ i ∈ supportOfList n' indE, x i = true),
        evalJetHom n' J ℓ (fun i => bitVal ℤ (decide (i ∈ supportOfList n' indU)))
          (∏ f : Fin eqs'.length,
            formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node x
              (HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt))) := by
  intro m_rows node dDen eqRowTables grpEqLists measCtx
  let vGroups_t := data.varGroups.getD t.val []
  let grpMeas_t := data.groupMeasurementMatrices.getD t.val []
  have hgms (g : Fin r) := hdata.symm ▸
    groupMeasurementMatrices_spec (n_free := n') (A₀ := A₀) (R := R) _ sv ss t g
  have hVG (g : Fin r) : (vGroups_t.getD g.val []).Nodup ∧ (∀ w ∈ vGroups_t.getD g.val [], w < n') ∧
      ∀ v : Fin n', v.val ∈ vGroups_t.getD g.val [] ↔ D.varAssign v t = g :=
    ⟨(href.2.2.1 t g).1, (hgms g).1, fun v => ((href.2.2.1 t g).2.2 v).trans mem_varGroup⟩
  let meas (g : Fin r) (ug : BitString (vGroups_t.getD g.val []).length) :=
    BooleanMeasurements.evalBoolMatrix (grpMeas_t.getD g.val []) (List.ofFn ug)
  let allowed (g : Fin r) := univ.filter fun ug : BitString (vGroups_t.getD g.val []).length =>
    checkRestrictedGroup n' indE (vGroups_t.getD g.val []) (List.ofFn ug) = true
  let factor (g : Fin r) (u : ∀ h : Fin r, BitString (vGroups_t.getD h.val []).length) :=
    evalJetHom n' J ℓ (fun i => bitVal ℤ (decide (i ∈ supportOfList n' indU)))
      (∏ f ∈ univ.filter (fun f : Fin eqs'.length =>
          D.factorAssign (eqScopeIndex n' eqs' f) t = g),
        formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node (localBitsEquiv hVG u)
          (HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt)))
  let fiber := SharedSummaries.fiberContribution meas allowed factor (fun _ hy g => (hy g).choose)
  have hloc : ∀ g x x', (∀ h, meas h (x h) = meas h (x' h)) → x g = x' g →
      factor g x = factor g x' := fun g x x' hm hg =>
    congrArg (evalJetHom n' J ℓ _) (Finset.prod_congr rfl fun f hf =>
      formalEqParityFactor_congr_fiber (k' := k') (ℓ := ℓ) href t
        (fun h => hdata.symm ▸ groupMeasurementMatrices_getD_eq _ sv ss t h) hVG
        (eqScopeIndex n' eqs' f) (listScopeFamily_eqScopeIndex n' eqs' f).symm.subset
        (fun _ hv => eqDesignRows_of_mem D f
          ((listScopeFamily_eqScopeIndex n' eqs' f).symm.subset hv))
        dDen x x' hm ((Finset.mem_filter.mp hf).2.symm ▸ hg))
  have hdg_eq (g : Fin r) : min (2 * n') ((data.varGroups.getD t.val []).getD g.val []).length =
      ((data.varGroups.getD t.val []).getD g.val []).length :=
    Nat.min_eq_right ((href.2.2.1 t g).2.1.trans (Nat.div_le_self _ _))
  -- Fold the per-word measurement step over all decoded words, then reindex by the measurement box.
  rw [MeasurementFold.run_accumulator,
    List.foldl_fixedContext (fun st w => measurementStepBody ⟨⟨⟨r * m_rows, r ^ (2 * Q)⟩, w⟩, st⟩)
      (CommonCountingAccum.toJetTable J ℓ)
      (fun T w => T + fiber fun g => (w.drop (g.val * m_rows)).take m_rows) measCtx,
    CommonCountingAccum.toJetTable_zeroJet, ← List.foldl_map, ← List.sum_eq_foldl, List.map_map,
    List.sum_map_range]
  · refine (sum_radix_eq_sum_piFinset_image meas
      (fun g ug => (BooleanMeasurements.length_evalBoolMatrix _ _).trans (hgms g).2.1)
      (fun g ug z hz => by
        obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hz
        exact abs_le.mp (Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr
          ((BooleanMeasurements.natAbs_evalBoolRow_le_sum row _).trans ((hgms g).2.2 row hrow).2)))
      fiber (fun y hy => by_contra fun h =>
        hy (by simp only [fiber, SharedSummaries.fiberContribution, dite_eq_right h]))).trans ?_
    refine (SharedSummaries.sum_prod_eq_sum_measurement_fibers meas _
      (fun g ug => Finset.mem_image_of_mem _ (Finset.mem_univ ug)) allowed factor hloc
      (fun _ hy g => (hy g).choose) fun y hy g => (hy g).choose_spec).symm.trans ?_
    rw [← sum_piFinset_checkRestrictedGroup_eq hVG indE]
    refine Finset.sum_congr rfl fun u _ => ?_
    simpa only [factor, map_prod] using congrArg (evalJetHom n' J ℓ _)
      (Finset.prod_fiberwise_of_maps_to (fun f _ => Finset.mem_univ _) _)
  · intro acc word _
    dsimp only [measurementStepBody, measCtx, fiber]
    split_ifs with hAll
    · refine ⟨rfl, (CommonCountingAccum.toJetTable_addJet _ _ _ _).trans <| congrArg _ ?_⟩
      choose ys hys using fun g : Fin r => Option.isSome_iff_exists.mp (by
        simpa only [vGroups_t, grpMeas_t, hdg_eq g] using
          (List.all_eq_true.mp hAll) _ (List.mem_map_of_mem (List.mem_range.mpr g.isLt)))
      have hys_spec (g : Fin r) := BooleanMeasurements.search_some Prod.fst Prod.snd _ (hys g)
      let rep (g : Fin r) : BitString (vGroups_t.getD g.val []).length :=
        fun j => (ys g)[j.val]'((hys_spec g).1.symm ▸ j.isLt)
      have hys_ofFn (g : Fin r) : ys g = List.ofFn (rep g) :=
        List.ext_getElem ((hys_spec g).1.trans List.length_ofFn.symm) fun i hi _ =>
          (List.getElem_ofFn (f := rep g) (i := i) _).symm
      have hrep_meas (g : Fin r) : meas g (rep g) = (word.drop (g.val * m_rows)).take m_rows := by
        simpa only [meas, ← hys_ofFn g] using (hys_spec g).2
      have hy : ∀ g, ∃ ug, meas g ug = (word.drop (g.val * m_rows)).take m_rows :=
        fun g => ⟨rep g, hrep_meas g⟩
      rw [CommonCountingAccum.toJetTable_prodJet]
      nth_rw 1 [List.map_map]
      rw [List.prod_map_range, SharedSummaries.fiberContribution, dite_eq_left hy]
      refine Finset.prod_congr rfl fun g _ => ?_
      simp only [Function.comp_apply, CommonCountingAccum.toJetTable_streamGroupJetSum_eq_sum,
        hdg_eq g, allowed, Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ug _ => ?_
      simp only [evalGroupFactorJet, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs with hcond
      · rw [List.getD_map_range _ [] g.isLt,
          toJetTable_prodJet_groupEquationsAt hcan hvars href t g dDen node indU _,
          funext (getD_applyGroupBits_buildBaseAssignment hVG rep (fun g => by
            rw [List.map_map, List.getD_map_range _ [] g.isLt, Function.comp_apply, hdg_eq g,
              hys g, Option.getD_some, hys_ofFn]) g ug)]
        exact hloc g _ _ (fun h => match h, eq_or_ne h g with
          | _, Or.inl rfl => by simp only [Function.update_self]
          | h, Or.inr hhg => by simpa only [Function.update_of_ne hhg] using
              (hrep_meas h).trans (hy h).choose_spec.symm) (by simp only [Function.update_self])
      · exact CommonCountingAccum.toJetTable_zeroJet J ℓ
    · refine ⟨rfl, ?_⟩
      have hy : ¬ ∀ g, ∃ ug, meas g ug = (word.drop (g.val * m_rows)).take m_rows := fun hy =>
        hAll (List.all_eq_true.mpr fun _ hopt => by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hopt
          let gf : Fin r := ⟨g, List.mem_range.mp hg⟩
          rw [hdg_eq gf, Option.isSome_iff_ne_none]
          exact fun hnone => (BooleanMeasurements.search_eq_none_iff_cube Prod.fst Prod.snd _).mp
            hnone (hy gf).choose (hy gf).choose_spec)
      rw [SharedSummaries.fiberContribution, dite_eq_right hy, add_zero]

/-! ### 2. Restricted Subset-Pair Möbius Fold and Exact Node Taylor-Jet Identity -/

/-- At node `t`, the executable restricted subset-pair Möbius fold computes the Taylor jet at
`t + 1` of the cleared parity product of the design's scaled integer replacement rows. -/
private theorem toJetTable_subsetPairFold_eq {n' Q r A₀ R q ℓ k' : ℕ} {τ : ℚ}
    {eqs' : List (List (List ℕ))} {sv ss : List (List ℕ)}
    (hcan : ∀ eq ∈ eqs', IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ eqs', ∀ m ∈ eq, ∀ v ∈ m, v < n')
    {data : ReplacementDesignData}
    (hdata : data = buildReplacementDesignData n' (r ^ (2 * Q)) Q r A₀ R
      (withNeutralScopesList (eqs'.map equationVars) n') sv ss)
    {D : ReplacementDesign (listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n'))
      Q r A₀ R τ}
    (href : data.Refines (withNeutralScopesList (eqs'.map equationVars) n') D) (t : Fin Q) :
    let P_eq : Fin eqs'.length → Finset (Finset (Fin n')) := fun f =>
      HeavyBranchFold.toFinsetEquation n' (eqs'[f.val]'f.isLt)
    let J := q + 1
    let node : ℤ := (t.val : ℤ) + 1
    let dDen : ℤ := (commonDenom Q R : ℤ)
    let subCtx := nodeSubsetStepCtx n' Q r J ℓ k' dDen eqs' data (buildEqRowTables n' eqs' data)
      t.val
    CommonCountingAccum.toJetTable J ℓ
        (SubsetPairFold.run subsetPairStepBody n' q (subCtx, zeroJet J ℓ)).2 =
      CommonCountingAccum.taylorOuterVJet J ℓ node
        (univariateClearedParityProduct univ P_eq dDen k' ℓ
          (designReplacementScaledIntMap D (eqScopeIndex n' eqs'))) := by
  intro P_eq J node dDen subCtx
  -- `G E U` is the measurement-fold jet of the cube restricted by `E`, at the Boolean point `U`.
  let G : Finset (Fin n') → Finset (Fin n') → JetTable J ℓ ℤ := fun E U =>
    ∑ x ∈ univ.filter (fun x : Fin n' → Bool => ∀ i ∈ E, x i = true),
      evalJetHom n' J ℓ (fun i => bitVal ℤ (decide (i ∈ U)))
        (∏ f : Fin eqs'.length, formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node x (P_eq f))
  let mobBody : SubsetPairFold.DecodedPair × JetTable J ℓ ℤ → JetTable J ℓ ℤ := fun p =>
    let term := G (supportOfList n' p.1.indE) (supportOfList n' p.1.indU)
    if p.1.negSign = true then p.2 - term else p.2 + term
  rw [SubsetPairFold.run_eq_foldl_map,
    List.foldl_fixedContext (fun st item => subsetPairStepBody (item, st))
      (CommonCountingAccum.toJetTable J ℓ) (fun T item => mobBody (item, T)) subCtx,
    CommonCountingAccum.toJetTable_zeroJet, ← SubsetPairFold.run_eq_foldl_map mobBody n' q 0,
    SubsetPairFold.run_mobius_eq_sum_restricted_subsets]
  · apply JetTable.ext
    intro j u_col
    let p_formal (x : Fin n' → Bool) : MvPolynomial (Fin n') ℤ :=
      (((∏ f : Fin eqs'.length, formalEqParityFactor dDen k' ℓ (eqDesignRows D f) node x
        (P_eq f)).coeff u_col.val).coeff j.val)
    have hlhs_entry :
        (∑ E ∈ (univ : Finset (Fin n')).powerset.filter (fun E => #E ≤ q),
          ∑ U ∈ E.powerset, (-1 : JetTable J ℓ ℤ) ^ (#E - #U) * G E U) j u_col =
        ∑ E ∈ (univ : Finset (Fin n')).powerset.filter (fun E => #E ≤ q),
          ∑ U ∈ E.powerset, (-1 : ℤ) ^ (#E - #U) *
            ∑ x ∈ univ.filter (fun x : Fin n' → Bool => ∀ i ∈ E, x i = true),
              MvPolynomial.eval (fun i => bitVal ℤ (decide (i ∈ U))) (p_formal x) := by
      simp only [JetTable.sum_apply]
      refine Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun U _ => ?_
      rw [show (-1 : JetTable J ℓ ℤ) ^ (#E - #U) = (((-1 : ℤ) ^ (#E - #U) : ℤ) : JetTable J ℓ ℤ) by
        simp, ← zsmul_eq_mul, JetTable.coe_zsmul, smul_eq_mul]
      simp only [G, JetTable.sum_apply, evalJetHom_apply, p_formal]
    have hp_deg (x : Fin n' → Bool) : (p_formal x).totalDegree ≤ q :=
      (totalDegree_coeff_prod_formalEqParityFactor_le univ dDen k' ℓ (eqDesignRows D) node x P_eq
        u_col.val j.val).trans (Nat.lt_succ_iff.mp j.isLt)
    rw [hlhs_entry, CommonCountingAccum.taylorOuterVJet_apply]
    refine (Eq.symm
      (by convert Cslib.BitString.sum_eval_eq_restricted_subsets q p_formal hp_deg)).trans ?_
    change _ = Polynomial.lcoeff ℤ j.val (Polynomial.taylor node
      (univariateClearedParityCoord univ P_eq dDen k' ℓ
        (designReplacementScaledIntMap D (eqScopeIndex n' eqs')) u_col.val))
    rw [taylor_univariateClearedParityCoord, univariateClearedParityCoord_eq_sum, map_sum]
    refine Finset.sum_congr (by ext; simp) fun x _ => ?_
    dsimp only [p_formal, Polynomial.lcoeff_apply]
    rw [← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom, ← Polynomial.coeff_map,
      Polynomial.map_prod]
    refine congrArg (fun P : Polynomial (Polynomial ℤ) => (P.coeff u_col.val).coeff j.val)
      (Finset.prod_congr rfl fun f _ => ?_)
    rw [map_formalEqParityFactor]
    refine congrArg (parityFactorCleared ℓ _)
      (Finset.sum_congr rfl fun M hM => congrArg (_ * ·) (Finset.prod_congr rfl fun v hvM => ?_))
    have hv_sc : v ∈ listScopeFamily n' (withNeutralScopesList (eqs'.map equationVars) n')
        (eqScopeIndex n' eqs' f) :=
      (listScopeFamily_eqScopeIndex n' eqs' f).symm ▸ Finset.mem_biUnion.mpr ⟨M, hM, hvM⟩
    dsimp only
    rw [Cslib.AffineTaylor.map_eval_self_affineInput,
      designReplacementScaledIntMap_of_mem D _ x hv_sc, eqDesignRows_of_mem D f hv_sc]
    exact congrArg (Polynomial.taylor node) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  · intro acc item _
    refine ⟨rfl, ?_⟩
    unfold subsetPairStepBody
    dsimp only [subCtx, nodeSubsetStepCtx, mobBody]
    rw [CommonCountingAccum.toJetTable_addJet]
    have hm := toJetTable_measurementFold_eq (J := J) (ℓ := ℓ) (k' := k') hcan hvars hdata href t
      item.indE item.indU
    cases item.negSign <;> simp only [Bool.false_eq_true, ↓reduceIte,
      CommonCountingAccum.toJetTable_smulJet, hm, neg_one_smul, sub_eq_add_neg, G, P_eq, node, dDen]

/-- Clearing a nonzero integer denominator `Ω` from the rational Taylor jet of `Ω⁻¹ • H`
recovers the integer Taylor jet of `H`. -/
private theorem zsmul_taylorOuterVJet_map_mul_inv {J ℓ : ℕ} (node Ω : ℤ) (hΩ : Ω ≠ 0)
    (H : Polynomial (Polynomial ℤ)) :
    Ω • CommonCountingAccum.taylorOuterVJet J ℓ (node : ℚ)
        (H.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) *
          Polynomial.C (Polynomial.C ((Ω : ℚ)⁻¹))) =
      JetTable.castRingHom ℚ (CommonCountingAccum.taylorOuterVJet J ℓ node H) := by
  apply JetTable.ext
  intro j u
  simp only [JetTable.coe_zsmul, zsmul_eq_mul, JetTable.castRingHom_apply,
    CommonCountingAccum.taylorOuterVJet_apply, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    Polynomial.coe_mapRingHom]
  rw [show (node : ℚ) = Int.castRingHom ℚ node from rfl, Polynomial.taylor_mul, Polynomial.taylor_C,
    Polynomial.coeff_mul_C, ← Polynomial.map_taylor, Polynomial.coeff_map, Int.coe_castRingHom,
    ← mul_assoc, mul_comm (Ω : ℚ), mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hΩ), mul_one]

end Stage2Exactness

/-! ### 3. Exact Root-Count Recovery (`evalBoundedIncidenceBranch_eq_rootCount`) -/

/-- **Proposition 5.3 exact root-count correctness**
([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §§5.3–5.5, Proposition 5.3,
pp. 37–39): whenever a reduced system `(n', eqs')` passes `checkBranchFeasible N₀_branch`,
`evalBoundedIncidenceBranch (prepareBranchEvalInput (n', eqs'))` equals
`HeavyBranchFold.rootCount n' eqs'`. -/
theorem evalBoundedIncidenceBranch_eq_rootCount {N₀_branch n' : ℕ}
    {eqs' : List (List (List ℕ))}
    (hfeas : checkBranchFeasible N₀_branch (n', eqs') = true) :
    evalBoundedIncidenceBranch (prepareBranchEvalInput (n', eqs')) =
      HeavyBranchFold.rootCount n' eqs' := by
  obtain ⟨_, hcan, hvars, hF⟩ := feasible_of_checkBranchFeasible hfeas
  have href_ex := exists_refines_prepare_of_feasible hfeas
  dsimp only [prepareBranchEvalInput, ParameterCheck.computeScheduleParams] at hF href_ex
  obtain ⟨hQn, hRn, hrn, hA₀n, haux, hshape, D, href, _, hrmeas_le⟩ := href_ex
  let β := ParameterCheck.chooseBeta (Nat.clog 2 n')
    (branchMaxFactorIncidence n' eqs') (branchMaxFactorWidth n' eqs')
  let r := ReplacementParams.numGroups n'
  let Q := ReplacementParams.numNodes n'
  let R := ReplacementParams.rowBound β n'
  let k' := sysMaxDegree eqs'
  let augScopes := withNeutralScopesList (eqs'.map equationVars) n'
  let scheds := BalancedSchedules.constructBalancedSchedules n' augScopes.length Q r
    (branchMaxFactorIncidence n' eqs' + branchMaxFactorWidth n' eqs')
    (scopeIncidencesList n' augScopes)
  let data := buildReplacementDesignData n' (r ^ (2 * Q)) Q r
    (ReplacementParams.intervalStart β n') R augScopes scheds.1 scheds.2
  have hQ_pos : 0 < Q := lt_of_le_of_lt (Nat.zero_le R) hF.rowBound_lt_numNodes
  rw [evalBoundedIncidenceBranch, validBranchEvalParams_prepare_of_feasible hfeas]
  simp only [prepareBranchEvalInput, ParameterCheck.computeScheduleParams, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte,
    Nat.max_eq_right (by omega : 1 ≤ ReplacementParams.numNodes n'), Nat.min_eq_right hQn,
    Nat.min_eq_right hRn, Nat.min_eq_right hrn, Nat.min_eq_right hA₀n, Nat.min_eq_right haux]
    at hshape href hrmeas_le ⊢
  simp only [hshape, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Nat.min_eq_right (hrmeas_le.trans
      ((by omega : n' ≤ eqs'.length * n' + n' + 1).trans (Nat.le_mul_of_pos_left _ (by omega)))),
    href.2.1]
  let ℓ := n' + 1
  let q := (k' * (R - 1)) * (eqs'.length + 2 * n') / Q
  let J := q + 1
  let dDen : ℤ := (commonDenom Q R : ℤ)
  let Ω : ℤ := ((dDen ^ k') ^ (2 * ℓ - 1)) ^ eqs'.length
  let nodes : List ℤ := (List.range Q).map fun (t : ℕ) => ((t : ℤ) + 1)
  let nodeJets : List JetRows := (List.range Q).map fun (t : ℕ) =>
    (SubsetPairFold.run subsetPairStepBody n' q
      (nodeSubsetStepCtx n' Q r J ℓ k' dDen eqs' data (buildEqRowTables n' eqs' data) t,
        zeroJet J ℓ)).2
  change min (2 ^ n') (CommonCountingAccum.recoverOuterJetSumModPowTwo nodes J ℓ Ω nodeJets).toNat =
    HeavyBranchFold.rootCount n' eqs'
  let P_eq (f : Fin eqs'.length) := HeavyBranchFold.toFinsetEquation n' eqs'[f]
  have hk_fin : ∀ f ∈ (univ : Finset (Fin eqs'.length)), ∀ M ∈ P_eq f, #M ≤ k' := fun f _ _ hM =>
    HeavyBranchFold.card_le_of_mem_toFinsetEquation
      (fun _ hm => length_mem_le_sysMaxDegree (List.getElem_mem f.isLt) hm) hM
  have hΩ_eq : Ω = clearedProductDenom dDen k' ℓ #(univ : Finset (Fin eqs'.length)) := by
    simp only [Ω, clearedProductDenom, Finset.card_univ, Fintype.card_fin]
  have hΩ_ne : Ω ≠ 0 := hΩ_eq ▸ clearedProductDenom_ne_zero (commonDenom_intCast_ne_zero Q R) k' ℓ _
  let H_tilde := univariateClearedParityProduct univ P_eq dDen k' ℓ
    (designReplacementScaledIntMap D (eqScopeIndex n' eqs'))
  let P_rat : Polynomial (Polynomial ℚ) :=
    H_tilde.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) *
      Polynomial.C (Polynomial.C ((Ω : ℚ)⁻¹))
  let H_zero (u : Fin ℓ) : ℤ := (H_tilde.coeff u.val).eval 0 / Ω
  have hclear (i : Fin nodes.length) :
      Ω • CommonCountingAccum.taylorOuterVJet J ℓ ((nodes[i.val]'i.isLt : ℤ) : ℚ) P_rat =
        JetTable.castRingHom ℚ (CommonCountingAccum.toJetTable J ℓ
          (nodeJets[i.val]'(by simpa only [nodeJets, nodes, List.length_map] using i.isLt))) := by
    simp only [nodeJets, nodes, List.getElem_map, List.getElem_range]
    rw [toJetTable_subsetPairFold_eq hcan hvars
      rfl href ⟨i.val, by simpa only [nodes, List.length_map, List.length_range] using i.isLt⟩]
    exact zsmul_taylorOuterVJet_map_mul_inv _ Ω hΩ_ne H_tilde
  clear_value scheds data
  have hdeg (u : Fin ℓ) : (P_rat.coeff u.val).natDegree < nodes.length * J := by
    simp only [P_rat, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    have hle2 : (H_tilde.coeff u.val).natDegree ≤ (k' * (R - 1)) * (eqs'.length + 2 * n') := by
      simpa only [H_tilde, univariateClearedParityCoord, Finset.card_univ, Fintype.card_fin, ℓ,
        Nat.add_sub_cancel] using
        natDegree_univariateClearedParityCoord_design_le D (eqScopeIndex n' eqs') univ P_eq hk_fin
          u.isLt
    exact ((Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_map_le])).trans
      hle2).trans_lt (by simpa only [nodes, List.length_map, List.length_range, J, q] using
        Nat.lt_mul_div_succ ((k' * (R - 1)) * (eqs'.length + 2 * n')) hQ_pos)
  have hH0 (u : Fin ℓ) : (P_rat.coeff u.val).eval 0 = (H_zero u : ℚ) := by
    have hdvdΩ : Ω ∣ (H_tilde.coeff u.val).eval 0 := hΩ_eq ▸
      dvd_eval_zero_univariateClearedParityCoord univ P_eq dDen (by omega : 1 ≤ ℓ)
        (designReplacementScaledIntMap D (eqScopeIndex n' eqs')) hk_fin
        (fun x f _ _ _ v _ => eval_zero_designReplacementScaledIntMap D _ x f v) u.val
    simp only [P_rat, Polynomial.coeff_mul_C, Polynomial.coeff_map, Polynomial.coe_mapRingHom,
      Polynomial.eval_mul, Polynomial.eval_C]
    rw [show (0 : ℚ) = Int.castRingHom ℚ 0 from rfl, Polynomial.eval_map_apply, Int.coe_castRingHom]
    nth_rw 1 [← Int.mul_ediv_cancel' hdvdΩ]
    rw [Int.cast_mul, mul_comm (Ω : ℚ), mul_assoc,
      mul_inv_cancel₀ (Int.cast_ne_zero.mpr hΩ_ne), mul_one]
  have hrc_le := HeavyBranchFold.rootCount_le_two_pow n' eqs'
  have hdvd : (2 : ℤ) ^ ℓ ∣ (∑ u : Fin ℓ, H_zero u) - (HeavyBranchFold.rootCount n' eqs' : ℤ) := by
    have hmod := emod_sum_ediv_eval_zero_clearedParityCoord_design_eq_commonZeroCount D
      (eqScopeIndex n' eqs') univ P_eq (Nat.lt_succ_self n') hk_fin
    rw [← hΩ_eq, ← HeavyBranchFold.rootCount_eq_commonZeroCount hcan hvars,
      ← Fin.sum_univ_eq_sum_range] at hmod
    exact Int.modEq_iff_dvd.mp (by
      rw [Int.ModEq, ← show (∑ u : Fin ℓ, H_zero u) % (2 : ℤ) ^ ℓ = _ from hmod, Int.emod_emod])
  rw [CommonCountingAccum.recoverOuterJetSumModPowTwo_eq
      (List.Nodup.map (fun _ _ h => by omega) List.nodup_range) hΩ_ne nodeJets
      (by simp only [nodeJets, List.length_map]) P_rat H_zero hclear hdeg hH0
      (Nat.cast_nonneg _)
      (by exact_mod_cast hrc_le.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self n')))
      hdvd,
    Int.toNat_natCast, Nat.min_eq_right hrc_le]

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
