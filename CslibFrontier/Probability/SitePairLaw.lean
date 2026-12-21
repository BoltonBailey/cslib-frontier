/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.SiteApproximation
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierExpectation
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Joint laws for two supplier sites

A joint law represents the rank of a two-supplier list by the probability that
either coordinate exceeds its threshold. This gives both an expectation formula
for the biased maximum and, by recovering both marginals, a distance formula in the
metric completion of the flags.

## Main definitions

* `IsSitePairLaw` records all the two-supplier rank identities.

## Main results

* `IsSitePairLaw.probability` derives normalization from the threshold identities.
* `IsSitePairLaw.val_eq_integral_max` recovers the value from the upper tails.
* `IsSitePairLaw.dist_siteLimit_sq` identifies squared distance with the second
  moment of the difference.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

open SupplierValue

universe u

variable {K : Type u} [Field K] {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- Two full lines in the one-dimensional target of the perfect pairing. -/
abbrev pairLines (K : Type*) [Field K] : Unit ⊕ Unit → Submodule K (Unit → K) :=
  Sum.elim (fun _ => ⊤) (fun _ => ⊤)

/-- The first and second labels in the two-supplier list. -/
abbrev pairLabels (j k : Y × ℝ) : Unit ⊕ Unit → Y × ℝ :=
  Sum.elim (fun _ => j) (fun _ => k)

/-- In a realization of the pair law, the mass where either coordinate exceeds its threshold
is the rank of the two corresponding suppliers. -/
@[expose] def IsSitePairLaw (y z : Y) (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ a b : ℝ, V.rank (pairLines K) (pairLabels (y, -a) (z, -b)) =
    μ.real {x | a < x.1 ∨ b < x.2}

/-- The two lines span a one-dimensional space, so the mass of the joint law is one.
At large negative thresholds the right derivative is bounded by a secant slope
that tends to zero. -/
theorem IsSitePairLaw.probability {y z : Y} {ν : Measure (ℝ × ℝ)}
    (hν : V.IsSitePairLaw y z ν) : IsProbabilityMeasure ν := by
  let A := pairLines K
  let lab := pairLabels (y, 0) (z, 0)
  let f := V.rootVal A lab
  let E (t : ℝ) := {p : ℝ × ℝ | -t < p.1 ∨ -t < p.2}
  have hA : ⨆ i, A i = ⊤ := eq_top_iff.mpr (le_iSup_of_le (Sum.inl ()) le_rfl)
  have hder : Tendsto (fun t : ℝ => derivWithin f (Ioi (-t)) (-t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ => (f 0 - V.val A lab) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun t => V.rightDeriv_rootVal_nonneg A lab (-t)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    refine ((V.convexOn_rootVal A lab).rightDeriv_le_slope_of_mem_interior
      (by simp) (mem_univ _) (neg_neg_of_pos ht)).trans ?_
    rw [slope_def_field, zero_sub, neg_neg]
    have hle : V.val A lab ≤ f (-t) := V.val_le_add A lab _ _ hA
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle _) ht.le
  have hr : Tendsto (fun t => ν.real (E t)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hder
    rw [sub_zero] at h
    refine h.congr fun t => ?_
    have hl : lower lab (-t) = pairLabels (y, - -t) (z, - -t) := by
      funext i
      cases i <;> simp [lower, lab, pairLabels]
    have hrank : ν.real (E t) = V.rank A (lower lab (-t)) := by
      rw [hl]
      exact (hν _ _).symm
    rw [hrank, V.rank_lower, Module.finrank_pi_fintype]
    simp [f]
  have hm : Monotone E := by
    intro a b hab p hp
    exact hp.imp (lt_of_le_of_lt (neg_le_neg hab)) (lt_of_le_of_lt (neg_le_neg hab))
  have hu : ⋃ t, E t = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.mpr ⟨1 - p.1, Or.inl ?_⟩
    linarith
  have hmass : Tendsto (ν ∘ E) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_ofReal hr)
    rw [ENNReal.ofReal_one] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (lt_mem_nhds zero_lt_one)] with t ht
    exact ENNReal.ofReal_toReal ((ENNReal.toReal_pos_iff.mp ht).2.ne)
  have h := tendsto_measure_iUnion_atTop (μ := ν) hm
  rw [hu] at h
  exact ⟨tendsto_nhds_unique h hmass⟩

variable {V} in
/-- In the pair law, the value of the biased two-line list is the expectation of the maximum
of its biased coordinates. -/
theorem IsSitePairLaw.val_eq_integral_max {y z : Y} {ν : Measure (ℝ × ℝ)}
    (hν : V.IsSitePairLaw y z ν)
    (b : ℝ)
    (hhi : Tendsto (fun s => V.rootVal (pairLines K) (pairLabels (y, b) (z, 0)) s - s)
      atTop (𝓝 0))
    (hlo : Tendsto (V.rootVal (pairLines K) (pairLabels (y, b) (z, 0))) atBot
      (𝓝 (V.val (pairLines K) (pairLabels (y, b) (z, 0))))) :
    V.val (pairLines K) (pairLabels (y, b) (z, 0)) = ∫ x, max (x.1 + b) x.2 ∂ν := by
  let := hν.probability V
  refine (V.integrable_and_val_eq_integral_of_rank_tail _ _
    (μ := ν) (f := fun x : ℝ × ℝ => max (x.1 + b) x.2) (by fun_prop) ?_ hhi hlo).2
  intro s
  have he : lower (pairLabels (y, b) (z, 0)) s = pairLabels (y, -(s - b)) (z, -s) := by
    funext i
    cases i <;> simp [pairLabels, lower, neg_sub]
  rw [he, hν (s - b) s]
  congr 1
  ext x
  simp [lt_max_iff, sub_lt_iff_lt_add]

open UniformSpace Cslib.Order

variable {y z : Y} {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
variable (hν : V.IsSitePairLaw y z ν)

include hν in
private theorem IsSitePairLaw.marginals :
    (∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = (ν.map Prod.fst).real (Ioi t)) ∧
    (∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = (ν.map Prod.snd).real (Ioi t)) := by
  let X (a : ℝ) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi a
  let Z (b : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi b
  let d (u : Y) (a : ℝ) := V.toDimCalculus.dim (PPExpr.atom (u, -a))
  have bounds (a b : ℝ) :
      d y a ≤ ν.real (X a ∪ Z b) ∧ d z b ≤ ν.real (X a ∪ Z b) ∧
      ν.real (X a ∪ Z b) ≤ d y a + d z b := by
    change _ ≤ ν.real {p | a < p.1 ∨ b < p.2} ∧ _ ≤ ν.real {p | a < p.1 ∨ b < p.2} ∧
      ν.real {p | a < p.1 ∨ b < p.2} ≤ _
    rw [← hν, ← V.dim_add_atom_atom]
    refine ⟨V.toDimCalculus.dim_mono ?_, V.toDimCalculus.dim_mono ?_, ?_⟩
    · intro N _ _ S
      rw [PPExpr.eval_add]
      exact le_sup_left
    · intro N _ _ S
      rw [PPExpr.eval_add]
      exact le_sup_right
    · exact (le_add_of_nonneg_right (V.toDimCalculus.dim_nonneg _)).trans_eq
        (V.toDimCalculus.dim_add_add_dim_inf _ _)
  -- Either single tail is within the joint tail at (n,n) of its atom dimension.
  let tail (n : ℕ) := X n ∪ Z n
  have hlim : Tendsto (fun n => ν.real (tail n)) atTop (𝓝 0) := by
    have hempty : ⋂ n, tail n = ∅ := by
      refine eq_empty_of_forall_notMem fun p hp => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (max p.1 p.2)
      exact (not_lt_of_ge hn.le) (lt_max_iff.mpr (mem_iInter.mp hp n))
    have ht := tendsto_measure_iInter_atTop (μ := ν) (s := tail)
      (fun n => ((measurable_fst measurableSet_Ioi).union
        (measurable_snd measurableSet_Ioi)).nullMeasurableSet)
      (fun _ _ h => union_subset_union (preimage_mono (Ioi_subset_Ioi (Nat.cast_le.mpr h)))
        (preimage_mono (Ioi_subset_Ioi (Nat.cast_le.mpr h)))) ⟨0, measure_ne_top _ _⟩
    rw [hempty, measure_empty] at ht
    exact (ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)).mpr ht
  have marginal (r : ℝ) (A : Set (ℝ × ℝ))
      (h : ∀ n, ∃ B, B ⊆ tail n ∧ r ≤ ν.real (A ∪ B) ∧
        ν.real (A ∪ B) ≤ r + ν.real (tail n)) : r = ν.real A := by
    rw [← sub_eq_zero, ← abs_eq_zero]
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => ?_)
      (abs_nonneg _)
    obtain ⟨B, hb, hr, hu⟩ := h n
    rw [abs_le]
    have ha : ν.real A ≤ ν.real (A ∪ B) := measureReal_mono subset_union_left
    constructor <;> linarith [measureReal_mono (μ := ν) hb, measureReal_union_le (μ := ν) A B]
  constructor
  · intro t
    rw [map_measureReal_apply measurable_fst measurableSet_Ioi]
    exact marginal (d y t) (X t) fun n => ⟨Z n, subset_union_right, (bounds t n).1,
      (bounds t n).2.2.trans (add_le_add_right (bounds n n).2.1 _)⟩
  · intro t
    rw [map_measureReal_apply measurable_snd measurableSet_Ioi]
    refine marginal (d z t) (Z t) fun n => ⟨X n, subset_union_left, ?_⟩
    rw [union_comm, add_comm]
    exact ⟨(bounds n t).2.1, (bounds n t).2.2.trans (add_le_add_left (bounds n n).1 _)⟩

section

variable (hx : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = (ν.map Prod.fst).real (Ioi t))
variable (hz : ∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = (ν.map Prod.snd).real (Ioi t))

include hν hx hz

/-- The pairing on two finite site grids is the mixed moment of their rounded coordinates. -/
private theorem IsSitePairLaw.pairing_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).pairing (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, gridValue a m x.1 * gridValue b n x.2 ∂ν := by
  simp only [map_measureReal_apply measurable_fst measurableSet_Ioi] at hx
  simp only [map_measureReal_apply measurable_snd measurableSet_Ioi] at hz
  refine V.pairing_siteFlag_eq_integral_of_joint (μ := ν) measurable_fst measurable_snd
    ha hb m n ⟨a, ha⟩ ⟨b, hb⟩ (fun _ _ => hx _) (fun _ _ => hz _) ?_
  intro k l hk hl
  rw [V.pairDim_siteFlag_eq_dim_inf y z ha hb hk hl]
  have h := V.toDimCalculus.dim_add_add_dim_inf
    (PPExpr.atom (y, -a (k + 1))) (PPExpr.atom (z, -b (l + 1)))
  rw [V.dim_add_atom_atom, hν (a (k + 1)) (b (l + 1)), hx, hz] at h
  have hu := measureReal_union_add_inter (μ := ν)
    (s := Prod.fst ⁻¹' Ioi (a (k + 1))) (measurable_snd measurableSet_Ioi :
      MeasurableSet (Prod.snd ⁻¹' Ioi (b (l + 1))))
  exact add_left_cancel (h.trans hu.symm)

/-- The squared distance on a finite pair of site grids is the second moment of the
difference between the rounded coordinates. -/
private theorem IsSitePairLaw.sqDist_eq_integral {a b : ℕ → ℝ} (ha : Monotone a) (hb : Monotone b)
    (m n : ℕ) :
    (siteFlag y a m ⟨a, ha⟩).sqDist (siteFlag z b n ⟨b, hb⟩) V.toDimCalculus =
      ∫ x, (gridValue a m x.1 - gridValue b n x.2) ^ 2 ∂ν := by
  let f := gridValue a m
  let g := gridValue b n
  have hf : MemLp f 2 (ν.map Prod.fst) :=
    memLp_gridSample (ν.map Prod.fst) (p := 2) id measurable_id a a m
  have hg : MemLp g 2 (ν.map Prod.snd) :=
    memLp_gridSample (ν.map Prod.snd) (p := 2) id measurable_id b b n
  rw [Flag.sqDist, V.pairing_siteFlag_eq_integral y _ hx ha ha m m,
    V.pairing_siteFlag_eq_integral z _ hz hb hb n n, hν.pairing_eq_integral V hx hz ha hb]
  change (∫ x, (f * f) x ∂ν.map Prod.fst) + (∫ x, (g * g) x ∂ν.map Prod.snd) -
    2 * (∫ p, f p.1 * g p.2 ∂ν) = _
  rw [integral_map measurable_fst.aemeasurable (hf.integrable_mul hf).aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable (hg.integrable_mul hg).aestronglyMeasurable]
  exact (integral_sq_sub_eq (hf.comp_of_map measurable_fst.aemeasurable)
    (hg.comp_of_map measurable_snd.aemeasurable)).symm

end

variable {V} in
omit [IsProbabilityMeasure ν] in
include hν in
/-- In the metric completion the squared distance is the second moment of the unrounded
coordinate difference. Finite second moments of the two marginals suffice. -/
theorem IsSitePairLaw.dist_siteLimit_sq (hx₂ : MemLp Prod.fst 2 ν) (hz₂ : MemLp Prod.snd 2 ν) :
    dist (V.siteLimit y) (V.siteLimit z) ^ 2 = ∫ x, (x.1 - x.2) ^ 2 ∂ν := by
  let := hν.probability V
  obtain ⟨hx, hz⟩ := hν.marginals V
  have hxlim : Tendsto (V.siteApprox y) atTop (𝓝 (V.siteLimit y)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit y _ hx
    exact (memLp_map_measure_iff (by fun_prop) measurable_fst.aemeasurable).2 hx₂
  have hzlim : Tendsto (V.siteApprox z) atTop (𝓝 (V.siteLimit z)) := by
    apply tendsto_nhds_limUnder
    apply V.exists_siteFlag_limit z _ hz
    exact (memLp_map_measure_iff (by fun_prop) measurable_snd.aemeasurable).2 hz₂
  have hlim := tendsto_integral_sq_gridValue_sub hx₂ hz₂
  apply tendsto_nhds_unique ((hxlim.dist hzlim).pow 2)
  rw [← prod_atTop_atTop_eq] at hlim
  refine (hlim.comp (tendsto_id.prodMk tendsto_id)).congr fun n => ?_
  rw [siteApprox, siteApprox, Completion.dist_eq, FlagSpace.dist_def,
    Real.sq_sqrt (Flag.sqDist_nonneg _ _)]
  exact (hν.sqDist_eq_integral V hx hz (monotone_siteMesh n) (monotone_siteMesh n) _ _).symm

end Cslib.SubspaceExpr.AdditiveSupplierValue
