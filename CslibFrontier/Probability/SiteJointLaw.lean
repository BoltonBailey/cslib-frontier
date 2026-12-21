/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SitePairLaw
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Joint realization of the two-site threshold ranks

For a finite set of biases the two flag grids give a probability measure on pairs of decreasing
Boolean functions of the threshold. On that compact space the threshold events are clopen.
Compactness of its probability measures therefore gives a single law realizing every bias.
Taking the supremum of the accepted rational thresholds gives two real coordinates, since the
prescribed real marginals put zero mass at infinity. This constructs the pair law used in
[OpenAI2026HamiltonianPermanent, Section 10.2], including when a marginal has atoms.

## Main results

* `Cslib.SubspaceExpr.AdditiveSupplierValue.exists_sitePairLaw` realizes the two
  marginals and all threshold ranks by a single probability measure on the plane.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

section

open Set MeasureTheory Filter Topology Finset

namespace Cslib.SubspaceExpr.AdditiveSupplierValue
namespace SiteCut

private abbrev Cut := {f : ℝ → Bool // Antitone f}

local instance : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
local instance : CompactSpace Cut := isCompact_iff_compactSpace.mp isClosed_antitone.isCompact

private abbrev Pair := Cut × Cut
local instance : MeasurableSpace Pair := borel _
local instance : BorelSpace Pair := ⟨rfl⟩

private def left (a : ℝ) : Set Pair := {p | p.1.val a = true}
private def right (a : ℝ) : Set Pair := {p | p.2.val a = true}

private theorem clopen_left (a : ℝ) : IsClopen (left a) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply a).comp (continuous_subtypeVal.comp continuous_fst))

private theorem clopen_right (a : ℝ) : IsClopen (right a) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply a).comp (continuous_subtypeVal.comp continuous_snd))

private theorem continuous_mass {S : Set Pair} (h : IsClopen S) :
    Continuous (fun μ : ProbabilityMeasure Pair => (μ : Measure Pair).real S) := by
  classical
  let g := BoundedContinuousFunction.indicator S h
  have hi (ν : ProbabilityMeasure Pair) :
      (∫ p, g p ∂(ν : Measure Pair)) = (ν : Measure Pair).real S := by
    change (∫ p, S.indicator (fun _ => (1 : ℝ)) p ∂(ν : Measure Pair)) = _
    rw [integral_indicator_const _ h.isClosed.measurableSet, smul_eq_mul, mul_one]
  simpa only [hi] using ProbabilityMeasure.continuous_integral g

universe u

variable {K : Type u} {Y : Type*} [Field K] [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue.{u, 0} K C)
variable (y z : Y)

private def Fits (S : Finset ℝ) (ν : ProbabilityMeasure Pair) : Prop :=
  (∀ a ∈ S, (ν : Measure Pair).real (left a) = V.toDimCalculus.dim (PPExpr.atom (y, -a))) ∧
  (∀ b ∈ S, (ν : Measure Pair).real (right b) = V.toDimCalculus.dim (PPExpr.atom (z, -b))) ∧
  ∀ a ∈ S, ∀ b ∈ S, (ν : Measure Pair).real (left a ∪ right b) =
    V.rank (pairLines K) (pairLabels (y, -a) (z, -b))

private theorem isClosed_fits (S : Finset ℝ) :
    IsClosed {ν : ProbabilityMeasure Pair | Fits V y z S ν} := by
  unfold Fits
  simp only [ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun a => isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq (continuous_mass (clopen_left a)) continuous_const
  refine IsClosed.inter (isClosed_iInter fun b => isClosed_iInter fun _ => ?_) ?_
  · exact isClosed_eq (continuous_mass (clopen_right b)) continuous_const
  refine isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_mass ((clopen_left a).union (clopen_right b))) continuous_const

private noncomputable def weightedDirac {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → Pair) :
    Measure Pair := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (p i)

private theorem weightedDirac_apply {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → Pair)
    (hw : ∀ i, 0 ≤ w i) {S : Set Pair} (hS : MeasurableSet S) [DecidablePred fun i => p i ∈ S] :
    weightedDirac w p S = ENNReal.ofReal (∑ i ∈ univ.filter (fun i => p i ∈ S), w i) := by
  classical
  rw [weightedDirac, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i),
    sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i ∈ S <;> simp [Measure.dirac_apply' _ hS, hi]

private theorem weightedDirac_real {ι : Type} [Fintype ι] (w : ι → ℝ) (p : ι → Pair)
    (hw : ∀ i, 0 ≤ w i) {S : Set Pair} (hS : MeasurableSet S) [DecidablePred fun i => p i ∈ S] :
    (weightedDirac w p).real S = ∑ i ∈ univ.filter (fun i => p i ∈ S), w i := by
  rw [Measure.real, weightedDirac_apply w p hw hS,
    ENNReal.toReal_ofReal (sum_nonneg fun i _ => hw i)]

private noncomputable def gridCutAt (a : ℕ → ℝ) (i : ℕ) : Cut :=
  ⟨fun t => decide (0 < i ∧ t ≤ a i), fun s t hst => by
    by_cases h : 0 < i ∧ t ≤ a i
    · simp [h, hst.trans h.2]
    · simp [h]⟩

private theorem grid_fits {n : ℕ} (a : ℕ → ℝ) (ha : Monotone a)
    (hs : StrictMono (fun i : Fin n => a (i + 1))) :
    ∃ ν, Fits V y z (univ.image (fun i : Fin n => a (i + 1))) ν := by
  classical
  let F := siteFlag (K := K) y a n ⟨a, ha⟩
  let G := siteFlag (K := K) z a n ⟨a, ha⟩
  let w := fun p : Fin F.n × Fin G.n => F.pairMass G V.toDimCalculus p.1 p.2
  let p := fun i : Fin F.n × Fin G.n => (gridCutAt a i.1, gridCutAt a i.2)
  have hw (i) : 0 ≤ w i := F.pairMass_nonneg G V.toDimCalculus i.1 i.2
  have htot : ∑ i, w i = 1 := by
    rw [show ∑ i, w i = F.gridDim G V.toDimCalculus univ from
      Flag.sum_pairMass_of_isUpperSet _ (by rw [coe_univ]; exact isUpperSet_univ)]
    exact (V.toDimCalculus.dim_eq_of_eval_eq fun M _ _ sub => by
      rw [Flag.eval_gridExpr_univ, PPExpr.eval_top]).trans V.dim_top
  let μ := weightedDirac w p
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [weightedDirac_apply w p hw MeasurableSet.univ]
    simp [htot]⟩
  refine ⟨⟨μ, hprob⟩, ?_⟩
  have hcut (i : Fin n) (j : Fin (n + 1)) :
      (gridCutAt a j).val (a (i + 1)) = true ↔ (i : ℕ) + 1 ≤ j := by
    simp only [gridCutAt, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, hij⟩
      let k : Fin n := ⟨(j : ℕ) - 1, by omega⟩
      have he : (k : ℕ) + 1 = j := by dsimp [k]; omega
      have hle : i ≤ k := hs.le_iff_le.mp (by simpa only [he] using hij)
      change (i : ℕ) ≤ k at hle
      omega
    · intro hij
      exact ⟨by omega, ha hij⟩
  have hlmem (i : Fin n) (q : Fin F.n × Fin G.n) :
      p q ∈ left (a (i + 1)) ↔ (i : ℕ) + 1 ≤ q.1 := hcut i q.1
  have hrmem (i : Fin n) (q : Fin F.n × Fin G.n) :
      p q ∈ right (a (i + 1)) ↔ (i : ℕ) + 1 ≤ q.2 := hcut i q.2
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    change μ.real _ = _
    rw [weightedDirac_real w p hw (clopen_left _).isClosed.measurableSet]
    rw [filter_congr (fun q _ => hlmem i q)]
    dsimp only [w]
    rw [Flag.sum_pairMass_of_isUpperSet _ (Flag.isUpperSet_rows (i + 1))]
    exact (V.toDimCalculus.dim_eq_of_eval_eq fun M _ _ sub =>
      Flag.eval_gridExpr_rows (F := F) (G := G) (i + 1) sub).trans (V.dim_siteFlag_thr y ha i.isLt)
  · intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    change μ.real _ = _
    rw [weightedDirac_real w p hw (clopen_right _).isClosed.measurableSet]
    rw [filter_congr (fun q _ => hrmem i q)]
    dsimp only [w]
    rw [Flag.sum_pairMass_of_isUpperSet _ (Flag.isUpperSet_cols (i + 1))]
    exact (V.toDimCalculus.dim_eq_of_eval_eq fun M _ _ sub =>
      Flag.eval_gridExpr_cols (F := F) (G := G) (i + 1) sub).trans (V.dim_siteFlag_thr z ha i.isLt)
  · intro t ht u hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    obtain ⟨j, _, rfl⟩ := mem_image.mp hu
    change μ.real _ = _
    rw [weightedDirac_real w p hw ((clopen_left _).union (clopen_right _)).isClosed.measurableSet]
    rw [filter_congr (fun q _ => (Set.mem_union _ _ _).trans ((hlmem i q).or (hrmem j q)))]
    exact V.sum_pairMass_either_site y z ha ha (u := ⟨a, ha⟩) (v := ⟨a, ha⟩) i.isLt j.isLt

private theorem exists_fits_all :
    ∃ ν, ∀ S : Finset ℝ, Fits V y z S ν := by
  classical
  have hfin (S : Finset ℝ) : ∃ ν, Fits V y z S ν := by
    let U := insert 0 S
    have hU : U.Nonempty := insert_nonempty _ _
    let n := U.card
    have hn : 0 < n := card_pos.mpr hU
    let e := U.orderEmbOfFin rfl
    let idx := fun k : ℕ => (⟨min (k - 1) (n - 1), by omega⟩ : Fin n)
    let a := fun k => e (idx k)
    have ha : Monotone a := fun i j hij =>
      e.monotone (show min (i - 1) (n - 1) ≤ min (j - 1) (n - 1) by omega)
    have he (i : Fin n) : idx (i + 1) = i := Fin.ext (by dsimp [idx]; omega)
    have hs : StrictMono (fun i : Fin n => a (i + 1)) := by
      simpa only [a, he] using e.strictMono
    obtain ⟨ν, hν⟩ := grid_fits V y z a ha hs
    have hsub : S ⊆ univ.image (fun i : Fin n => a (i + 1)) := by
      intro t ht
      let j := (U.orderIsoOfFin rfl).symm ⟨t, mem_insert_of_mem ht⟩
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      simp only [a, he, e, ← coe_orderIsoOfFin_apply, j, OrderIso.apply_symm_apply]
    exact ⟨ν, fun a ha => hν.1 a (hsub ha), fun b hb => hν.2.1 b (hsub hb),
      fun a ha b hb => hν.2.2 a (hsub ha) b (hsub hb)⟩
  have h := CompactSpace.iInter_nonempty (isClosed_fits V y z) (fun I => by
    obtain ⟨ν, hν⟩ := hfin (I.biUnion id)
    refine ⟨ν, mem_iInter.mpr fun S => mem_iInter.mpr fun hS => ?_⟩
    have hs : S ⊆ I.biUnion id := subset_biUnion_of_mem id hS
    exact ⟨fun a ha => hν.1 a (hs ha), fun b hb => hν.2.1 b (hs hb),
      fun a ha b hb => hν.2.2 a (hs ha) b (hs hb)⟩)
  exact h.imp fun _ hν => mem_iInter.mp hν

private theorem realize_cut {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (A : ℝ → Set Ω) (ha : Antitone A)
    (hm : ∀ t, MeasurableSet (A t)) (hlaw : ∀ t, μ (A t) = ρ (Ioi t)) :
    ∃ f : Ω → ℝ, Measurable f ∧ μ.map f = ρ ∧ ∀ a : ℝ, f ⁻¹' Ioi a =ᵐ[μ] A a := by
  classical
  let X := fun ω : Ω => ⨆ q : ℚ, if ω ∈ A q then ((q : ℝ) : EReal) else ⊥
  have hX : Measurable X := Measurable.iSup (fun q =>
    Measurable.ite (hm (q : ℝ)) measurable_const measurable_const)
  let emb := fun x : ℝ => (x : EReal)
  have hemb : MeasurableEmbedding emb := EReal.measurableEmbedding_coe
  have hun (a : EReal) : X ⁻¹' Ioi a = ⋃ q : {q : ℚ // a < ((q : ℝ) : EReal)}, A q := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, X, lt_iSup_iff, mem_iUnion, Subtype.exists]
    apply exists_congr
    intro q
    by_cases h : ω ∈ A q <;> simp [h]
  have htail (a : EReal) : μ (X ⁻¹' Ioi a) = ρ (emb ⁻¹' Ioi a) := by
    let I := {q : ℚ // a < ((q : ℝ) : EReal)}
    have hdir {β : Type} (B : ℝ → Set β) (hB : Antitone B) :
        Directed (· ⊆ ·) (fun q : I => B q) := by
      apply Antitone.directed_le
      exact fun i j h => hB (Rat.cast_le.mpr (show i.val ≤ j.val from h))
    have hreal : emb ⁻¹' Ioi a = ⋃ q : I, Ioi (q : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, mem_iUnion, emb]
      constructor
      · intro h
        obtain ⟨q, h₁, h₂⟩ := EReal.exists_rat_btwn_of_lt h
        exact ⟨⟨q, by exact_mod_cast h₁⟩, by exact_mod_cast h₂⟩
      · rintro ⟨q, h₂⟩
        exact q.property.trans (by exact_mod_cast h₂)
    rw [hun a, hreal, (hdir A ha).measure_iUnion,
      (hdir Ioi (fun _ _ h => Ioi_subset_Ioi h)).measure_iUnion]
    simp only [hlaw]
  have hmap : μ.map X = ρ.map emb := by
    apply Measure.ext_of_Iic
    intro a
    simp only [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      Measure.map_apply hX measurableSet_Ioi, hemb.map_apply, htail]
  let f := fun ω => (X ω).toReal
  have hf : Measurable f := measurable_ereal_toReal.comp hX
  have hfinite : emb ∘ f =ᵐ[μ] X := by
    apply ae_of_ae_map hX.aemeasurable (p := fun x => emb x.toReal = x)
    rw [hmap, hemb.ae_map_iff]
    exact .of_forall fun x => by simp [emb]
  have hpush : μ.map f = ρ := by
    apply hemb.map_injective
    rw [Measure.map_map hemb.measurable hf, Measure.map_congr hfinite, hmap]
  refine ⟨f, hf, hpush, fun a => ?_⟩
  have hmid : f ⁻¹' Ioi a =ᵐ[μ] X ⁻¹' Ioi (a : EReal) := by
    simpa [emb, preimage_comp] using hfinite.preimage (Ioi (a : EReal))
  apply hmid.trans
  apply ae_eq_of_subset_of_measure_ge
  · rw [hun]
    exact iUnion_subset fun q => ha (by exact_mod_cast q.property.le)
  · rw [hlaw, htail]
    exact measure_mono fun _ h => EReal.coe_lt_coe_iff.mpr h
  · exact (hX measurableSet_Ioi).nullMeasurableSet
  · finiteness

open SupplierValue in
private theorem probability_of_tail (ρ : Measure ℝ)
    (hy : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = ρ.real (Ioi t)) :
    IsProbabilityMeasure ρ := by
  -- Duplicating the site gives a diagonal pair law, whose total mass is already known.
  let diag := fun x : ℝ => (x, x)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  have law : V.IsSitePairLaw y y (ρ.map diag) := by
    intro a b
    change _ = (ρ.map diag).real (Prod.fst ⁻¹' Ioi a ∪ Prod.snd ⁻¹' Ioi b)
    rw [map_measureReal_apply hd ((measurable_fst measurableSet_Ioi).union
      (measurable_snd measurableSet_Ioi))]
    have lower (a b : ℝ) (hab : a ≤ b) :
        V.rank (pairLines K) (pairLabels (y, -a) (y, -b)) = ρ.real (Ioi a) := by
      rw [← hy, V.dim_atom]
      exact V.rank_add_lower (fun _ : Unit => ⊤) (fun _ => (y, -b)) (fun _ => (y, -a))
        (fun _ => ⟨rfl, neg_le_neg hab⟩)
    change _ = ρ.real (Ioi a ∪ Ioi b)
    rcases le_total a b with h | h
    · rw [Set.union_eq_self_of_subset_right (Ioi_subset_Ioi h), lower a b h]
    · rw [Set.union_eq_self_of_subset_left (Ioi_subset_Ioi h), ← lower b a h]
      exact V.rank_congr _ _ _ _ fun ℓ => by simp only [pairLines, pairLabels,
        labSum_sumElim, sup_comm]
  exact (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mp (law.probability V)

/-- There exists a joint law on the real plane realizing all two-site threshold ranks and
both prescribed real marginals. This includes atomic marginals at the cone tip. -/
public theorem _root_.Cslib.SubspaceExpr.AdditiveSupplierValue.exists_sitePairLaw (ρ σ : Measure ℝ)
    (hy : ∀ t, V.toDimCalculus.dim (PPExpr.atom (y, -t)) = ρ.real (Ioi t))
    (hz : ∀ t, V.toDimCalculus.dim (PPExpr.atom (z, -t)) = σ.real (Ioi t)) :
    ∃ ν : Measure (ℝ × ℝ), IsProbabilityMeasure ν ∧ ν.map Prod.fst = ρ ∧ ν.map Prod.snd = σ ∧
      V.IsSitePairLaw y z ν := by
  classical
  let := probability_of_tail V y ρ hy
  let := probability_of_tail V z σ hz
  obtain ⟨μ, hμ⟩ := exists_fits_all V y z
  have hleft (a : ℝ) : (μ : Measure Pair) (left a) = ρ (Ioi a) :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (((hμ {a}).1 a (by simp)).trans (hy a))
  have hright (a : ℝ) : (μ : Measure Pair) (right a) = σ (Ioi a) :=
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (((hμ {a}).2.1 a (by simp)).trans (hz a))
  have hanti (p : Cut) {a b : ℝ} (h : a ≤ b) (hb : p.val b = true) : p.val a = true := by
    have he := p.property h
    rw [hb] at he
    exact top_unique he
  obtain ⟨f, hf, hfρ, hfc⟩ := realize_cut (μ : Measure Pair) ρ left
    (fun _ _ h p hp => hanti p.1 h hp) (fun a => (clopen_left a).isClosed.measurableSet) hleft
  obtain ⟨g, hg, hgσ, hgc⟩ := realize_cut (μ : Measure Pair) σ right
    (fun _ _ h p hp => hanti p.2 h hp) (fun a => (clopen_right a).isClosed.measurableSet) hright
  let pair := fun p => (f p, g p)
  have hm : Measurable pair := hf.prodMk hg
  refine ⟨(μ : Measure Pair).map pair, (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2
    inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]; exact hfρ
  · rw [Measure.map_map measurable_snd hm]; exact hgσ
  intro a b
  have h := (hμ {a, b}).2.2 a (by simp) b (by simp)
  rw [← h]
  change _ = (Measure.map pair (μ : Measure Pair)).real (Prod.fst ⁻¹' Ioi a ∪ Prod.snd ⁻¹' Ioi b)
  rw [map_measureReal_apply hm ((measurable_fst measurableSet_Ioi).union
    (measurable_snd measurableSet_Ioi))]
  exact congrArg ENNReal.toReal (measure_congr ((hfc a).union (hgc b))).symm

end SiteCut
end Cslib.SubspaceExpr.AdditiveSupplierValue

end
