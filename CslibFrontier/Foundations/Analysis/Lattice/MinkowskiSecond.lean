/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Minkowski's Second Theorem on Successive Minima

This file proves Minkowski's second theorem for a full `ℤ`-lattice `L` in a finite-dimensional
real normed space `E` and any definite seminorm `p : Seminorm ℝ E`, together with its
specialization to `ZLattice.successiveMinimum`.

## Main results

* `Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd`: Blichfeldt's packing
  bound in `ℝ≥0∞` for a measurable set with pairwise disjoint lattice translates.
* `Cslib.ForMathlib.Seminorm.successiveMinimum`: the `k`-th successive minimum of a lattice `L`
  with respect to a seminorm `p`.
* `Cslib.ForMathlib.Seminorm.measure_closedBall_zero_eq_ball`: equality of Haar measures of
  unit closed and open seminorm balls.
* `Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le`: Minkowski's second theorem for a
  definite seminorm `p`.
* `Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le`: specialization to
  `Metric.closedBall 0 1` and `ZLattice.successiveMinimum`.
-/

open MeasureTheory MeasureTheory.Measure Bornology Metric Set Filter
open scoped Topology ENNReal Pointwise

section Centroid

private lemma centroid_mem_interior_of_convex_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {A : Set E} (hconv : Convex ℝ A)
    (hbdd : IsBounded A) (hpos : 0 < μ A) :
    (μ.real A)⁻¹ • ∫ x in A, x ∂μ ∈ interior A := by
  have hfin : μ A ≠ ∞ := hbdd.measure_lt_top.ne
  have hreal_pos : 0 < μ.real A := ENNReal.toReal_pos hpos.ne' hfin
  have hspan : affineSpan ℝ A = ⊤ := by
    by_contra hne
    have hzero : μ A ≤ 0 := (measure_mono (subset_affineSpan ℝ A)).trans
      (Measure.addHaar_affineSubspace μ _ hne).le
    exact hpos.not_ge hzero
  have hint_pos : 0 < μ (interior A) := by
    have hcl : μ A ≤ μ (interior A) := calc
      μ A ≤ μ (closure A) := measure_mono subset_closure
      _ = μ (interior A ∪ frontier A) := by rw [closure_eq_interior_union_frontier]
      _ ≤ μ (interior A) + μ (frontier A) := measure_union_le _ _
      _ = μ (interior A) := by rw [hconv.addHaar_frontier μ, add_zero]
    exact hpos.trans_le hcl
  by_contra hc
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hc
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  have hint_id : IntegrableOn (fun x : E => x) A μ :=
    (continuousOn_id.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hint_f : IntegrableOn (fun x => f x) A μ :=
    (f.continuous.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  set c : E := (μ.real A)⁻¹ • ∫ x in A, x ∂μ
  have hint_const : IntegrableOn (fun _ => f c) A μ :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hR
  have hae_int : ∀ᵐ x ∂(μ.restrict A), x ∈ interior A := by
    rw [ae_iff, Measure.restrict_apply₀' (hconv.nullMeasurableSet μ)]
    have hsub : {x | x ∉ interior A} ∩ A ⊆ frontier A := fun x hx => ⟨subset_closure hx.2, hx.1⟩
    exact measure_mono_null hsub (hconv.addHaar_frontier μ)
  have hae_nonneg : 0 ≤ᵐ[μ.restrict A] fun x => f c - f x :=
    hae_int.mono fun x hx => (sub_pos.mpr (hf x hx)).le
  have hpos_int : 0 < ∫ x in A, (f c - f x) ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hae_nonneg (hint_const.sub hint_f)]
    have hsub : interior A ⊆ Function.support (fun x => f c - f x) ∩ A := fun x hx =>
      ⟨sub_ne_zero.mpr (hf x hx).ne', interior_subset hx⟩
    exact hint_pos.trans_le (measure_mono hsub)
  have hzero_int : ∫ x in A, (f c - f x) ∂μ = 0 := by
    rw [integral_sub hint_const hint_f, setIntegral_const, smul_eq_mul,
      f.integral_comp_comm hint_id]
    simp only [c, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hreal_pos.ne', one_mul, sub_self]
  exact hpos_int.ne' hzero_int

end Centroid

section SeminormEquiv

private lemma seminorm_le_const_mul_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let C : ℝ := 1 + ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (apply_nonneg p _)
    linarith
  refine ⟨C, hC_pos, fun x => ?_⟩
  have hx : ∑ i, b.coord i x • b i = x := by
    simpa only [Module.Basis.coord_apply] using b.sum_repr x
  calc p x = p (∑ i, b.coord i x • b i) := by rw [hx]
    _ ≤ ∑ i, p (b.coord i x • b i) := Finset.map_sum_le_sum p _ _
    _ = ∑ i, ‖b.coord i x‖ * p (b i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * p (b i) := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (apply_nonneg p _)
        exact (b.coord i).toContinuousLinearMap.le_opNorm x
    _ = (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)

private lemma seminorm_continuous_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (p : Seminorm ℝ E) : Continuous p := by
  obtain ⟨C, _, hC⟩ := seminorm_le_const_mul_norm p
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  refine ⟨ε / max C 1, div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right C 1)), fun y hy => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hy
  have h1 : |p y - p x| ≤ p (y - x) := abs_sub_map_le_sub p y x
  have h2 : p (y - x) ≤ C * ‖y - x‖ := hC (y - x)
  have h3 : C * ‖y - x‖ < max C 1 * (ε / max C 1) := calc
    C * ‖y - x‖ ≤ max C 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ < max C 1 * (ε / max C 1) :=
        mul_lt_mul_of_pos_left hy (lt_of_lt_of_le zero_lt_one (le_max_right C 1))
  rw [mul_div_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).ne'] at h3
  exact (h1.trans h2).trans_lt h3

private lemma exists_pos_mul_norm_le_seminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ p x := by
  by_cases hsub : Subsingleton E
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    simp [Subsingleton.elim x 0]
  rw [not_subsingleton_iff_nontrivial] at hsub
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hcont : Continuous p := seminorm_continuous_of_finiteDimensional p
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hne hcont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx₀_mem
    exact zero_ne_one hx₀_mem
  have hc_pos : 0 < p x₀ :=
    lt_of_le_of_ne (apply_nonneg p x₀) (Ne.symm (fun h => hx₀_ne (hp x₀ h)))
  refine ⟨p x₀, hc_pos, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hunit : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hle : p x₀ ≤ p (‖x‖⁻¹ • x) := hx₀_min hunit
  rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x))] at hle
  calc p x₀ * ‖x‖ ≤ (‖x‖⁻¹ * p x) * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
    _ = p x := by
        rw [mul_comm (‖x‖⁻¹), mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

private lemma finite_lattice_seminorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] (r : ℝ) :
    Set.Finite {v : E | v ∈ L ∧ p v ≤ r} := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_seminorm p hp
  have hsub : {v : E | v ∈ L ∧ p v ≤ r} ⊆ Metric.closedBall (0 : E) (r / c) ∩ L := by
    intro v ⟨hvL, hvp⟩
    refine ⟨?_, hvL⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos, mul_comm]
    exact (hc v).trans hvp
  refine Set.Finite.subset ?_ hsub
  change (Metric.closedBall (0 : E) (r / c) ∩ (L.toAddSubgroup : Set E)).Finite
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall
    AddSubgroup.isClosed_of_discreteTopology

private lemma seminorm_ball_isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0) (r : ℝ) :
    IsBounded {x : E | p x ≤ r} := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_mul_norm_le_seminorm p hp
  refine (isBounded_closedBall (x := (0 : E)) (r := r / c)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, le_div_iff₀ hc_pos, mul_comm]
  exact (hc x).trans hx

end SeminormEquiv

section SuccessiveMinimum

/-- The `k`-th successive minimum of a `ℤ`-lattice `L` in `E` with respect to a seminorm `p`. -/
@[expose] public noncomputable def Cslib.ForMathlib.Seminorm.successiveMinimum {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : Seminorm ℝ E) (L : Submodule ℤ E) (k : ℕ) :
    ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ k ≤ Module.finrank ℝ ↥(Submodule.span ℝ {v : E | v ∈ L ∧ p v ≤ r})}

private lemma exists_min_outside_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {k : ℕ}
    (hk : k < Module.finrank ℝ E) (v : Fin k → E) (hv : LinearIndependent ℝ v) :
    ∃ u ∈ L, u ∉ Submodule.span ℝ (Set.range v) ∧
      ∀ w ∈ L, w ∉ Submodule.span ℝ (Set.range v) → p u ≤ p w := by
  have ⟨w₀, hw₀L, hw₀W⟩ : ∃ w₀ ∈ L, w₀ ∉ Submodule.span ℝ (Set.range v) := by
    by_contra hall
    push Not at hall
    have hdim := finrank_span_eq_card hv
    have htop : Submodule.span ℝ (Set.range v) = ⊤ :=
      top_le_iff.mp ((IsZLattice.span_top (K := ℝ) (L := L)) ▸ Submodule.span_le.mpr hall)
    rw [htop, finrank_top, Fintype.card_fin] at hdim
    omega
  obtain ⟨u, ⟨⟨huL, hu₀⟩, huW⟩, hu_min⟩ := Set.exists_min_image
    {w | (w ∈ L ∧ p w ≤ p w₀) ∧ w ∉ Submodule.span ℝ (Set.range v)} p
    ((finite_lattice_seminorm_le hp L (p w₀)).subset fun _ h => h.1) ⟨w₀, ⟨hw₀L, le_rfl⟩, hw₀W⟩
  exact ⟨u, huL, huW, fun w hwL hwW => (le_or_gt (p w) (p w₀)).elim
    (fun h => hu_min w ⟨⟨hwL, h⟩, hwW⟩) fun h => hu₀.trans h.le⟩

private lemma min_outside_span_eq_successiveMinimum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {p : Seminorm ℝ E}
    (L : Submodule ℤ E) {k : ℕ} (v : Fin k → E) (hv : LinearIndependent ℝ v)
    (hvL : ∀ i : Fin k, v i ∈ L) {u : E} (huL : u ∈ L)
    (huW : u ∉ Submodule.span ℝ (Set.range v))
    (hmin : ∀ w ∈ L, w ∉ Submodule.span ℝ (Set.range v) → p u ≤ p w)
    (hle : ∀ i : Fin k, p (v i) ≤ p u) :
    p u = Cslib.ForMathlib.Seminorm.successiveMinimum p L (k + 1) := by
  have hv'sub : Set.range (Fin.snoc v u) ⊆ {w : E | w ∈ L ∧ p w ≤ p u} :=
    Set.range_subset_iff.mpr fun i =>
      Fin.lastCases ⟨by simpa using huL, by simp⟩ (fun j => by simpa using ⟨hvL j, hle j⟩) i
  have hmem : p u ∈ {r : ℝ | 0 ≤ r ∧
      k + 1 ≤ Module.finrank ℝ ↥(Submodule.span ℝ {w : E | w ∈ L ∧ p w ≤ r})} :=
    ⟨apply_nonneg p u, ((finrank_span_eq_card (linearIndependent_finSnoc.mpr ⟨hv, huW⟩)).trans
      (Fintype.card_fin _)).symm.le.trans (Submodule.finrank_mono (Submodule.span_mono hv'sub))⟩
  refine le_antisymm (le_csInf ⟨p u, hmem⟩ fun r ⟨_, hr⟩ => not_lt.mp fun hru => ?_)
    (csInf_le ⟨0, fun _ ⟨hr, _⟩ => hr⟩ hmem)
  have hsub : {w : E | w ∈ L ∧ p w ≤ r} ⊆ Submodule.span ℝ (Set.range v) := fun w ⟨hwL, hwr⟩ =>
    not_not.mp fun hwW => (hmin w hwL hwW).not_gt (hwr.trans_lt hru)
  have hdim := Submodule.finrank_mono (Submodule.span_le.mpr hsub)
  rw [finrank_span_eq_card hv, Fintype.card_fin] at hdim
  omega

private lemma range_snoc_lt {E : Type*} {k m : ℕ} (hm : m ≤ k) (v : Fin k → E) (u : E) :
    (Set.range fun j : Fin m =>
        Fin.snoc (α := fun _ => E) v u ⟨j.val, j.isLt.trans_le (hm.trans k.le_succ)⟩) =
      Set.range fun j : Fin m => v ⟨j.val, j.isLt.trans_le hm⟩ := by
  ext y
  refine exists_congr fun j => ?_
  dsimp only
  have hj : (⟨j.val, j.isLt.trans_le (hm.trans k.le_succ)⟩ : Fin (k + 1)) =
      (⟨j.val, j.isLt.trans_le hm⟩ : Fin k).castSucc := rfl
  rw [hj, Fin.snoc_castSucc (α := fun _ => E)]

private lemma exists_filtrationBasis_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∀ k : ℕ, k ≤ Module.finrank ℝ E →
      ∃ v : Fin k → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
        (∀ i : Fin k, p (v i) = Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) ∧
        (∀ i : Fin k, 0 < p (v i)) ∧
        Monotone (fun i : Fin k => p (v i)) ∧
        (∀ (i : Fin k) (w : E), w ∈ L → p w < p (v i) →
          w ∈ Submodule.span ℝ (Set.range fun j : Fin i.val => v ⟨j.val, j.isLt.trans i.isLt⟩))
  | 0, _ => ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i _ _ => i.elim0, fun i => i.elim0⟩
  | k + 1, hk => by
    obtain ⟨v, hv, hvL, hv_eq, hv_pos, hv_mono, hv_filt⟩ :=
      exists_filtrationBasis_aux hp L k (Nat.le_of_succ_le hk)
    obtain ⟨u, huL, huW, hmin⟩ := exists_min_outside_span hp L hk v hv
    have hle_prev : ∀ i : Fin k, p (v i) ≤ p u := fun i => by
      by_contra hlt
      exact huW (Submodule.span_mono (Set.range_subset_iff.mpr fun j => Set.mem_range_self _)
        (hv_filt i u huL (not_le.mp hlt)))
    have hu_eq := min_outside_span_eq_successiveMinimum L v hv hvL huL huW hmin hle_prev
    have hu_pos : 0 < p u :=
      lt_of_le_of_ne (apply_nonneg p u) fun h => huW (hp u h.symm ▸ Submodule.zero_mem _)
    let v' : Fin (k + 1) → E := Fin.snoc v u
    refine ⟨v', linearIndependent_finSnoc.mpr ⟨hv, huW⟩,
      Fin.lastCases (by simpa [v'] using huL) (fun j => by simpa [v'] using hvL j),
      Fin.lastCases (by simpa [v'] using hu_eq) (fun j => by simpa [v'] using hv_eq j),
      Fin.lastCases (by simpa [v'] using hu_pos) (fun j => by simpa [v'] using hv_pos j),
      fun a b hab => ?_, fun i w hwL hpw => ?_⟩
    · refine Fin.lastCases (fun b hb => ?_) (fun a' b hab' => ?_) a b hab
      · rw [Fin.eq_last_of_not_lt fun h => hb.not_gt h]
      · exact Fin.lastCases (fun _ => by simpa [v'] using hle_prev a')
          (fun b' h => by simpa [v'] using hv_mono (Fin.castSucc_le_castSucc_iff.mp h)) b hab'
    · refine Fin.lastCases (fun hpw => ?_) (fun i' hpw => ?_) i hpw
      · have hw_s : w ∈ Submodule.span ℝ (Set.range v) := by
          by_contra hnot
          exact (by simpa [v'] using hpw : p w < p u).not_ge (hmin w hwL hnot)
        change w ∈ Submodule.span ℝ (Set.range fun j : Fin k =>
          Fin.snoc (α := fun _ => E) v u ⟨j.val, j.isLt.trans_le (le_rfl.trans k.le_succ)⟩)
        rw [range_snoc_lt le_rfl v u]
        simpa only [Fin.eta] using hw_s
      · have hpw' : p w < p (v i') := by simpa [v'] using hpw
        change w ∈ Submodule.span ℝ (Set.range fun j : Fin i'.val =>
          Fin.snoc (α := fun _ => E) v u ⟨j.val, j.isLt.trans_le (i'.isLt.le.trans k.le_succ)⟩)
        rw [range_snoc_lt i'.isLt.le v u]
        exact hv_filt i' w hwL hpw'

end SuccessiveMinimum

section Compression

private noncomputable def sliceEquiv (n k : ℕ) :
    (Fin n → ℝ) ≃ᵐ ({j : Fin n // j.val < k} → ℝ) × ({j : Fin n // ¬ j.val < k} → ℝ) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℝ) (fun j : Fin n => j.val < k)

private lemma sliceEquiv_symm_apply (n k : ℕ) (x : {j : Fin n // j.val < k} → ℝ)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) (j : Fin n) :
    (sliceEquiv n k).symm (x, z) j = if hj : j.val < k then x ⟨j, hj⟩ else z ⟨j, hj⟩ :=
  Equiv.piEquivPiSubtypeProd_symm_apply (fun j : Fin n => j.val < k) (fun _ => ℝ) (x, z) j

private lemma sliceEquiv_fst_apply (n k : ℕ) (y : Fin n → ℝ) (j : {j : Fin n // j.val < k}) :
    (sliceEquiv n k y).1 j = y j.val := rfl

private def sliceFiber (n k : ℕ) (U : Set (Fin n → ℝ))
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : Set ({j : Fin n // j.val < k} → ℝ) :=
  {x | (sliceEquiv n k).symm (x, z) ∈ U}

private noncomputable def sliceCentroid (n k : ℕ) (U : Set (Fin n → ℝ))
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : {j : Fin n // j.val < k} → ℝ :=
  (volume.real (sliceFiber n k U z))⁻¹ • ∫ x in sliceFiber n k U z, x

private noncomputable def compressStep (n k : ℕ) (r : ℝ) (U : Set (Fin n → ℝ)) :
    Set (Fin n → ℝ) :=
  {y | 0 < volume (sliceFiber n k U (sliceEquiv n k y).2) ∧
    (sliceEquiv n k).symm
      (sliceCentroid n k U (sliceEquiv n k y).2 +
        r⁻¹ • ((sliceEquiv n k y).1 - sliceCentroid n k U (sliceEquiv n k y).2),
      (sliceEquiv n k y).2) ∈ U}

private lemma sliceFiber_measurable {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : MeasurableSet U)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : MeasurableSet (sliceFiber n k U z) :=
  hU.preimage ((sliceEquiv n k).symm.measurable.comp measurable_prodMk_right)

private lemma sliceFiber_isBounded {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : IsBounded U)
    (z : {j : Fin n // ¬ j.val < k} → ℝ) : IsBounded (sliceFiber n k U z) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Fin n → ℝ)
  refine (isBounded_closedBall (x := (0 : {j : Fin n // j.val < k} → ℝ)) (r := max R 0)).subset
    fun x hx => ?_
  have hmem := mem_closedBall_zero_iff.mp (hR hx)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
  intro j
  calc ‖x j‖ = ‖(sliceEquiv n k).symm (x, z) j.val‖ := by
        rw [sliceEquiv_symm_apply]; simp [j.property]
    _ ≤ ‖(sliceEquiv n k).symm (x, z)‖ := norm_le_pi_norm _ _
    _ ≤ R := hmem
    _ ≤ max R 0 := le_max_left R 0

private lemma measurable_volume_sliceFiber {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) : Measurable (fun z => volume (sliceFiber n k U z)) := by
  have hpre : MeasurableSet ((sliceEquiv n k).symm ⁻¹' U) :=
    hU.preimage (sliceEquiv n k).symm.measurable
  have heq : (fun z => volume (sliceFiber n k U z)) =
      fun z => ∫⁻ x, ((sliceEquiv n k).symm ⁻¹' U).indicator 1 (x, z) := by
    ext z
    rw [← lintegral_indicator_one (sliceFiber_measurable hU z)]
    refine lintegral_congr fun x => ?_
    change (sliceFiber n k U z).indicator (fun _ => (1 : ℝ≥0∞)) x =
      ((sliceEquiv n k).symm ⁻¹' U).indicator 1 (x, z)
    rfl
  rw [heq]
  exact (Measurable.indicator measurable_const hpre).lintegral_prod_left'

private lemma sliceCentroid_measurable {n k : ℕ} {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    Measurable (sliceCentroid n k U) := by
  have hpre : MeasurableSet ((sliceEquiv n k).symm ⁻¹' U) :=
    hU.preimage (sliceEquiv n k).symm.measurable
  have hint_meas : Measurable (fun z => ∫ x in sliceFiber n k U z, x) := by
    have heq : (fun z => ∫ x in sliceFiber n k U z, x) =
        fun z => ∫ x, ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst (x, z) := by
      funext z
      rw [← integral_indicator (sliceFiber_measurable hU z)]
      have h_ind : (fun x => (sliceFiber n k U z).indicator (fun x => x) x) =
          fun x => ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst (x, z) := by
        funext x; rfl
      rw [h_ind]
    rw [heq]
    have hfun : Measurable (fun p : ({j : Fin n // j.val < k} → ℝ) ×
        ({j : Fin n // ¬ j.val < k} → ℝ) =>
        ((sliceEquiv n k).symm ⁻¹' U).indicator Prod.fst p) :=
      Measurable.indicator measurable_fst hpre
    exact (hfun.stronglyMeasurable.integral_prod_left').measurable
  refine ((measurable_volume_sliceFiber hU).ennreal_toReal.inv).smul hint_meas

private lemma compressStep_measurable {n k : ℕ} {r : ℝ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) : MeasurableSet (compressStep n k r U) := by
  have hvol_meas := measurable_volume_sliceFiber (n := n) (k := k) hU
  have hm1 : MeasurableSet {y : Fin n → ℝ | 0 < volume (sliceFiber n k U (sliceEquiv n k y).2)} :=
    measurableSet_lt measurable_const
      (hvol_meas.comp (measurable_snd.comp (sliceEquiv n k).measurable))
  have hc := (sliceCentroid_measurable hU).comp (measurable_snd.comp (sliceEquiv n k).measurable)
  have hx := measurable_fst.comp (sliceEquiv n k).measurable
  have hmap : Measurable (fun y : Fin n → ℝ => (sliceEquiv n k).symm
      (sliceCentroid n k U (sliceEquiv n k y).2 +
        r⁻¹ • ((sliceEquiv n k y).1 - sliceCentroid n k U (sliceEquiv n k y).2),
      (sliceEquiv n k y).2)) :=
    (sliceEquiv n k).symm.measurable.comp
      ((hc.add ((hx.sub hc).const_smul r⁻¹)).prodMk
        (measurable_snd.comp (sliceEquiv n k).measurable))
  exact hm1.inter (hU.preimage hmap)

private lemma volume_eq_lintegral_sliceFiber {n k : ℕ} {S : Set (Fin n → ℝ)}
    (hS : MeasurableSet S) :
    volume S = ∫⁻ z : {j : Fin n // ¬ j.val < k} → ℝ, volume (sliceFiber n k S z) := by
  have hp := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n => ℝ)
    (fun j : Fin n => j.val < k)
  change MeasurePreserving (sliceEquiv n k) volume volume at hp
  have heq : volume S = (volume.prod volume) ((sliceEquiv n k).symm ⁻¹' S) :=
    (hp.symm.measure_preimage hS.nullMeasurableSet).symm
  rw [heq, Measure.prod_apply_symm (hS.preimage (sliceEquiv n k).symm.measurable)]
  rfl

private lemma sliceFiber_compressStep_eq_empty {n k : ℕ} {r : ℝ} {U : Set (Fin n → ℝ)}
    {z : {j : Fin n // ¬ j.val < k} → ℝ} (hz : volume (sliceFiber n k U z) = 0) :
    sliceFiber n k (compressStep n k r U) z = ∅ := by
  ext x
  simp only [sliceFiber, compressStep, (sliceEquiv n k).apply_symm_apply, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hpos
  rw [show {x | (sliceEquiv n k).symm (x, z) ∈ U} = sliceFiber n k U z from rfl, hz] at hpos
  exact absurd hpos (lt_irrefl 0)

private lemma compressStep_volume {n k : ℕ} (hk : k ≤ n) {r : ℝ} (hr : 0 < r)
    {U : Set (Fin n → ℝ)} (hU : MeasurableSet U) :
    volume (compressStep n k r U) = ENNReal.ofReal (r ^ k) * volume U := by
  rw [volume_eq_lintegral_sliceFiber (compressStep_measurable hU),
    volume_eq_lintegral_sliceFiber hU,
    ← lintegral_const_mul' (ENNReal.ofReal (r ^ k)) _ ENNReal.ofReal_ne_top]
  · refine lintegral_congr fun z => ?_
    by_cases hz : volume (sliceFiber n k U z) = 0
    · rw [sliceFiber_compressStep_eq_empty hz, measure_empty, hz, mul_zero]
    · set c := sliceCentroid n k U z
      have hset : sliceFiber n k (compressStep n k r U) z =
          (c +ᵥ ·) '' ((r • ·) '' ((-c +ᵥ ·) '' sliceFiber n k U z)) := by
        ext x
        simp only [sliceFiber, compressStep, (sliceEquiv n k).apply_symm_apply, Set.mem_ofPred_eq,
          Set.mem_image, vadd_eq_add]
        refine ⟨fun ⟨_, hx⟩ => ⟨_, ⟨_, ⟨_, hx, rfl⟩, rfl⟩, by
            dsimp only [c]; rw [neg_add_cancel_left, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
            abel⟩,
          fun ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, h⟩ => ⟨pos_iff_ne_zero.mpr hz, h ▸ by
            change (sliceEquiv n k).symm (c + r⁻¹ • (c + r • (-c + w) - c), z) ∈ U
            rwa [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
              add_neg_cancel_left]⟩⟩
      have hcard : Fintype.card {x : Fin n // x.val < k} = k := by
        rw [Fintype.card_congr (⟨fun a => ⟨a.val.val, a.property⟩,
          fun i => ⟨⟨i.val, i.isLt.trans_le hk⟩, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩ :
            {x : Fin n // x.val < k} ≃ Fin k), Fintype.card_fin]
      rw [hset, Set.image_vadd, measure_vadd, Set.image_smul, Measure.addHaar_smul,
        Set.image_vadd, measure_vadd, Module.finrank_pi, hcard, abs_of_pos (pow_pos hr k)]

private lemma compressStep_subset {n k : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {U : Set (Fin n → ℝ)} (hU_bdd : IsBounded U)
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n k U z)) :
    compressStep n k r U ⊆ U := by
  intro y hy
  rcases hy with ⟨hpos, hw⟩
  set z := (sliceEquiv n k y).2
  set c := sliceCentroid n k U z
  have hc_mem : c ∈ sliceFiber n k U z :=
    interior_subset (centroid_mem_interior_of_convex_bounded (hU_conv z)
      (sliceFiber_isBounded hU_bdd z) hpos)
  set w := c + r⁻¹ • ((sliceEquiv n k y).1 - c)
  have hw_mem : w ∈ sliceFiber n k U z := by simpa [sliceFiber, w, c, z] using hw
  have hy_eq : (sliceEquiv n k y).1 = (1 - r) • c + r • w := by
    simp only [w, smul_add, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul, sub_smul]
    abel
  have hmem : (sliceEquiv n k y).1 ∈ sliceFiber n k U z := by
    rw [hy_eq]
    exact hU_conv z hc_mem hw_mem (sub_nonneg.mpr hr1) hr0.le (by ring)
  change (sliceEquiv n k).symm ((sliceEquiv n k y).1, z) ∈ U at hmem
  simpa [z] using hmem

private lemma compressStep_convex_fiber {n k : ℕ} {r : ℝ} {U : Set (Fin n → ℝ)}
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n k U z)) :
    ∀ z, Convex ℝ (sliceFiber n k (compressStep n k r U) z) := by
  intro z
  by_cases hz : volume (sliceFiber n k U z) = 0
  · rw [sliceFiber_compressStep_eq_empty hz]
    exact convex_empty
  · have hpos : 0 < volume (sliceFiber n k U z) := pos_iff_ne_zero.mpr hz
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hsimp1 : (sliceEquiv n k) ((sliceEquiv n k).symm (x₁, z)) = (x₁, z) :=
      (sliceEquiv n k).apply_symm_apply (x₁, z)
    have hsimp2 : (sliceEquiv n k) ((sliceEquiv n k).symm (x₂, z)) = (x₂, z) :=
      (sliceEquiv n k).apply_symm_apply (x₂, z)
    have hsimp3 : (sliceEquiv n k) ((sliceEquiv n k).symm (a • x₁ + b • x₂, z)) =
        (a • x₁ + b • x₂, z) := (sliceEquiv n k).apply_symm_apply (a • x₁ + b • x₂, z)
    simp only [sliceFiber, compressStep, hsimp1, hsimp2, hsimp3, Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
    refine ⟨hpos, ?_⟩
    set c := sliceCentroid n k U z
    have hcomb : c + r⁻¹ • (a • x₁ + b • x₂ - c) =
        a • (c + r⁻¹ • (x₁ - c)) + b • (c + r⁻¹ • (x₂ - c)) := by
      have hc : c = (a + b) • c := by rw [hab, one_smul]
      conv_lhs => rw [hc]
      module
    change c + r⁻¹ • (a • x₁ + b • x₂ - c) ∈ sliceFiber n k U z
    rw [hcomb]
    exact hU_conv z hx₁.2 hx₂.2 ha hb hab

private lemma sliceEquiv_symm_combine {n k : ℕ} (a b : ℝ) (hab : a + b = 1)
    (x₁ x₂ : {j : Fin n // j.val < k} → ℝ) (z : {j : Fin n // ¬ j.val < k} → ℝ) :
    (sliceEquiv n k).symm (a • x₁ + b • x₂, z) =
      a • (sliceEquiv n k).symm (x₁, z) + b • (sliceEquiv n k).symm (x₂, z) := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sliceEquiv_symm_apply]
  split_ifs with hj
  · rfl
  · calc z ⟨j, hj⟩ = (a + b) * z ⟨j, hj⟩ := by rw [hab, one_mul]
      _ = a * z ⟨j, hj⟩ + b * z ⟨j, hj⟩ := add_mul _ _ _

private lemma convex_fiber_pred {n k : ℕ} {U : Set (Fin n → ℝ)}
    (hU_conv : ∀ z, Convex ℝ (sliceFiber n (k + 1) U z)) :
    ∀ z, Convex ℝ (sliceFiber n k U z) := by
  intro z x₁ hx₁ x₂ hx₂ a b ha hb hab
  let z' : {j : Fin n // ¬ j.val < k + 1} → ℝ :=
    fun j => z ⟨j.val, fun h => j.property (Nat.lt_succ_of_lt h)⟩
  let x₁' : {j : Fin n // j.val < k + 1} → ℝ := fun j => (sliceEquiv n k).symm (x₁, z) j.val
  let x₂' : {j : Fin n // j.val < k + 1} → ℝ := fun j => (sliceEquiv n k).symm (x₂, z) j.val
  have h1 : (sliceEquiv n (k + 1)).symm (x₁', z') = (sliceEquiv n k).symm (x₁, z) := by
    ext j
    rw [sliceEquiv_symm_apply, sliceEquiv_symm_apply]
    by_cases hj1 : j.val < k <;> by_cases hj2 : j.val < k + 1 <;>
      simp [x₁', z', sliceEquiv_symm_apply, hj1, hj2]
    omega
  have h2 : (sliceEquiv n (k + 1)).symm (x₂', z') = (sliceEquiv n k).symm (x₂, z) := by
    ext j
    rw [sliceEquiv_symm_apply, sliceEquiv_symm_apply]
    by_cases hj1 : j.val < k <;> by_cases hj2 : j.val < k + 1 <;>
      simp [x₂', z', sliceEquiv_symm_apply, hj1, hj2]
    omega
  have hcomb : (sliceEquiv n (k + 1)).symm (a • x₁' + b • x₂', z') =
      (sliceEquiv n k).symm (a • x₁ + b • x₂, z) := by
    rw [sliceEquiv_symm_combine a b hab, sliceEquiv_symm_combine a b hab, h1, h2]
  change (sliceEquiv n k).symm (a • x₁ + b • x₂, z) ∈ U
  rw [← hcomb]
  exact hU_conv z' (by change (sliceEquiv n (k + 1)).symm (x₁', z') ∈ U; rw [h1]; exact hx₁)
    (by change (sliceEquiv n (k + 1)).symm (x₂', z') ∈ U; rw [h2]; exact hx₂) ha hb hab

private lemma compressStep_diff {n k : ℕ} {r : ℝ} (hr : r ≠ 0) {U : Set (Fin n → ℝ)}
    {y₁ y₂ : Fin n → ℝ} (hy₁ : y₁ ∈ compressStep n k r U) (hy₂ : y₂ ∈ compressStep n k r U)
    (hagree : ∀ j : Fin n, k ≤ j.val → y₁ j = y₂ j) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, (∀ j : Fin n, k ≤ j.val → u₁ j = u₂ j) ∧ y₁ - y₂ = r • (u₁ - u₂) := by
  have hz : (sliceEquiv n k y₁).2 = (sliceEquiv n k y₂).2 :=
    funext fun j => hagree j.val (Nat.le_of_not_lt j.property)
  set c := sliceCentroid n k U (sliceEquiv n k y₁).2
  refine ⟨_, hy₁.2, _, by simpa [c, ← hz] using hy₂.2,
    fun j hj => by simp [sliceEquiv_symm_apply, Nat.not_lt.mpr hj], funext fun j => ?_⟩
  by_cases hj : j.val < k
  · simp only [sliceEquiv_symm_apply, sliceEquiv_fst_apply, hj, dite_true, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hr]
    ring
  · simp [sliceEquiv_symm_apply, hj, sub_eq_zero.mpr (hagree j (Nat.le_of_not_lt hj))]

private noncomputable def compressChain (n : ℕ) (lam : Fin n → ℝ) (U₀ : Set (Fin n → ℝ)) :
    ℕ → Set (Fin n → ℝ)
  | 0 => U₀
  | d + 1 =>
      if h : d + 1 < n then
        compressStep n (n - (d + 1))
          (lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩)
          (compressChain n lam U₀ d)
      else compressChain n lam U₀ d

private lemma compressChain_props {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    MeasurableSet (compressChain n lam U₀ d) ∧
      IsBounded (compressChain n lam U₀ d) ∧
      (∀ z, Convex ℝ (sliceFiber n (n - d) (compressChain n lam U₀ d) z)) := by
  intro U₀
  induction d with
  | zero =>
    have hcont := seminorm_continuous_of_finiteDimensional p'
    refine ⟨(isOpen_lt hcont continuous_const).measurableSet, ?_, ?_⟩
    · exact (seminorm_ball_isBounded hp' (lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2)).subset
        fun y (hy : p' y < _) => le_of_lt hy
    · intro z x₁ hx₁ x₂ hx₂ a b ha hb hab
      change (sliceEquiv n (n - 0)).symm (a • x₁ + b • x₂, z) ∈ U₀
      rw [sliceEquiv_symm_combine a b hab]
      have hconv : Convex ℝ {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2} := by
        simpa only [Seminorm.ball, sub_zero] using
          p'.convex_ball 0 (lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2)
      exact hconv hx₁ hx₂ ha hb hab
  | succ d ih =>
    obtain ⟨hm, hbdd, hconv⟩ := ih (Nat.lt_of_succ_lt hd)
    simp only [compressChain, hd, ↓reduceDIte]
    have hsub_eq : n - d = n - (d + 1) + 1 := by omega
    rw [hsub_eq] at hconv
    have hconv_pred := convex_fiber_pred hconv
    set r := lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩
    have hr0 : 0 < r := div_pos (hlam_pos _) (hlam_pos _)
    have hr1 : r ≤ 1 := (div_le_one (hlam_pos _)).mpr (hlam_mono (Fin.mk_le_mk.mpr (by omega)))
    refine ⟨compressStep_measurable hm, ?_, compressStep_convex_fiber hconv_pred⟩
    exact hbdd.subset (compressStep_subset hr0 hr1 hbdd hconv_pred)

private lemma compressChain_mono {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (hd₂ : d₂ < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    compressChain n lam U₀ d₂ ⊆ compressChain n lam U₀ d₁ := by
  intro U₀
  induction d₂ with
  | zero =>
    obtain rfl : d₁ = 0 := Nat.le_zero.mp h12
    exact Subset.rfl
  | succ d ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact Subset.rfl
    · have hd1 : d₁ ≤ d := Nat.lt_succ_iff.mp hlt
      obtain ⟨_, hbdd, hconv⟩ :=
        compressChain_props hn hp' hlam_pos hlam_mono d (Nat.lt_of_succ_lt hd₂)
      have hsub_eq : n - d = n - (d + 1) + 1 := by omega
      rw [hsub_eq] at hconv
      have hconv_pred := convex_fiber_pred hconv
      set r := lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩
      have hr0 : 0 < r := div_pos (hlam_pos _) (hlam_pos _)
      have hr1 : r ≤ 1 := (div_le_one (hlam_pos _)).mpr (hlam_mono (Fin.mk_le_mk.mpr (by omega)))
      have hstep : compressChain n lam U₀ (d + 1) ⊆ compressChain n lam U₀ d := by
        simp only [compressChain, hd₂, ↓reduceDIte]
        exact compressStep_subset hr0 hr1 hbdd hconv_pred
      exact hstep.trans (ih hd1 (Nat.lt_of_succ_lt hd₂))

private lemma compressChain_diff {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    ∀ {y₁ y₂ : Fin n → ℝ}, y₁ ∈ compressChain n lam U₀ d → y₂ ∈ compressChain n lam U₀ d →
      (∀ j : Fin n, n - d ≤ j.val → y₁ j = y₂ j) →
      p' (y₁ - y₂) < lam ⟨n - d - 1, by omega⟩ := by
  intro U₀
  induction d with
  | zero =>
    intro y₁ y₂ hy₁ hy₂ _
    simp only [compressChain, U₀, Set.mem_ofPred_eq] at hy₁ hy₂
    exact (map_sub_le_add p' y₁ y₂).trans_lt ((add_lt_add hy₁ hy₂).trans_eq (add_halves _))
  | succ d ih =>
    intro y₁ y₂ hy₁ hy₂ hagree
    have hr0 : 0 < lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩ :=
      div_pos (hlam_pos _) (hlam_pos _)
    obtain ⟨u₁, hu₁, u₂, hu₂, huagree, hdiff⟩ := compressStep_diff hr0.ne'
      (by simpa only [compressChain, hd, ↓reduceDIte] using hy₁)
      (by simpa only [compressChain, hd, ↓reduceDIte] using hy₂) hagree
    have hlt := ih (Nat.lt_of_succ_lt hd) hu₁ hu₂ fun j hj => huagree j (by omega)
    rw [show (⟨n - d - 1, by omega⟩ : Fin n) = ⟨n - (d + 1), by omega⟩ from
      Fin.ext (by dsimp; omega)] at hlt
    rw [hdiff, map_smul_eq_mul, Real.norm_of_nonneg hr0.le]
    exact (mul_lt_mul_of_pos_left hlt hr0).trans_eq (div_mul_cancel₀ _ (hlam_pos _).ne')

private lemma compressChain_volume {n : ℕ} (hn : 0 < n) {p' : Seminorm ℝ (Fin n → ℝ)}
    (hp' : ∀ y, p' y = 0 → y = 0) {lam : Fin n → ℝ} (hlam_pos : ∀ i, 0 < lam i)
    (hlam_mono : Monotone lam) (d : ℕ) (hd : d < n) :
    let U₀ := {y : Fin n → ℝ | p' y < lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2}
    volume (compressChain n lam U₀ d) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * lam ⟨n - d - 1, by omega⟩ ^ (n - d) *
        ∏ i : Fin n with n - d ≤ i.val, lam i) * volume {y : Fin n → ℝ | p' y < 1} := by
  intro U₀
  induction d with
  | zero =>
    set c := lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ / 2
    have hc : 0 < c := half_pos (hlam_pos _)
    have hU₀ : U₀ = c • {y : Fin n → ℝ | p' y < 1} := by
      ext y
      refine ⟨fun hy => ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩, fun ⟨w, hw, h⟩ => h ▸ ?_⟩
      · rw [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
          inv_mul_lt_one₀ hc]
        exact hy
      · simpa [U₀, map_smul_eq_mul, Real.norm_of_nonneg hc.le] using mul_lt_mul_of_pos_left hw hc
    have hfilt : (Finset.univ.filter fun i : Fin n => n - 0 ≤ i.val) = ∅ := by
      ext i; simp [i.isLt.not_ge]
    rw [compressChain, hU₀, Measure.addHaar_smul, Module.finrank_pi, Fintype.card_fin, hfilt,
      Finset.prod_empty, mul_one, abs_of_pos (pow_pos hc n),
      show (⟨n - 0 - 1, by omega⟩ : Fin n) = ⟨n - 1, Nat.pred_lt hn.ne'⟩ from rfl,
      Nat.sub_zero, show c = (2 : ℝ)⁻¹ * lam ⟨n - 1, Nat.pred_lt hn.ne'⟩ from
        div_eq_inv_mul _ _, mul_pow]
  | succ d ih =>
    have hm := (compressChain_props hn hp' hlam_pos hlam_mono d (Nat.lt_of_succ_lt hd)).1
    have hr : 0 < lam ⟨n - (d + 1) - 1, by omega⟩ / lam ⟨n - (d + 1), by omega⟩ :=
      div_pos (hlam_pos _) (hlam_pos _)
    simp only [compressChain, hd, ↓reduceDIte]
    rw [compressStep_volume (Nat.sub_le n (d + 1)) hr hm, ih (Nat.lt_of_succ_lt hd),
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 2
    rw [show (Finset.univ.filter fun i : Fin n => n - (d + 1) ≤ i.val) =
        insert ⟨n - (d + 1), by omega⟩ (Finset.univ.filter fun i : Fin n => n - d ≤ i.val) by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega,
      Finset.prod_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
      show lam ⟨n - d - 1, by omega⟩ = lam ⟨n - (d + 1), by omega⟩ from
        congrArg lam (Fin.ext (by dsimp; omega)),
      show lam ⟨n - (d + 1), by omega⟩ ^ (n - d) =
        lam ⟨n - (d + 1), by omega⟩ ^ (n - (d + 1)) * lam ⟨n - (d + 1), by omega⟩ from by
          rw [show n - d = (n - (d + 1)) + 1 by omega, pow_succ], div_pow]
    field_simp [(hlam_pos _).ne']

private lemma prod_shift_last {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) :
    f ⟨n - (n - 1) - 1, by omega⟩ ^ (n - (n - 1)) *
      (∏ i : Fin n with n - (n - 1) ≤ i.val, f i) = ∏ i : Fin n, f i := by
  have hfilt : (Finset.univ.filter fun i : Fin n => n - (n - 1) ≤ i.val) =
      Finset.univ.erase ⟨0, hn⟩ := by
    rw [Nat.sub_sub_self hn]
    ext i
    simp [Fin.ext_iff, Nat.succ_le_iff, Nat.pos_iff_ne_zero]
  rw [hfilt, show (⟨n - (n - 1) - 1, by omega⟩ : Fin n) = ⟨0, hn⟩ from Fin.ext (by dsimp; omega),
    Nat.sub_sub_self hn, pow_one, Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ⟨0, hn⟩)]

/-- Two points of the fully compressed body whose difference lies in `L` coincide: the filtration
property of the basis forces their coordinates to agree one block at a time. -/
private lemma eq_of_sub_mem_of_mem_compressChain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : Seminorm ℝ E} {L : Submodule ℤ E} {n : ℕ} (hn : 0 < n)
    (b : Module.Basis (Fin n) ℝ E) {v : Fin n → E} (hbv : ∀ i, v i = b i)
    {p' : Seminorm ℝ (Fin n → ℝ)} (hp' : ∀ y, p' y = 0 → y = 0)
    (hpe : ∀ x, p' (b.equivFun x) = p x) (hv_pos : ∀ i, 0 < p (v i))
    (hv_mono : Monotone fun i => p (v i))
    (hv_filt : ∀ (i : Fin n) (w : E), w ∈ L → p w < p (v i) →
      w ∈ Submodule.span ℝ (Set.range fun j : Fin i.val => v ⟨j.val, j.isLt.trans i.isLt⟩))
    {x₁ x₂ : E} (hx : x₁ - x₂ ∈ L)
    (hx₁ : b.equivFun x₁ ∈ compressChain n (fun i => p (v i))
      {y | p' y < p (v ⟨n - 1, Nat.pred_lt hn.ne'⟩) / 2} (n - 1))
    (hx₂ : b.equivFun x₂ ∈ compressChain n (fun i => p (v i))
      {y | p' y < p (v ⟨n - 1, Nat.pred_lt hn.ne'⟩) / 2} (n - 1)) :
    x₁ = x₂ := by
  refine b.equivFun.injective (funext fun j => ?_)
  suffices h : ∀ d ≤ n, ∀ j : Fin n, n - d ≤ j.val → b.equivFun x₁ j = b.equivFun x₂ j from
    h n le_rfl j (by simp)
  intro d hd
  induction d with
  | zero => exact fun j hj => absurd hj (by omega)
  | succ d ih =>
    intro j hj
    have hlt := compressChain_diff hn hv_pos d hd
      (compressChain_mono hn hp' hv_pos hv_mono (Nat.le_sub_one_of_lt hd)
        (Nat.pred_lt hn.ne') hx₁)
      (compressChain_mono hn hp' hv_pos hv_mono (Nat.le_sub_one_of_lt hd)
        (Nat.pred_lt hn.ne') hx₂) (ih (Nat.le_of_succ_le hd))
    have hmem := hv_filt ⟨n - d - 1, by omega⟩ (x₁ - x₂) hx (by
      rw [← hpe, map_sub]
      exact hlt)
    have hker : Submodule.span ℝ (Set.range fun t : Fin (n - d - 1) =>
        v ⟨t.val, t.isLt.trans (by omega)⟩) ≤ LinearMap.ker (b.coord j) :=
      Submodule.span_le.mpr fun _ ⟨t, ht⟩ => ht ▸ by
        dsimp only
        rw [SetLike.mem_coe, LinearMap.mem_ker, hbv, b.coord_apply, b.repr_self,
          Finsupp.single_apply]
        exact ite_eq_right_iff.mpr fun h => by
          have hval := congrArg Fin.val h
          dsimp at hval
          omega
    have he0 := hker hmem
    rw [LinearMap.mem_ker, b.coord_apply, map_sub] at he0
    exact sub_eq_zero.mp he0

end Compression

section MainTheorem

/-- The closed and open unit balls of a seminorm in a finite-dimensional real normed space have
equal additive Haar measure. -/
public theorem Cslib.ForMathlib.Seminorm.measure_closedBall_zero_eq_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (p : Seminorm ℝ E) :
    μ {x : E | p x ≤ 1} = μ {x : E | p x < 1} := by
  refine le_antisymm ?_ (measure_mono fun _ (hx : p _ < 1) => hx.le)
  have hdiff : {x : E | p x ≤ 1} \ {x : E | p x < 1} ⊆ frontier {x : E | p x ≤ 1} := by
    intro x ⟨hx_le, hx_nlt⟩
    refine ⟨subset_closure hx_le, fun hnhds => ?_⟩
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have htend : Filter.Tendsto (fun t : ℝ => t • x) (𝓝 (1 : ℝ)) (𝓝 x) := by
      simpa only [one_smul] using (hc.continuousAt (x := (1 : ℝ))).tendsto
    obtain ⟨δ, hδ, hmem⟩ := Metric.eventually_nhds_iff.mp
      (htend.eventually (mem_interior_iff_mem_nhds.mp hnhds))
    have hm : p ((1 + δ / 2) • x) ≤ 1 := hmem (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ)
    have hpx1 : p x = 1 := le_antisymm hx_le (not_lt.mp hx_nlt)
    rw [map_smul_eq_mul, Real.norm_of_nonneg (by linarith), hpx1, mul_one] at hm
    linarith
  have hconv : Convex ℝ {x : E | p x ≤ 1} := by
    simpa only [Seminorm.closedBall, sub_zero] using p.convex_closedBall 0 1
  calc μ {x : E | p x ≤ 1}
      ≤ μ ({x : E | p x < 1} ∪ frontier {x : E | p x ≤ 1}) :=
        measure_mono fun x hx => (lt_or_ge (p x) 1).imp id fun h => hdiff ⟨hx, h.not_gt⟩
    _ ≤ μ {x : E | p x < 1} + μ (frontier {x : E | p x ≤ 1}) := measure_union_le _ _
    _ = μ {x : E | p x < 1} := by rw [hconv.addHaar_frontier μ, add_zero]

/-- A full-rank discrete lattice in a finite-dimensional real normed space admits `finrank ℝ E`
linearly independent lattice vectors attaining the seminorm successive minima. -/
public theorem Cslib.ForMathlib.Seminorm.exists_linearIndependent_eq_successiveMinimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0) (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ v : Fin (Module.finrank ℝ E) → E, LinearIndependent ℝ v ∧ (∀ i, v i ∈ L) ∧
      (∀ i, p (v i) = Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) ∧
      Monotone (fun i => p (v i)) := by
  obtain ⟨v, hv, hvL, hv_eq, _, hv_mono, _⟩ :=
    exists_filtrationBasis_aux hp L (Module.finrank ℝ E) le_rfl
  exact ⟨v, hv, hvL, hv_eq, hv_mono⟩

private lemma map_linearEquiv_addHaar_eq_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {n : ℕ} (e : E ≃ₗ[ℝ] (Fin n → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : Set (Fin n → ℝ), MeasurableSet s →
      μ.real (e ⁻¹' s) = c * volume.real s := by
  let ec := e.toContinuousLinearEquiv
  let μ' : Measure (Fin n → ℝ) := Measure.map ec μ
  have : μ'.IsAddHaarMeasure := Measure.isAddHaarMeasure_map μ ec.toAddMonoidHom
    ec.continuous ec.surjective (isProperMap_iff_tendsto_cocompact.mp ec.toHomeomorph.isProperMap).2
  refine ⟨Measure.addHaarScalarFactor μ' volume,
    NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' volume),
    fun s hs => ?_⟩
  rw [show μ.real (e ⁻¹' s) = μ'.real s from by
      change μ.real (ec ⁻¹' s) = (Measure.map ec μ).real s
      rw [measureReal_def, measureReal_def, Measure.map_apply ec.continuous.measurable hs]]
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ' (volume : Measure (Fin n → ℝ))]
  simp only [measureReal_def, smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]

/-- **Blichfeldt's packing principle**: any measurable set whose `L`-translates are pairwise
disjoint has measure at most `ENNReal.ofReal (ZLattice.covolume L μ)` in `ℝ≥0∞` (in particular,
it has finite measure). -/
public theorem Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ : MeasurableSet Ω)
    (hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ → Disjoint ((l₁ : E) +ᵥ Ω) ((l₂ : E) +ᵥ Ω)) :
    μ Ω ≤ ENNReal.ofReal (ZLattice.covolume L μ) := by
  have : MeasurableVAdd L E := (inferInstance : MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  let b₀ := Module.Free.chooseBasis ℤ L
  have hdom := ZLattice.isAddFundamentalDomain b₀ μ
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L μ hdom, measureReal_def,
    ENNReal.ofReal_toReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨l₁, l₂, hne, hnot⟩ :=
    MeasureTheory.exists_pair_mem_lattice_not_disjoint_vadd hdom hΩ.nullMeasurableSet hlt
  exact hnot (hdisj l₁ l₂ hne)

/-- **Minkowski's Second Theorem** for a definite seminorm `p` on a finite-dimensional real normed
space `E` and a full `ℤ`-lattice `L`:
`(∏ i : Fin (Module.finrank ℝ E), Cslib.ForMathlib.Seminorm.successiveMinimum p L (i + 1)) *`
`μ.real {x | p x ≤ 1} ≤ 2 ^ (Module.finrank ℝ E) * ZLattice.covolume L μ`. -/
public theorem Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (p : Seminorm ℝ E) (hp : ∀ x : E, p x = 0 → x = 0)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    (∏ i : Fin (Module.finrank ℝ E),
        Cslib.ForMathlib.Seminorm.successiveMinimum p L (i.val + 1)) *
      μ.real {x : E | p x ≤ 1} ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * ZLattice.covolume L μ := by
  by_cases hn0 : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    let b₀ := Module.Free.chooseBasis ℤ L
    have huniv : ∀ S : Set E, (0 : E) ∈ S → S = Set.univ := fun S h0 =>
      Set.eq_univ_iff_forall.mpr fun x => Subsingleton.elim x 0 ▸ h0
    rw [hn0, pow_zero, one_mul, Fin.prod_univ_zero, one_mul,
      ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b₀ μ),
      huniv {x : E | p x ≤ 1} (by simp),
      huniv (ZSpan.fundamentalDomain (Module.Basis.ofZLatticeBasis ℝ L b₀))
        (by simp [ZSpan.mem_fundamentalDomain])]
  generalize hn_def : Module.finrank ℝ E = n at hn0 ⊢
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  obtain ⟨v, hv, hvL, hv_eq, hv_pos, hv_mono, hv_filt⟩ :=
    exists_filtrationBasis_aux hp L n hn_def.ge
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := top_le_iff.mpr (Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card hv, Fintype.card_fin, hn_def]))
  let b : Module.Basis (Fin n) ℝ E := Module.Basis.mk hv htop
  let p' : Seminorm ℝ (Fin n → ℝ) := p.comp b.equivFun.symm.toLinearMap
  have hpe : ∀ x, p' (b.equivFun x) = p x := fun x => by simp [p']
  have hp' : ∀ y, p' y = 0 → y = 0 := fun y hy =>
    b.equivFun.symm.injective (by rw [hp (b.equivFun.symm y) hy, map_zero])
  rw [Finset.prod_congr rfl fun i _ => (hv_eq i).symm]
  let U₀ : Set (Fin n → ℝ) := {y | p' y < p (v ⟨n - 1, Nat.pred_lt hn.ne'⟩) / 2}
  let Ω' := compressChain n (fun i => p (v i)) U₀ (n - 1)
  have hΩ'_meas := (compressChain_props hn hp' hv_pos hv_mono (n - 1) (Nat.pred_lt hn.ne')).1
  have hΩ'_vol_real : volume.real Ω' =
      ((2 : ℝ)⁻¹ ^ n * ∏ i : Fin n, p (v i)) * volume.real {y : Fin n → ℝ | p' y < 1} := by
    rw [measureReal_def, compressChain_volume hn hp' hv_pos hv_mono (n - 1) (Nat.pred_lt hn.ne'),
      mul_assoc, prod_shift_last hn fun i => p (v i), ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (mul_nonneg (pow_nonneg (by norm_num) n) (Finset.prod_nonneg fun i _ => (hv_pos i).le))]
    rfl
  obtain ⟨c, _, hc_eq⟩ := map_linearEquiv_addHaar_eq_smul μ b.equivFun
  have hB_vol : μ.real {x : E | p x < 1} = c * volume.real {y : Fin n → ℝ | p' y < 1} := by
    rw [show {x : E | p x < 1} = b.equivFun ⁻¹' {y | p' y < 1} from
      Set.ext fun x => show p x < 1 ↔ p' (b.equivFun x) < 1 by rw [hpe]]
    exact hc_eq _ (isOpen_lt (seminorm_continuous_of_finiteDimensional p')
      continuous_const).measurableSet
  have hdisj : ∀ l₁ l₂ : L, l₁ ≠ l₂ →
      Disjoint ((l₁ : E) +ᵥ (b.equivFun ⁻¹' Ω')) ((l₂ : E) +ᵥ (b.equivFun ⁻¹' Ω')) := by
    rintro l₁ l₂ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz2⟩
    have hx : x₁ - x₂ ∈ L := (show x₁ - x₂ = (l₂ : E) - (l₁ : E) from
      sub_eq_sub_iff_add_eq_add.mpr (by simpa only [vadd_eq_add, add_comm x₁] using hz2.symm)) ▸
      L.sub_mem l₂.property l₁.property
    exact hne (Subtype.ext (add_right_cancel ((eq_of_sub_mem_of_mem_compressChain hn b
      (fun i => (Module.Basis.mk_apply hv htop i).symm) hp' hpe hv_pos hv_mono hv_filt hx hx₁
      hx₂) ▸ hz2.symm)))
  have hcov_le := ENNReal.toReal_le_of_le_ofReal (ZLattice.covolume_pos L μ).le
    (Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd L μ
      (hΩ'_meas.preimage b.equivFun.toContinuousLinearEquiv.continuous.measurable) hdisj)
  calc (∏ i : Fin n, p (v i)) * μ.real {x : E | p x ≤ 1}
      = (∏ i : Fin n, p (v i)) * (c * volume.real {y : Fin n → ℝ | p' y < 1}) := by
        rw [measureReal_def, Cslib.ForMathlib.Seminorm.measure_closedBall_zero_eq_ball μ p,
          ← measureReal_def, hB_vol]
    _ = (2 : ℝ) ^ n * μ.real (b.equivFun ⁻¹' Ω') := by
        rw [hc_eq Ω' hΩ'_meas, hΩ'_vol_real, inv_pow]
        field_simp
    _ ≤ (2 : ℝ) ^ n * ZLattice.covolume L μ :=
        mul_le_mul_of_nonneg_left hcov_le (pow_nonneg zero_le_two n)

/-- **Minkowski's Second Theorem** for the norm closed unit ball and `ZLattice.successiveMinimum`.
-/
public theorem Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    (∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1)) *
        μ.real (Metric.closedBall (0 : E) 1) ≤
      (2 : ℝ) ^ (Module.finrank ℝ E) * ZLattice.covolume L μ := by
  have hp : ∀ x : E, (normSeminorm ℝ E) x = 0 → x = 0 := fun x hx => norm_eq_zero.mp hx
  have hmain :=
    Cslib.ForMathlib.Seminorm.prod_successiveMinimum_mul_volume_le (normSeminorm ℝ E) hp L μ
  rw [show {x : E | (normSeminorm ℝ E) x ≤ 1} = Metric.closedBall (0 : E) 1 from by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right]] at hmain
  obtain ⟨v, hv, hvL, hv_eq, _, hv_mono, _⟩ :=
    exists_filtrationBasis_aux hp L (Module.finrank ℝ E) le_rfl
  have hle : ∀ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1) ≤
      Cslib.ForMathlib.Seminorm.successiveMinimum (normSeminorm ℝ E) L (i.val + 1) := fun i =>
    ZLattice.successiveMinimum_le_of_linearIndependent
      (hv.comp (fun j : Fin (i.val + 1) => (⟨j.val, by omega⟩ : Fin (Module.finrank ℝ E)))
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j => hvL _) (Real.sInf_nonneg fun _ h => h.1) fun j =>
      (hv_mono (Fin.mk_le_mk.mpr (by omega) :
        (⟨j.val, by omega⟩ : Fin (Module.finrank ℝ E)) ≤ i)).trans (hv_eq i).le
  have hprod : (∏ i : Fin (Module.finrank ℝ E), ZLattice.successiveMinimum L (i.val + 1)) ≤
      ∏ i : Fin (Module.finrank ℝ E),
        Cslib.ForMathlib.Seminorm.successiveMinimum (normSeminorm ℝ E) L (i.val + 1) :=
    Finset.prod_le_prod₀ (fun i _ => ZLattice.successiveMinimum_nonneg L _) (fun i _ => hle i)
  exact (mul_le_mul_of_nonneg_right hprod ENNReal.toReal_nonneg).trans hmain

end MainTheorem

-- Boundary witness: `ℤ² ⊆ ℝ²` with `sup` norm (`covolume = 1`, `vol([-1, 1]²) = 4`, `λ₁ = λ₂ = 1`).
private example :
    (∏ i : Fin (Module.finrank ℝ (Fin 2 → ℝ)),
        ZLattice.successiveMinimum (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))))
          (i.val + 1)) *
        (volume : Measure (Fin 2 → ℝ)).real (Metric.closedBall (0 : Fin 2 → ℝ) 1) ≤
      (2 : ℝ) ^ (Module.finrank ℝ (Fin 2 → ℝ)) *
        ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) volume ∧
      (volume : Measure (Fin 2 → ℝ)).real (Metric.closedBall (0 : Fin 2 → ℝ) 1) = 4 ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))) volume = 1 := by
  let L : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  refine ⟨Cslib.ForMathlib.ZLattice.prod_successiveMinimum_mul_volume_closedBall_le L volume,
    ?_, ?_⟩
  · rw [measureReal_def, Real.volume_pi_closedBall _ zero_le_one]
    norm_num
  · let bℤ : Module.Basis (Fin 2) ℤ L :=
      Module.Basis.span ((Pi.basisFun ℝ (Fin 2)).linearIndependent.restrict_scalars' ℤ)
    rw [ZLattice.covolume_eq_det L bℤ]
    have hmat : Matrix.of (Subtype.val ∘ ⇑bℤ) = 1 := by
      ext i j
      dsimp only [bℤ, Matrix.of_apply, Function.comp_apply]
      rw [Module.Basis.coe_span_apply, Pi.basisFun_apply, Matrix.one_apply]
      simp [Pi.single_apply, eq_comm]
    rw [hmat, Matrix.det_one, abs_one]

-- Positive packing witness and infinite-measure contrapositive witness for Blichfeldt's bound in
-- `ℝ≥0∞` on `ℤ ⊆ ℝ`.
private example :
    let L : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ))
    (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (ZLattice.covolume L volume) ∧
      ¬ ∀ l₁ l₂ : L, l₁ ≠ l₂ →
        Disjoint ((l₁ : ℝ) +ᵥ Set.Ici (0 : ℝ)) ((l₂ : ℝ) +ᵥ Set.Ici (0 : ℝ)) := by
  let L : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ))
  have hrange : Set.range (Module.Basis.singleton Unit ℝ) = {(1 : ℝ)} := by
    rw [Module.Basis.coe_singleton]
    exact Set.range_const
  have hmem_int : ∀ l : L, ∃ n : ℤ, (l : ℝ) = n := fun l => by
    have hl : (l : ℝ) ∈ Submodule.span ℤ {(1 : ℝ)} := hrange ▸ l.property
    obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hl
    exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  refine ⟨Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd
      L volume measurableSet_Ico fun l₁ l₂ hne => Set.disjoint_left.mpr ?_, ?_⟩
  · rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxy⟩
    obtain ⟨n₁, hn₁⟩ := hmem_int l₁
    obtain ⟨n₂, hn₂⟩ := hmem_int l₂
    have hfl₁ : ⌊(l₁ : ℝ) + y₁⌋ = n₁ :=
      Int.floor_eq_iff.mpr ⟨by linarith [hy₁.1], by linarith [hy₁.2]⟩
    have hfl₂ : ⌊(l₁ : ℝ) + y₁⌋ = n₂ := by
      have hsum : (l₁ : ℝ) + y₁ = (n₂ : ℝ) + y₂ := by
        simpa only [vadd_eq_add, hn₂] using hxy.symm
      exact Int.floor_eq_iff.mpr ⟨by linarith [hy₂.1], by linarith [hy₂.2]⟩
    exact hne (Subtype.ext (by rw [hn₁, hn₂, ← hfl₁, hfl₂]))
  · intro hdisj
    have hle := Cslib.ForMathlib.ZLattice.measure_le_covolume_of_pairwise_disjoint_vadd
      L volume measurableSet_Ici hdisj
    rw [Real.volume_Ici] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
