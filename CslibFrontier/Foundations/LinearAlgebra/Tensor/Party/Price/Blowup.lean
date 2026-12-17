/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact

/-!
# Spectral points and prices under rescaling

For fixed nonempty parties each tensor's spectral value is between zero and its number of
entries. Compactness of these intervals gives pointwise ultralimits which preserve all the
spectral-point laws. Convergence of the rescaled chart distances controls the rates
of every finite set by transport of a binary diagonal. This gives a spectral space
with compatible prices on tensors with a nonzero entry.

## Main results

`SpectralSpace.delta_le_sum_dist` bounds the rate of any finite set by the total
distance to a chosen site.
`SpectralPoint.exists_ultralimit` gives the compactness step for
`SpectralSpace.exists_of_rescaled_family`. The final result
`SpectralSpace.exists_of_tendsto_prices` recovers the rates from ordinary price limits.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Homogeneous flat
  prices][OpenAI2026EuclideanSpectrum]
-/

public section

namespace Cslib.PartyTensor

open Filter Finset
open scoped Topology

section
variable {K : Type*} [CommSemiring K]

/-- Every family of spectral points on nonempty parties has a pointwise spectral limit
along each specified ultrafilter. -/
theorem SpectralPoint.exists_ultralimit {α : Type*} {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] (U : Ultrafilter α) (p : α → SpectralPoint K I) :
    ∃ q : SpectralPoint K I, ∀ T : PartyTensor K I, Tendsto (fun a => p a T) U (𝓝 (q T)) := by
  have hc (T : PartyTensor K I) : ∃ x : ℝ, Tendsto (fun a => p a T) U (𝓝 x) := by
    have hI := isCompact_Icc (a := (0 : ℝ)) (b := Fintype.card (∀ i, T.Index i))
    obtain ⟨x, _, hx⟩ := hI.ultrafilter_le_nhds (U.map fun a => p a T) (by
        rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
        exact Eventually.of_forall fun a => ⟨(p a).nonneg T, (p a).toUpperFunctional.le_card T⟩)
    exact ⟨x, hx⟩
  choose q hq using hc
  let Q : SpectralPoint K I :=
    { toFun := q
      nonneg := fun T => ge_of_tendsto' (hq T) fun a => (p a).nonneg T
      map_one := tendsto_nhds_unique (hq 1)
        (tendsto_const_nhds.congr fun a => (p a).map_one.symm)
      map_mul := fun T W => tendsto_nhds_unique (hq (T * W))
        (((hq T).mul (hq W)).congr fun a => ((p a).map_mul T W).symm)
      le_sum := fun T b h => le_of_tendsto_of_tendsto' (hq T)
        (tendsto_finsetSum univ fun i _ => hq (b i)) fun a => (p a).le_sum T b h }
  exact ⟨Q, hq⟩

end

namespace SpectralSpace

variable {K : Type*} [Field K] {E : Type*} [PseudoMetricSpace E] [DecidableEq E]

omit [PseudoMetricSpace E] in
private theorem labels (A : Finset E) :
    ∃ (n : ℕ) (z : Fin n → E), Function.Injective z ∧ univ.image z = A := by
  let e := Fintype.equivFin A
  refine ⟨_, Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, ?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ (e.symm i).property, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

/-- Collapsing every leg of a binary diagonal to one site bounds its rate by the
sum of the distances moved. -/
theorem delta_le_sum_dist (S : SpectralSpace K E) (A : Finset E) (o : E) :
    S.delta A ≤ ∑ x ∈ A, dist x o := by
  obtain ⟨n, z, hinj, hz⟩ := labels A
  have hsum : (∑ i, dist (z i) o) = ∑ x ∈ A, dist x o := by
    rw [← hz, sum_image hinj.injOn]
  have hne : (unit K (Fin n) 2).entry (fun _ => (0 : Fin 2)) ≠ 0 := by
    rw [unit_entry_of fun _ _ => rfl]
    exact one_ne_zero
  have h := S.toPricedSpace.transport z (fun _ => o) _ hne
  rw [S.price_unit_two, S.toPricedSpace.price_const o hne, sub_zero] at h
  have hc (i : Fin n) : Fintype.card ((unit K (Fin n) 2).Index i) = 2 :=
    (Fintype.card_congr (Equiv.refl (Fin 2))).trans (Fintype.card_fin _)
  simp only [hc, Nat.cast_ofNat, ← sum_mul, hz, hsum] at h
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  exact (le_abs_self _).trans h

omit [DecidableEq E] in
private theorem rate_limit {α : Type*} {V : α → Type*}
    [∀ a, PseudoMetricSpace (V a)] [∀ a, DecidableEq (V a)] (G : ∀ a, SpectralSpace K (V a))
    (U : Ultrafilter α) (chart : ∀ a, E → V a) (r : α → ℝ)
    (hm : ∀ x y, Tendsto (fun a => r a * dist (chart a x) (chart a y)) U (𝓝 (dist x y)))
    (A : Finset E) : ∃ d : ℝ, 0 ≤ d ∧
      Tendsto (fun a => r a * (G a).delta (A.image (chart a))) U (𝓝 d) := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · exact ⟨0, le_rfl, by simp [SpectralSpace.delta_empty]⟩
  obtain ⟨o, _⟩ := ha
  let D (a : α) := ∑ x ∈ A, r a * dist (chart a x) (chart a o)
  let L := ∑ x ∈ A, dist x o
  let f (a : α) := r a * (G a).delta (A.image (chart a))
  have hD : Tendsto D U (𝓝 L) := tendsto_finsetSum A fun x _ => hm x o
  have hL : 0 ≤ L := sum_nonneg fun _ _ => dist_nonneg
  have hbounds (a : α) : f a ∈ Set.Icc (min (D a) 0) (max (D a) 0) := by
    have h := ((G a).delta_le_sum_dist (A.image (chart a)) (chart a o)).trans
      (sum_image_le_of_nonneg fun _ _ => dist_nonneg)
    unfold f D
    rw [← mul_sum]
    rcases le_total 0 (r a) with hr | hr
    · exact ⟨(min_le_right _ _).trans (mul_nonneg hr ((G a).delta_nonneg _)),
        (mul_le_mul_of_nonneg_left h hr).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left h hr),
        (mul_nonpos_of_nonpos_of_nonneg hr ((G a).delta_nonneg _)).trans (le_max_right _ _)⟩
  have hlo : Tendsto (fun a => min (D a) 0) U (𝓝 0) := by
    simpa only [min_eq_right hL] using hD.min (tendsto_const_nhds (x := (0 : ℝ)))
  have hhi : Tendsto (fun a => max (D a) 0) U (𝓝 L) := by
    simpa only [max_eq_left hL] using hD.max (tendsto_const_nhds (x := (0 : ℝ)))
  obtain ⟨d, _, hd⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := L + 1)).ultrafilter_le_nhds
    (U.map f) (by
      rw [le_principal_iff, Ultrafilter.coe_map, Filter.mem_map]
      filter_upwards [hlo.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
        hhi.eventually (gt_mem_nhds (show L < L + 1 by linarith))] with a hl hu
      exact ⟨hl.le.trans (hbounds a).1, (hbounds a).2.trans hu.le⟩)
  have hf : Tendsto f U (𝓝 d) := hd
  exact ⟨d, le_of_tendsto_of_tendsto' hlo hf fun a => (hbounds a).1, hf⟩

/-- If the scaled chart distances converge to the target distances along an ultrafilter,
the finite-set rates converge as well, and a spectral space realizes these rates and
the limiting prices of all nonzero tensors. -/
theorem exists_of_rescaled_family {α : Type*} {V : α → Type*}
    [∀ a, PseudoMetricSpace (V a)] [∀ a, DecidableEq (V a)] (G : ∀ a, SpectralSpace K (V a))
    (U : Ultrafilter α) (chart : ∀ a, E → V a)
    (r : α → ℝ)
    (hmetric : ∀ x y, Tendsto (fun a => r a * dist (chart a x) (chart a y)) U (𝓝 (dist x y))) :
    ∃ Q : SpectralSpace K E,
      (∀ A, Tendsto (fun a => r a * (G a).delta (A.image (chart a))) U (𝓝 (Q.delta A))) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
        (y : ∀ i, T.Index i), T.entry y ≠ 0 →
          Tendsto (fun a => r a * (G a).toPricedSpace.price (chart a ∘ z) T) U
            (𝓝 (Q.toPricedSpace.price z T)) := by
  classical
  choose d hnonneg hd using rate_limit G U chart r hmetric
  let point {I : Type} [Fintype I] [DecidableEq I] (z : I → E) : SpectralPoint K I :=
    if _ : Nonempty I then (SpectralPoint.exists_ultralimit U (fun a => (G a).point
      (chart a ∘ z))).choose else SpectralPoint.support K I
  have hp {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (z : I → E) (T : PartyTensor K I) :
      Tendsto (fun a => (G a).point (chart a ∘ z) T) U (𝓝 (point z T)) := by
    simpa only [point, dite_eq_left (inferInstance : Nonempty I)] using
      (SpectralPoint.exists_ultralimit U (fun a => (G a).point (chart a ∘ z))).choose_spec T
  have hzero : d ∅ = 0 := tendsto_nhds_unique (hd ∅) (by simp [SpectralSpace.delta_empty])
  have hprice {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
      (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
      Tendsto (fun a => r a * (G a).toPricedSpace.price (chart a ∘ z) T) U
        (𝓝 (d (univ.image z) * Real.log (point z T))) := by
    rcases isEmpty_or_nonempty I with hi | hi
    · simp [PricedSpace.price, toPricedSpace, univ_eq_empty, hzero, SpectralSpace.delta_empty]
    have hn : 0 < point z T := zero_lt_one.trans_le (ge_of_tendsto' (hp z T)
      fun a => ((G a).point (chart a ∘ z)).toUpperFunctional.one_le hy)
    simpa only [PricedSpace.price, toPricedSpace, image_image, mul_assoc] using
      (hd (univ.image z)).mul ((hp z T).log hn.ne')
  let Q : SpectralSpace K E :=
    { point := point
      delta := d
      delta_nonneg := hnonneg
      delta_empty := hzero
      delta_pair := fun x y => tendsto_nhds_unique (hd {x,y}) (by
        simpa only [image_insert, image_singleton, SpectralSpace.delta_pair] using hmetric x y)
      point_unit := fun z hpos n hn => by
        apply tendsto_nhds_unique (hp z (unit K _ n))
        apply tendsto_const_nhds.congr'
        filter_upwards [(hd (univ.image z)).eventually (lt_mem_nhds hpos)] with a hz
        have hδ : 0 < (G a).delta (univ.image (chart a ∘ z)) := by
          rw [← image_image]
          refine lt_of_le_of_ne ((G a).delta_nonneg _) fun he => ?_
          rw [← he, mul_zero] at hz
          exact lt_irrefl _ hz
        exact ((G a).point_unit _ hδ n hn).symm
      price_push := fun z π T y hy => tendsto_nhds_unique
        (hprice z (push π T) _ (push_entry_ne_zero π hy))
        ((hprice (z ∘ π) T y hy).congr fun a => congrArg (r a * ·)
          ((G a).price_push (chart a ∘ z) π T y hy).symm) }
  exact ⟨Q, hd, hprice⟩

variable {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y] (S : SpectralSpace K Y)

/-- Ordinary limits of all nonzero tensor prices already determine a spectral blowup:
the diagonal tensors supply its rates and an ultrafilter selects compatible spectral points. -/
theorem exists_of_tendsto_prices (chart : ℝ → E → Y)
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
      (y : ∀ i, T.Index i), T.entry y ≠ 0 → ∃ p : ℝ,
        Tendsto (fun h => S.toPricedSpace.price (chart h ∘ z) T / h) (𝓝[>] 0) (𝓝 p))
    (hm : ∀ x y, Tendsto (fun h => h⁻¹ * dist (chart h x) (chart h y)) (𝓝[>] 0) (𝓝 (dist x y))) :
    ∃ Q : SpectralSpace K E,
      (∀ A, Tendsto (fun h => S.delta (A.image (chart h)) / h) (𝓝[>] 0) (𝓝 (Q.delta A))) ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → E) (T : PartyTensor K I)
        (y : ∀ i, T.Index i), T.entry y ≠ 0 → Tendsto (fun h => S.toPricedSpace.price
          (chart h ∘ z) T / h) (𝓝[>] 0) (𝓝 (Q.toPricedSpace.price z T)) := by
  have hdiag (A : Finset E) : ∃ d : ℝ, Tendsto
      (fun h : ℝ => h⁻¹ * S.delta (A.image (chart h))) (𝓝[>] 0) (𝓝 d) := by
    obtain ⟨n, z, _, hz⟩ := labels A
    obtain ⟨d, hd⟩ := hp z (unit K _ 2) (fun _ => (0 : Fin 2))
      (by rw [unit_entry_of fun _ _ => rfl]; exact one_ne_zero)
    simp_rw [S.price_unit_two, ← image_image, hz] at hd
    refine ⟨d / Real.log 2, (hd.div_const _).congr fun h => ?_⟩
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  let U := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have hU : (U : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  obtain ⟨Q, hQ, ht⟩ := exists_of_rescaled_family (fun _ => S) U chart Inv.inv
    (fun x y => (hm x y).mono_left hU)
  refine ⟨Q, fun A => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hdiag A
    rw [tendsto_nhds_unique (hQ A) (hd.mono_left hU)]
    simpa only [div_eq_inv_mul] using hd
  intro I _ _ z T y hy
  obtain ⟨p, h⟩ := hp z T y hy
  have heq := tendsto_nhds_unique (h.mono_left hU) (by simpa [div_eq_inv_mul] using ht z T y hy)
  exact heq ▸ h

end SpectralSpace

end Cslib.PartyTensor
