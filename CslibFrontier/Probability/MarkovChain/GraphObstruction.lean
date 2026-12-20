/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MarkovChain.OrbitPlacement
import CslibFrontier.Foundations.Geometry.CAT0.PowerObstruction
import CslibFrontier.Foundations.Geometry.CAT0.Smoothing
import CslibFrontier.Foundations.Geometry.CAT0.GridLawIter
import CslibFrontier.Foundations.Analysis.PositiveLinearMap.RootMeanSquare

/-!
# Graph families with a Euclidean comparison, via rotation orbits

A step of the proof of [OpenAI2026HamiltonianPermanent, Lemma 6.3] (#8623), not the lemma: the
comparison on Euclidean tables, which the lemma obtains by superposing expanders on the graphs, is
assumed here.

Let a family of Hadamard spaces have no ports, and let `G` be a `D`-regular multigraph on `n`
vertices with a comparison `V ≤ b E` between the pair variance and the mean squared arc length on
all power-realizable and all Euclidean tables of its vertices. For every `p`, the entropy argument
on rotation orbits (`Cslib.RotationOrbit.exists_large_ratio`) places the words `A^p` in a member
with pair variance proportional to `p log n / log D` times the energy of each coordinate, and we
rescale every coordinate to unit energy. Smoothing this placement by resampling
(`Cslib.CAT0.Smoothing.smooth`) keeps most of its pair variance, does not increase the energies of
its one-coordinate profiles and bounds their `(2 + η)`-th moments. Once `n` is large,
`Cslib.CAT0.GridLaw.false_of_placements` turns these placements into a contradiction.

The Euclidean comparison forces `G` to be connected: a unit vector placed on the vertices reachable
from one vertex would have zero energy and positive pair variance.

## Main results

* `Cslib.CAT0.GridLaw.false_of_graphs`: the step above. In a family without ports, no family of
  `D`-regular multigraphs of unbounded order has a common comparison on all power-realizable and
  all Euclidean tables.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 6.3
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.Probability
open Cslib.ForMathlib.PositiveLinearMap (sqrt_map_dist_sq_le)
open scoped BigOperators

namespace Cslib.CAT0.GridLaw

open Cslib.RotationOrbit Cslib.CAT0.Smoothing

variable {p : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {M : HadamardClass} {Y : Type} [MetricSpace Y] [CompleteCAT0Space Y] (hY : M.Mem Y)
  {K K' : ℕ}

/-! ### Smoothing -/

omit [DecidableEq A] [Nonempty A] in
/-- **Smoothing does not increase weighted mean squares of profiles.** -/
private theorem profE_energy_smooth_le (hK' : 0 < K') (w : A → A → ℝ) (hw : ∀ a b, 0 ≤ w a b)
    (f : (Fin p → A) → Y) :
    (single hY (smooth K K' f)).profE (profEnergy w) ≤ (single hY f).profE (profEnergy w) := by
  rw [profE_single, profE_single]
  refine Finset.expect_le_expect fun i _ => ?_
  simp only [profEnergy, Finset.expect_sum_comm, ← Finset.mul_expect]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left
      (expect_dist_smooth_update_sq_le (Nat.add_pos_right K hK') f i a b) (hw a b)

omit [DecidableEq A] [Nonempty A] in
/-- **Moments of the smoothed profiles.** -/
private theorem profE_moment_smooth_le (hK' : 0 < K') {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : keep A K K' ^ 2 * (1 + η * (2 + keep A K K' * ((Fintype.card A : ℝ) - 1))) ≤
      1 + η / 2) (f : (Fin p → A) → Y) :
    (single hY (smooth K K' f)).profE (profMoment (2 + η)) ≤
      𝔼 i, ∑ a, ∑ b, (𝔼 x, prof f i x a b ^ 2) ^ ((2 + η) / 2) := by
  rw [profE_single]
  refine Finset.expect_le_expect fun i _ => ?_
  simp only [profMoment, Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
    expect_dist_smooth_update_rpow_le (Nat.add_pos_right K hK') hη0 hη1 hη f i a b

omit [DecidableEq A] [Nonempty A] in
/-- The pair variance of all coordinates is the mean squared distance of two independent words. -/
private theorem pv_univ_eq {Z : Type*} [MetricSpace Z] (f : (Fin p → A) → Z) :
    pv f univ = 𝔼 x, 𝔼 y, dist (f x) (f y) ^ 2 := by
  simp only [pv, Finset.piecewise_univ]

omit [DecidableEq A] in
/-- **Smoothing keeps most of the pair variance of all coordinates.** -/
private theorem sqrt_pv_univ_le_smooth (hK' : 0 < K') (f : (Fin p → A) → Y) :
    √(pv f univ) ≤ √(pv (smooth K K' f) univ) +
      2 * √((1 - keep A K K') * ∑ i, pv f {i}) := by
  rw [pv_univ_eq, pv_univ_eq]
  simp only [pv_singleton]
  let f' := smooth K K' f
  let Λ : ((Fin p → A) × (Fin p → A) → ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun F => 𝔼 x, 𝔼 y, F (x, y)
      map_add' := fun _ _ => by simp only [Pi.add_apply, Finset.expect_add_distrib]
      map_smul' := fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_expect]
      monotone' := fun _ _ h =>
        Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ }
  have h := sqrt_map_dist_sq_le Λ (Y := fun _ => Y)
    (fun p => f p.1) (fun p => f p.2) (fun p => f' p.1) (fun p => f' p.2)
  have hdisp := Real.sqrt_le_sqrt
    ((Finset.expect_le_expect fun x _ =>
      dist_smooth_sq_le (Nat.add_pos_right K hK') f (f x) x).trans
      (expect_dist_resample_sq_le (Nat.add_pos_right K hK') f))
  refine h.trans (add_le_add_right ?_ _)
  have hΛ (F) : Λ F = 𝔼 x, 𝔼 y, F (x, y) := rfl
  simp only [hΛ, Finset.expect_const Finset.univ_nonempty, two_mul]
  exact add_le_add hdisp hdisp

/-- The smoothed placement of a placement with unit coordinate energies has pair variance at least
a quarter of the original lower bound, mean profile energy at most one, and bounded moments. -/
private theorem smooth_bounds [NeZero p] {Dg : Type} [Fintype Dg] [Nonempty Dg]
    (G : RotationMap A Dg) (hG : G.toSimpleGraph.Connected) (f : (Fin p → A) → Y)
    (hE : ∀ i, coordEnergy G f i = 1) {h : ℝ} (hpv : p * h < pv f univ)
    (hK : (1 - keep A K 1) * (Fintype.card A ^ 3 * Fintype.card Dg) ≤ h / 16)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hη : keep A K 1 ^ 2 * (1 + η * (2 + keep A K 1 * ((Fintype.card A : ℝ) - 1))) ≤
      1 + η / 2) :
    p * (h / 4) ≤ pv (smooth K 1 f) univ ∧
      (single hY (smooth K 1 f)).profE (profEnergy (energyW G)) ≤ 1 ∧
      (single hY (smooth K 1 f)).profE (profMoment (2 + η)) ≤
        Fintype.card A ^ 2 * (Fintype.card A ^ 3 * Fintype.card Dg : ℝ) ^ ((2 + η) / 2) := by
  set c₃ : ℝ := Fintype.card A ^ 3 * Fintype.card Dg
  have hkeep := sub_nonneg.mpr (keep_le_one (A := A) K 1)
  have hh : 0 ≤ h := by nlinarith [mul_nonneg hkeep (by positivity : 0 ≤ c₃)]
  refine ⟨?_, ?_, ?_⟩
  · have hs := sqrt_pv_univ_le_smooth (K := K) one_pos f
    have hd : (1 - keep A K 1) * ∑ i, pv f {i} ≤ p * h / 16 := by
      calc
        _ ≤ (1 - keep A K 1) * ∑ _ : Fin p, c₃ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => by simpa only [hE, mul_one] using pv_singleton_le G hG f i)
          hkeep
        _ = p * ((1 - keep A K 1) * c₃) := by simp [mul_left_comm]
        _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hK (by positivity)
    have hsd : √((1 - keep A K 1) * ∑ i, pv f {i}) ≤ √(p * h) / 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt (by positivity)]
      norm_num
      exact hd
    rw [← Real.sqrt_le_sqrt_iff (pv_nonneg _ _), ← mul_div_assoc,
      Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [hs, Real.sqrt_le_sqrt hpv.le, hsd]
  · refine (profE_energy_smooth_le hY one_pos (energyW G) (energyW_nonneg G) f).trans
      (le_of_eq ?_)
    rw [profE_energy_single G hY f]
    simp only [hE, Finset.expect_const univ_nonempty]
  · refine (profE_moment_smooth_le hY one_pos hη0 hη1 hη f).trans ?_
    calc 𝔼 i, ∑ a, ∑ b, (𝔼 x, prof f i x a b ^ 2) ^ ((2 + η) / 2)
        ≤ 𝔼 _i : Fin p, ∑ _a : A, ∑ _b : A, c₃ ^ ((2 + η) / 2) := by
          refine Finset.expect_le_expect fun i _ => Finset.sum_le_sum fun a _ =>
            Finset.sum_le_sum fun b _ => Real.rpow_le_rpow
              (Finset.expect_nonneg fun _ _ => sq_nonneg _) ?_ (by linarith)
          simpa only [hE, mul_one] using expect_prof_sq_le G hG f i a b
      _ = _ := by
          rw [Finset.expect_const univ_nonempty]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-! ### Rescaling and connectivity -/

omit [DecidableEq A] in
/-- Rescale an orbit placement with a strict energy gap so that every coordinate
has unit energy. The gap excludes the constant case, even before rescaling. -/
private theorem normalized_placement [NeZero p] {Dg : Type} [Fintype Dg] [Nonempty Dg]
    (G : RotationMap A Dg) (hG : G.toSimpleGraph.Connected) (hy : M.Mem Y)
    (g : Orbit p A → Y) {h : ℝ} (hg : p * h * walkEnergy G g < indepEnergy g) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : M.Mem Z) (f : (Fin p → A) → Z),
      (∀ i, coordEnergy G f i = 1) ∧ p * h < pv f univ := by
  set f : (Fin p → A) → Y := fun x => g (RotationOrbit.mk x)
  set E := walkEnergy G g
  have hE : ∀ i, coordEnergy G f i = E := fun i => (walkEnergy_eq_coordEnergy G g i).symm
  have hpvf : pv f univ = indepEnergy g := by rw [pv_univ_eq, indepEnergy_eq]
  rw [← hpvf] at hg
  -- Zero walk energy would make every coordinate constant.
  have hE0 : 0 < E := by
    have nonneg : 0 ≤ E := by unfold E walkEnergy; positivity
    refine nonneg.lt_of_ne fun hz => ?_
    rw [← hz, mul_zero] at hg
    refine hg.not_ge ((pv_le_sum_pv_singleton f univ).trans (Finset.sum_nonpos fun i _ => ?_))
    exact (pv_singleton_le G hG f i).trans (by rw [hE, ← hz, mul_zero])
  -- rescale to unit energy
  set c := 1 / √E
  have : Fact (0 < c) := ⟨by positivity⟩
  have hc2 : c ^ 2 * E = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt hE0.le, div_mul_cancel₀ _ hE0.ne']
  set f' : (Fin p → A) → Rescaled c Y := Rescaled.of ∘ f
  refine ⟨Rescaled c Y, inferInstance, M.rescale _ c hy, f', fun i => ?_, ?_⟩
  · have hscale : coordEnergy G f' i = c ^ 2 * coordEnergy G f i := by
      unfold coordEnergy
      simp only [f', Function.comp_apply, Rescaled.dist_of, mul_pow, ← Finset.mul_expect]
    rw [hscale, hE, hc2]
  · have hscale : pv f' univ = c ^ 2 * pv f univ := by
      unfold pv
      simp only [f', Function.comp_apply, Rescaled.dist_of, mul_pow, ← Finset.mul_expect]
    rw [hscale]
    calc
      _ = c ^ 2 * (p * h * E) := by rw [mul_left_comm, hc2, mul_one]
      _ < _ := mul_lt_mul_of_pos_left hg (by positivity)

omit [Nonempty A] in
/-- The Euclidean comparison connects any two vertices: otherwise a unit vector placed on the
vertices reachable from the first would have zero energy and positive pair variance. -/
private theorem reachable_of_euclidean {Dg : Type} [Fintype Dg] (G : RotationMap A Dg) {b : ℝ}
    (heuc : ∀ v : A → EuclideanSpace ℝ (A × A), profVar (fun a c => ‖v c - v a‖) ≤
      b * profEnergy (energyW G) fun a c => ‖v c - v a‖) (a c : A) :
    G.toSimpleGraph.Reachable a c := by
  classical
  by_contra hac
  let v : A → EuclideanSpace ℝ (A × A) := fun x =>
    if G.toSimpleGraph.Reachable a x then EuclideanSpace.single (a, a) 1 else 0
  have hE : profEnergy (energyW G) (fun x y => ‖v y - v x‖) = 0 := by
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : G.toSimpleGraph.Reachable x y
    · have hv : v y = v x := by
        simp only [v, show G.toSimpleGraph.Reachable a y ↔ G.toSimpleGraph.Reachable a x from
          ⟨fun h => h.trans hxy.symm, fun h => h.trans hxy⟩]
      simp [hv]
    · have hcount : G.edgeCount x y = 0 :=
        not_not.mp (hxy ∘ RotationMap.reachable_of_edgeCount_ne_zero)
      simp [energyW, hcount]
  have hV : 0 < profVar fun x y => ‖v y - v x‖ :=
    Finset.expect_pos' (fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _)
      ⟨a, mem_univ _, Finset.expect_pos' (fun _ _ => sq_nonneg _) ⟨c, mem_univ _, by simp [v, hac]⟩⟩
  have h := heuc v
  rw [hE, mul_zero] at h
  exact h.not_gt hV

/-! ### Graph families with both comparisons -/

open Filter Topology in
/-- A step of the proof of [OpenAI2026HamiltonianPermanent, Lemma 6.3] (#8623), not the lemma: the
comparison on Euclidean tables, which the lemma obtains by superposing expanders, is assumed here.
Let a family of Hadamard spaces have no ports. Then no family of `D`-regular multigraphs of
unbounded order has a common comparison `V ≤ b E` of the pair variance and the mean squared arc
length on all power-realizable tables and all Euclidean tables of its vertices. -/
theorem false_of_graphs {ι : Type*} (X : ι → Type) [∀ i, MetricSpace (X i)]
    (hmem : ∀ i, M.Mem (X i)) (hno : ¬RotationMap.HasPorts X) {Dg : Type} [Fintype Dg] {b : ℝ}
    (fam : ∀ N : ℕ, ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (G : RotationMap A Dg),
      N ≤ Fintype.card A ∧
        (∀ ρ : A → A → ℝ, M.PowerRealizable ρ → profVar ρ ≤ b * profEnergy (energyW G) ρ) ∧
        ∀ v : A → EuclideanSpace ℝ (A × A), profVar (fun a c => ‖v c - v a‖) ≤
          b * profEnergy (energyW G) fun a c => ‖v c - v a‖) :
    False := by
  have hcat : ∀ i, CompleteCAT0Space (X i) := fun i => M.cat0 _ (hmem i)
  set B := max b 0
  set L := Real.logb 2 (Fintype.card Dg + 1)
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by simp)
  have hC₂ : (0 : ℝ) < C₂ := by norm_num
  set T₀ : ℝ := max (16 * C₂ * (2 + L)) ((B + 2) * (8 * C₂ * (1 + L) * 16))
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ T₀)
  obtain ⟨A, _, _, G, hNA, hpow, heuc⟩ := fam (max N 2)
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a, c, hac⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card A)
  have hG : G.toSimpleGraph.Connected := ⟨reachable_of_euclidean G heuc⟩
  -- A walk between two distinct vertices uses a label.
  have : Nonempty Dg := by
    obtain ⟨w⟩ := hG.preconnected a c
    cases w with
    | nil => exact absurd rfl hac
    | cons h _ =>
      obtain ⟨-, d, -⟩ := (RotationMap.toSimpleGraph_adj G).1 h
      exact ⟨d⟩
  have mono (d : A → A → ℝ) (h : profVar d ≤ b * profEnergy (energyW G) d) :
      profVar d ≤ B * profEnergy (energyW G) d :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => mul_nonneg (energyW_nonneg G _ _) (sq_nonneg _)))
  set n := (Fintype.card A : ℝ)
  have hℓ : T₀ ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    exact hN.trans (Nat.cast_le.mpr ((le_max_left _ _).trans hNA))
  obtain ⟨hsize, hmargin⟩ := max_le_iff.mp hℓ
  set h₀ := Real.logb 2 n / (8 * C₂ * (1 + L))
  have budget : B + 2 ≤ h₀ / 16 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    exact hmargin
  -- A sufficiently small redraw probability preserves the variance budget.
  have keepLim : Tendsto (fun K => keep A K 1) atTop (𝓝 1) := by
    simpa only [keep, Nat.cast_one, one_mul] using tendsto_natCast_div_add_atTop n
  obtain ⟨K, h1keep⟩ : ∃ K, (1 - keep A K 1) * (n ^ 3 * Fintype.card Dg) ≤ h₀ / 16 := by
    have lim := ((tendsto_const_nhds (x := (1 : ℝ))).sub keepLim).mul_const
      (n ^ 3 * Fintype.card Dg)
    exact (lim.eventually_le_const (by linarith [le_max_right b 0])).exists
  have hkeep1 : keep A K 1 < 1 := by
    simp only [Smoothing.keep, Nat.cast_one, one_mul]
    exact (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ (by positivity))
  -- At exponent two the moment inequality is strict, so it persists slightly above two.
  have near : ∀ᶠ η : ℝ in 𝓝 0,
      keep A K 1 ^ 2 * (1 + η * (2 + keep A K 1 * (n - 1))) < 1 + η / 2 := by
    apply ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
    simpa using pow_lt_one₀ (Smoothing.keep_nonneg K 1) hkeep1 (by decide : 2 ≠ 0)
  have pos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη0, hη1, hηc⟩ :=
    (pos.and (((gt_mem_nhds zero_lt_one).and near).filter_mono nhdsWithin_le_nhds)).exists
  refine false_of_placements (M := M) (energyW G) (energyW_nonneg G) (C₀ := B)
    (q := 2 + η) (h := h₀ / 4) (E₀ := 1) (Mq := n ^ 2 * (n ^ 3 * Fintype.card Dg) ^ ((2 + η) / 2))
    (le_max_right b 0) (by linarith only [hη0])
    (by linarith only [budget]) (fun p hp0 => ?_) (fun ρ hρ => mono _ (hpow ρ hρ))
    (fun v => mono _ (heuc v))
  have : NeZero p := ⟨hp0.ne'⟩
  obtain ⟨k, g, hg⟩ := exists_large_ratio (p := p) G hno hsize
  rw [mul_div_assoc] at hg
  obtain ⟨Y', _, hY', f', hE', hpv'⟩ := normalized_placement (h := h₀) G hG (hmem k) g hg
  have : CompleteCAT0Space Y' := M.cat0 _ hY'
  exact ⟨Y', inferInstance, hY', _,
    smooth_bounds hY' G hG f' hE' hpv' h1keep hη0.le hη1.le hηc.le⟩

end Cslib.CAT0.GridLaw
