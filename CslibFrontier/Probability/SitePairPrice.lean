/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import CslibFrontier.Probability.LogisticMeasure
public import CslibFrontier.Probability.SitePairLaw
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SpanningRecovery
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank

/-!
# Recovering the rooted two-line price

The two-line exterior formula gives the single-site marginal and the asymptotics used in
[OpenAI2026HamiltonianPermanent, Sections 10.1–10.2]. The latter follow for two full lines
by reducing both limits to the corresponding single-supplier calculation.

## Main definitions

* `HasPairPrices` prescribes a normalized two-line price at distinct sites.

## Main results

* `HasPairPrices.dim_atom` identifies each threshold dimension with a logistic tail.
* `HasPairPrices.tendsto_rootVal_sub` gives the high-bias limit for finite lists.
* `HasPairPrices.tendsto_rootVal` gives the low-bias limit for spanning lists.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory Set Filter Topology

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

open Cslib.SubspaceExpr.SupplierValue

universe u

variable {K : Type u} {Z : Type*} [Field K] [MetricSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- The price of two full lines at distinct sites in a one-dimensional target, with the
bias of the second line normalized to zero. -/
@[expose] def HasPairPrices : Prop :=
  ∀ y z : Z, y ≠ z → ∀ b : ℝ, V.val (pairLines K) (pairLabels (y, b) (z, 0)) =
    dist y z * Real.softplus (b / dist y z)

/-- Bias translation turns the two-line price against the cone tip into the single-site
root price at every root bias. -/
private theorem HasPairPrices.rootVal (h : V.HasPairPrices) {y : Z} (hy : y ≠ C.tip) (t s : ℝ) :
    V.rootVal (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => (y, t)) s =
      s + dist y C.tip * Real.log (1 + Real.exp ((t - s) / dist y C.tip)) := by
  let lab := pairLabels (y, t - s) (C.tip, 0)
  have hs := V.val_shift (pairLines K) lab
    (iSup_root (fun _ : Unit => (⊤ : Submodule K (Unit → K)))) s
  have he : (fun i => ((lab i).1, (lab i).2 + s)) = pairLabels (y, t) (C.tip, s) := by
    funext i
    cases i <;> simp [lab, pairLabels]
  rw [he] at hs
  change V.val (pairLines K) (pairLabels (y, t) (C.tip, s)) = _
  rw [hs, show V.val (pairLines K) lab = _ from h y C.tip hy (t - s)]
  simp [Real.softplus, add_comm]

variable {V} in
/-- The atom dimensions at a site give the logistic law at its distance from the cone tip.
The scale-zero case is the point mass at zero. -/
theorem HasPairPrices.dim_atom (h : V.HasPairPrices) (y : Z) (t : ℝ) :
    V.toDimCalculus.dim (PPExpr.atom (y, -t)) =
      (Logistic.scaledMeasure (dist y C.tip)).real (Ioi t) := by
  by_cases hy : y = C.tip
  · subst y
    rw [dist_self, V.dim_atom_tip, Logistic.scaledMeasure]
    simp only [zero_mul, Measure.map_const, measure_univ, one_smul]
    by_cases ht : t < 0 <;> simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, ht]
  have hr := dist_pos.mpr hy
  rw [V.dim_atom_of_root_price y (-t) hr (fun s _ => h.rootVal V hy (-t) s), neg_div,
    Logistic.scaledMeasure_real_Ioi hr]

private abbrev line (K : Type*) [Field K] : Unit → Submodule K (Unit → K) := fun _ => ⊤
private abbrev oneLabel (j : Z × ℝ) : Unit → Z × ℝ := fun _ => j

private theorem pathConnected (C : SiteCone Z) : PathConnectedSpace Z := by
  have path (z : Z) : Path C.tip z :=
    ⟨⟨fun t => C.dil t z, (C.continuous_dil z).comp continuous_subtypeVal⟩,
      C.dil_zero z, C.dil_one z⟩
  exact ⟨⟨C.tip⟩, fun y z => ⟨(path y).symm.trans (path z)⟩⟩

private theorem single_zero [Nontrivial Z] (h : V.HasPairPrices) (y : Z) :
    V.val (line K) (oneLabel (y, 0)) = 0 := by
  let : PathConnectedSpace Z := pathConnected (C := C)
  let p := fun z : Z => V.val (pairLines K) (pairLabels (y, 0) (z, 0))
  have hc : Continuous p := by
    apply (V.continuous_val (pairLines K) (iSup_root (line K))).comp
    apply continuous_pi
    intro i
    cases i
    · exact continuous_const
    · exact continuous_id.prodMk continuous_const
  have he : Tendsto p (𝓝[≠] y) (𝓝 0) := by
    have hlim : Tendsto (fun z => dist y z * Real.softplus 0) (𝓝[≠] y) (𝓝 0) := by
      simpa using (((continuous_const (y := y)).dist continuous_id).continuousAt
        (x := y)).continuousWithinAt.tendsto.mul_const (Real.softplus 0)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [p, zero_div] using (h y z (Ne.symm hz) 0).symm
  have hp : p y = 0 := tendsto_nhds_unique hc.continuousAt.continuousWithinAt.tendsto he
  have hm := V.val_congr (pairLines K) (pairLabels (y, 0) (y, 0)) (line K) (oneLabel (y, 0))
    (fun ℓ => by simp only [pairLines, pairLabels, labSum_sumElim, sup_idem])
  exact hm.symm.trans hp

private theorem pair_comm (j k : Z × ℝ) :
    V.val (pairLines K) (pairLabels j k) = V.val (pairLines K) (pairLabels k j) :=
  V.val_congr _ _ _ _ fun ℓ => by simp only [pairLines, pairLabels, labSum_sumElim, sup_comm]

/-- A single spanning line at any site has value equal to its bias. -/
private theorem HasPairPrices.val_single (h : V.HasPairPrices) (y : Z) (t : ℝ) :
    V.val (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => (y, t)) = t := by
  cases subsingleton_or_nontrivial Z with
  | inl hs =>
    simpa [hs.elim y C.tip] using (V.val_root (E := Unit → K) t)
  | inr _ =>
    have hshift := V.val_shift (line K) (oneLabel (y, 0)) (show ⨆ i, line K i = ⊤ from iSup_const) t
    simpa only [oneLabel, zero_add, single_zero V h y, Module.finrank_fintype_fun_eq_card,
      Fintype.card_unit, Nat.cast_one, mul_one] using hshift

private theorem tendsto_cost_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun u => r * Real.softplus (u / r)) atBot (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const hr)
  have hlog := (Real.continuousAt_log (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.comp
    (show Tendsto (fun u : ℝ => 1 + Real.exp (u / r)) atBot (𝓝 1) by simpa using he.const_add 1)
  simpa only [Real.softplus, Function.comp_def, Real.log_one, mul_zero] using hlog.const_mul r

/-- The full line has vanishing excess at high root bias and recovers its own bias at low
root bias, including when its site is the cone tip. -/
private theorem HasPairPrices.rootVal_single_limits (hp : V.HasPairPrices) (y : Z) (t : ℝ) :
    let A := fun _ : Unit => (⊤ : Submodule K (Unit → K))
    let lab := fun _ : Unit => (y, t)
    Tendsto (fun s => V.rootVal A lab s - s) atTop (𝓝 0) ∧
      Tendsto (V.rootVal A lab) atBot (𝓝 t) := by
  dsimp only
  by_cases hy : y = C.tip
  · subst y
    have hcost (s : ℝ) : V.rootVal (line K) (oneLabel (C.tip, t)) s = max t s := by
      change V.val (pairLines K) (pairLabels (C.tip, t) (C.tip, s)) = _
      have hred (a b : ℝ) (hle : b ≤ a) :
          V.val (pairLines K) (pairLabels (C.tip, a) (C.tip, b)) = a := by
        have h := V.val_add_redundant (line K) (oneLabel (C.tip, a)) iSup_const
          ⊤ C.tip hle (le_labSum (line K) (oneLabel (C.tip, a)) ())
        simpa only [pairLines, pairLabels, line, oneLabel, V.val_root,
          Module.finrank_fintype_fun_eq_card, Fintype.card_unit, Nat.cast_one, mul_one] using h
      rcases le_total s t with h | h
      · rw [max_eq_left h, hred t s h]
      · rw [max_eq_right h, pair_comm, hred s t h]
    constructor
    · exact tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun s hs => by
        change 0 = V.rootVal _ _ s - s
        rw [hcost, max_eq_right hs, sub_self])
    · exact tendsto_const_nhds.congr' ((eventually_le_atBot t).mono fun s hs => by
        rw [hcost, max_eq_left hs])
  let r := dist y C.tip
  have hr : 0 < r := dist_pos.mpr hy
  have hcost (s : ℝ) : V.rootVal (line K) (oneLabel (y, t)) s =
      s + r * Real.softplus ((t - s) / r) := hp.rootVal V hy t s
  constructor
  · have hT : Tendsto (fun s : ℝ => t - s) atTop atBot := tendsto_atBot.mpr fun k =>
      (eventually_ge_atTop (t - k)).mono fun s hs => by linarith
    refine ((tendsto_cost_zero hr).comp hT).congr fun s => ?_
    dsimp only [Function.comp_apply]
    rw [hcost]
    ring
  · have hT : Tendsto (fun s : ℝ => s - t) atBot atBot := tendsto_atBot.mpr fun k =>
      (eventually_le_atBot (t + k)).mono fun s hs => by linarith
    have hlim := (tendsto_cost_zero hr).comp hT
    refine (show Tendsto (fun s : ℝ => t + r * Real.softplus ((s - t) / r)) atBot (𝓝 t) by
      simpa using hlim.const_add t).congr fun s => ?_
    rw [hcost, Real.softplus_eq_add_softplus_neg ((t - s) / r)]
    rw [← neg_div, neg_sub]
    field_simp
    ring

private theorem scalar_limits (h : V.HasPairPrices) (j : Z × ℝ) :
    let A := fun _ : Unit => (⊤ : Submodule K K)
    V.val A (fun _ => j) = j.2 ∧
      Tendsto (fun s => V.rootVal A (fun _ => j) s - s) atTop (𝓝 0) ∧
      Tendsto (V.rootVal A (fun _ => j)) atBot (𝓝 j.2) := by
  dsimp only
  let e := LinearEquiv.funUnique Unit K K
  have hm : (fun i => (line K i).map e.toLinearMap) = (fun _ : Unit => (⊤ : Submodule K K)) := by
    funext i
    simp [line, Submodule.map_top, LinearEquiv.range]
  have hv := V.val_map e (line K) (fun _ => j)
  have hr := V.rootVal_map (line K) (fun _ => j) e
  rw [hm] at hv hr
  rw [hv, hr]
  exact ⟨h.val_single V j.1 j.2, h.rootVal_single_limits V j.1 j.2⟩

variable {V} {E : Type u} {σ : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [Fintype σ]

/-- Prices of distinct pairs determine the high-root limit for every finite list. -/
theorem HasPairPrices.tendsto_rootVal_sub (h : V.HasPairPrices)
    (A : σ → Submodule K E) (lab : σ → Z × ℝ) :
    Tendsto (fun s => V.rootVal A lab s - s * Module.finrank K E) atTop (𝓝 0) :=
  V.tendsto_rootVal_sub_of_singletons A lab fun i => (V.scalar_limits h (lab i)).2.1

/-- Prices of distinct pairs determine the low-root limit for every spanning list. -/
theorem HasPairPrices.tendsto_rootVal (h : V.HasPairPrices)
    (A : σ → Submodule K E) (lab : σ → Z × ℝ) (hA : ⨆ i, A i = ⊤) :
    Tendsto (V.rootVal A lab) atBot (𝓝 (V.val A lab)) := by
  apply V.tendsto_rootVal_of_singletons A lab hA
  intro i
  rw [(V.scalar_limits h (lab i)).1]
  exact (V.scalar_limits h (lab i)).2.2

end Cslib.SubspaceExpr.AdditiveSupplierValue
