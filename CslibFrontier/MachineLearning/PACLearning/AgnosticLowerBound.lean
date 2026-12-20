/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.MachineLearning.PACLearning.VCLowerBound
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.Minimax.Assouad
import CslibFrontier.Probability.Minimax.LeCam
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative realizable and agnostic PAC sample-complexity lower bounds

This module formalizes the remaining quantitative lower-bound halves of the fundamental theorem of
statistical learning [ShalevShwartzBenDavid2014, Theorem 6.8] for arbitrary binary concept classes
on domains with measurable singletons, valid for both deterministic and randomized learners:

1. **Realizable confidence lower bound `Ω(log (1 / δ) / ε)`:**
   Whenever `C` contains two concepts `c₀, c₁` that agree at a point `x₁` and disagree at another
   point `x₀`, every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) over a family containing the
   realizable distributions uses at least `log (1 / (2 δ)) / (4 ε)` examples
   (`realizable_log_lower_bound_randomized`). Combined with the EHKV dimension lower bound
   `VCLowerBound.card_le_of_isRPACLearnerFor` [EHKV1989, §3, Theorem 1], any shattered set `W` of
   size `|W| ≥ 2` forces `((|W| - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ m` for `ε ≤ 1 / 8`,
   `δ < 1 / 14` (`realizable_sample_complexity_lower_bound_randomized`).
2. **Agnostic confidence lower bound `Ω(log (1 / δ) / ε²)`:**
   Whenever `C` contains two concepts differing at a single point `x₀`, two-point Le Cam testing
   [LeCam1973] coupled with Bhattacharyya tensorization on `m` i.i.d. biased-coin labels
   (`Cslib.Probability.PMF.bhattacharyya_iid`) yields `log (1 / (4 δ)) / (8 ε²) ≤ m` for every
   randomized agnostic `(ε, δ)`-PAC learner with `ε ≤ 1 / 4`
   (`agnostic_log_lower_bound_randomized`).
3. **Agnostic VC-dimension lower bound `Ω(d / ε²)`:**
   On any finite set `W` shattered by `C`, Assouad's hypercube lemma
   (`Cslib.Probability.PMF.assouad_avg_ge`) [Assouad1983] [Tsybakov2009, Section 2.7.2,
   Theorem 2.12] combined with i.i.d. Hellinger subadditivity
   (`Cslib.Probability.PMF.dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist`) yields
   `(1 - 4 δ)² |W| / (128 ε²) ≤ m` for every randomized agnostic `(ε, δ)`-PAC learner with
   `ε ≤ 1 / 4` and `δ ≤ 1 / 4` (`agnostic_vc_lower_bound_randomized`).
4. **Combined agnostic lower bound `Ω((d + log (1 / δ)) / ε²)`:**
   Combining the dimension and confidence bounds yields
   `(|W| + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m` for every nonempty shattered `W`, `ε ≤ 1 / 4`,
   `δ ≤ 1 / 8` (`agnostic_sample_complexity_lower_bound_randomized`), together with `vcDim` and
   `sampleComplexity` / `rsampleComplexity` corollaries (`sampleComplexity_univ_ge_of_vcDim`,
   `rsampleComplexity_univ_ge_of_vcDim`).

All bounds restrict the learner to a finite subdomain via `IsRPACLearnerFor.restrictDomain`
(`VCLowerBound.lean`), so no measurability assumption on the concepts in `C` is needed.

## Main results

* `realizable_log_lower_bound_randomized`, `realizable_log_lower_bound`,
  `realizable_log_lower_bound_of_setShatters_randomized`: realizable `Ω(log (1 / δ) / ε)` lower
  bound.
* `realizable_sample_complexity_lower_bound_randomized`,
  `realizable_sample_complexity_lower_bound`, `sampleComplexity_realizable_ge_of_vcDim`,
  `rsampleComplexity_realizable_ge_of_vcDim`: combined realizable `Ω((d + log (1 / δ)) / ε)`
  lower bound.
* `agnostic_log_lower_bound_randomized`, `agnostic_log_lower_bound`,
  `agnostic_log_lower_bound_of_setShatters_randomized`: agnostic `Ω(log (1 / δ) / ε²)` lower
  bound.
* `agnostic_vc_lower_bound_randomized`, `agnostic_vc_lower_bound`: agnostic `Ω(d / ε²)` lower
  bound.
* `agnostic_sample_complexity_lower_bound_randomized`, `agnostic_sample_complexity_lower_bound`,
  `sampleComplexity_univ_ge_of_vcDim`, `rsampleComplexity_univ_ge_of_vcDim`: combined agnostic
  `Ω((d + log (1 / δ)) / ε²)` lower bound.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 6.8.
* [A. Ehrenfeucht, D. Haussler, M. Kearns, L. Valiant,
  *A General Lower Bound on the Number of Examples Needed for Learning*][EHKV1989], §3, Theorem 1.
* [A. B. Tsybakov, *Introduction to Nonparametric Estimation*][Tsybakov2009], Section 2.7.2,
  Theorem 2.12.
* [L. Le Cam, *Convergence of Estimates Under Dimensionality Restrictions*][LeCam1973]
* [P. Assouad, *Densité et dimension*][Assouad1983]
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal unitInterval Cslib.Probability.PMF

namespace Cslib.MachineLearning.PACLearning

/-! ### Elementary analytic and finite-`PMF` helpers -/

section Helpers

private theorem one_sub_dist_ge_bhattacharyya_sq_div_two {β : Type*} [Fintype β]
    (p q : PMF β) :
    Cslib.Probability.PMF.bhattacharyya p q ^ 2 / 2 ≤ 1 - dist p q := by
  set B := Cslib.Probability.PMF.bhattacharyya p q
  have h := Cslib.Probability.PMF.dist_sq_le_hellingerSq_mul_two_sub p q
  rw [Cslib.Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya] at h
  have hsq2 : dist p q ^ 2 ≤ (1 - B ^ 2 / 2) ^ 2 := by
    nlinarith [Cslib.Probability.PMF.bhattacharyya_nonneg p q,
      Cslib.Probability.PMF.bhattacharyya_le_one p q]
  nlinarith [dist_nonneg (x := p) (y := q), Cslib.Probability.PMF.bhattacharyya_le_one p q]

private theorem one_sub_sqrt_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    1 - Real.sqrt (1 - u) ≤ u := by
  linarith [Real.le_sqrt_of_sq_le (show (1 - u) ^ 2 ≤ 1 - u by nlinarith)]

private theorem measure_pi_toMeasure_eq_iid_toMeasure {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF β) (m : ℕ) :
    Measure.pi (fun _ : Fin m => p.toMeasure) = (Cslib.Probability.PMF.iid p m).toMeasure := by
  rw [Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.toMeasure_pi]

private theorem pmf_toMeasure_apply_eq_toOuterMeasure {β : Type*} [Finite β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF β) (E : Set β) :
    p.toMeasure E = p.toOuterMeasure E :=
  PMF.toMeasure_apply_eq_toOuterMeasure_apply p E.toFinite.measurableSet

private theorem pmf_toMeasure_toReal_eq_sum_ite {β : Type*} [Fintype β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (p : PMF β) (E : Set β)
    [DecidablePred (· ∈ E)] :
    (p.toMeasure E).toReal = ∑ a : β, (p a).toReal * if a ∈ E then (1 : ℝ) else 0 := by
  rw [pmf_toMeasure_apply_eq_toOuterMeasure,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]

private theorem finset_lintegral_le {Ω ι : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] [Fintype ι] {F : ι → Ω → ℝ≥0∞} {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hF_m : ∀ v, AEMeasurable (F v) Q)
    (hF : ∀ v, ∫⁻ ω, F v ω ∂Q ≤ ENNReal.ofReal δ)
    (hpt : ∀ ω, ENNReal.ofReal c ≤ ∑ v : ι, F v ω) :
    c ≤ (Fintype.card ι : ℝ) * δ :=
  (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
    calc ENNReal.ofReal c
        = ∫⁻ _ : Ω, ENNReal.ofReal c ∂Q := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ ω, (∑ v : ι, F v ω) ∂Q := lintegral_mono hpt
      _ = ∑ v : ι, ∫⁻ ω, F v ω ∂Q := lintegral_finsetSum' Finset.univ fun v _ => hF_m v
      _ ≤ ∑ _v : ι, ENNReal.ofReal δ := Finset.sum_le_sum fun v _ => hF v
      _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * δ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

private theorem two_point_lintegral_le {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {f₀ f₁ : Ω → ℝ≥0∞} {c δ : ℝ}
    (hδ0 : 0 ≤ δ) (hf₀_m : AEMeasurable f₀ Q) (hf₁_m : AEMeasurable f₁ Q)
    (hf₀ : ∫⁻ ω, f₀ ω ∂Q ≤ ENNReal.ofReal δ)
    (hf₁ : ∫⁻ ω, f₁ ω ∂Q ≤ ENNReal.ofReal δ)
    (hpt : ∀ ω, ENNReal.ofReal c ≤ f₀ ω + f₁ ω) :
    c ≤ 2 * δ := by
  simpa only [Fintype.card_bool, Nat.cast_ofNat] using
    finset_lintegral_le (ι := Bool) (F := fun b => if b then f₀ else f₁) Q hδ0
      (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
      (fun ω => by simpa only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] using hpt ω)

private theorem eval_eq_bool_of_inter_eq {α : Type*} {c : α → Bool} {W T : Set α}
    (h : c ⁻¹' {true} ∩ W = T) {x : α} (hx : x ∈ W) :
    (c x = true) ↔ x ∈ T := by
  simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, hx, and_true,
    eq_iff_iff] using congrArg (x ∈ ·) h

private theorem exists_setShatters_card_eq_vcDim {α : Type*} {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) {k : ℕ} (hk : 1 ≤ k) (hvc : k ≤ vcDim C) :
    ∃ W : Finset α, W.card = vcDim C ∧ SetShatters C ↑W :=
  Nat.sSup_mem (Set.ne_empty_iff_nonempty.mp fun h => by
    have : k ≤ 0 := by simpa [vcDim, h] using hvc
    omega) hbdd

end Helpers

/-! ### Realizable `Ω(log (1 / δ) / ε)` and combined `Ω((d + log (1 / δ)) / ε)` lower bounds -/

section RealizableLog

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Finite-domain realizable confidence lower bound under an `AEMeasurable` dominating family `G`
of failure probabilities. -/
theorem realizable_log_lower_bound_of_dom [Finite α] {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  classical
  have hne : x₀ ≠ x₁ := fun h => hdiff (h ▸ heq)
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  let _ : Fintype α := Fintype.ofFinite α
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  let q2ε : I := ⟨2 * (ε : ℝ), by positivity, by linarith⟩
  let μ : PMF α := (Cslib.Probability.PMF.coin q2ε).map fun b => if b then x₀ else x₁
  have hμ₀ : μ x₀ = ENNReal.ofReal (2 * (ε : ℝ)) := by
    simp only [μ, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      hne, Cslib.Probability.PMF.coin_apply, q2ε, add_zero]
  have hμ₁ : μ x₁ = ENNReal.ofReal (1 - 2 * (ε : ℝ)) := by
    simp only [μ, PMF.map_apply, tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
      hne.symm, Cslib.Probability.PMF.coin_apply, q2ε, zero_add]
  let D₀ : PMF (α × Bool) := μ.map fun x => (x, c₀ x)
  let D₁ : PMF (α × Bool) := μ.map fun x => (x, c₁ x)
  have hD_apply (g : α → Bool) (x : α) (y : Bool) :
      (μ.map fun u => (u, g u)) (x, y) = if y = g x then μ x else 0 := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single x
      (fun _ _ hux => by simp [Ne.symm hux]) (fun h => absurd (Finset.mem_univ x) h)]
    by_cases hyg : y = g x <;> simp [hyg]
  have hD_real (g : α → Bool) (hg : g ∈ C) :
      IsRealizableBy (μ.map fun u => (u, g u)).toMeasure C := ⟨g, hg, by
    rw [error, pmf_toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_fintype]
    exact Finset.sum_eq_zero fun ⟨x, y⟩ _ => by
      by_cases hxy : y = g x <;> simp [Set.indicator_apply, hD_apply, hxy]⟩
  let S₁ : LabeledSample α Bool m := fun _ => (x₁, c₀ x₁)
  have hS₁_D (g : α → Bool) (hg : g x₁ = c₀ x₁) :
      Cslib.Probability.PMF.iid (μ.map fun u => (u, g u)) m S₁ =
        ENNReal.ofReal ((1 - 2 * (ε : ℝ)) ^ m) := by
    rw [Cslib.Probability.PMF.iid_apply,
      Finset.prod_congr rfl (g := fun _ => ENNReal.ofReal (1 - 2 * (ε : ℝ))) fun _ _ => by
        simp only [S₁, hg, hD_apply, ↓reduceIte, hμ₁],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 1 - 2 * (ε : ℝ))]
  have hε_lt : (↑ε.val : ℝ≥0∞) < ENNReal.ofReal (2 * (ε : ℝ)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hG₀ := hG D₀.toMeasure (h𝒟 (hD_real c₀ hc₀))
  have hG₁ := hG D₁.toMeasure (h𝒟 (hD_real c₁ hc₁))
  have hpow_le : (1 - 2 * (ε : ℝ)) ^ m ≤ 2 * (δ : ℝ) := by
    have hfail_ge (g : α → Bool) (ω : Ω) (hg : g ∈ C) (hg1 : g x₁ = c₀ x₁)
        (hne' : A ω S₁ x₀ ≠ g x₀) :
        ENNReal.ofReal ((1 - 2 * (ε : ℝ)) ^ m) ≤
          (Measure.pi fun _ : Fin m => (μ.map fun u => (u, g u)).toMeasure)
            {S : LabeledSample α Bool m |
              optimalError (μ.map fun u => (u, g u)).toMeasure C + ↑ε.val <
                error (μ.map fun u => (u, g u)).toMeasure (A ω S)} := by
      have herr : ENNReal.ofReal (2 * (ε : ℝ)) ≤
          error (μ.map fun u => (u, g u)).toMeasure (A ω S₁) := by
        rw [← hμ₀, ← show (μ.map fun u => (u, g u)) (x₀, g x₀) = μ x₀ by simp [hD_apply],
          ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact measure_mono (Set.singleton_subset_iff.mpr hne')
      rw [measure_pi_toMeasure_eq_iid_toMeasure, ← hS₁_D g hg1,
        ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact measure_mono <| Set.singleton_subset_iff.mpr <| by
        simpa only [Set.mem_ofPred_eq, (hD_real g hg).optimalError_eq_zero, zero_add] using
          hε_lt.trans_le herr
    refine two_point_lintegral_le Q hδ0.le hG₀.1 hG₁.1
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₀.2.1)
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₁.2.1) fun ω => ?_
    by_cases h0 : A ω S₁ x₀ ≠ c₀ x₀
    · exact ((hfail_ge c₀ ω hc₀ rfl h0).trans (hG₀.2.2 ω)).trans le_self_add
    · exact ((hfail_ge c₁ ω hc₁ heq.symm (not_ne_iff.mp h0 ▸ hdiff)).trans (hG₁.2.2 ω)).trans
        le_add_self
  have h2 := (pow_le_pow_left₀ (Real.exp_nonneg _)
    ((Real.exp_neg_le_one_sub_div_two (x := 4 * (ε : ℝ)) (by positivity) (by linarith)).trans_eq
      (by ring)) m).trans hpow_le
  real_log [h2]

/-- **Realizable confidence lower bound `Ω(log (1 / δ) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 6.8]: if `C` contains two concepts `c₀, c₁` that agree on
some point `x₁` and disagree on another point `x₀`, then every randomized `(ε, δ)`-PAC learner
(`ε ≤ 1 / 4`) over a family containing the realizable distributions uses at least
`log (1 / (2 δ)) / (4 ε)` examples. -/
theorem realizable_log_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  obtain ⟨Ω, _, Q, _, A, hA⟩ :=
    hlearn.restrictDomain (s := ({x₀, x₁} : Set α))
      (𝒟' := realizableDistributions (restrictDomain C ({x₀, x₁} : Set α)))
      fun _ hD => h𝒟 (isRealizableBy_map_inclusion hD)
  exact realizable_log_lower_bound_of_dom
    (x₀ := (⟨x₀, by simp⟩ : ({x₀, x₁} : Set α))) (x₁ := (⟨x₁, by simp⟩ : ({x₀, x₁} : Set α)))
    (mem_restrictDomain.mpr ⟨c₀, hc₀, rfl⟩) (mem_restrictDomain.mpr ⟨c₁, hc₁, rfl⟩)
    heq hdiff hε subset_rfl Q A _ fun D _ hD =>
      ⟨(hA D hD).1, (hA D hD).2, fun _ => le_rfl⟩

/-- Deterministic corollary of `realizable_log_lower_bound_randomized`. -/
theorem realizable_log_lower_bound {C : ConceptClass α Bool}
    {x₀ x₁ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C)
    (heq : c₀ x₁ = c₁ x₁) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m :=
  realizable_log_lower_bound_randomized.{_, 0} hc₀ hc₁ heq hdiff hε h𝒟
    hlearn.toIsRPACLearnerFor

/-- **Realizable confidence lower bound from a 2-point shattered set**: if `C` shatters a finite
set `W` of size `|W| ≥ 2`, every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) over a family
containing the realizable distributions uses at least `log (1 / (2 δ)) / (4 ε)` examples. -/
theorem realizable_log_lower_bound_of_setShatters_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  obtain ⟨c₀, hc₀, h0⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨c₁, hc₁, h1⟩ := hW {x₀} (Set.singleton_subset_iff.mpr hx₀)
  have h00 : c₀ x₀ = false := by simpa using eval_eq_bool_of_inter_eq h0 hx₀
  have h01 : c₀ x₁ = false := by simpa using eval_eq_bool_of_inter_eq h0 hx₁
  have h10 : c₁ x₀ = true := by simpa using eval_eq_bool_of_inter_eq h1 hx₀
  have h11 : c₁ x₁ = false := by simpa [hne.symm] using eval_eq_bool_of_inter_eq h1 hx₁
  exact realizable_log_lower_bound_randomized hc₀ hc₁ (by rw [h01, h11])
    (by rw [h00, h10]; decide) hε h𝒟 hlearn

/-- **Combined realizable PAC lower bound `Ω((d + log (1 / δ)) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 6.8] [EHKV1989, §3, Theorem 1]: if `C` shatters a finite set
`W` of size `|W| ≥ 2`, then every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`, `δ < 1 / 14`) over
a family containing the realizable distributions satisfies
`((|W| - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ m`. -/
theorem realizable_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hvc := card_le_of_isRPACLearnerFor hW hε hδ h𝒟 hlearn
  have hlog := realizable_log_lower_bound_of_setShatters_randomized hW hW2 (by linarith) h𝒟 hlearn
  rw [div_le_iff₀ (by positivity)] at hlog ⊢
  linarith

/-- Deterministic corollary of `realizable_sample_complexity_lower_bound_randomized`. -/
theorem realizable_sample_complexity_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m :=
  realizable_sample_complexity_lower_bound_randomized.{_, 0} hW hW2 hε hδ h𝒟
    hlearn.toIsRPACLearnerFor

/-- **Combined realizable randomized sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem rsampleComplexity_realizable_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C 𝒟}.Nonempty) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      rsampleComplexity C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd (by omega) hvc
  rw [← hWcard] at hvc ⊢
  exact realizable_sample_complexity_lower_bound_randomized hW hvc hε hδ h𝒟
    (Nat.sInf_mem hlearnable)

/-- **Combined realizable deterministic sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem sampleComplexity_realizable_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 2 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × Bool))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C 𝒟}.Nonempty) :
    (((vcDim C : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      sampleComplexity IsPACLearnerFor C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd (by omega) hvc
  rw [← hWcard] at hvc ⊢
  exact realizable_sample_complexity_lower_bound hW hvc hε hδ h𝒟 (Nat.sInf_mem hlearnable)

end RealizableLog

/-! ### Agnostic `Ω(log (1 / δ) / ε²)` lower bound via Bhattacharyya–Le Cam -/

section AgnosticLog

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Error of a single-point biased-coin label distribution `(coin p).map (x₀, ·)`. -/
private theorem pointCoin_error [Finite α] (x₀ : α) (p : I) (h : α → Bool) :
    error ((Cslib.Probability.PMF.coin p).map (x₀, ·)).toMeasure h =
      if h x₀ then ENNReal.ofReal (1 - (p : ℝ)) else ENNReal.ofReal (p : ℝ) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [error, pmf_toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀
      (fun _ _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
      (fun h0 => absurd (Finset.mem_univ x₀) h0),
    Fintype.sum_bool]
  by_cases hx : h x₀ = true <;> simp [hx, Cslib.Probability.PMF.coin_apply]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
/-- Bhattacharyya affinity of two opposite-bias single-point coin laws `(1/2 ± ε)` equals
`√(1 - 4 ε²)`. -/
private theorem pointCoin_bhattacharyya [Finite α] (x₀ : α)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) :
    Cslib.Probability.PMF.bhattacharyya
        ((Cslib.Probability.PMF.coin ⟨1 / 2 - ε, by linarith, by linarith⟩).map (x₀, ·))
        ((Cslib.Probability.PMF.coin ⟨1 / 2 + ε, by linarith, by linarith⟩).map (x₀, ·)) =
      Real.sqrt (1 - 4 * ε ^ 2) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Cslib.Probability.PMF.bhattacharyya_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x₀
      (fun _ _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
      (fun h0 => absurd (Finset.mem_univ x₀) h0)]
  simp only [Fintype.sum_bool, PMF.map_apply, tsum_fintype, Prod.mk.injEq, true_and,
    ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, add_zero, zero_add,
    Cslib.Probability.PMF.coin_apply_toReal]
  rw [show (1 / 2 - ε) * (1 / 2 + ε) = (1 - 4 * ε ^ 2) / 4 by ring,
    show (1 - (1 / 2 - ε)) * (1 - (1 / 2 + ε)) = (1 - 4 * ε ^ 2) / 4 by ring,
    Real.sqrt_div (by nlinarith : (0 : ℝ) ≤ 1 - 4 * ε ^ 2),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  ring

/-- Finite-domain agnostic confidence lower bound under an `AEMeasurable` dominating family `G` of
failure probabilities. -/
theorem agnostic_log_lower_bound_of_dom [Finite α] {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  have hmem_val (b : Bool) : ∃ c ∈ C, c x₀ = b := by
    cases h0 : c₀ x₀ <;> cases h1 : c₁ x₀ <;> cases b <;>
      first | exact absurd (h0.trans h1.symm) hdiff | exact ⟨c₀, hc₀, h0⟩ | exact ⟨c₁, hc₁, h1⟩
  let _ : Fintype α := Fintype.ofFinite α
  let pLo : I := ⟨1 / 2 - (ε : ℝ), by linarith, by linarith⟩
  let pHi : I := ⟨1 / 2 + (ε : ℝ), by linarith, by linarith⟩
  let q₀ : PMF (α × Bool) := (Cslib.Probability.PMF.coin pLo).map (x₀, ·)
  let q₁ : PMF (α × Bool) := (Cslib.Probability.PMF.coin pHi).map (x₀, ·)
  have hopt_q (p : I) (b : Bool) (hb : (if b then 1 - (p : ℝ) else (p : ℝ)) = 1 / 2 - (ε : ℝ))
      (hnb : (if !b then 1 - (p : ℝ) else (p : ℝ)) = 1 / 2 + (ε : ℝ)) :
      optimalError ((Cslib.Probability.PMF.coin p).map (x₀, ·)).toMeasure C =
        ENNReal.ofReal (1 / 2 - (ε : ℝ)) :=
    le_antisymm
      (let ⟨c, hc, hcx⟩ := hmem_val b
       (iInf₂_le c hc).trans_eq <| by
         rw [pointCoin_error, hcx]
         cases b <;> simp_all)
      (le_iInf₂ fun h _ => by
        rw [pointCoin_error]
        cases hb' : b <;> cases h x₀ <;>
          simp only [hb', Bool.not_false, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte] at hb hnb ⊢ <;>
          exact ENNReal.ofReal_le_ofReal (by linarith))
  have hopt₀ : optimalError q₀.toMeasure C = ENNReal.ofReal (1 / 2 - (ε : ℝ)) :=
    hopt_q pLo false (by simp [pLo]) (by simp [pLo]; ring)
  have hopt₁ : optimalError q₁.toMeasure C = ENNReal.ofReal (1 / 2 - (ε : ℝ)) :=
    hopt_q pHi true (by simp [pHi]; ring) (by simp [pHi])
  have hbc_iid : Cslib.Probability.PMF.bhattacharyya
      (Cslib.Probability.PMF.iid q₀ m) (Cslib.Probability.PMF.iid q₁ m) ^ 2 =
      (1 - 4 * (ε : ℝ) ^ 2) ^ m := by
    rw [Cslib.Probability.PMF.bhattacharyya_iid, pointCoin_bhattacharyya x₀ hε0.le hε, ← pow_mul,
      mul_comm m 2, pow_mul, Real.sq_sqrt (by nlinarith)]
  have hG₀ := hG q₀.toMeasure
  have hG₁ := hG q₁.toMeasure
  have hle_2δ : (1 - 4 * (ε : ℝ) ^ 2) ^ m / 2 ≤ 2 * (δ : ℝ) := by
    refine two_point_lintegral_le Q hδ0.le hG₀.1 hG₁.1
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₀.2.1)
      (by simpa [ENNReal.ofReal_coe_nnreal] using hG₁.2.1) fun ω => ?_
    set E₀ : Set (LabeledSample α Bool m) :=
      {S | optimalError q₀.toMeasure C + ↑ε.val < error q₀.toMeasure (A ω S)}
    set E₁ : Set (LabeledSample α Bool m) :=
      {S | optimalError q₁.toMeasure C + ↑ε.val < error q₁.toMeasure (A ω S)}
    have hsep (S : LabeledSample α Bool m) :
        (1 : ℝ) ≤ (if S ∈ E₀ then 1 else 0) + (if S ∈ E₁ then 1 else 0) := by
      have hlt : ENNReal.ofReal (1 / 2 - (ε : ℝ)) + ↑ε.val < ENNReal.ofReal (1 / 2 + (ε : ℝ)) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) hε0.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      have hmem : S ∈ E₀ ∨ S ∈ E₁ := by
        cases hval : A ω S x₀
        · exact Or.inr (by simpa only [E₁, Set.mem_ofPred_eq, hopt₁, q₁, pointCoin_error, hval,
            Bool.false_eq_true, ↓reduceIte, pHi] using hlt)
        · exact Or.inl (by simpa only [E₀, Set.mem_ofPred_eq, hopt₀, q₀, pointCoin_error, hval,
            ↓reduceIte, pLo, show 1 - (1 / 2 - (ε : ℝ)) = 1 / 2 + (ε : ℝ) by ring] using hlt)
      rcases hmem with h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> norm_num
    have hlecam := Cslib.Probability.PMF.leCam_add_ge
      (Cslib.Probability.PMF.iid q₀ m) (Cslib.Probability.PMF.iid q₁ m)
      (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) hsep
    rw [one_mul, ← pmf_toMeasure_toReal_eq_sum_ite, ← pmf_toMeasure_toReal_eq_sum_ite,
      ← measure_pi_toMeasure_eq_iid_toMeasure, ← measure_pi_toMeasure_eq_iid_toMeasure] at hlecam
    calc ENNReal.ofReal ((1 - 4 * (ε : ℝ) ^ 2) ^ m / 2)
        ≤ ENNReal.ofReal (((Measure.pi fun _ : Fin m => q₀.toMeasure) E₀).toReal +
            ((Measure.pi fun _ : Fin m => q₁.toMeasure) E₁).toReal) :=
          ENNReal.ofReal_le_ofReal
            ((hbc_iid ▸ one_sub_dist_ge_bhattacharyya_sq_div_two _ _).trans hlecam)
      _ ≤ G q₀.toMeasure ω + G q₁.toMeasure ω := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact add_le_add (hG₀.2.2 ω) (hG₁.2.2 ω)
  have h1 := (Real.exp_neg_le_one_sub_div_two (x := 8 * (ε : ℝ) ^ 2) (by positivity)
    (by nlinarith)).trans_eq (show 1 - 8 * (ε : ℝ) ^ 2 / 2 = 1 - 4 * (ε : ℝ) ^ 2 by ring)
  have h2 : Real.exp (-(8 * (ε : ℝ) ^ 2)) ^ m ≤ 4 * (δ : ℝ) :=
    (pow_le_pow_left₀ (Real.exp_nonneg _) h1 m).trans (by linarith)
  real_log [h2]

/-- **Agnostic confidence lower bound `Ω(log (1 / δ) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 6.8] [LeCam1973]: if `C` contains two concepts differing on
some point `x₀`, then every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) uses at least
`log (1 / (4 δ)) / (8 ε²)` examples. -/
theorem agnostic_log_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨Ω, _, Q, _, A, hA⟩ :=
    hlearn.restrictDomain (s := ({x₀} : Set α)) fun _ _ => Set.mem_univ _
  exact agnostic_log_lower_bound_of_dom (x₀ := (⟨x₀, rfl⟩ : ({x₀} : Set α)))
    (mem_restrictDomain.mpr ⟨c₀, hc₀, rfl⟩) (mem_restrictDomain.mpr ⟨c₁, hc₁, rfl⟩)
    hdiff hε Q A _ fun D _ =>
      ⟨(hA D (Set.mem_univ _)).1, (hA D (Set.mem_univ _)).2, fun _ => le_rfl⟩

/-- Deterministic corollary of `agnostic_log_lower_bound_randomized`. -/
theorem agnostic_log_lower_bound {C : ConceptClass α Bool}
    {x₀ : α} {c₀ c₁ : α → Bool} (hc₀ : c₀ ∈ C) (hc₁ : c₁ ∈ C) (hdiff : c₀ x₀ ≠ c₁ x₀)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_log_lower_bound_randomized.{_, 0} hc₀ hc₁ hdiff hε hlearn.toIsRPACLearnerFor

/-- **Agnostic confidence lower bound from a nonempty shattered set**: if `C` shatters a nonempty
finite set `W`, every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) uses at least
`log (1 / (4 δ)) / (8 ε²)` examples. -/
theorem agnostic_log_lower_bound_of_setShatters_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨c₀, hc₀, h0⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨c₁, hc₁, h1⟩ := hW {x₀} (Set.singleton_subset_iff.mpr hx₀)
  have h0' : c₀ x₀ = false := by simpa using eval_eq_bool_of_inter_eq h0 hx₀
  have h1' : c₁ x₀ = true := by simpa using eval_eq_bool_of_inter_eq h1 hx₀
  exact agnostic_log_lower_bound_randomized hc₀ hc₁ (by rw [h0', h1']; decide) hε hlearn

end AgnosticLog

/-! ### Agnostic `Ω(d / ε²)` and combined `Ω((d + log (1 / δ)) / ε²)` lower bounds -/

section AgnosticVC

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private noncomputable def biasedLabelPMF {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) : PMF (ι × Bool) :=
  (Cslib.Probability.PMF.uniformOfFintype ι).bind fun x =>
    (Cslib.Probability.PMF.coin pHi).map fun b => (x, if b then v x else !v x)

private theorem biasedLabelPMF_apply {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) (x : ι) (y : Bool) :
    biasedLabelPMF pHi v (x, y) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ *
        if y = v x then ENNReal.ofReal (pHi : ℝ) else ENNReal.ofReal (1 - (pHi : ℝ)) := by
  classical
  rw [biasedLabelPMF, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x
      (fun u _ hux => by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [Ne.symm hux])
      (fun h => absurd (Finset.mem_univ x) h),
    Cslib.Probability.PMF.uniformOfFintype_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  congr 1
  cases y <;> cases v x <;> simp [Cslib.Probability.PMF.coin_apply]

private theorem biasedLabelPMF_apply_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    (pHi : I) (v : ι → Bool) (x : ι) (y : Bool) :
    (biasedLabelPMF pHi v (x, y)).toReal =
      (Fintype.card ι : ℝ)⁻¹ * if y = v x then (pHi : ℝ) else 1 - (pHi : ℝ) := by
  rw [biasedLabelPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1
  split_ifs
  · exact ENNReal.toReal_ofReal pHi.property.1
  · exact ENNReal.toReal_ofReal (sub_nonneg.mpr pHi.property.2)

private theorem error_biasedLabelPMF_toReal {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v h : ι → Bool) :
    let pHi : I := ⟨1 / 2 + η, by linarith, by linarith⟩
    (error (biasedLabelPMF pHi v).toMeasure h).toReal =
      (1 / 2 - η) + ∑ x : ι, if h x ≠ v x then 2 * η / (Fintype.card ι : ℝ) else 0 := by
  classical
  intro pHi
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [error, pmf_toMeasure_apply_eq_toOuterMeasure,
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_prod_type]
  have hcoord (x : ι) :
      (∑ y : Bool, if (x, y) ∈ {p : ι × Bool | h p.1 ≠ p.2} then
          (biasedLabelPMF pHi v (x, y)).toReal else 0) =
        (Fintype.card ι : ℝ)⁻¹ * (1 / 2 - η) +
          if h x ≠ v x then 2 * η / (Fintype.card ι : ℝ) else 0 := by
    rw [Fintype.sum_bool]
    simp only [Set.mem_ofPred_eq, biasedLabelPMF_apply_toReal, pHi]
    cases h x <;> cases v x <;> simp <;> field_simp [hd_pos.ne'] <;> ring
  rw [Finset.sum_congr rfl fun x _ => by convert hcoord x,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]

private theorem hellingerSq_biasedLabelPMF_update_le {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v : ι → Bool) (i : ι) :
    let pHi : I := ⟨1 / 2 + η, by linarith, by linarith⟩
    Cslib.Probability.PMF.hellingerSq (biasedLabelPMF pHi v)
      (biasedLabelPMF pHi (Function.update v i (!v i))) ≤
        4 * η ^ 2 / (Fintype.card ι : ℝ) := by
  intro pHi
  set v' := Function.update v i (!v i)
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcoord_eq (x : ι) (hxi : x ≠ i) :
      (∑ y : Bool, Real.sqrt ((biasedLabelPMF pHi v (x, y)).toReal *
          (biasedLabelPMF pHi v' (x, y)).toReal)) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [Fintype.sum_bool]
    simp only [biasedLabelPMF_apply_toReal, show v' x = v x from Function.update_of_ne hxi _ v, pHi]
    cases v x <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      rw [Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith)),
        Real.sqrt_mul_self (mul_nonneg (by positivity) (by linarith))] <;> ring
  have hcoord_i :
      (∑ y : Bool, Real.sqrt ((biasedLabelPMF pHi v (i, y)).toReal *
          (biasedLabelPMF pHi v' (i, y)).toReal)) =
        (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (1 - 4 * η ^ 2) := by
    rw [Fintype.sum_bool]
    simp only [biasedLabelPMF_apply_toReal, show v' i = !v i from Function.update_self i _ v, pHi]
    have hprod : (Fintype.card ι : ℝ)⁻¹ * (1 / 2 + η) *
        ((Fintype.card ι : ℝ)⁻¹ * (1 - (1 / 2 + η))) =
        ((Fintype.card ι : ℝ)⁻¹ / 2) ^ 2 * (1 - 4 * η ^ 2) := by ring
    cases v i <;>
      simp only [Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true,
        ↓reduceIte, mul_comm ((Fintype.card ι : ℝ)⁻¹ * (1 - (1 / 2 + η))), hprod,
        Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ / 2)] <;>
      ring
  have hbc : Cslib.Probability.PMF.bhattacharyya (biasedLabelPMF pHi v) (biasedLabelPMF pHi v') =
      1 - (1 - Real.sqrt (1 - 4 * η ^ 2)) / (Fintype.card ι : ℝ) := by
    rw [Cslib.Probability.PMF.bhattacharyya_eq_sum, Fintype.sum_prod_type,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcoord_i,
      Finset.sum_congr rfl fun x hx => hcoord_eq x (Finset.ne_of_mem_erase hx),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    field_simp [hd_pos.ne']
    ring
  rw [Cslib.Probability.PMF.hellingerSq_eq_one_sub_bhattacharyya, hbc, sub_sub_cancel]
  exact div_le_div_of_nonneg_right (one_sub_sqrt_one_sub_le (by positivity) (by nlinarith))
    hd_pos.le

private theorem error_eq_ofReal_toReal {ι : Type*} [MeasurableSpace ι]
    (D : Measure (ι × Bool)) [IsFiniteMeasure D] (h : ι → Bool) :
    error D h = ENNReal.ofReal (error D h).toReal :=
  (ENNReal.ofReal_toReal (measure_ne_top D _)).symm

/-- Optimal risk over a shattered concept class on the biased-label distribution
`biasedLabelPMF ⟨1/2 + η, _⟩ v` equals `1/2 - η`. -/
private theorem optimalError_biasedLabelPMF [Fintype α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) (v : α → Bool) :
    optimalError (biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩ v).toMeasure C =
      ENNReal.ofReal (1 / 2 - η) := by
  classical
  have hvC : v ∈ C := by
    obtain ⟨c, hc, hcv⟩ := hshat {x : α | v x = true} (Set.subset_univ _)
    rwa [show c = v from funext fun x =>
      Bool.eq_iff_iff.mpr (eval_eq_bool_of_inter_eq hcv (Set.mem_univ x))] at hc
  refine le_antisymm
    ((iInf₂_le v hvC).trans_eq <| by
      rw [error_eq_ofReal_toReal, error_biasedLabelPMF_toReal hη0 hη v v]
      simp)
    (le_iInf₂ fun h _ => by
      rw [error_eq_ofReal_toReal, error_biasedLabelPMF_toReal hη0 hη v h]
      exact ENNReal.ofReal_le_ofReal <| by
        linarith [Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) =>
          show 0 ≤ if h x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0 by
            split_ifs <;> positivity])

/-- Per-vertex Markov inequality converting excess Hamming loss under `biasedLabelPMF` into the
`ε`-excess-risk failure probability of a deterministic learner `L`. -/
private theorem biasedLabelPMF_markov [Fintype α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (L : Learner α Bool m)
    (v : α → Bool) :
    let η : ℝ := 2 * (ε : ℝ)
    let P : PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith [NNReal.coe_pos.2 ε.property.1], by linarith⟩ v
    ∑ S : LabeledSample α Bool m, (Cslib.Probability.PMF.iid P m S).toReal *
        (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
      (ε : ℝ) + 2 * η * ((Measure.pi fun _ : Fin m => P.toMeasure)
        {S : LabeledSample α Bool m |
          optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)}).toReal := by
  classical
  intro η P
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hη0 : 0 < η := by positivity
  have hη_le : η ≤ 1 / 2 := by linarith
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set Ev : Set (LabeledSample α Bool m) :=
    {S | optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)}
  have hS_le (S : LabeledSample α Bool m) :
      (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
        (ε : ℝ) + 2 * η * if S ∈ Ev then (1 : ℝ) else 0 := by
    by_cases hS : S ∈ Ev
    · simp only [hS, ↓reduceIte, mul_one]
      have hloss_le : (∑ x : α, if L S x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0) ≤
          2 * η := (Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; positivity]).trans
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hd_pos.ne'])
      linarith
    · simp only [hS, ↓reduceIte, mul_zero, add_zero]
      have hnot : ¬ (optimalError P.toMeasure C + ↑ε.val < error P.toMeasure (L S)) := hS
      rw [not_lt, optimalError_biasedLabelPMF hshat hη0.le hη_le v, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ 1 / 2 - η) hε0.le,
        error_eq_ofReal_toReal, error_biasedLabelPMF_toReal hη0.le hη_le v (L S)] at hnot
      linarith [(ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hnot]
  exact (Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (hS_le S) ENNReal.toReal_nonneg).trans_eq <| by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [show (∑ S : LabeledSample α Bool m, (Cslib.Probability.PMF.iid P m S).toReal * (ε : ℝ)) =
        (ε : ℝ) by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul],
      measure_pi_toMeasure_eq_iid_toMeasure, pmf_toMeasure_toReal_eq_sum_ite, Finset.mul_sum]
    exact congrArg ((ε : ℝ) + ·) (Finset.sum_congr rfl fun _ _ => by ring)

/-- Pointwise Assouad + Markov bound for a deterministic learner `L` on the hypercube of
biased-label distributions `biasedLabelPMF ⟨1/2 + 2ε, _⟩ v`. -/
private theorem biasedLabelPMF_assouad_markov [Fintype α] [DecidableEq α] [Nonempty α]
    {C : ConceptClass α Bool} (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (L : Learner α Bool m) :
    let η : ℝ := 2 * (ε : ℝ)
    let P : (α → Bool) → PMF (α × Bool) :=
      biasedLabelPMF ⟨1 / 2 + η, by linarith [NNReal.coe_pos.2 ε.property.1], by linarith⟩
    η * (1 - Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))) ≤ (ε : ℝ) +
      2 * η * ((Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
        ((Measure.pi fun _ : Fin m => (P v).toMeasure)
          {S : LabeledSample α Bool m |
            optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (L S)}).toReal) := by
  intro η P
  have hη0 : 0 < η := mul_pos two_pos (NNReal.coe_pos.2 ε.property.1)
  have hη_le : η ≤ 1 / 2 := by linarith
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcube_pos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  set τ : ℝ := Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))
  let coordLoss (x : α) (h v : α → Bool) : ℝ :=
    if h x ≠ v x then 2 * η / (Fintype.card α : ℝ) else 0
  have hdist_edge (i : α) (v : α → Bool) :
      dist (Cslib.Probability.PMF.iid (P v) m)
        (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m) ≤ τ := by
    have h1 := Cslib.Probability.PMF.dist_iid_le_sqrt_two_mul_nat_mul_hellingerDist
      (P v) (P (Function.update v i (!v i))) m
    rw [Cslib.Probability.PMF.hellingerDist_eq_sqrt_hellingerSq,
      ← Real.sqrt_mul (by positivity)] at h1
    exact h1.trans <| Real.sqrt_le_sqrt <|
      (mul_le_mul_of_nonneg_left (hellingerSq_biasedLabelPMF_update_le hη0.le hη_le v i)
        (by positivity)).trans_eq (by ring)
  have hass := Cslib.Probability.PMF.assouad_avg_ge
    (fun v => Cslib.Probability.PMF.iid (P v) m)
    (coordLoss := coordLoss) (loss := fun h v => ∑ x : α, coordLoss x h v)
    (sep := 2 * η / (Fintype.card α : ℝ))
    (fun _ _ _ => by
      dsimp only [coordLoss]
      split_ifs <;> positivity)
    (fun _ _ => le_rfl)
    (fun x h v => by
      dsimp only [coordLoss]
      rw [Function.update_self]
      cases h x <;> cases v x <;> simp) L
  have hlhs : η * (1 - τ) ≤ (2 * η / (Fintype.card α : ℝ) / 2) * ∑ i : α,
      (1 - (Fintype.card (α → Bool) : ℝ)⁻¹ * ∑ v : α → Bool,
        dist (Cslib.Probability.PMF.iid (P v) m)
          (Cslib.Probability.PMF.iid (P (Function.update v i (!v i))) m)) :=
    (show η * (1 - τ) = (2 * η / (Fintype.card α : ℝ) / 2) * ∑ _i : α, (1 - τ) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hd_pos.ne']).trans_le <|
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => by
        linarith [(inv_mul_le_iff₀ hcube_pos).mpr <|
          (Finset.sum_le_sum fun v _ => hdist_edge i v).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])]) (by positivity)
  exact hlhs.trans <| hass.trans <|
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ => biasedLabelPMF_markov hshat hε L v)
      (inv_nonneg.mpr hcube_pos.le)).trans_eq <| by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, mul_add, inv_mul_cancel_left₀ hcube_pos.ne']
        ring

/-- Finite-domain agnostic VC-dimension lower bound under an `AEMeasurable` dominating family `G`
of failure probabilities. -/
theorem agnostic_vc_lower_bound_of_dom [Fintype α] {C : ConceptClass α Bool}
    (hshat : SetShatters C Set.univ)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner α Bool m) (G : Measure (α × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (α × Bool)) [IsProbabilityMeasure D],
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample α Bool m | optimalError D C + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (Fintype.card α : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  rcases isEmpty_or_nonempty α with hα | hα
  · simp [Fintype.card_eq_zero]
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hδ0 : (0 : ℝ) < δ := NNReal.coe_pos.2 δ.property.1
  have hd_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcube_pos : (0 : ℝ) < Fintype.card (α → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  let η : ℝ := 2 * (ε : ℝ)
  have hη0 : 0 < η := by positivity
  let P : (α → Bool) → PMF (α × Bool) :=
    biasedLabelPMF ⟨1 / 2 + η, by linarith, by linarith⟩
  set τ : ℝ := Real.sqrt (8 * m * η ^ 2 / (Fintype.card α : ℝ))
  have hmain : (Fintype.card (α → Bool) : ℝ) * ((η * (1 - τ) - (ε : ℝ)) / (2 * η)) ≤
      (Fintype.card (α → Bool) : ℝ) * (δ : ℝ) :=
    finset_lintegral_le Q hδ0.le (fun v => (hG (P v).toMeasure).1)
      (fun v => by simpa [ENNReal.ofReal_coe_nnreal] using (hG (P v).toMeasure).2.1) fun ω => by
        have h1 := biasedLabelPMF_assouad_markov hshat hε (A ω)
        have hsum_le : (Fintype.card (α → Bool) : ℝ) * ((η * (1 - τ) - (ε : ℝ)) / (2 * η)) ≤
            ∑ v : α → Bool, ((Measure.pi fun _ : Fin m => (P v).toMeasure)
              {S : LabeledSample α Bool m |
                optimalError (P v).toMeasure C + ↑ε.val < error (P v).toMeasure (A ω S)}).toReal :=
          (le_inv_mul_iff₀ hcube_pos).mp ((div_le_iff₀ (by positivity)).mpr (by linarith))
        refine (ENNReal.ofReal_le_ofReal hsum_le).trans <| ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
        exact Finset.sum_le_sum fun v _ =>
          (ENNReal.ofReal_toReal (measure_ne_top _ _)).trans_le ((hG (P v).toMeasure).2.2 ω)
  have hfinal : η * (1 - τ) ≤ (ε : ℝ) + 2 * η * (δ : ℝ) := by
    linarith [(div_le_iff₀ (by positivity)).mp (le_of_mul_le_mul_left hmain hcube_pos)]
  have hsq : (1 - 4 * (δ : ℝ)) ^ 2 ≤ 32 * (m : ℝ) * η ^ 2 / (Fintype.card α : ℝ) :=
    (pow_le_pow_left₀ (by linarith) (by nlinarith : 1 - 4 * (δ : ℝ) ≤ 2 * τ) 2).trans_eq <| by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
  rw [div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ hd_pos] at hsq
  linarith

/-- **Agnostic VC-dimension lower bound `Ω(d / ε²)`** [ShalevShwartzBenDavid2014, Theorem 6.8]
[Assouad1983] [Tsybakov2009, Section 2.7.2, Theorem 2.12]: if `C` shatters a finite set `W`, then
every randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 4`) satisfies
`(1 - 4 δ)² |W| / (128 ε²) ≤ m`. -/
theorem agnostic_vc_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (W.card : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m := by
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn.restrictDomain (s := (↑W : Set α)) fun _ _ => Set.mem_univ _
  rw [← Fintype.card_coe W]
  exact agnostic_vc_lower_bound_of_dom hW.restrictDomain hε hδ Q A _ fun D _ =>
    ⟨(hA D (Set.mem_univ _)).1, (hA D (Set.mem_univ _)).2, fun _ => le_rfl⟩

/-- Deterministic corollary of `agnostic_vc_lower_bound_randomized`. -/
theorem agnostic_vc_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (W.card : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_vc_lower_bound_randomized.{_, 0} hW hε hδ hlearn.toIsRPACLearnerFor

/-- Arithmetic combination of an agnostic `Ω(d / ε²)` dimension lower bound and an agnostic
`Ω(log (1 / δ) / ε²)` confidence lower bound into `((d : ℝ) + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m`
for `δ ≤ 1 / 8`. -/
theorem agnostic_combine_dim_log_bound {d m : ℕ} {ε δ : ℝ} (hε0 : 0 < ε) (hδ : δ ≤ 1 / 8)
    (hdim : (1 - 4 * δ) ^ 2 * (d : ℝ) / (128 * ε ^ 2) ≤ m)
    (hlog : Real.log (1 / (4 * δ)) / (8 * ε ^ 2) ≤ m) :
    ((d : ℝ) + 64 * Real.log (1 / (4 * δ))) / (1024 * ε ^ 2) ≤ m := by
  have h14 : (1 / 4 : ℝ) ≤ (1 - 4 * δ) ^ 2 := by nlinarith
  have hdim' : (d : ℝ) ≤ 512 * ε ^ 2 * m := by
    rw [div_le_iff₀ (by positivity)] at hdim
    have hmul : (1 / 4 : ℝ) * (d : ℝ) ≤ (1 - 4 * δ) ^ 2 * (d : ℝ) :=
      mul_le_mul_of_nonneg_right h14 (Nat.cast_nonneg _)
    linarith
  rw [div_le_iff₀ (by positivity)] at hlog ⊢
  linarith

/-- **Combined agnostic PAC lower bound `Ω((d + log (1 / δ)) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 6.8]: if `C` shatters a nonempty finite set `W`, then every
randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 8`) satisfies
`(|W| + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m`. -/
theorem agnostic_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_combine_dim_log_bound (NNReal.coe_pos.2 ε.property.1) hδ
    (agnostic_vc_lower_bound_randomized hW hε (by linarith) hlearn)
    (agnostic_log_lower_bound_of_setShatters_randomized hW hWne hε hlearn)

/-- Deterministic corollary of `agnostic_sample_complexity_lower_bound_randomized`. -/
theorem agnostic_sample_complexity_lower_bound {C : ConceptClass α Bool}
    {W : Finset α} (hW : SetShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_sample_complexity_lower_bound_randomized.{_, 0} hW hWne hε hδ hlearn.toIsRPACLearnerFor

/-- **Combined agnostic randomized sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem rsampleComplexity_univ_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C Set.univ}.Nonempty) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      rsampleComplexity C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd le_rfl hvc
  rw [← hWcard] at hvc ⊢
  exact agnostic_sample_complexity_lower_bound_randomized hW (Finset.card_pos.mp hvc) hε hδ
    (Nat.sInf_mem hlearnable)

/-- **Combined agnostic deterministic sample-complexity lower bound in terms of `vcDim`**
[ShalevShwartzBenDavid2014, Theorem 6.8]. -/
theorem sampleComplexity_univ_ge_of_vcDim {C : ConceptClass α Bool}
    (hbdd : HasFiniteVCDim C) (hvc : 1 ≤ vcDim C)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C Set.univ}.Nonempty) :
    ((vcDim C : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      sampleComplexity IsPACLearnerFor C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_setShatters_card_eq_vcDim hbdd le_rfl hvc
  rw [← hWcard] at hvc ⊢
  exact agnostic_sample_complexity_lower_bound hW (Finset.card_pos.mp hvc) hε hδ
    (Nat.sInf_mem hlearnable)

end AgnosticVC

end Cslib.MachineLearning.PACLearning
