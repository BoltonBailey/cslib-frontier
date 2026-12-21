/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.NatarajanDimension
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.PACLearning.UniformConvergenceProperty
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.MeasureTheory.MeasurableSpace.Embedding
import CslibFrontier.MachineLearning.PACLearning.AgnosticLowerBound
import CslibFrontier.MachineLearning.PACLearning.NatarajanAgnostic
import CslibFrontier.MachineLearning.PACLearning.NatarajanUpperBound
import CslibFrontier.MachineLearning.PACLearning.SampleComplexityLower
import CslibFrontier.MachineLearning.PACLearning.SampleComplexityLower.EHKVProof
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.TFAE

/-!
# Multiclass PAC lower bounds and the multiclass fundamental theorem

This module completes the lower-bound half and 6-way equivalence of the multiclass fundamental
theorem of statistical learning [ShalevShwartzBenDavid2014, Theorem 29.3] [Natarajan1989]
[BenDavidCesaBianchiHausslerLong1995], pairing with the countable-domain upper bounds in
`NatarajanUpperBound.lean` and `NatarajanAgnostic.lean`:

1. **Multiclass-to-binary reduction on an N-shattered finite set `W`:**
   Given `NatarajanShatters C ↑W` witnessed by `f₀, f₁ : α → β` differing at every `x ∈ W`,
   pushing any binary distribution `D` on `↑W × Bool` forward along the countable injection
   `Φ (x, b) = (x.1, if b then f₀ x.1 else f₁ x.1)` and decoding `h : α → β` by
   `dec h x = decide (h x.1 = f₀ x.1)` satisfies both
   `optimalError (D.map Φ) C ≤ optimalError D Set.univ` and
   `error D (dec h) ≤ error (D.map Φ) h`.
   Consequently, every multiclass PAC learner for `C` (realizable or agnostic, deterministic or
   randomized) dominates the failure probability of a binary learner for the full class
   `Set.univ : ConceptClass ↑W Bool`.
2. **Multiclass EHKV realizable `Ω(d / ε)` lower bound and finite Natarajan dimension:**
   On any domain `α` and label space `β` with measurable singletons (no countability or finiteness
   needed), every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`, `δ < 1 / 14`) over a family
   containing `realizableDistributions C` satisfies `|W| ≤ 32 ε m + 1` for every finite N-shattered
   set `W` (`card_le_of_natarajanShatters_isRPACLearnerFor`) [EHKV1989, §3, Theorem 1]. Hence
   `natarajanDim C ≤ ⌊32 ε m + 1⌋` (`natarajanDim_le_of_isRPACLearnerFor`), and PAC learnability
   (deterministic or randomized, realizable or agnostic) implies `HasFiniteNatarajanDim C`
   (`IsRPACLearnable.hasFiniteNatarajanDim`, `IsPACLearnable.hasFiniteNatarajanDim`).
3. **Quantitative multiclass realizable `Ω((d + log (1 / δ)) / ε)` and agnostic
   `Ω((d + log (1 / δ)) / ε²)` lower bounds** [ShalevShwartzBenDavid2014, Theorem 29.3]:
   Applying `AgnosticLowerBound.lean`'s finite-domain dominated-learner bounds yields:
   * Realizable `((|W| - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ m` (`2 ≤ |W|`, `ε ≤ 1 / 8`,
     `δ < 1 / 14`) (`natarajan_realizable_sample_complexity_lower_bound_randomized`).
   * Agnostic `(|W| + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m` (`W.Nonempty`, `ε ≤ 1 / 4`,
     `δ ≤ 1 / 8`) (`natarajan_agnostic_sample_complexity_lower_bound_randomized`).
   * `sampleComplexity` and `rsampleComplexity` corollaries in terms of `natarajanDim C`.
4. **The 6-way multiclass fundamental theorem (`tfae_hasFiniteNatarajanDim`):**
   On a countable domain with measurable singletons and a finite nonempty label type with
   measurable singletons, the six conditions of [ShalevShwartzBenDavid2014, Theorem 29.3] —
   uniform convergence, agnostic ERM learnability, agnostic PAC learnability, realizable PAC
   learnability, realizable ERM learnability, and finite Natarajan dimension — are all equivalent.

## Main results

* `card_le_of_natarajanShatters_isRPACLearnerFor`, `card_le_of_natarajanShatters_isPACLearnerFor`,
  `natarajanDim_le_of_isRPACLearnerFor`: multiclass EHKV `Ω(d / ε)` lower bound.
* `IsRPACLearnable.hasFiniteNatarajanDim`, `IsPACLearnable.hasFiniteNatarajanDim`,
  `IsPACLearnable.hasFiniteNatarajanDim_of_univ`: PAC learnability implies finite Natarajan
  dimension on general measurable-singleton spaces.
* `natarajan_realizable_log_lower_bound_randomized`,
  `natarajan_realizable_sample_complexity_lower_bound_randomized`,
  `natarajan_realizable_sample_complexity_lower_bound`,
  `rsampleComplexity_realizable_ge_of_natarajanDim`,
  `sampleComplexity_realizable_ge_of_natarajanDim`: multiclass realizable
  `Ω((d + log (1 / δ)) / ε)` lower bounds.
* `natarajan_agnostic_log_lower_bound_randomized`,
  `natarajan_agnostic_dim_lower_bound_randomized`,
  `natarajan_agnostic_sample_complexity_lower_bound_randomized`,
  `natarajan_agnostic_sample_complexity_lower_bound`,
  `rsampleComplexity_univ_ge_of_natarajanDim`, `sampleComplexity_univ_ge_of_natarajanDim`:
  multiclass agnostic `Ω((d + log (1 / δ)) / ε²)` lower bounds.
* `tfae_hasFiniteNatarajanDim`, `isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim`,
  `isRPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim`,
  `isPACLearnable_univ_iff_hasFiniteNatarajanDim`,
  `isRPACLearnable_univ_iff_hasFiniteNatarajanDim`: the multiclass fundamental theorem on countable
  domains with finitely many labels.

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 29.3.
* [B. K. Natarajan, *On Learning Sets and Functions*][Natarajan1989]
* [S. Ben-David, N. Cesa-Bianchi, D. Haussler, P. M. Long, *Characterizations of Learnability for
  Classes of `{0, ..., n}`-Valued Functions*][BenDavidCesaBianchiHausslerLong1995]
* [A. Ehrenfeucht, D. Haussler, M. Kearns, L. Valiant,
  *A General Lower Bound on the Number of Examples Needed for Learning*][EHKV1989], §3, Theorem 1.
-/

public section

open Cslib.ForMathlib.MeasurableEmbedding (of_countable)

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

/-! ### Multiclass-to-binary embedding on an N-shattered finite set -/

section Reduction

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

private def natarajanEncode {W : Finset α} (f₀ f₁ : α → β) (p : (↑W : Set α) × Bool) : α × β :=
  (p.1.val, if p.2 then f₀ p.1.val else f₁ p.1.val)

private def natarajanDecode {W : Finset α} [DecidableEq β] (f₀ : α → β) (h : α → β) :
    (↑W : Set α) → Bool :=
  fun x => decide (h x.val = f₀ x.val)

private def natarajanPullbackLearner {W : Finset α} [DecidableEq β] (f₀ f₁ : α → β)
    {m : ℕ} {Ω : Type*} (A : Ω → Learner α β m) : Ω → Learner (↑W : Set α) Bool m :=
  fun ω S => natarajanDecode (W := W) f₀ (A ω (natarajanEncode (W := W) f₀ f₁ ∘ S))

private noncomputable def natarajanDom {C : ConceptClass α β} {W : Finset α} (f₀ f₁ : α → β)
    {m : ℕ} (ε : Set.Ioo (0 : ℝ≥0) 1) {Ω : Type*} (A : Ω → Learner α β m) :
    Measure ((↑W : Set α) × Bool) → Ω → ℝ≥0∞ :=
  fun D ω => (Measure.pi fun _ : Fin m => D.map (natarajanEncode (W := W) f₀ f₁))
    {S : LabeledSample α β m |
      optimalError (D.map (natarajanEncode (W := W) f₀ f₁)) C + ↑ε.val <
        error (D.map (natarajanEncode (W := W) f₀ f₁)) (A ω S)}

private theorem measurableEmbedding_natarajanEncode {W : Finset α} {f₀ f₁ : α → β}
    (hne : ∀ x ∈ W, f₀ x ≠ f₁ x) :
    MeasurableEmbedding (natarajanEncode (W := W) f₀ f₁) := by
  have _ : Finite (↑W : Set α) := W.finite_toSet
  have _ : Countable ((↑W : Set α) × Bool) := inferInstance
  refine of_countable fun ⟨x, b⟩ ⟨x', b'⟩ h => ?_
  simp only [natarajanEncode, Prod.mk.injEq] at h
  obtain rfl : x = x' := Subtype.ext h.1
  have hne_x := hne x.val x.property
  cases b <;> cases b' <;> simp_all [hne_x.symm]

private theorem error_natarajanDecode_le {W : Finset α} [DecidableEq β] {f₀ f₁ : α → β}
    (hne : ∀ x ∈ W, f₀ x ≠ f₁ x) (D : Measure ((↑W : Set α) × Bool)) (h : α → β) :
    error D (natarajanDecode (W := W) f₀ h) ≤ error (D.map (natarajanEncode (W := W) f₀ f₁)) h := by
  rw [error, error, (measurableEmbedding_natarajanEncode hne).map_apply]
  refine measure_mono fun ⟨x, b⟩ hp => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, natarajanEncode, natarajanDecode] at hp ⊢
  cases b <;> simp_all [hne x.val x.property]

private theorem exists_concept_error_map_natarajanEncode {C : ConceptClass α β} {W : Finset α}
    {f₀ f₁ : α → β} (hne : ∀ x ∈ W, f₀ x ≠ f₁ x)
    (hshat : ∀ B ⊆ (↑W : Set α),
      ∃ c ∈ C, (∀ x ∈ B, c x = f₀ x) ∧ ∀ x ∈ (↑W : Set α) \ B, c x = f₁ x)
    (v : (↑W : Set α) → Bool) :
    ∃ c ∈ C, ∀ D : Measure ((↑W : Set α) × Bool),
      error (D.map (natarajanEncode (W := W) f₀ f₁)) c = error D v := by
  obtain ⟨c, hc, h₀, h₁⟩ := hshat (Subtype.val '' {x : (↑W : Set α) | v x = true})
    (fun _ ⟨x, _, hx⟩ => hx ▸ x.property)
  refine ⟨c, hc, fun D => ?_⟩
  rw [error, error, (measurableEmbedding_natarajanEncode hne).map_apply]
  congr 1
  ext ⟨x, b⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, natarajanEncode]
  have hcx : c x.val = if v x then f₀ x.val else f₁ x.val := by
    cases hv : v x
    · simpa only [Bool.false_eq_true, ↓reduceIte] using
        h₁ x.val ⟨x.property, fun ⟨y, hy, hyx⟩ => by
          cases Subtype.ext hyx
          simp [hv] at hy⟩
    · simpa only [↓reduceIte] using h₀ x.val ⟨x, hv, rfl⟩
  rw [hcx]
  have hne_x := hne x.val x.property
  cases v x <;> cases b <;> simp [hne_x, hne_x.symm]

private theorem optimalError_map_natarajanEncode_le {C : ConceptClass α β} {W : Finset α}
    {f₀ f₁ : α → β} (hne : ∀ x ∈ W, f₀ x ≠ f₁ x)
    (hshat : ∀ B ⊆ (↑W : Set α),
      ∃ c ∈ C, (∀ x ∈ B, c x = f₀ x) ∧ ∀ x ∈ (↑W : Set α) \ B, c x = f₁ x)
    (D : Measure ((↑W : Set α) × Bool)) :
    optimalError (D.map (natarajanEncode (W := W) f₀ f₁)) C ≤
      optimalError D (Set.univ : ConceptClass (↑W : Set α) Bool) :=
  le_iInf₂ fun v _ =>
    let ⟨c, hc, hce⟩ := exists_concept_error_map_natarajanEncode hne hshat v
    (iInf₂_le c hc).trans_eq (hce D)

private theorem isRealizableBy_map_natarajanEncode {C : ConceptClass α β} {W : Finset α}
    {f₀ f₁ : α → β} (hne : ∀ x ∈ W, f₀ x ≠ f₁ x)
    (hshat : ∀ B ⊆ (↑W : Set α),
      ∃ c ∈ C, (∀ x ∈ B, c x = f₀ x) ∧ ∀ x ∈ (↑W : Set α) \ B, c x = f₁ x)
    {D : Measure ((↑W : Set α) × Bool)}
    (hD : IsRealizableBy D (Set.univ : ConceptClass (↑W : Set α) Bool)) :
    IsRealizableBy (D.map (natarajanEncode (W := W) f₀ f₁)) C :=
  let ⟨v, _, hv⟩ := hD
  let ⟨c, hc, hce⟩ := exists_concept_error_map_natarajanEncode hne hshat v
  ⟨c, hc, (hce D).trans hv⟩

private theorem failure_natarajanDecode_le {C : ConceptClass α β} {W : Finset α} [DecidableEq β]
    {f₀ f₁ : α → β} (hne : ∀ x ∈ W, f₀ x ≠ f₁ x)
    (hshat : ∀ B ⊆ (↑W : Set α),
      ∃ c ∈ C, (∀ x ∈ B, c x = f₀ x) ∧ ∀ x ∈ (↑W : Set α) \ B, c x = f₁ x)
    {m : ℕ} (D : Measure ((↑W : Set α) × Bool)) [IsProbabilityMeasure D]
    (A : Learner α β m) (ε : ℝ≥0∞) :
    (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample (↑W : Set α) Bool m |
          optimalError D (Set.univ : ConceptClass (↑W : Set α) Bool) + ε <
            error D (natarajanDecode (W := W) f₀ (A (natarajanEncode (W := W) f₀ f₁ ∘ S)))} ≤
      (Measure.pi fun _ : Fin m => D.map (natarajanEncode (W := W) f₀ f₁))
        {S : LabeledSample α β m |
          optimalError (D.map (natarajanEncode (W := W) f₀ f₁)) C + ε <
            error (D.map (natarajanEncode (W := W) f₀ f₁)) (A S)} := by
  have hemb := measurableEmbedding_natarajanEncode hne
  have _ : Finite (↑W : Set α) := W.finite_toSet
  have _ : Countable (LabeledSample (↑W : Set α) Bool m) := inferInstance
  have hembS : MeasurableEmbedding fun (S : LabeledSample (↑W : Set α) Bool m) i =>
      natarajanEncode (W := W) f₀ f₁ (S i) :=
    of_countable fun _ _ hST => funext fun i => hemb.injective (congrFun hST i)
  rw [(Measure.pi_map_pi fun _ => hemb.measurable.aemeasurable).symm, hembS.map_apply]
  refine measure_mono fun S hS => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hS ⊢
  exact ((add_le_add (optimalError_map_natarajanEncode_le hne hshat D) le_rfl).trans_lt hS).trans_le
    (error_natarajanDecode_le hne D _)

private theorem natarajan_dom_witness {C : ConceptClass α β} {W : Finset α} [DecidableEq β]
    {f₀ f₁ : α → β} (hne : ∀ x ∈ W, f₀ x ≠ f₁ x)
    (hshat : ∀ B ⊆ (↑W : Set α),
      ∃ c ∈ C, (∀ x ∈ B, c x = f₀ x) ∧ ∀ x ∈ (↑W : Set α) \ B, c x = f₁ x)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} {𝒟 : Set (Measure (α × β))}
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {A : Ω → Learner α β m}
    (hA : ∀ (D : Measure (α × β)) [IsProbabilityMeasure D], D ∈ 𝒟 →
      AEMeasurable (fun ω => (Measure.pi fun _ : Fin m => D)
        {S | optimalError D C + ↑ε.val < error D (A ω S)}) Q ∧
      ∫⁻ ω, (Measure.pi fun _ : Fin m => D)
        {S | optimalError D C + ↑ε.val < error D (A ω S)} ∂Q ≤ ↑δ.val)
    (D : Measure ((↑W : Set α) × Bool)) [IsProbabilityMeasure D]
    (hmem : D.map (natarajanEncode (W := W) f₀ f₁) ∈ 𝒟) :
    AEMeasurable (natarajanDom (C := C) (W := W) f₀ f₁ ε A D) Q ∧
      (∫⁻ ω, natarajanDom (C := C) (W := W) f₀ f₁ ε A D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S | optimalError D (Set.univ : ConceptClass (↑W : Set α) Bool) + ↑ε.val <
          error D (natarajanPullbackLearner (W := W) f₀ f₁ A ω S)} ≤
        natarajanDom (C := C) (W := W) f₀ f₁ ε A D ω := by
  have hres := hA _ hmem
  exact ⟨hres.1, hres.2, fun ω => failure_natarajanDecode_le hne hshat D (A ω) ↑ε.val⟩

private theorem setShatters_univ_all {γ : Type*} :
    SetShatters (Set.univ : ConceptClass γ Bool) Set.univ := by
  classical
  exact fun T _ => ⟨fun x => decide (x ∈ T), Set.mem_univ _, Set.ext fun _ => by simp⟩

end Reduction

/-! ### Multiclass EHKV `Ω(d / ε)` lower bound and finite Natarajan dimension -/

section EHKV

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

open Classical in
private theorem ehkv_of_dom {s : Type*} [MeasurableSpace s] [MeasurableSingletonClass s]
    [Fintype s] {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Learner s Bool m) (G : Measure (s × Bool) → Ω → ℝ≥0∞)
    (hG : ∀ (D : Measure (s × Bool)) [IsProbabilityMeasure D],
      IsRealizableBy D (Set.univ : ConceptClass s Bool) →
      AEMeasurable (G D) Q ∧ (∫⁻ ω, G D ω ∂Q ≤ ↑δ.val) ∧
      ∀ ω, (Measure.pi fun _ : Fin m => D)
        {S : LabeledSample s Bool m |
          optimalError D (Set.univ : ConceptClass s Bool) + ↑ε.val < error D (A ω S)} ≤ G D ω) :
    (Fintype.card s : ℝ) ≤ 32 * (ε : ℝ) * m + 1 := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  by_cases hs2 : Fintype.card s < 2
  · cast_nlinarith [Nat.lt_succ_iff.mp hs2, show (0 : ℝ) ≤ m from m.cast_nonneg]
  push Not at hs2
  by_contra hlt
  push Not at hlt
  set Ws : Finset s := Finset.univ
  have hWs_card : 2 ≤ Ws.card := by rwa [Finset.card_univ]
  obtain ⟨w₀, hw₀⟩ : Ws.Nonempty := Finset.card_pos.mp (by omega)
  set W' : Finset s := Ws.erase w₀ with hW'_def
  have hd : 1 ≤ W'.card := by
    rw [Finset.card_erase_of_mem hw₀]
    omega
  set P : Measure s := adversarialMeasure Ws w₀ (ε : ℝ)
  have hP_prob : IsProbabilityMeasure P := adversarialMeasure_isProbabilityMeasure hε0 hε hd
  have hP_w : ∀ w ∈ W', P {w} = ENNReal.ofReal (8 * (ε : ℝ) / W'.card) :=
    fun _ hw => adversarialMeasure_singleton hw
  have hP_supp : P (↑Ws : Set s)ᶜ = 0 := adversarialMeasure_support hw₀
  have hm_real : (m : ℝ) < (W'.card : ℝ) / (32 * (ε : ℝ)) := by
    rw [Finset.card_erase_of_mem hw₀, Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_one,
      lt_div_iff₀ (by positivity)]
    linarith
  set μ : Measure (Fin m → s) := Measure.pi fun _ : Fin m => P
  set B : Set (Fin m → s) := {xs | (seenElements W' xs).card ≤ W'.card / 2}
  let concepts : Finset s → Set s := fun S => {w₀} ∪ (↑S : Set s)
  let Dbin : Finset s → Measure (s × Bool) := fun S => P.map fun x => (x, decide (x ∈ concepts S))
  have hDbin_real (S : Finset s) : IsRealizableBy (Dbin S) (Set.univ : ConceptClass s Bool) :=
    ⟨fun x => decide (x ∈ concepts S), Set.mem_univ _, error_realizable_self_eq_zero P .of_discrete⟩
  let Abin : Ω → LabeledSample s Bool m → Set s := fun ω T => (A ω T) ⁻¹' {true}
  have hterm_le (S : Finset s) (ω : Ω) :
      μ {xs : Fin m → s |
          hypothesisError P (Abin ω (sampleOf (concepts S) xs)) (concepts S) >
            ENNReal.ofReal (ε : ℝ)} ≤ G (Dbin S) ω := by
    have herr_eq (T : LabeledSample s Bool m) :
        error (Dbin S) (A ω T) = hypothesisError P (Abin ω T) (concepts S) := by
      rw [show A ω T = fun x => decide (x ∈ Abin ω T) from funext fun _ => by simp [Abin]]
      convert error_map_eq_hypothesisError P (Abin ω T) (concepts S)
        ((Abin ω T).toFinite.measurableSet) ((concepts S).toFinite.measurableSet)
    rw [show μ {xs : Fin m → s |
          hypothesisError P (Abin ω (sampleOf (concepts S) xs)) (concepts S) >
            ENNReal.ofReal (ε : ℝ)} =
        (Measure.pi fun _ : Fin m => Dbin S) {T : LabeledSample s Bool m |
          optimalError (Dbin S) (Set.univ : ConceptClass s Bool) + ↑ε.val <
            error (Dbin S) (A ω T)} by
      rw [show Measure.pi (fun _ : Fin m => Dbin S) = μ.map (sampleOf (concepts S)) by
            convert pi_map_sampleOf P ((concepts S).toFinite.measurableSet),
        Measure.map_apply .of_discrete (Set.toFinite _).measurableSet]
      exact congrArg μ <| Set.ext fun _ => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, (hDbin_real S).optimalError_eq_zero,
          zero_add, herr_eq, ENNReal.ofReal_coe_nnreal, gt_iff_lt]]
    exact (hG (Dbin S) (hDbin_real S)).2.2 ω
  have hintegrate : (2 ^ W'.card / 2 : ℕ) • μ B ≤ ∑ S ∈ W'.powerset, ∫⁻ ω, G (Dbin S) ω ∂Q := by
    rw [← lintegral_finsetSum' W'.powerset fun S _ => (hG (Dbin S) (hDbin_real S)).1,
      ← mul_one ((2 ^ W'.card / 2 : ℕ) • μ B), ← measure_univ (μ := Q), ← lintegral_const]
    exact lintegral_mono fun ω =>
      (ehkv_sum_lower_bound hWs_card hw₀ hε0 (Abin ω) P hP_w hP_supp concepts
        fun S _ => by simp [concepts, Ws]).trans (Finset.sum_le_sum fun S _ => hterm_le S ω)
  exact ehkv_final_contradiction hd (markov_bad_samples hw₀ hWs_card hε0 hε hm_real P hP_w) <|
    hintegrate.trans_lt <| (ENNReal.sum_lt_sum_of_nonempty W'.powerset_nonempty fun S _ =>
      (hG (Dbin S) (hDbin_real S)).2.1.trans_lt <| by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hδ).trans_eq
      (by rw [Finset.sum_const, Finset.card_powerset])

/-- **Multiclass EHKV lower bound `Ω(d / ε)`** [EHKV1989, §3, Theorem 1]
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C : ConceptClass α β` N-shatters a finite set `W`,
then every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`, `δ < 1 / 14`) over a family containing
the realizable distributions satisfies `|W| ≤ 32 ε m + 1`. Holds on arbitrary domains and label
spaces with measurable singletons without measurability assumptions on `C`. -/
theorem card_le_of_natarajanShatters_isRPACLearnerFor.{u} {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    (W.card : ℝ) ≤ 32 * (ε : ℝ) * m + 1 := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  rw [← Fintype.card_coe W]
  exact ehkv_of_dom hε hδ Q (natarajanPullbackLearner f₀ f₁ A) (natarajanDom (C := C) f₀ f₁ ε A)
    fun D _ hD =>
      natarajan_dom_witness hne hshat hA D (h𝒟 (isRealizableBy_map_natarajanEncode hne hshat hD))

/-- Deterministic corollary of `card_le_of_natarajanShatters_isRPACLearnerFor`. -/
theorem card_le_of_natarajanShatters_isPACLearnerFor {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    (W.card : ℝ) ≤ 32 * (ε : ℝ) * m + 1 :=
  card_le_of_natarajanShatters_isRPACLearnerFor.{_, _, 0} hW hε hδ h𝒟 hlearn.toIsRPACLearnerFor

/-- The Natarajan dimension of a class with a randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`,
`δ < 1 / 14`) over a family containing the realizable distributions is at most `⌊32 ε m + 1⌋`. -/
theorem natarajanDim_le_of_isRPACLearnerFor.{u} {C : ConceptClass α β} {m : ℕ}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    natarajanDim C ≤ (⌊32 * (ε : ℝ) * m + 1⌋₊ : ℕ) :=
  natarajanDim_le_iff.mpr fun _ hW =>
    Nat.cast_le.mpr (Nat.le_floor
      (card_le_of_natarajanShatters_isRPACLearnerFor hW hε hδ h𝒟 hlearn))

private noncomputable def eighth : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 8, by norm_num, by norm_num⟩

private noncomputable def fifteenth : Set.Ioo (0 : ℝ≥0) 1 := ⟨1 / 15, by norm_num, by norm_num⟩

/-- **Multiclass PAC learnability implies finite Natarajan dimension** on every domain and label
space with measurable singletons [ShalevShwartzBenDavid2014, Theorem 29.3]: a class that is
randomized PAC learnable over a family containing the distributions it realizes has finite
Natarajan dimension. -/
theorem IsRPACLearnable.hasFiniteNatarajanDim {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (h : IsRPACLearnable C 𝒟)
    (h𝒟 : realizableDistributions C ⊆ 𝒟) : HasFiniteNatarajanDim C := by
  obtain ⟨m, hm⟩ := h eighth fifteenth
  have hle := natarajanDim_le_of_isRPACLearnerFor
    (by norm_num [eighth]) (by norm_num [fifteenth]) h𝒟 hm
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- Deterministic multiclass PAC learnability implies finite Natarajan dimension on every domain
and label space with measurable singletons. -/
theorem IsPACLearnable.hasFiniteNatarajanDim {C : ConceptClass α β}
    {𝒟 : Set (Measure (α × β))} (h : IsPACLearnable C 𝒟)
    (h𝒟 : realizableDistributions C ⊆ 𝒟) : HasFiniteNatarajanDim C :=
  h.toIsRPACLearnable.hasFiniteNatarajanDim h𝒟

/-- Agnostic multiclass PAC learnability implies finite Natarajan dimension on every domain and
label space with measurable singletons. -/
theorem IsPACLearnable.hasFiniteNatarajanDim_of_univ {C : ConceptClass α β}
    (h : IsPACLearnable C Set.univ) : HasFiniteNatarajanDim C :=
  h.hasFiniteNatarajanDim (Set.subset_univ _)

end EHKV

/-! ### Quantitative multiclass realizable and agnostic sample-complexity lower bounds -/

section Quantitative

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- **Multiclass realizable confidence lower bound `Ω(log (1 / δ) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C` N-shatters a finite set `W` of size `|W| ≥ 2`,
every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) over a family containing the realizable
distributions uses at least `log (1 / (2 δ)) / (4 ε)` examples. -/
theorem natarajan_realizable_log_lower_bound_randomized.{u} {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    Real.log (1 / (2 * (δ : ℝ))) / (4 * (ε : ℝ)) ≤ m := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  obtain ⟨x₀, hx₀, x₁, hx₁, hne_x⟩ := Finset.one_lt_card.mp (by omega : 1 < W.card)
  have _ : Finite (↑W : Set α) := W.finite_toSet
  let p₀ : (↑W : Set α) := ⟨x₀, hx₀⟩
  let p₁ : (↑W : Set α) := ⟨x₁, hx₁⟩
  have hp_ne : p₀ ≠ p₁ := fun h => hne_x (congrArg Subtype.val h)
  exact realizable_log_lower_bound_of_dom (C := (Set.univ : ConceptClass (↑W : Set α) Bool))
    (x₀ := p₀) (x₁ := p₁)
    (c₀ := fun _ => false) (c₁ := fun x => decide (x = p₀))
    (Set.mem_univ _) (Set.mem_univ _)
    (by simp [hp_ne.symm]) (by simp) hε subset_rfl Q
    (natarajanPullbackLearner f₀ f₁ A) (natarajanDom (C := C) f₀ f₁ ε A)
    fun D _ hD =>
      natarajan_dom_witness hne hshat hA D (h𝒟 (isRealizableBy_map_natarajanEncode hne hshat hD))

/-- **Combined multiclass realizable PAC lower bound `Ω((d + log (1 / δ)) / ε)`**
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C` N-shatters a finite set `W` of size `|W| ≥ 2`,
every randomized `(ε, δ)`-PAC learner (`ε ≤ 1 / 8`, `δ < 1 / 14`) over a family containing the
realizable distributions satisfies `((|W| - 1) + 8 log (1 / (2 δ))) / (64 ε) ≤ m`. -/
theorem natarajan_realizable_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α β}
    {W : Finset α} (hW : NatarajanShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m := by
  have hε0 : (0 : ℝ) < ε := NNReal.coe_pos.2 ε.property.1
  have hvc := card_le_of_natarajanShatters_isRPACLearnerFor hW hε hδ h𝒟 hlearn
  have hlog := natarajan_realizable_log_lower_bound_randomized hW hW2 (by linarith) h𝒟 hlearn
  rw [div_le_iff₀ (by positivity)] at hlog ⊢
  linarith

/-- Deterministic corollary of `natarajan_realizable_sample_complexity_lower_bound_randomized`. -/
theorem natarajan_realizable_sample_complexity_lower_bound {C : ConceptClass α β}
    {W : Finset α} (hW : NatarajanShatters C ↑W) (hW2 : 2 ≤ W.card)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearn : IsPACLearnerFor m ε δ C 𝒟) :
    (((W.card : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤ m :=
  natarajan_realizable_sample_complexity_lower_bound_randomized.{_, _, 0} hW hW2 hε hδ h𝒟
    hlearn.toIsRPACLearnerFor

/-- **Multiclass realizable randomized sample-complexity lower bound in terms of `natarajanDim`**
[ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem rsampleComplexity_realizable_ge_of_natarajanDim {C : ConceptClass α β}
    {d : ℕ} (hd : natarajanDim C = d) (hd2 : 2 ≤ d)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C 𝒟}.Nonempty) :
    (((d : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      rsampleComplexity C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_natarajanShatters_card_eq hd (by omega)
  rw [← hWcard] at hd2 ⊢
  exact natarajan_realizable_sample_complexity_lower_bound_randomized hW hd2 hε hδ h𝒟
    (Nat.sInf_mem hlearnable)

/-- **Multiclass realizable deterministic sample-complexity lower bound in terms of
`natarajanDim`** [ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem sampleComplexity_realizable_ge_of_natarajanDim {C : ConceptClass α β}
    {d : ℕ} (hd : natarajanDim C = d) (hd2 : 2 ≤ d)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 8) (hδ : (δ : ℝ) < 1 / 14)
    {𝒟 : Set (Measure (α × β))} (h𝒟 : realizableDistributions C ⊆ 𝒟)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C 𝒟}.Nonempty) :
    (((d : ℝ) - 1) + 8 * Real.log (1 / (2 * (δ : ℝ)))) / (64 * (ε : ℝ)) ≤
      sampleComplexity IsPACLearnerFor C ε δ 𝒟 := by
  obtain ⟨W, hWcard, hW⟩ := exists_natarajanShatters_card_eq hd (by omega)
  rw [← hWcard] at hd2 ⊢
  exact natarajan_realizable_sample_complexity_lower_bound hW hd2 hε hδ h𝒟
    (Nat.sInf_mem hlearnable)

/-- **Multiclass agnostic confidence lower bound `Ω(log (1 / δ) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C` N-shatters a nonempty finite set `W`, every
randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`) uses at least
`log (1 / (4 δ)) / (8 ε²)` examples. -/
theorem natarajan_agnostic_log_lower_bound_randomized.{u} {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    Real.log (1 / (4 * (δ : ℝ))) / (8 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  obtain ⟨x₀, hx₀⟩ := hWne
  have _ : Finite (↑W : Set α) := W.finite_toSet
  exact agnostic_log_lower_bound_of_dom (C := (Set.univ : ConceptClass (↑W : Set α) Bool))
    (x₀ := (⟨x₀, hx₀⟩ : (↑W : Set α)))
    (c₀ := fun _ => false) (c₁ := fun _ => true) (Set.mem_univ _) (Set.mem_univ _)
    (by decide) hε Q
    (natarajanPullbackLearner f₀ f₁ A) (natarajanDom (C := C) f₀ f₁ ε A)
    fun D _ => natarajan_dom_witness hne hshat hA D (Set.mem_univ _)

/-- **Multiclass agnostic Natarajan-dimension lower bound `Ω(d / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C` N-shatters a finite set `W`, every randomized
agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 4`) satisfies
`(1 - 4 δ)² |W| / (128 ε²) ≤ m`. -/
theorem natarajan_agnostic_dim_lower_bound_randomized.{u} {C : ConceptClass α β} {W : Finset α}
    (hW : NatarajanShatters C ↑W)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 4)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    (1 - 4 * (δ : ℝ)) ^ 2 * (W.card : ℝ) / (128 * (ε : ℝ) ^ 2) ≤ m := by
  classical
  obtain ⟨f₀, f₁, hne, hshat⟩ := hW
  obtain ⟨Ω, _, Q, _, A, hA⟩ := hlearn
  rw [← Fintype.card_coe W]
  exact agnostic_vc_lower_bound_of_dom (C := (Set.univ : ConceptClass (↑W : Set α) Bool))
    setShatters_univ_all hε hδ Q
    (natarajanPullbackLearner f₀ f₁ A) (natarajanDom (C := C) f₀ f₁ ε A)
    fun D _ => natarajan_dom_witness hne hshat hA D (Set.mem_univ _)

/-- **Combined multiclass agnostic PAC lower bound `Ω((d + log (1 / δ)) / ε²)`**
[ShalevShwartzBenDavid2014, Theorem 29.3]: if `C` N-shatters a nonempty finite set `W`, every
randomized agnostic `(ε, δ)`-PAC learner (`ε ≤ 1 / 4`, `δ ≤ 1 / 8`) satisfies
`(|W| + 64 log (1 / (4 δ))) / (1024 ε²) ≤ m`. -/
theorem natarajan_agnostic_sample_complexity_lower_bound_randomized.{u} {C : ConceptClass α β}
    {W : Finset α} (hW : NatarajanShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsRPACLearnerFor.{_, _, u} m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  agnostic_combine_dim_log_bound (NNReal.coe_pos.2 ε.property.1) hδ
    (natarajan_agnostic_dim_lower_bound_randomized hW hε (by linarith) hlearn)
    (natarajan_agnostic_log_lower_bound_randomized hW hWne hε hlearn)

/-- Deterministic corollary of `natarajan_agnostic_sample_complexity_lower_bound_randomized`. -/
theorem natarajan_agnostic_sample_complexity_lower_bound {C : ConceptClass α β}
    {W : Finset α} (hW : NatarajanShatters C ↑W) (hWne : W.Nonempty)
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearn : IsPACLearnerFor m ε δ C Set.univ) :
    ((W.card : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤ m :=
  natarajan_agnostic_sample_complexity_lower_bound_randomized.{_, _, 0} hW hWne hε hδ
    hlearn.toIsRPACLearnerFor

/-- **Multiclass agnostic randomized sample-complexity lower bound in terms of `natarajanDim`**
[ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem rsampleComplexity_univ_ge_of_natarajanDim {C : ConceptClass α β}
    {d : ℕ} (hd : natarajanDim C = d) (hd1 : 1 ≤ d)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsRPACLearnerFor.{_, _, 0} n ε δ C Set.univ}.Nonempty) :
    ((d : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      rsampleComplexity C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_natarajanShatters_card_eq hd (by omega)
  rw [← hWcard] at hd1 ⊢
  exact natarajan_agnostic_sample_complexity_lower_bound_randomized hW (Finset.card_pos.mp hd1)
    hε hδ (Nat.sInf_mem hlearnable)

/-- **Multiclass agnostic deterministic sample-complexity lower bound in terms of `natarajanDim`**
[ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem sampleComplexity_univ_ge_of_natarajanDim {C : ConceptClass α β}
    {d : ℕ} (hd : natarajanDim C = d) (hd1 : 1 ≤ d)
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hε : (ε : ℝ) ≤ 1 / 4) (hδ : (δ : ℝ) ≤ 1 / 8)
    (hlearnable : {n : ℕ | IsPACLearnerFor n ε δ C Set.univ}.Nonempty) :
    ((d : ℝ) + 64 * Real.log (1 / (4 * (δ : ℝ)))) / (1024 * (ε : ℝ) ^ 2) ≤
      sampleComplexity IsPACLearnerFor C ε δ Set.univ := by
  obtain ⟨W, hWcard, hW⟩ := exists_natarajanShatters_card_eq hd (by omega)
  rw [← hWcard] at hd1 ⊢
  exact natarajan_agnostic_sample_complexity_lower_bound hW (Finset.card_pos.mp hd1)
    hε hδ (Nat.sInf_mem hlearnable)

end Quantitative

/-! ### The multiclass fundamental theorem of statistical learning -/

section FundamentalTheorem

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [Finite β] [Nonempty β]

/-- **The multiclass fundamental theorem of PAC learning, realizable case**
[ShalevShwartzBenDavid2014, Theorem 29.3]: on a countable domain with measurable singletons and
finitely many labels, a multiclass concept class is PAC learnable over the distributions it
realizes iff it has finite Natarajan dimension. -/
theorem isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim {C : ConceptClass α β} :
    IsPACLearnable C (realizableDistributions C) ↔ HasFiniteNatarajanDim C :=
  ⟨fun h => h.hasFiniteNatarajanDim subset_rfl,
    isPACLearnable_realizableDistributions_of_hasFiniteNatarajanDim⟩

/-- **The multiclass fundamental theorem of PAC learning, realizable case, for randomized
learners** [ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem isRPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim {C : ConceptClass α β} :
    IsRPACLearnable C (realizableDistributions C) ↔ HasFiniteNatarajanDim C :=
  ⟨fun h => h.hasFiniteNatarajanDim subset_rfl,
    fun h => (isPACLearnable_realizableDistributions_of_hasFiniteNatarajanDim h).toIsRPACLearnable⟩

/-- **The multiclass fundamental theorem of statistical learning** [ShalevShwartzBenDavid2014,
Theorem 29.3]: on a countable domain with measurable singletons and finitely many labels, a
multiclass concept class has the uniform convergence property iff every ERM learns it agnostically,
iff it is agnostically PAC learnable, iff it is PAC learnable in the realizable setting, iff every
ERM learns it in the realizable setting, iff it has finite Natarajan dimension. -/
theorem tfae_hasFiniteNatarajanDim [DecidableEq β] {C : ConceptClass α β} :
    List.TFAE
      [HasUniformConvergence C Set.univ,
       IsERMLearnable C Set.univ,
       IsPACLearnable C Set.univ,
       IsPACLearnable C (realizableDistributions C),
       IsERMLearnable C (realizableDistributions C),
       HasFiniteNatarajanDim C] := by
  tfae_have 1 ↔ 6 := ⟨fun h => h.isERMLearnable.isPACLearnable.hasFiniteNatarajanDim_of_univ,
    hasUniformConvergence_univ_of_hasFiniteNatarajanDim⟩
  tfae_have 2 ↔ 6 := ⟨fun h => h.isPACLearnable.hasFiniteNatarajanDim_of_univ,
    fun h => (hasUniformConvergence_univ_of_hasFiniteNatarajanDim h).isERMLearnable⟩
  tfae_have 3 ↔ 6 := ⟨IsPACLearnable.hasFiniteNatarajanDim_of_univ,
    isPACLearnable_univ_of_hasFiniteNatarajanDim⟩
  tfae_have 4 ↔ 6 := isPACLearnable_realizableDistributions_iff_hasFiniteNatarajanDim
  tfae_have 5 ↔ 6 := ⟨fun h => h.isPACLearnable.hasFiniteNatarajanDim subset_rfl, fun h =>
    ((hasUniformConvergence_univ_of_hasFiniteNatarajanDim h).isERMLearnable).antitone_family
      (Set.subset_univ _)⟩
  tfae_finish

/-- **The multiclass fundamental theorem of PAC learning, agnostic case**
[ShalevShwartzBenDavid2014, Theorem 29.3]: on a countable domain with measurable singletons and
finitely many labels, a multiclass concept class is agnostically PAC learnable iff it has finite
Natarajan dimension. -/
theorem isPACLearnable_univ_iff_hasFiniteNatarajanDim {C : ConceptClass α β} :
    IsPACLearnable C Set.univ ↔ HasFiniteNatarajanDim C :=
  ⟨IsPACLearnable.hasFiniteNatarajanDim_of_univ, isPACLearnable_univ_of_hasFiniteNatarajanDim⟩

/-- **The multiclass fundamental theorem of PAC learning, agnostic case, for randomized learners**
[ShalevShwartzBenDavid2014, Theorem 29.3]. -/
theorem isRPACLearnable_univ_iff_hasFiniteNatarajanDim {C : ConceptClass α β} :
    IsRPACLearnable C Set.univ ↔ HasFiniteNatarajanDim C :=
  ⟨fun h => h.hasFiniteNatarajanDim (Set.subset_univ _),
    fun h => (isPACLearnable_univ_of_hasFiniteNatarajanDim h).toIsRPACLearnable⟩

end FundamentalTheorem

end Cslib.MachineLearning.PACLearning
