/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.RealizableSample
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Choose.Sum
import CslibFrontier.MachineLearning.PACLearning.FiniteClass
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sample compression schemes

A *sample compression scheme of size `k`* for a concept class `C`
[LittlestoneWarmuth1986] [FloydWarmuth1995] keeps at most `k` examples of every sample that `C`
realizes, and reconstructs from the kept examples alone a hypothesis that labels the *whole*
sample correctly. Here a scheme keeps a list of indices into the sample, so kept examples may
repeat and their order is part of the message, and the reconstructed hypothesis need not belong
to `C`.

The **compression bound** says that a small scheme generalizes. On `m` i.i.d. examples from a
distribution realizable by `C`, the reconstructed hypothesis has error greater than `ε` with
probability at most `(m + 1) ^ k (1 - ε) ^ (m - k)`. For each of the at most `(m + 1) ^ k` ways
to choose the kept indices, the reconstructed hypothesis depends only on the kept examples, so
conditionally on them it must also label at least `m - k` independent fresh examples correctly;
a hypothesis of error greater than `ε` does so with probability at most `(1 - ε) ^ (m - k)`
(`measure_pi_lt_error_and_forall_notMem_apply_eq_le`). A union bound over the index choices
finishes the proof.

The bound needs the misclassification sets of the reconstruction map to be measurable jointly in
the kept examples and the test example (`MeasurableReconstruction`). This holds on countable
domains with measurable singletons (`measurableReconstruction_of_countable`) and whenever the
reconstruction is jointly measurable (`measurableReconstruction_of_measurable`). No measurability
of the compression map is needed: the union bound runs over the index choices, not over samples.

## Main definitions

- `SampleCompressionScheme C k`: compression and reconstruction maps of size `k` for `C`.
- `SampleCompressionScheme.learner`: the learner that reconstructs from the compressed sample.
- `MeasurableReconstruction`: joint measurability of the misclassification sets of a
  reconstruction map.

## Main results

- `measure_pi_lt_error_and_forall_notMem_apply_eq_le`: a learner that reads only the examples
  indexed by `J` and labels the other examples correctly has error greater than `ε` with
  probability at most `(1 - ε) ^ (m - |J|)`.
- `SampleCompressionScheme.measure_pi_lt_error_learner_le`: the compression bound
  `(m + 1) ^ k (1 - ε) ^ (m - k)` for every distribution realizable by `C`.
- `SampleCompressionScheme.isPACLearnerFor`: the scheme's learner is an `(ε, δ)`-PAC learner over
  `realizableDistributions C` whenever `(m + 1) ^ k (1 - ε) ^ (m - k) ≤ δ`;
  `SampleCompressionScheme.isPACLearnerFor_of_log_le` replaces the condition by
  `k log (m + 1) + log (1 / δ) ≤ ε (m - k)`.
- `SampleCompressionScheme.isPACLearnable`: a class with a sample compression scheme of finite
  size is PAC learnable in the realizable setting.

## Source mapping

Littlestone and Warmuth introduced compression schemes and showed that they give PAC learners
[LittlestoneWarmuth1986]; Floyd and Warmuth study their variants [FloydWarmuth1995] (locators in
both unverified). [ShalevShwartzBenDavid2014, Definition 30.4] defines a scheme of size `k` by maps
`A : Z ^ m → [m] ^ k` and `B : Z ^ k → H` with zero sample error on every realizable sample. Here
a scheme keeps a list of *at most* `k` indices and the reconstructed hypothesis need not lie in
`C`; this generality costs the factor `(m + 1) ^ k ≥ ∑ j ≤ k, m ^ j` in place of the `m ^ k`
index sequences of the union bound in the proof of [ShalevShwartzBenDavid2014, Theorem 30.2].
That theorem is the agnostic bound via Bernstein's inequality for `m ≥ 2 k`, and its realizable
[ShalevShwartzBenDavid2014, Corollary 30.3] gives error at most `8 k log (m / δ) / m`. The bound
here is the direct realizable one: each fixed index choice survives with probability at most
`(1 - ε) ^ (m - k)`, with no restriction on `m`. The learner is a semantic map; no running time is
claimed.

## References

* [N. Littlestone, M. K. Warmuth, *Relating data compression and learnability*]
  [LittlestoneWarmuth1986]
* [S. Floyd, M. K. Warmuth, *Sample compression, learnability, and the Vapnik–Chervonenkis
  dimension*][FloydWarmuth1995]
* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014]
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

/-- A *sample compression scheme of size `k`* for the concept class `C`. On every sample realized
by `C`, `compress` keeps at most `k` indices into the sample, and `reconstruct`, applied to the
kept examples in the kept order, returns a hypothesis that labels every example of the sample
correctly. The reconstructed hypothesis need not belong to `C`. -/
structure SampleCompressionScheme (C : ConceptClass α β) (k : ℕ) where
  /-- The indices of the kept examples. -/
  compress : ∀ {m : ℕ}, LabeledSample α β m → List (Fin m)
  /-- The hypothesis reconstructed from a list of kept examples. -/
  reconstruct : List (α × β) → α → β
  /-- On a realizable sample at most `k` examples are kept. -/
  length_compress_le : ∀ {m : ℕ} (S : LabeledSample α β m), Realizable C S →
    (compress S).length ≤ k
  /-- On a realizable sample the reconstructed hypothesis labels every example correctly. -/
  reconstruct_correct : ∀ {m : ℕ} (S : LabeledSample α β m), Realizable C S →
    ∀ i, reconstruct ((compress S).map S) (S i).1 = (S i).2

namespace SampleCompressionScheme

variable {C : ConceptClass α β} {k : ℕ}

/-- The learner of a sample compression scheme: compress the sample, then reconstruct. -/
@[expose] def learner (κ : SampleCompressionScheme C k) {m : ℕ} : Learner α β m :=
  fun S => κ.reconstruct ((κ.compress S).map S)

/-- The learner's hypothesis is the reconstruction from the compressed sample. -/
theorem learner_apply (κ : SampleCompressionScheme C k) {m : ℕ} (S : LabeledSample α β m) :
    κ.learner S = κ.reconstruct ((κ.compress S).map S) := rfl

/-- On a realizable sample, the learner of a scheme labels every example correctly. -/
theorem learner_apply_eq (κ : SampleCompressionScheme C k) {m : ℕ} {S : LabeledSample α β m}
    (hS : Realizable C S) (i : Fin m) : κ.learner S (S i).1 = (S i).2 :=
  κ.reconstruct_correct S hS i

/-- A scheme for `C` restricts to every subclass of `C`, with the same compression and
reconstruction maps. -/
@[expose] def ofSubset (κ : SampleCompressionScheme C k) {C' : ConceptClass α β} (h : C' ⊆ C) :
    SampleCompressionScheme C' k where
  compress := κ.compress
  reconstruct := κ.reconstruct
  length_compress_le S hS :=
    κ.length_compress_le S (let ⟨c, hc, hcS⟩ := hS; ⟨c, h hc, hcS⟩)
  reconstruct_correct S hS :=
    κ.reconstruct_correct S (let ⟨c, hc, hcS⟩ := hS; ⟨c, h hc, hcS⟩)

end SampleCompressionScheme

variable [MeasurableSpace α] [MeasurableSpace β]

/-- A reconstruction map has *measurable misclassification sets* when, for every number `j` of
kept examples, the set of pairs (kept examples, test example) on which the reconstructed
hypothesis errs is measurable. -/
@[expose] def MeasurableReconstruction (ρ : List (α × β) → α → β) : Prop :=
  ∀ j : ℕ, MeasurableSet
    {q : (LabeledSample α β j × α) × β | Function.uncurry (fun T x => ρ (List.ofFn T) x) q.1 ≠ q.2}

/-- On countable domains with measurable singletons every reconstruction map has measurable
misclassification sets. -/
theorem measurableReconstruction_of_countable [Countable α] [Countable β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (ρ : List (α × β) → α → β) :
    MeasurableReconstruction ρ :=
  fun _ => (Set.to_countable _).measurableSet

/-- A reconstruction map that is jointly measurable in the kept examples and the test example,
for every number of kept examples, has measurable misclassification sets when equality on `β` is
measurable. -/
theorem measurableReconstruction_of_measurable [MeasurableEq β] {ρ : List (α × β) → α → β}
    (hρ : ∀ j : ℕ, Measurable (Function.uncurry fun (T : LabeledSample α β j) x =>
      ρ (List.ofFn T) x)) :
    MeasurableReconstruction ρ :=
  fun j => measurableSet_misclassified (hρ j)

/-- If `g` has a jointly measurable misclassification set, then `S ↦ error D (g S)` is
measurable. -/
theorem measurable_error_of_uncurry (D : Measure (α × β)) [SFinite D] {m : ℕ}
    {g : LabeledSample α β m → α → β}
    (hgm : MeasurableSet {q : (LabeledSample α β m × α) × β | Function.uncurry g q.1 ≠ q.2}) :
    Measurable fun S => error D (g S) :=
  measurable_measure_prodMk_left <|
    hgm.preimage (f := fun q : LabeledSample α β m × (α × β) => ((q.1, q.2.1), q.2.2))
      (by fun_prop)

/-- **Conditional hold-out slicing bound.** If `g` depends only on the coordinates in `J` and has
jointly measurable misclassification sets, and on every fixed-`J` slice (where `g` outputs a fixed
hypothesis `h` with measurable misclassification set) the event `T` projects into a hold-out event
`U` on `Fin (m - J.card)` i.i.d. examples of probability at most `bound`, then `T` has probability
at most `bound` under `D ^ m`. -/
theorem measure_pi_le_of_dependsOn_holdout (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (J : Finset (Fin m)) {g : LabeledSample α β m → α → β}
    (hg : DependsOn g (J : Set (Fin m)))
    (hgm : MeasurableSet {q : (LabeledSample α β m × α) × β | Function.uncurry g q.1 ≠ q.2})
    {T : Set (LabeledSample α β m)} (hT : MeasurableSet T) (bound : ℝ≥0∞)
    (hslice : ∀ (h : α → β), MeasurableSet {p : α × β | h p.1 ≠ p.2} →
      ∀ (eqv : Fin (m - J.card) ≃ {i : Fin m // i ∉ J}),
      ∃ U : Set (LabeledSample α β (m - J.card)),
        (∀ S ∈ T, g S = h → (fun j => S (eqv j).val) ∈ U) ∧
        Measure.pi (fun _ : Fin (m - J.card) => D) U ≤ bound) :
    Measure.pi (fun _ : Fin m => D) T ≤ bound := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => α × β) (· ∈ J)
  have he := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => D) (· ∈ J)
  rw [← he.symm.measure_preimage_equiv T, Measure.prod_apply (e.symm.measurable hT)]
  have hcard : Fintype.card {i : Fin m // i ∉ J} = m - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let eqv : Fin (m - J.card) ≃ {i : Fin m // i ∉ J} := (Fintype.equivFinOfCardEq hcard).symm
  let reidx : ((i : {i // i ∉ J}) → α × β) ≃ᵐ LabeledSample α β (m - J.card) :=
    MeasurableEquiv.piCongrLeft (fun _ => α × β) eqv.symm
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin (m - J.card) => D) eqv.symm
  have hbound (u : (i : {i // i ∈ J}) → α × β) :
      Measure.pi (fun _ : {i // i ∉ J} => D) (Prod.mk u ⁻¹' (e.symm ⁻¹' T)) ≤ bound := by
    rcases (Prod.mk u ⁻¹' (e.symm ⁻¹' T)).eq_empty_or_nonempty with h0 | ⟨v₀, _⟩
    · simp only [h0, measure_empty, zero_le]
    set h := g (e.symm (u, v₀))
    have hh : MeasurableSet {p : α × β | h p.1 ≠ p.2} :=
      hgm.preimage (f := fun p : α × β => ((e.symm (u, v₀), p.1), p.2)) (by fun_prop)
    obtain ⟨U, hTU, hU⟩ := hslice h hh eqv
    have hpre : Prod.mk u ⁻¹' (e.symm ⁻¹' T) ⊆ reidx ⁻¹' U := fun v hv => by
      have hconst : g (e.symm (u, v)) = h := hg fun i hi => by
        simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Finset.mem_coe.1 hi,
          dite_true]
      have hfn : (fun j => e.symm (u, v) (eqv j).val) = reidx v := funext fun j => by
        simp only [e, reidx, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, (eqv j).property,
          dite_false, Subtype.coe_eta, MeasurableEquiv.coe_piCongrLeft,
          Equiv.piCongrLeft_apply_eq_cast, Equiv.symm_symm, cast_eq]
      simpa only [mem_preimage, ← hfn] using hTU _ hv hconst
    exact (measure_mono hpre).trans ((hmp.measure_preimage_equiv U).trans_le hU)
  exact (lintegral_mono hbound).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-- **Hold-out bound.** Let `g` be a learner whose hypothesis depends only on the examples indexed
by `J`, with measurable misclassification sets. Then, on `m` i.i.d. examples from `D`, the
probability that `g` has error greater than `ε` and still labels every example outside `J`
correctly is at most `(1 - ε) ^ (m - |J|)`. -/
theorem measure_pi_lt_error_and_forall_notMem_apply_eq_le (D : Measure (α × β))
    [IsProbabilityMeasure D] {m : ℕ} (J : Finset (Fin m)) {g : LabeledSample α β m → α → β}
    (hg : DependsOn g (J : Set (Fin m)))
    (hgm : MeasurableSet {q : (LabeledSample α β m × α) × β | Function.uncurry g q.1 ≠ q.2})
    (ε : ℝ≥0∞) :
    Measure.pi (fun _ : Fin m => D)
        {S | ε < error D (g S) ∧ ∀ i ∉ J, g S (S i).1 = (S i).2} ≤ (1 - ε) ^ (m - J.card) := by
  classical
  have hT : MeasurableSet
      {S : LabeledSample α β m | ε < error D (g S) ∧ ∀ i ∉ J, g S (S i).1 = (S i).2} := by
    refine (measurableSet_lt measurable_const (measurable_error_of_uncurry D hgm)).inter
      (s₁ := {S | ε < error D (g S)})
      (s₂ := {S : LabeledSample α β m | ∀ i ∉ J, g S (S i).1 = (S i).2}) ?_
    have heq : {S : LabeledSample α β m | ∀ i ∉ J, g S (S i).1 = (S i).2} =
        ⋂ i ∈ (Jᶜ : Finset (Fin m)), {S | g S (S i).1 = (S i).2} := by
      ext S
      simp only [mem_ofPred_eq, mem_iInter, Finset.mem_compl]
    rw [heq]
    refine Finset.measurableSet_biInter _ fun i _ => ?_
    simpa only [preimage_compl, preimage_ofPred_eq, Function.uncurry_apply_pair, ne_eq, not_not,
      compl_ofPred] using
      (hgm.preimage (f := fun S : LabeledSample α β m => ((S, (S i).1), (S i).2))
        (by fun_prop)).compl
  refine measure_pi_le_of_dependsOn_holdout D J hg hgm hT _ fun h hh eqv => ?_
  by_cases hε : ε < error D h
  · refine ⟨{w | ∀ j, h (w j).1 = (w j).2},
      fun S hS hgS j => hgS ▸ hS.2 (eqv j).val (eqv j).property, ?_⟩
    rw [measure_pi_forall_apply_eq_eq_pow_card D hh, Fintype.card_fin]
    gcongr
  · exact ⟨∅, fun S hS hgS => hε (hgS ▸ hS.1), by simp⟩

namespace SampleCompressionScheme

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- Reconstructing from the sub-sample indexed by `r : Fin j → Fin m` depends only on the
coordinates in `Finset.univ.image r`. -/
theorem dependsOn_reconstruct_ofFn {m j : ℕ} (ρ : List (α × β) → α → β) (r : Fin j → Fin m) :
    DependsOn (fun S : LabeledSample α β m => ρ (List.ofFn (S ∘ r)))
      ((Finset.univ.image r : Finset (Fin m)) : Set (Fin m)) :=
  fun _ _ h => congrArg (fun L => ρ (List.ofFn L)) <|
    funext fun t => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))

/-- A measurable reconstruction map pulled back along `r : Fin j → Fin m` has jointly measurable
misclassification set on `m`-samples. -/
theorem measurableSet_uncurry_reconstruct_ofFn {m j : ℕ} {ρ : List (α × β) → α → β}
    (hρ : MeasurableReconstruction ρ) (r : Fin j → Fin m) :
    MeasurableSet {q : (LabeledSample α β m × α) × β |
      Function.uncurry (fun S : LabeledSample α β m => ρ (List.ofFn (S ∘ r))) q.1 ≠ q.2} :=
  (hρ j).preimage (f := fun q : (LabeledSample α β m × α) × β => ((q.1.1 ∘ r, q.1.2), q.2))
    (by fun_prop)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- The image of a length-`≤ k` index list has cardinality at most `k`. -/
theorem card_image_le_of_fin_succ {k m : ℕ} (ι : Σ j : Fin (k + 1), Fin j → Fin m) :
    (Finset.univ.image ι.2).card ≤ k :=
  Finset.card_image_le.trans (by
    simpa only [Finset.card_univ, Fintype.card_fin] using Nat.lt_succ_iff.1 ι.1.isLt)

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- Union bound over all index lists of length at most `k` into `Fin m` (count `≤ (m + 1) ^ k`). -/
theorem measure_iUnion_indexLists_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {k m : ℕ} (B : (Σ j : Fin (k + 1), Fin j → Fin m) → Set Ω) {bound : ℝ≥0∞}
    (hB : ∀ ι, μ (B ι) ≤ bound) :
    μ (⋃ ι, B ι) ≤ ((m + 1) ^ k : ℕ) * bound := by
  have hcard : Fintype.card (Σ j : Fin (k + 1), Fin j → Fin m) ≤ (m + 1) ^ k := by
    simpa only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin,
      Fin.sum_univ_eq_sum_range] using Cslib.sum_range_pow_le_add_one_pow m k
  calc μ (⋃ ι, B ι)
      ≤ ∑ ι, μ (B ι) := measure_iUnion_fintype_le μ B
    _ ≤ ∑ _ι : Σ j : Fin (k + 1), Fin j → Fin m, bound := Finset.sum_le_sum fun ι _ => hB ι
    _ ≤ ((m + 1) ^ k : ℕ) * bound := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr

variable {C : ConceptClass α β} {k : ℕ}

/-- **Compression bound** [LittlestoneWarmuth1986] [FloydWarmuth1995]. If `C` has a sample
compression scheme of size `k` with measurable reconstruction and `D` is realizable by `C`, then
on `m` i.i.d. examples the scheme's learner has error greater than `ε` with probability at most
`(m + 1) ^ k (1 - ε) ^ (m - k)`. -/
theorem measure_pi_lt_error_learner_le (κ : SampleCompressionScheme C k)
    (hκ : MeasurableReconstruction κ.reconstruct) {D : Measure (α × β)} [IsProbabilityMeasure D]
    (hD : IsRealizableBy D C) (m : ℕ) (ε : ℝ≥0∞) :
    Measure.pi (fun _ : Fin m => D) {S | ε < error D (κ.learner S)} ≤
      ((m + 1) ^ k : ℕ) * (1 - ε) ^ (m - k) := by
  classical
  let g (ι : Σ j : Fin (k + 1), Fin j → Fin m) (S : LabeledSample α β m) : α → β :=
    κ.reconstruct (List.ofFn (S ∘ ι.2))
  let B (ι : Σ j : Fin (k + 1), Fin j → Fin m) : Set (LabeledSample α β m) :=
    {S | ε < error D (g ι S) ∧ ∀ i ∉ Finset.univ.image ι.2, g ι S (S i).1 = (S i).2}
  have hsub : {S | ε < error D (κ.learner S)} ≤ᵐ[Measure.pi fun _ : Fin m => D] ⋃ ι, B ι := by
    filter_upwards [hD.ae_realizable m] with S hS hlt
    let ι : Σ j : Fin (k + 1), Fin j → Fin m :=
      ⟨⟨(κ.compress S).length, Nat.lt_succ_of_le (κ.length_compress_le S hS)⟩, (κ.compress S).get⟩
    have hgS : g ι S = κ.learner S := by
      simp only [g, ι, learner_apply, ← List.map_ofFn, List.ofFn_get]
    exact mem_iUnion.2 ⟨ι, hgS ▸ hlt, fun i _ => hgS ▸ κ.learner_apply_eq hS i⟩
  refine (measure_mono_ae hsub).trans (measure_iUnion_indexLists_le _ B fun ι => ?_)
  exact (measure_pi_lt_error_and_forall_notMem_apply_eq_le D (Finset.univ.image ι.2)
    (dependsOn_reconstruct_ofFn κ.reconstruct ι.2)
    (measurableSet_uncurry_reconstruct_ofFn hκ ι.2) ε).trans
    (pow_le_pow_right_of_le_one tsub_le_self (Nat.sub_le_sub_left (card_image_le_of_fin_succ ι) m))

/-- **Sample compression schemes give PAC learners**: the learner of a scheme of size `k` with
measurable reconstruction is an `(ε, δ)`-PAC learner over the distributions realizable by `C`
from `m` examples whenever `(m + 1) ^ k (1 - ε) ^ (m - k) ≤ δ`. -/
theorem isPACLearnerFor (κ : SampleCompressionScheme C k)
    (hκ : MeasurableReconstruction κ.reconstruct) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : ((m : ℝ) + 1) ^ k * (1 - (ε.val : ℝ)) ^ (m - k) ≤ δ.val) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) := by
  refine ⟨κ.learner, fun D _ hD => ?_⟩
  rw [IsRealizableBy.optimalError_eq_zero hD, zero_add]
  refine (κ.measure_pi_lt_error_learner_le hκ hD m _).trans ?_
  have hm' : ((m + 1) ^ k : ℝ≥0) * (1 - ε.val) ^ (m - k) ≤ δ.val := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub ε.property.2.le]
    exact hm
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_natCast,
    ENNReal.coe_one, ENNReal.coe_sub, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
    ENNReal.coe_le_coe.2 hm'

/-- The compression bound in logarithmic form: the learner of a scheme of size `k` with
measurable reconstruction is an `(ε, δ)`-PAC learner over the distributions realizable by `C`
from `m` examples whenever `k log (m + 1) + log (1 / δ) ≤ ε (m - k)`. -/
theorem isPACLearnerFor_of_log_le (κ : SampleCompressionScheme C k)
    (hκ : MeasurableReconstruction κ.reconstruct) {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hm : k * Real.log (m + 1) + Real.log (δ.val : ℝ)⁻¹ ≤ ε.val * (m - k : ℕ)) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) := by
  refine κ.isPACLearnerFor hκ ?_
  have hδ : (0 : ℝ) < δ.val := by exact_mod_cast δ.property.1
  exact (mul_le_mul_of_nonneg_left
    (Real.one_sub_pow_le_exp (by exact_mod_cast ε.property.2.le) (by rw [mul_comm]))
    (by positivity)).trans (by real_log [hm])

/-- For `0 < r < 1`, `(m + 1) ^ k r ^ (m - k) ≤ δ` for some `m`. -/
private theorem exists_pow_mul_pow_le (k : ℕ) {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hδ : 0 < δ) : ∃ m : ℕ, ((m : ℝ) + 1) ^ k * r ^ (m - k) ≤ δ := by
  have hlim : Tendsto
      (fun n : ℕ => ((n + (k + 1) : ℕ) : ℝ) ^ k * r ^ (n + (k + 1)) * (r ^ (k + 1))⁻¹)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by rwa [abs_of_pos hr0])).comp
        (tendsto_add_atTop_nat (k + 1))).mul_const (r ^ (k + 1))⁻¹
  obtain ⟨n, hn⟩ := (hlim.eventually (ge_mem_nhds hδ)).exists
  refine ⟨n + k, le_of_eq_of_le ?_ hn⟩
  have hrk : r ^ (k + 1) ≠ 0 := pow_ne_zero _ hr0.ne'
  simp only [Nat.add_sub_cancel]
  rw [pow_add r n (k + 1)]
  field_simp
  push_cast
  ring

/-- A class with a sample compression scheme of finite size and measurable reconstruction is PAC
learnable in the realizable setting [LittlestoneWarmuth1986]. -/
theorem isPACLearnable (κ : SampleCompressionScheme C k)
    (hκ : MeasurableReconstruction κ.reconstruct) :
    IsPACLearnable C (realizableDistributions C) := fun ε δ => by
  obtain ⟨m, hm⟩ := exists_pow_mul_pow_le k (sub_pos.2 (by exact_mod_cast ε.property.2))
    (sub_lt_self _ (by exact_mod_cast ε.property.1)) (by exact_mod_cast δ.property.1)
  exact ⟨m, κ.isPACLearnerFor hκ hm⟩

end SampleCompressionScheme

end Cslib.MachineLearning.PACLearning
