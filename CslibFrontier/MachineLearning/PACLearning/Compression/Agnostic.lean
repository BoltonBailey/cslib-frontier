/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Compression.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.MachineLearning.PACLearning.UniformConvergence
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.MapMeasure

/-!
# Agnostic sample compression generalization bounds

`CslibFrontier/MachineLearning/PACLearning/Compression/Basic.lean` proves the realizable sample
compression bound `(m + 1) ^ k (1 - ε) ^ (m - k)` for schemes that achieve zero empirical error on
every realizable sample. Here we drop the realizability and zero-error requirements and treat
*general* (agnostic) sample compression schemes (`GeneralCompressionScheme α β k`) of size `k` over
an arbitrary distribution `D` on `α × β` [LittlestoneWarmuth1986; FloydWarmuth1995;
ShalevShwartzBenDavid2014, Theorem 30.2] (locators unverified).

For each sample `S : LabeledSample α β m`, let `I = κ.compress S` (`I.length ≤ k`), let
`J = I.toFinset` be the set of distinct kept indices (`|J| ≤ k`), and let `h_S = κ.learner S` be
the hypothesis reconstructed from `I.map S`. Conditioning on the examples in `J`, the remaining
`|Jᶜ| = m - |J| ≥ m - k` examples are independent draws from `D`, so the held-out error
`heldOutError J h_S S` is an empirical average of independent `Bernoulli(error D h_S)` trials.

We establish two generalization bounds via a single union bound over the at most `(m + 1) ^ k`
index lists `Fin j → Fin m` (`j ≤ k`):

1. **Two-sided Hoeffding bound** (`GeneralCompressionScheme.measure_pi_abs_sub_heldOutError_le`
   and `measure_pi_hoeffding_gt_le`): for every `m > k` and `δ ∈ (0, 1]`, with probability at least
   `1 - δ` over `S ~ D ^ m`,
   `|heldOutError (keptSet S) (learner S) S - (error D (learner S)).toReal| ≤
      √((k log (m + 1) + log (2 / δ)) / (2 (m - k)))`.
2. **Multiplicative-Chernoff / Bernstein fast-rate bound**
   (`GeneralCompressionScheme.measure_pi_bernstein_gt_le` and
   `GeneralCompressionScheme.measure_pi_fastRate_gt_le`):
   via the lower-tail multiplicative Chernoff bound (`Cslib.Probability.PMF.pi_sum_le_one_sub_mul`),
   for `c = (k log (m + 1) + log (1 / δ)) / (m - k)` and `m > k`, with probability at least `1 - δ`,
   `error D h_S ≤ q + c + √(c² + 2 q c) ≤ q + √(2 c q) + 2 c`, where `q = heldOutError J h_S S`.
   This improves the constants `(4, 8)` of [ShalevShwartzBenDavid2014, Theorem 30.2] to `(1, 2)`
   and avoids the hypothesis `m ≥ 2 k` (requiring only `k < m`). When `q = 0`, it smoothly yields
   the fast rate `2 c = O((k log (m + 1) + log (1 / δ)) / (m - k))`
   (`GeneralCompressionScheme.measure_pi_zero_heldOut_gt_le`).

## Main definitions

- `GeneralCompressionScheme α β k`: size-`k` compression scheme without realizability or
  zero-error requirements.
- `SampleCompressionScheme.toGeneral`: views a realizable `SampleCompressionScheme C k` as a
  `GeneralCompressionScheme α β k` by truncating off-realizability lists to length `≤ k`.
- `heldOutMiscount J h S`, `heldOutError J h S`: misclassification count and empirical error rate
  of `h` on the held-out complement `Jᶜ`.

## Main results

- `measure_pi_bernstein_single_le`: single-hypothesis lower-tail Chernoff inversion on `Fin n`.
- `GeneralCompressionScheme.measure_pi_abs_sub_heldOutError_le`: raw Hoeffding tail
  `(m + 1) ^ k * 2 exp (-2 (m - k) ε²)`.
- `GeneralCompressionScheme.measure_pi_hoeffding_gt_le`: `δ`-parameterized two-sided Hoeffding
  compression bound.
- `GeneralCompressionScheme.measure_pi_bernstein_tail_le`: raw Bernstein/Chernoff tail
  `(m + 1) ^ k * exp (-(m - k) c)`.
- `GeneralCompressionScheme.measure_pi_bernstein_gt_le`: sharp quadratic form
  `q + c + √(c² + 2 q c)`.
- `GeneralCompressionScheme.measure_pi_fastRate_gt_le`: relaxed additive form
  `q + √(2 q c) + 2 c` (`[ShalevShwartzBenDavid2014, Theorem 30.2]`).
- `GeneralCompressionScheme.measure_pi_zero_heldOut_gt_le`: zero held-out error corollary
  `2 c = 2 (k log (m + 1) + log (1 / δ)) / (m - k)` (`[ShalevShwartzBenDavid2014, Corollary 30.3]`).

## References

* [S. Shalev-Shwartz, S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*][ShalevShwartzBenDavid2014], Theorem 30.2 and Corollary 30.3 (locators unverified)
* [S. Floyd, M. K. Warmuth, *Sample compression, learnability, and the Vapnik–Chervonenkis
  dimension*][FloydWarmuth1995] (locator unverified)
* [N. Littlestone, M. K. Warmuth, *Relating data compression and learnability*]
  [LittlestoneWarmuth1986] (locator unverified)
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.MachineLearning.PACLearning

variable {α β : Type*}

/-- A *general (agnostic) sample compression scheme of size `k`*: on every sample `S` of length
`m`, `compress S` returns a list of at most `k` indices into `S`, and `reconstruct` maps the kept
labeled examples to a hypothesis. Unlike `SampleCompressionScheme`, no realizability or zero-error
property is assumed. -/
structure GeneralCompressionScheme (α β : Type*) (k : ℕ) where
  /-- The indices of the kept examples. -/
  compress : ∀ {m : ℕ}, LabeledSample α β m → List (Fin m)
  /-- The hypothesis reconstructed from a list of kept examples. -/
  reconstruct : List (α × β) → α → β
  /-- At most `k` examples are kept on every sample. -/
  length_compress_le : ∀ {m : ℕ} (S : LabeledSample α β m), (compress S).length ≤ k

namespace GeneralCompressionScheme

variable {k : ℕ}

/-- The hypothesis reconstructed from the compressed sample. -/
@[expose] def learner (κ : GeneralCompressionScheme α β k) {m : ℕ} : Learner α β m :=
  fun S => κ.reconstruct ((κ.compress S).map S)

/-- The finite set of distinct indices kept by `κ` on `S`. -/
@[expose] def keptSet (κ : GeneralCompressionScheme α β k) {m : ℕ}
    (S : LabeledSample α β m) : Finset (Fin m) :=
  (κ.compress S).toFinset

theorem card_keptSet_le (κ : GeneralCompressionScheme α β k) {m : ℕ}
    (S : LabeledSample α β m) : (κ.keptSet S).card ≤ k :=
  (List.toFinset_card_le _).trans (κ.length_compress_le S)

end GeneralCompressionScheme

/-- View a realizable `SampleCompressionScheme C k` as a `GeneralCompressionScheme α β k` by
truncating lists to length at most `k`. On every sample realized by `C`, both the compressed list
and reconstructed learner are unchanged. -/
@[expose] def SampleCompressionScheme.toGeneral {C : ConceptClass α β} {k : ℕ}
    (κ : SampleCompressionScheme C k) : GeneralCompressionScheme α β k where
  compress S := (κ.compress S).take k
  reconstruct := κ.reconstruct
  length_compress_le S := List.length_take_le k (κ.compress S)

theorem SampleCompressionScheme.toGeneral_compress_eq {C : ConceptClass α β} {k : ℕ}
    (κ : SampleCompressionScheme C k) {m : ℕ} {S : LabeledSample α β m} (hS : Realizable C S) :
    κ.toGeneral.compress S = κ.compress S :=
  List.take_of_length_le (κ.length_compress_le S hS)

theorem SampleCompressionScheme.toGeneral_learner_eq {C : ConceptClass α β} {k : ℕ}
    (κ : SampleCompressionScheme C k) {m : ℕ} {S : LabeledSample α β m} (hS : Realizable C S) :
    κ.toGeneral.learner S = κ.learner S := by
  rw [GeneralCompressionScheme.learner, SampleCompressionScheme.learner,
    κ.toGeneral_compress_eq hS]
  rfl

/-! ### Held-out empirical error -/

section HeldOut

variable [DecidableEq β]

/-- Number of examples in `S` indexed outside `J` misclassified by `h`. -/
@[expose] def heldOutMiscount {m : ℕ} (J : Finset (Fin m)) (h : α → β)
    (S : LabeledSample α β m) : ℕ :=
  (Jᶜ.filter fun i => h (S i).1 ≠ (S i).2).card

/-- Empirical error rate of `h` on the held-out complement `Jᶜ` of `S`. Returns `0` when
`Jᶜ` is empty (i.e. `J = Finset.univ`). -/
@[expose] noncomputable def heldOutError {m : ℕ} (J : Finset (Fin m)) (h : α → β)
    (S : LabeledSample α β m) : ℝ :=
  (heldOutMiscount J h S : ℝ) / (Jᶜ.card : ℝ)

theorem heldOutError_nonneg {m : ℕ} (J : Finset (Fin m)) (h : α → β)
    (S : LabeledSample α β m) : 0 ≤ heldOutError J h S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem heldOutError_le_one {m : ℕ} (J : Finset (Fin m)) (h : α → β)
    (S : LabeledSample α β m) : heldOutError J h S ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.2 (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

theorem heldOutError_eq_zero_iff {m : ℕ} {J : Finset (Fin m)} (hJ : J.card < m) (h : α → β)
    (S : LabeledSample α β m) :
    heldOutError J h S = 0 ↔ ∀ i ∉ J, h (S i).1 = (S i).2 := by
  have hpos : 0 < Jᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  simp only [heldOutError, div_eq_zero_iff, Nat.cast_eq_zero, ne_of_gt hpos, or_false,
    heldOutMiscount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_compl, ne_eq,
    not_not]

theorem heldOutError_le_empiricalMiscount_div {m k : ℕ} {J : Finset (Fin m)}
    (hJk : J.card ≤ k) (hkm : k < m) (h : α → β) (S : LabeledSample α β m) :
    heldOutError J h S ≤ (empiricalMiscount h S : ℝ) / (m - k : ℕ) := by
  have hcard : m - k ≤ Jᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have hsub : heldOutMiscount J h S ≤ empiricalMiscount h S :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 (by omega))
    (Nat.cast_le.2 hcard)).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.2 hsub) (Nat.cast_nonneg _))

end HeldOut

/-! ### Single-hypothesis multiplicative Chernoff / Bernstein tail -/

section SingleHypothesis

variable [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]

/-- **Single-hypothesis lower-tail Chernoff inversion**: for a fixed hypothesis `h` with measurable
misclassification set, on `n > 0` i.i.d. examples from `D`,
`error D h > q + c + √(c² + 2 q c)` (where `q = empiricalMiscount h S / n`) with probability at
most `exp (-n c)`. Applies `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` at `δ = √(2 c / p)`. -/
theorem measure_pi_bernstein_single_le (D : Measure (α × β)) [IsProbabilityMeasure D]
    {h : α → β} (hh : MeasurableSet {p : α × β | h p.1 ≠ p.2})
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) :
    Measure.pi (fun _ : Fin n => D)
        {S | (empiricalMiscount h S : ℝ) / n + c +
              Real.sqrt (c ^ 2 + 2 * ((empiricalMiscount h S : ℝ) / n) * c) <
            (error D h).toReal} ≤
      ENNReal.ofReal (Real.exp (-(n * c))) := by
  classical
  set p := (error D h).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := error D h)) with hpz | hppos
  · refine (measure_mono_null (fun S hS => ?_) measure_empty).le.trans zero_le
    linarith [show (0 : ℝ) ≤ (empiricalMiscount h S : ℝ) / n + c +
        Real.sqrt (c ^ 2 + 2 * ((empiricalMiscount h S : ℝ) / n) * c) by positivity,
      show (empiricalMiscount h S : ℝ) / n + c +
        Real.sqrt (c ^ 2 + 2 * ((empiricalMiscount h S : ℝ) / n) * c) < p from hS]
  set f : α × β → Bool := fun x => decide (h x.1 ≠ x.2)
  have hft : f ⁻¹' {true} = {x : α × β | h x.1 ≠ x.2} := Set.ext fun _ => by simp [f]
  have hf : Measurable f := measurable_to_bool (hft ▸ hh)
  set qPmf : PMF Bool := (D.map f).toPMF
  let score : Fin n → Bool → ℝ := fun _ b => if b = true then 1 else 0
  set δ : ℝ := Real.sqrt (2 * c / p)
  have hsub : {S : LabeledSample α β n |
        (empiricalMiscount h S : ℝ) / n + c +
          Real.sqrt (c ^ 2 + 2 * ((empiricalMiscount h S : ℝ) / n) * c) < p} ⊆
      (fun S i => f (S i)) ⁻¹' {b : Fin n → Bool |
        ∑ i, score i (b i) ≤ (1 - δ) * (n * p)} := fun S hS => by
    simp only [mem_ofPred_eq, mem_preimage, score, f, decide_eq_true_eq]
    rw [Finset.sum_boole]
    set q := (empiricalMiscount h S : ℝ) / n
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hlt_sqrt : Real.sqrt (c ^ 2 + 2 * q * c) < p - q - c := by
      linarith [show q + c + Real.sqrt (c ^ 2 + 2 * q * c) < p from hS]
    have hsq := (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hlt_sqrt)).1 hlt_sqrt
    have hδp : δ * p ≤ p - q :=
      (pow_le_pow_iff_left₀ (by positivity)
        (by linarith [Real.sqrt_nonneg (c ^ 2 + 2 * q * c)]) two_ne_zero).1 <| by
        have : (δ * p) ^ 2 = 2 * c * p := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
        nlinarith
    have hnq : ((Finset.univ.filter fun i => h (S i).1 ≠ (S i).2).card : ℝ) = n * q := by
      dsimp only [q, empiricalMiscount]
      field_simp
    nlinarith
  refine (measure_mono hsub).trans ?_
  have hfm : Measurable fun (S : Fin n → α × β) i => f (S i) :=
    measurable_pi_iff.2 fun i => hf.comp (measurable_pi_apply i)
  rw [← Measure.map_apply hfm (Set.toFinite _).measurableSet,
    Cslib.Probability.PMF.map_measurePi_eq_toMeasure_pi _ fun _ => hf.aemeasurable,
    PMF.toMeasure_apply_eq_toOuterMeasure,
    ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Real.exp_pos _).le]
  have hqt : (qPmf true).toReal = p := by
    rw [Measure.toPMF_apply, Measure.map_apply hf (measurableSet_singleton _), hft]
    rfl
  exact (Cslib.Probability.PMF.pi_sum_le_one_sub_mul (fun _ : Fin n => qPmf) score
    (fun _ b _ => by cases b <;> simp [score]) (μ := n * p) (δ := δ)
    (by simp [score, hqt]) (Real.sqrt_nonneg _)).trans_eq <| by
      congr 2
      rw [Real.sq_sqrt (by positivity)]
      field_simp [show p ≠ 0 from hppos.ne']

end SingleHypothesis

/-! ### Generic hold-out slicing and compression union bound on `Measure.pi` -/

section Holdout

variable [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β]

/-- Index-wise `g S (S i).1 ≠ (S i).2` count outside `J` is measurable in `S` when `g` has a
jointly measurable misclassification set. -/
private theorem measurable_heldOutMiscount {m : ℕ} (J : Finset (Fin m))
    {g : LabeledSample α β m → α → β}
    (hgm : MeasurableSet {q : (LabeledSample α β m × α) × β | Function.uncurry g q.1 ≠ q.2}) :
    Measurable fun S : LabeledSample α β m => (heldOutMiscount J (g S) S : ℝ) := by
  have heq : (fun S : LabeledSample α β m => (heldOutMiscount J (g S) S : ℝ)) =
      fun S => ∑ i ∈ Jᶜ, if g S (S i).1 ≠ (S i).2 then (1 : ℝ) else 0 := by
    simp only [heldOutMiscount, ← Finset.sum_boole]
  rw [heq]
  exact Finset.measurable_sum _ fun i _ =>
    Measurable.ite (hgm.preimage (f := fun S : LabeledSample α β m => ((S, (S i).1), (S i).2))
      (by fun_prop)) measurable_const measurable_const

/-- Shared compression union-and-holdout bound: if `P : ℝ → ℝ → Prop` is jointly measurable and
for every fixed hypothesis `h` with measurable misclassification set and every held-out sample size
`n ≥ m - k`, the probability of `P (empiricalError h w) (error D h).toReal` on `Fin n` i.i.d.
examples is at most `bound`, then on `Fin m` i.i.d. examples
`P (heldOutError (κ.keptSet S) (κ.learner S) S) (error D (κ.learner S)).toReal` has probability at
most `(m + 1) ^ k * bound`. -/
private theorem measure_pi_compression_holdout_le (D : Measure (α × β)) [IsProbabilityMeasure D]
    {k m : ℕ} (κ : GeneralCompressionScheme α β k) (hκ : MeasurableReconstruction κ.reconstruct)
    (P : ℝ → ℝ → Prop) (hP : MeasurableSet {q : ℝ × ℝ | P q.1 q.2}) (bound : ℝ≥0∞)
    (hsingle : ∀ {n : ℕ}, m - k ≤ n → ∀ h : α → β, MeasurableSet {p : α × β | h p.1 ≠ p.2} →
      Measure.pi (fun _ : Fin n => D)
        {w | P ((empiricalMiscount h w : ℝ) / n) (error D h).toReal} ≤ bound) :
    Measure.pi (fun _ : Fin m => D)
        {S | P (heldOutError (κ.keptSet S) (κ.learner S) S) (error D (κ.learner S)).toReal} ≤
      ((m + 1) ^ k : ℕ) * bound := by
  classical
  let g (ι : Σ j : Fin (k + 1), Fin j → Fin m) (S : LabeledSample α β m) : α → β :=
    κ.reconstruct (List.ofFn (S ∘ ι.2))
  let B (ι : Σ j : Fin (k + 1), Fin j → Fin m) : Set (LabeledSample α β m) :=
    {S | P (heldOutError (Finset.univ.image ι.2) (g ι S) S) (error D (g ι S)).toReal}
  have hsub : {S : LabeledSample α β m |
        P (heldOutError (κ.keptSet S) (κ.learner S) S) (error D (κ.learner S)).toReal} ⊆
      ⋃ ι, B ι := by
    intro S hS
    let ι : Σ j : Fin (k + 1), Fin j → Fin m :=
      ⟨⟨(κ.compress S).length, Nat.lt_succ_of_le (κ.length_compress_le S)⟩, (κ.compress S).get⟩
    have hg_eq : g ι S = κ.learner S := by
      simp only [g, ι, GeneralCompressionScheme.learner, ← List.map_ofFn, List.ofFn_get]
    have hset_eq : Finset.univ.image ι.2 = κ.keptSet S := by
      ext a
      simp only [ι, GeneralCompressionScheme.keptSet, Finset.mem_image, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_iff_get]
    exact Set.mem_iUnion.2 ⟨ι, by simpa only [B, mem_ofPred_eq, hg_eq, hset_eq] using hS⟩
  refine (measure_mono hsub).trans
    (SampleCompressionScheme.measure_iUnion_indexLists_le _ B fun ι => ?_)
  set J : Finset (Fin m) := Finset.univ.image ι.2
  have hgm := SampleCompressionScheme.measurableSet_uncurry_reconstruct_ofFn hκ ι.2
  have hT : MeasurableSet (B ι) := hP.preimage <|
    ((measurable_heldOutMiscount J hgm).div_const (Jᶜ.card : ℝ)).prodMk
      (measurable_error_of_uncurry D hgm).ennreal_toReal
  refine measure_pi_le_of_dependsOn_holdout D J
    (SampleCompressionScheme.dependsOn_reconstruct_ofFn κ.reconstruct ι.2) hgm hT bound
    fun h hh eqv => ⟨{w | P ((empiricalMiscount h w : ℝ) / (m - J.card : ℕ)) (error D h).toReal},
      fun S hS hgS => ?_,
      hsingle (Nat.sub_le_sub_left (SampleCompressionScheme.card_image_le_of_fin_succ ι) m) h hh⟩
  have hcard : Jᶜ.card = m - J.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hcnt : heldOutMiscount J h S = empiricalMiscount h (fun j => S (eqv j).val) := by
    rw [heldOutMiscount, empiricalMiscount, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_coe_sort Jᶜ]
    convert (Fintype.sum_equiv
      (eqv.trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl.symm))
      (fun j => if h (S (eqv j).val).1 ≠ (S (eqv j).val).2 then (1 : ℕ) else 0)
      (fun i => if h (S i.val).1 ≠ (S i.val).2 then 1 else 0) fun _ => rfl).symm
  change P (heldOutError J (g ι S) S) (error D (g ι S)).toReal at hS
  rw [show g ι S = h from hgS] at hS
  simpa only [mem_ofPred_eq, heldOutError, hcard, hcnt] using hS

end Holdout

namespace GeneralCompressionScheme

variable [MeasurableSpace α] [MeasurableSpace β] [DecidableEq β] {k : ℕ}

/-! ### Agnostic Hoeffding compression bound -/

/-- **Two-sided Hoeffding tail for agnostic sample compression schemes**
[LittlestoneWarmuth1986; FloydWarmuth1995] (locators unverified). For any distribution `D` on
`α × β` (no realizability assumption) and any `ε ≥ 0`, on `m` i.i.d. examples the empirical error
on the held-out complement differs from `error D (κ.learner S)` by at least `ε` with probability at
most `(m + 1) ^ k * 2 exp (-2 (m - k) ε²)`. -/
theorem measure_pi_abs_sub_heldOutError_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Measure.pi (fun _ : Fin m => D)
        {S | ε ≤ |heldOutError (κ.keptSet S) (κ.learner S) S -
            (error D (κ.learner S)).toReal|} ≤
      ((m + 1) ^ k : ℕ) * ENNReal.ofReal (2 * Real.exp (-2 * (m - k : ℕ) * ε ^ 2)) :=
  measure_pi_compression_holdout_le D κ hκ (fun q p => ε ≤ |q - p|)
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))) _
    fun {n} hn h hh =>
      (measure_pi_le_abs_empiricalMiscount_div_sub_error D hh n hε).trans <|
        ENNReal.ofReal_le_ofReal <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <| by
          have : ((m - k : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
          nlinarith [sq_nonneg ε]) two_pos.le

private theorem pow_add_one_mul_exp_neg_le (m k : ℕ) {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    (((m + 1) ^ k : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal (a * Real.exp (-(k * Real.log (m + 1) + Real.log (a / δ)))) ≤
      ENNReal.ofReal δ := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast
  rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log (by positivity : (0 : ℝ) < (m : ℝ) + 1), Real.exp_log (div_pos ha hδ)]
  field_simp

private theorem complexity_num_nonneg (m k : ℕ) {a δ : ℝ} (hδ : 0 < δ) (hδa : δ ≤ a) :
    0 ≤ k * Real.log ((m : ℝ) + 1) + Real.log (a / δ) :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by linarith)))
    (Real.log_nonneg ((one_le_div hδ).2 hδa))

/-- **`δ`-parameterized two-sided Hoeffding bound for agnostic sample compression**: for `k < m`
and `0 < δ`, with probability at least `1 - δ` over `S ~ D ^ m`, the held-out empirical error and
true error of `κ.learner S` differ by less than `√((k log (m + 1) + log (2 / δ)) / (2 (m - k)))`. -/
theorem measure_pi_hoeffding_gt_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (hkm : k < m) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D)
        {S | Real.sqrt ((k * Real.log (m + 1) + Real.log (2 / δ)) / (2 * (m - k : ℕ))) ≤
          |heldOutError (κ.keptSet S) (κ.learner S) S - (error D (κ.learner S)).toReal|} ≤
      ENNReal.ofReal δ := by
  rcases le_or_gt 2 δ with hδ2 | hδ2
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (by linarith))
  have hmk : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.2 (by omega)
  refine (κ.measure_pi_abs_sub_heldOutError_le hκ D m (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sq_sqrt (div_nonneg (complexity_num_nonneg m k hδ hδ2.le) (by positivity)),
    show -2 * ((m - k : ℕ) : ℝ) * ((k * Real.log (m + 1) + Real.log (2 / δ)) /
      (2 * (m - k : ℕ))) = -(k * Real.log (m + 1) + Real.log (2 / δ)) by field_simp]
  exact pow_add_one_mul_exp_neg_le m k two_pos hδ

/-! ### Agnostic multiplicative-Chernoff / Bernstein fast-rate bound -/

/-- **Raw Bernstein/Chernoff tail for agnostic sample compression**: for `k < m` and `c ≥ 0`,
`error D (κ.learner S) > q + c + √(c² + 2 q c)` (where `q = heldOutError (κ.keptSet S)
(κ.learner S) S`) with probability at most `(m + 1) ^ k * exp (-(m - k) * c)`. -/
theorem measure_pi_bernstein_tail_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (hkm : k < m) {c : ℝ} (hc : 0 ≤ c) :
    Measure.pi (fun _ : Fin m => D)
        {S | heldOutError (κ.keptSet S) (κ.learner S) S + c +
            Real.sqrt (c ^ 2 + 2 * heldOutError (κ.keptSet S) (κ.learner S) S * c) <
          (error D (κ.learner S)).toReal} ≤
      ((m + 1) ^ k : ℕ) * ENNReal.ofReal (Real.exp (-((m - k : ℕ) * c))) :=
  measure_pi_compression_holdout_le D κ hκ
    (fun q p => q + c + Real.sqrt (c ^ 2 + 2 * q * c) < p)
    (measurableSet_lt
      ((measurable_fst.add measurable_const).add
        ((measurable_const.add ((measurable_const.mul measurable_fst).mul measurable_const)).sqrt))
      measurable_snd) _
    fun {n} hn h hh =>
      (measure_pi_bernstein_single_le D hh (by omega) hc).trans <|
        ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.2 <| by
          have : ((m - k : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
          nlinarith

/-- **Sharp quadratic agnostic sample compression bound** [ShalevShwartzBenDavid2014, Theorem 30.2]
(locator unverified; tighter constants). For `k < m`, `0 < δ`, and
`c = (k log (m + 1) + log (1 / δ)) / (m - k)`, with probability at least `1 - δ` over `S ~ D ^ m`,
`(error D (κ.learner S)).toReal ≤ q + c + √(c² + 2 q c)`, where `q` is the held-out error on
`(κ.keptSet S)ᶜ`. -/
theorem measure_pi_bernstein_gt_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (hkm : k < m) {δ : ℝ} (hδ : 0 < δ) :
    let c := (k * Real.log (m + 1) + Real.log (1 / δ)) / (m - k : ℕ)
    Measure.pi (fun _ : Fin m => D)
        {S | heldOutError (κ.keptSet S) (κ.learner S) S + c +
            Real.sqrt (c ^ 2 + 2 * heldOutError (κ.keptSet S) (κ.learner S) S * c) <
          (error D (κ.learner S)).toReal} ≤
      ENNReal.ofReal δ := by
  intro c
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 hδ1)
  have hmk : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.2 (by omega)
  refine (κ.measure_pi_bernstein_tail_le hκ D hkm
    (div_nonneg (complexity_num_nonneg m k hδ hδ1.le) hmk.le)).trans ?_
  rw [show ((m - k : ℕ) : ℝ) * c = k * Real.log (m + 1) + Real.log (1 / δ) by
    dsimp only [c]
    field_simp, ← one_mul (Real.exp _)]
  exact pow_add_one_mul_exp_neg_le m k one_pos hδ

/-- **Relaxed additive fast-rate bound for agnostic sample compression**
[ShalevShwartzBenDavid2014, Theorem 30.2] (locator unverified): for `k < m`, `0 < δ`, and
`c = (k log (m + 1) + log (1 / δ)) / (m - k)`,
`(error D (κ.learner S)).toReal ≤ q + √(2 q c) + 2 c` with probability at least `1 - δ`.
The coefficients `(√2, 2)` improve on the textbook Bernstein constants `(2, 4)` (or `(√4, 4)`
with `m / 2`). -/
theorem measure_pi_fastRate_gt_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (hkm : k < m) {δ : ℝ} (hδ : 0 < δ) :
    let c := (k * Real.log (m + 1) + Real.log (1 / δ)) / (m - k : ℕ)
    Measure.pi (fun _ : Fin m => D)
        {S | heldOutError (κ.keptSet S) (κ.learner S) S +
            Real.sqrt (2 * heldOutError (κ.keptSet S) (κ.learner S) S * c) + 2 * c <
          (error D (κ.learner S)).toReal} ≤
      ENNReal.ofReal δ := by
  intro c
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 hδ1)
  have hc : 0 ≤ c := div_nonneg (complexity_num_nonneg m k hδ hδ1.le) (Nat.cast_nonneg _)
  refine (measure_mono fun S hS => ?_).trans (κ.measure_pi_bernstein_gt_le hκ D hkm hδ)
  have hq : 0 ≤ heldOutError (κ.keptSet S) (κ.learner S) S := heldOutError_nonneg _ _ _
  have hsqrt : Real.sqrt (c ^ 2 + 2 * heldOutError (κ.keptSet S) (κ.learner S) S * c) ≤
      c + Real.sqrt (2 * heldOutError (κ.keptSet S) (κ.learner S) S * c) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      have hsq := Real.sq_sqrt (show 0 ≤ 2 * heldOutError (κ.keptSet S) (κ.learner S) S * c by
        positivity)
      nlinarith [mul_nonneg hc
        (Real.sqrt_nonneg (2 * heldOutError (κ.keptSet S) (κ.learner S) S * c))]⟩
  simp only [mem_ofPred_eq] at hS ⊢
  linarith

omit [DecidableEq β] in
/-- **Zero held-out error corollary** [ShalevShwartzBenDavid2014, Corollary 30.3] (locator
unverified): the event where `κ.learner S` labels every held-out example correctly yet has true
error above `2 * (k log (m + 1) + log (1 / δ)) / (m - k)` has probability at most `δ`. -/
theorem measure_pi_zero_heldOut_gt_le (κ : GeneralCompressionScheme α β k)
    (hκ : MeasurableReconstruction κ.reconstruct) (D : Measure (α × β)) [IsProbabilityMeasure D]
    {m : ℕ} (hkm : k < m) {δ : ℝ} (hδ : 0 < δ) :
    Measure.pi (fun _ : Fin m => D)
        {S | (∀ i ∉ κ.keptSet S, κ.learner S (S i).1 = (S i).2) ∧
          2 * (k * Real.log (m + 1) + Real.log (1 / δ)) / (m - k : ℕ) <
            (error D (κ.learner S)).toReal} ≤
      ENNReal.ofReal δ := by
  classical
  refine (measure_mono fun S hS => ?_).trans (κ.measure_pi_fastRate_gt_le hκ D hkm hδ)
  have hq0 : heldOutError (κ.keptSet S) (κ.learner S) S = 0 :=
    (heldOutError_eq_zero_iff ((κ.card_keptSet_le S).trans_lt hkm) _ _).2 hS.1
  simpa only [mem_ofPred_eq, hq0, mul_zero, zero_mul, zero_div, Real.sqrt_zero, zero_add,
    mul_div_assoc'] using hS.2

end GeneralCompressionScheme

end Cslib.MachineLearning.PACLearning
