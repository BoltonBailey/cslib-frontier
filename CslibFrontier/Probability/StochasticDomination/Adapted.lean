/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.StochasticDomination.PoissonBinomial
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Process.Filtration
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Stochastic domination for adapted Bernoulli event counts

First-order stochastic domination between adapted event counts `adaptedCount A n` under a
general filtration `ℱ : Filtration ℕ m` (and specifically under `ProbabilityTheory.Kernel.traj` /
`ProbabilityTheory.Kernel.trajMeasure`, as well as finite-horizon sequential `PMF` processes) and
the Poisson-binomial distribution `Cslib.Probability.PMF.poissonBinomial` (or Mathlib's
`ProbabilityTheory.binomial` in the uniform-envelope case).

Both lower-envelope domination (`ps[t] ≤ P[A t | ℱ t]`, giving `adaptedCount ≥_st poissonBinomial`)
and upper-envelope domination (`P[A t | ℱ t] ≤ ps[t]`, giving `poissonBinomial ≥_st adaptedCount`)
are proved, together with active-before-target variants requiring the conditional probability
bound only on `{ω | adaptedCount A t ω < r}`.

## Main definitions

* `Cslib.Probability.adaptedCount`: cumulative number of events among `A 0, ..., A (n - 1)`.
* `Cslib.Probability.shiftFiltration`: filtration shifted forward by a starting index `a`.
* `Cslib.Probability.PMF.seqCount`: finite-horizon sequential `PMF` success counts along
  `Cslib.Probability.PMF.seqProcess`.

## Main results

* `Cslib.Probability.adaptedCount_stochasticallyDominates_poissonBinomial`,
  `Cslib.Probability.poissonBinomial_stochasticallyDominates_adaptedCount`: unconditional adapted
  domination over a general filtration.
* `Cslib.Probability.adaptedCount_min_stochasticallyDominates_poissonBinomial`,
  `Cslib.Probability.adaptedCount_real_Iio_le_binomial`: active-before-target (`count < r`)
  domination and uniform binomial tail bounds.
* `Cslib.Probability.traj_adaptedCount_stochasticallyDominates_poissonBinomial`,
  `Cslib.Probability.poissonBinomial_stochasticallyDominates_traj_adaptedCount`,
  `Cslib.Probability.trajMeasure_adaptedCount_stochasticallyDominates_poissonBinomial`,
  `Cslib.Probability.poissonBinomial_stochasticallyDominates_trajMeasure_adaptedCount`:
  lower- and upper-envelope specializations to `ProbabilityTheory.Kernel.traj` and
  `Kernel.trajMeasure`.
* `Cslib.Probability.PMF.seqCount_stochasticallyDominates_poissonBinomial`,
  `Cslib.Probability.PMF.seqCount_active_toReal_Iio_le`,
  `Cslib.Probability.PMF.seqCount_ge_le`,
  `Cslib.Probability.PMF.seqCount_le_le`: sequential finite-horizon `PMF` domination and
  Azuma–Hoeffding tail bounds.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal unitInterval

section AdaptedCount

/-- Number of events among `A 0, ..., A (n - 1)` occurring at outcome `ω`. -/
@[expose]
noncomputable def adaptedCount {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ t ∈ Finset.range n, (A t).indicator (fun _ => 1) ω

@[simp]
theorem adaptedCount_zero {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    adaptedCount A 0 ω = 0 := by
  simp [adaptedCount]

theorem adaptedCount_succ {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    adaptedCount A (n + 1) ω = adaptedCount A n ω + (A n).indicator (fun _ => 1) ω := by
  simp [adaptedCount, Finset.sum_range_succ]

theorem adaptedCount_le {Ω : Type*} (A : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    adaptedCount A n ω ≤ n :=
  (Finset.sum_le_sum (g := fun _ => 1) fun t _ => by
    by_cases h : ω ∈ A t <;> simp [h]).trans_eq (by simp)

theorem adaptedCount_mono {Ω : Type*} (A : ℕ → Set Ω) (ω : Ω) :
    Monotone fun n => adaptedCount A n ω :=
  fun _ _ hmn => Finset.sum_le_sum_of_subset (Finset.range_mono hmn)

theorem measurable_adaptedCount {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m) {A : ℕ → Set Ω} (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t))
    (n : ℕ) :
    Measurable[ℱ n] (adaptedCount A n) :=
  Finset.measurable_sum (Finset.range n) fun t ht =>
    (measurable_const.indicator (hA t)).mono (ℱ.mono (Finset.mem_range.mp ht)) le_rfl

theorem adapted_adaptedCount {Ω : Type*} [m : MeasurableSpace Ω]
    (ℱ : Filtration ℕ m) {A : ℕ → Set Ω} (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) :
    Adapted ℱ (adaptedCount A) :=
  fun n => measurable_adaptedCount ℱ hA n

end AdaptedCount

section FiltrationComparison

private theorem poissonBinomial_append_singleton_real_Ici_succ (qs : List I) (p : I) (r : ℕ) :
    (PMF.poissonBinomial (qs ++ [p])).toMeasure.real (Set.Ici (r + 1)) =
      (1 - (p : ℝ)) * (PMF.poissonBinomial qs).toMeasure.real (Set.Ici (r + 1)) +
        (p : ℝ) * (PMF.poissonBinomial qs).toMeasure.real (Set.Ici r) := by
  rw [PMF.poissonBinomial_perm (List.perm_append_singleton p qs),
    measureReal_def, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici,
    PMF.poissonBinomial_cons, PMF.toOuterMeasure_bind_apply, tsum_bool]
  simp only [PMF.coin_apply, ↓reduceIte, Bool.false_eq_true, PMF.toOuterMeasure_map_apply]
  have hpre : (fun k => k + 1) ⁻¹' Set.Ici (r + 1) = Set.Ici r := Set.ext fun _ => by simp
  rw [hpre, Set.preimage_id', ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici]
  ennreal_to_real
  rw [ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
    ← measureReal_def, ← measureReal_def, add_comm]

private theorem adaptedCount_succ_real_Ici_sub {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (k r : ℕ) (p : I) :
    (P.map (adaptedCount A (k + 1))).real (Set.Ici (r + 1)) -
        ((1 - (p : ℝ)) * (P.map (adaptedCount A k)).real (Set.Ici (r + 1)) +
          (p : ℝ) * (P.map (adaptedCount A k)).real (Set.Ici r)) =
      (∫ ω in {ω | adaptedCount A k ω = r}, P[(A k).indicator (fun _ => (1 : ℝ)) | ℱ k] ω ∂P) -
        (p : ℝ) * P.real {ω | adaptedCount A k ω = r} := by
  have hmap (n s : ℕ) :
      (P.map (adaptedCount A n)).real (Set.Ici s) = P.real {ω | s ≤ adaptedCount A n ω} := by
    rw [measureReal_def,
      Measure.map_apply ((measurable_adaptedCount ℱ hA n).mono (ℱ.le _) le_rfl) measurableSet_Ici,
      ← measureReal_def]
    rfl
  have hS_ℱ : MeasurableSet[ℱ k] {ω | adaptedCount A k ω = r} :=
    (measurable_adaptedCount ℱ hA k) (measurableSet_singleton r)
  have hS : MeasurableSet {ω | adaptedCount A k ω = r} := ℱ.le k _ hS_ℱ
  have hAk : MeasurableSet (A k) := ℱ.le (k + 1) _ (hA k)
  have hsplit : P.real {ω | r ≤ adaptedCount A k ω} =
      P.real {ω | r + 1 ≤ adaptedCount A k ω} + P.real {ω | adaptedCount A k ω = r} := by
    rw [← measureReal_union (Set.disjoint_left.2 fun _ h1 h2 => by grind) hS]
    exact congrArg P.real (Set.ext fun _ => by simp only [Set.mem_ofPred_eq, Set.mem_union]; omega)
  have hunion : {ω | r + 1 ≤ adaptedCount A (k + 1) ω} =
      {ω | r + 1 ≤ adaptedCount A k ω} ∪ ({ω | adaptedCount A k ω = r} ∩ A k) := Set.ext fun ω => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, adaptedCount_succ]
    by_cases hω : ω ∈ A k
    · simp only [hω, Set.indicator_of_mem, and_true]
      omega
    · simp [hω]
  have hstep : P.real {ω | r + 1 ≤ adaptedCount A (k + 1) ω} =
      P.real {ω | r + 1 ≤ adaptedCount A k ω} +
        ∫ ω in {ω | adaptedCount A k ω = r}, P[(A k).indicator (fun _ => (1 : ℝ)) | ℱ k] ω ∂P := by
    rw [hunion, measureReal_union (Set.disjoint_left.2 fun _ h1 h2 => by grind) (hS.inter hAk),
      setIntegral_condExp (ℱ.le k) ((integrable_const (1 : ℝ)).indicator hAk) hS_ℱ,
      show (fun _ : Ω => (1 : ℝ)) = 1 from rfl, integral_indicator_one hAk]
    simp only [measureReal_def, Measure.restrict_apply hAk, Set.inter_comm]
  rw [hmap, hmap, hmap, hstep, hsplit]
  ring

private theorem map_adaptedCount_zero {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (A : ℕ → Set Ω) :
    P.map (adaptedCount A 0) = (PMF.poissonBinomial []).toMeasure := by
  rw [show adaptedCount A 0 = fun _ => 0 from funext (adaptedCount_zero A),
    Measure.map_const, measure_univ, one_smul, PMF.poissonBinomial_nil, PMF.toMeasure_pure]

/-- **Adapted Poisson-binomial domination (lower envelope)**: if `A t` is `ℱ (t + 1)`-measurable
and `P[A t | ℱ t] ≥ ps[t]` a.e. for all `t < ps.length`, then the law of `adaptedCount A ps.length`
stochastically dominates `PMF.poissonBinomial ps`. -/
theorem adaptedCount_stochasticallyDominates_poissonBinomial {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length),
      (fun _ => (ps[t] : ℝ)) ≤ᵐ[P] P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t]) :
    StochasticallyDominates (P.map (adaptedCount A ps.length))
      (PMF.poissonBinomial ps).toMeasure := by
  induction ps using List.reverseRecOn with
  | nil => rw [List.length_nil, map_adaptedCount_zero]
  | append_singleton qs p ih =>
    have hdom := ih fun t ht => by
      have h := hp t (by simp [Nat.lt_succ_of_lt ht])
      simp only [List.getElem_append_left ht] at h
      exact h
    rw [List.length_append, List.length_singleton, stochasticallyDominates_nat_iff_Ici]
    rintro (_ | r)
    · simp
    · have hce : (p : ℝ) * P.real {ω | adaptedCount A qs.length ω = r} ≤
          ∫ ω in {ω | adaptedCount A qs.length ω = r},
            P[(A qs.length).indicator (fun _ => (1 : ℝ)) | ℱ qs.length] ω ∂P := by
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using
          setIntegral_mono_ae (integrable_const (p : ℝ)).integrableOn
            (integrable_condExp (μ := P)).integrableOn (by simpa using hp qs.length (by simp))
      have hreal : (PMF.poissonBinomial (qs ++ [p])).toMeasure.real (Set.Ici (r + 1)) ≤
          (P.map (adaptedCount A (qs.length + 1))).real (Set.Ici (r + 1)) := by
        rw [poissonBinomial_append_singleton_real_Ici_succ]
        nlinarith [adaptedCount_succ_real_Ici_sub (P := P) ℱ hA qs.length r p,
          hdom.real_Ici_le (r + 1), hdom.real_Ici_le r, p.property.1, p.property.2]
      ennreal_to_real using hreal

/-- **Adapted Poisson-binomial domination (upper envelope)**: if `A t` is `ℱ (t + 1)`-measurable
and `P[A t | ℱ t] ≤ ps[t]` a.e. for all `t < ps.length`, then `PMF.poissonBinomial ps`
stochastically dominates the law of `adaptedCount A ps.length`. -/
theorem poissonBinomial_stochasticallyDominates_adaptedCount {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length),
      P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t] ≤ᵐ[P] fun _ => (ps[t] : ℝ)) :
    StochasticallyDominates (PMF.poissonBinomial ps).toMeasure
      (P.map (adaptedCount A ps.length)) := by
  induction ps using List.reverseRecOn with
  | nil => rw [List.length_nil, map_adaptedCount_zero]
  | append_singleton qs p ih =>
    have hdom := ih fun t ht => by
      have h := hp t (by simp [Nat.lt_succ_of_lt ht])
      simp only [List.getElem_append_left ht] at h
      exact h
    rw [List.length_append, List.length_singleton, stochasticallyDominates_nat_iff_Ici]
    rintro (_ | r)
    · simp
    · have hce : (∫ ω in {ω | adaptedCount A qs.length ω = r},
            P[(A qs.length).indicator (fun _ => (1 : ℝ)) | ℱ qs.length] ω ∂P) ≤
          (p : ℝ) * P.real {ω | adaptedCount A qs.length ω = r} := by
        simpa [setIntegral_const, smul_eq_mul, mul_comm] using
          setIntegral_mono_ae (integrable_condExp (μ := P)).integrableOn
            (integrable_const (p : ℝ)).integrableOn (by simpa using hp qs.length (by simp))
      have hreal : (P.map (adaptedCount A (qs.length + 1))).real (Set.Ici (r + 1)) ≤
          (PMF.poissonBinomial (qs ++ [p])).toMeasure.real (Set.Ici (r + 1)) := by
        rw [poissonBinomial_append_singleton_real_Ici_succ]
        nlinarith [adaptedCount_succ_real_Ici_sub (P := P) ℱ hA qs.length r p,
          hdom.real_Ici_le (r + 1), hdom.real_Ici_le r, p.property.1, p.property.2]
      ennreal_to_real using hreal

/-- If `adaptedCount A n ω < r` and `B t` agrees with `A t` at `ω` for every `t < n` where
`adaptedCount A t ω < r`, then `adaptedCount B n ω = adaptedCount A n ω`. -/
theorem adaptedCount_congr_of_lt {Ω : Type*} {A B : ℕ → Set Ω} {r n : ℕ} {ω : Ω}
    (hlt : adaptedCount A n ω < r)
    (hiff : ∀ t < n, adaptedCount A t ω < r → (ω ∈ B t ↔ ω ∈ A t)) :
    adaptedCount B n ω = adaptedCount A n ω := by
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  have ht_lt : adaptedCount A t ω < r := (adaptedCount_mono A ω ht.le).trans_lt hlt
  by_cases hmem : ω ∈ A t <;> simp [hiff t ht ht_lt, hmem]

private theorem adaptedCount_min_eq {Ω : Type*} {A B : ℕ → Set Ω} {r : ℕ} {ω : Ω}
    (hiff : ∀ t, adaptedCount A t ω < r → (ω ∈ B t ↔ ω ∈ A t)) (n : ℕ) :
    min (adaptedCount A n ω) r = min (adaptedCount B n ω) r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [adaptedCount_succ, adaptedCount_succ]
    by_cases hlt : adaptedCount A n ω < r
    · have hmem : ω ∈ B n ↔ ω ∈ A n := hiff n hlt
      by_cases ha : ω ∈ A n <;> simp [hmem, ha] <;> omega
    · omega

/-- Extending an `ℱ (t + 1)`-measurable event `E` by `Sᶜ` (`S` `ℱ t`-measurable) lifts an
a.e. conditional lower bound `p ≤ P[E | ℱ t]` on `P.restrict S` to all of `P`. -/
theorem ae_le_condExp_union_compl {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {t : ℕ}
    {E S : Set Ω} (hE : MeasurableSet[ℱ (t + 1)] E) (hS_ℱ : MeasurableSet[ℱ t] S) {p : I}
    (hp : (fun _ => (p : ℝ)) ≤ᵐ[P.restrict S] P[E.indicator (fun _ => (1 : ℝ)) | ℱ t]) :
    (fun _ => (p : ℝ)) ≤ᵐ[P] P[(E ∪ Sᶜ).indicator (fun _ => (1 : ℝ)) | ℱ t] := by
  have hS : MeasurableSet S := ℱ.le t _ hS_ℱ
  have hind_eq : (E ∪ Sᶜ).indicator (fun _ => (1 : ℝ)) =
      S.indicator (E.indicator (fun _ => 1)) + Sᶜ.indicator (fun _ => 1) := by
    ext ω
    by_cases hωS : ω ∈ S <;> by_cases hωE : ω ∈ E <;> simp [hωS, hωE]
  have hI_int : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    (integrable_const 1).indicator (ℱ.le (t + 1) _ hE)
  have hce : P[(E ∪ Sᶜ).indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[P]
      S.indicator (P[E.indicator (fun _ => (1 : ℝ)) | ℱ t]) + Sᶜ.indicator (fun _ => 1) := by
    rw [hind_eq]
    refine (condExp_add (hI_int.indicator hS)
      ((integrable_const 1).indicator hS.compl) (ℱ t)).trans ?_
    simpa only [condExp_const (ℱ.le t) (1 : ℝ)] using
      (condExp_indicator hI_int hS_ℱ).add (condExp_indicator (integrable_const (1 : ℝ)) hS_ℱ.compl)
  filter_upwards [hce, (ae_restrict_iff' hS).mp hp] with ω hω hSω
  rw [hω]
  by_cases hmem : ω ∈ S
  · simp [hmem, hSω hmem]
  · simp [hmem, p.property.2]

private theorem map_min_adaptedCount_eq {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    (ℱ : Filtration ℕ m) {A B : ℕ → Set Ω} (hB : ∀ t, MeasurableSet[ℱ (t + 1)] (B t))
    (n r : ℕ) (heq : ∀ ω, min (adaptedCount A n ω) r = min (adaptedCount B n ω) r) :
    (P.map (adaptedCount B n)).map (fun k => min k r) =
      P.map (fun ω => min (adaptedCount A n ω) r) := by
  rw [Measure.map_map measurable_from_top ((measurable_adaptedCount ℱ hB n).mono (ℱ.le _) le_rfl)]
  exact congrArg (P.map ·) (funext fun ω => (heq ω).symm)

/-- **Active-before-target adapted domination (lower envelope)**: if `P[A t | ℱ t] ≥ ps[t]`
holds a.e. on the active event `{ω | adaptedCount A t ω < r}`, then the capped count
`min (adaptedCount A ps.length) r` dominates `min · r` of `PMF.poissonBinomial ps`. -/
theorem adaptedCount_min_stochasticallyDominates_poissonBinomial {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (ps : List I) (r : ℕ)
    (hp : ∀ t (ht : t < ps.length),
      (fun _ => (ps[t] : ℝ)) ≤ᵐ[P.restrict {ω | adaptedCount A t ω < r}]
        P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t]) :
    StochasticallyDominates (P.map fun ω => min (adaptedCount A ps.length ω) r)
      ((PMF.poissonBinomial ps).map fun k => min k r).toMeasure := by
  let A' : ℕ → Set Ω := fun t => A t ∪ ({ω | adaptedCount A t ω < r})ᶜ
  have hA' : ∀ t, MeasurableSet[ℱ (t + 1)] (A' t) := fun t =>
    (hA t).union ((measurable_adaptedCount ℱ hA t).mono (ℱ.mono t.le_succ) le_rfl
      measurableSet_Iio).compl
  have hmap := (adaptedCount_stochasticallyDominates_poissonBinomial ℱ hA' ps fun t ht =>
    ae_le_condExp_union_compl ℱ (hA t) ((measurable_adaptedCount ℱ hA t) measurableSet_Iio)
      (hp t ht)).map measurable_from_top fun _ _ h => min_le_min_right r h
  rwa [map_min_adaptedCount_eq (A := A) ℱ hA' ps.length r
      (fun _ => adaptedCount_min_eq (fun _ ht => by simp [A', ht]) ps.length),
    PMF.toMeasure_map _ _ measurable_from_top] at hmap

/-- **Active-before-target binomial tail bound**: if `P[A t | ℱ t] ≥ p` a.e. on
`{adaptedCount A t < r}` for every `t < n`, then
`P.real {ω | adaptedCount A n ω < r} ≤ (binomial n p).real (Set.Iio r)`. -/
theorem adaptedCount_real_Iio_le_binomial {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (n r : ℕ) (p : I)
    (hp : ∀ t, t < n →
      (fun _ => (p : ℝ)) ≤ᵐ[P.restrict {ω | adaptedCount A t ω < r}]
        P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t]) :
    P.real {ω | adaptedCount A n ω < r} ≤ (ProbabilityTheory.binomial n p).real (Set.Iio r) := by
  have hdom := adaptedCount_min_stochasticallyDominates_poissonBinomial ℱ hA (List.replicate n p) r
    fun t ht => by simpa using hp t (by simpa using ht)
  rw [List.length_replicate] at hdom
  have hm_min : Measurable (fun ω => min (adaptedCount A n ω) r) :=
    (measurable_from_top : Measurable fun k => min k r).comp
      ((measurable_adaptedCount ℱ hA n).mono (ℱ.le _) le_rfl)
  have hpre : (fun k => min k r) ⁻¹' Set.Iio r = Set.Iio r := Set.ext fun _ => by simp [min_lt_iff]
  have hpre' : (fun ω => min (adaptedCount A n ω) r) ⁻¹' Set.Iio r =
      {ω | adaptedCount A n ω < r} := Set.ext fun _ => by simp [min_lt_iff]
  have hle := hdom.le_real_Iio r
  rw [measureReal_def, Measure.map_apply hm_min measurableSet_Iio, hpre',
    ← PMF.toMeasure_map (fun k => min k r) _ measurable_from_top, measureReal_def,
    Measure.map_apply measurable_from_top measurableSet_Iio, hpre,
    PMF.toMeasure_poissonBinomial_replicate, ← measureReal_def, ← measureReal_def] at hle
  exact hle

/-- **Active-before-target adapted domination (upper envelope)**: if `P[A t | ℱ t] ≤ ps[t]` a.e.
on `{ω | adaptedCount A t ω < r}`, then `min · r` of `PMF.poissonBinomial ps` stochastically
dominates `min (adaptedCount A ps.length) r`. -/
theorem poissonBinomial_stochasticallyDominates_adaptedCount_min {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m) {A : ℕ → Set Ω}
    (hA : ∀ t, MeasurableSet[ℱ (t + 1)] (A t)) (ps : List I) (r : ℕ)
    (hp : ∀ t (ht : t < ps.length),
      P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t] ≤ᵐ[P.restrict {ω | adaptedCount A t ω < r}]
        fun _ => (ps[t] : ℝ)) :
    StochasticallyDominates ((PMF.poissonBinomial ps).map fun k => min k r).toMeasure
      (P.map fun ω => min (adaptedCount A ps.length ω) r) := by
  let A'' : ℕ → Set Ω := fun t => A t ∩ {ω | adaptedCount A t ω < r}
  have hA'' : ∀ t, MeasurableSet[ℱ (t + 1)] (A'' t) := fun t =>
    (hA t).inter ((measurable_adaptedCount ℱ hA t).mono (ℱ.mono t.le_succ) le_rfl measurableSet_Iio)
  have hp'' : ∀ t (ht : t < ps.length),
      P[(A'' t).indicator (fun _ => (1 : ℝ)) | ℱ t] ≤ᵐ[P] fun _ => (ps[t] : ℝ) := by
    intro t ht
    let S : Set Ω := {ω | adaptedCount A t ω < r}
    have hSm_ℱ : MeasurableSet[ℱ t] S := (measurable_adaptedCount ℱ hA t) measurableSet_Iio
    have hce : P[(A'' t).indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[P]
        S.indicator (P[(A t).indicator (fun _ => (1 : ℝ)) | ℱ t]) := by
      rw [show (A'' t).indicator (fun _ => (1 : ℝ)) =
            S.indicator ((A t).indicator (fun _ => 1)) from
          funext fun ω => by
            by_cases hS : ω ∈ S <;> by_cases hAt : ω ∈ A t <;> simp [A'', S, hS, hAt]]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator (ℱ.le (t + 1) _ (hA t)))
        hSm_ℱ
    filter_upwards [hce, (ae_restrict_iff' (ℱ.le t _ hSm_ℱ)).mp (hp t ht)] with ω hω hSω
    rw [hω]
    by_cases hmem : ω ∈ S
    · simpa [hmem] using hSω hmem
    · simp [hmem, (ps[t]).property.1]
  have hmap := (poissonBinomial_stochasticallyDominates_adaptedCount ℱ hA'' ps hp'').map
    measurable_from_top fun _ _ h => min_le_min_right r h
  rwa [map_min_adaptedCount_eq (A := A) ℱ hA'' ps.length r
      (fun _ => adaptedCount_min_eq (fun _ ht => by simp [A'', ht]) ps.length),
    PMF.toMeasure_map _ _ measurable_from_top] at hmap

end FiltrationComparison

section KernelTraj

/-- Shift a `ℕ`-indexed filtration forward by `a` steps. -/
@[expose]
def shiftFiltration {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℕ m) (a : ℕ) :
    Filtration ℕ m where
  seq t := ℱ (a + t)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij a)
  le' t := ℱ.le (a + t)

@[simp]
theorem shiftFiltration_apply {Ω : Type*} [m : MeasurableSpace Ω] (ℱ : Filtration ℕ m)
    (a t : ℕ) :
    shiftFiltration ℱ a t = ℱ (a + t) :=
  rfl

/-- Conditional expectation of a measurable event indicator under `Kernel.traj κ a x₀` at time
`b ≥ a` equals the `Kernel.traj κ b` real probability at `Preorder.frestrictLe b x`. -/
theorem traj_condExp_indicator_eq
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a b : ℕ} (hab : a ≤ b) (x₀ : Π i : Finset.Iic a, X i)
    {E : Set (Π n, X n)} (hE : MeasurableSet E) :
    (Kernel.traj κ a x₀)[E.indicator (fun _ => (1 : ℝ)) | Filtration.piLE b] =ᵐ[
        Kernel.traj κ a x₀]
      fun x => (Kernel.traj κ b (Preorder.frestrictLe b x)).real E :=
  (Kernel.condExp_traj hab (f := E.indicator (1 : (Π n, X n) → ℝ))
      ((integrable_const (1 : ℝ)).indicator hE)).mono fun _ hx => by
    dsimp only at hx ⊢
    rwa [integral_indicator_one hE] at hx

private theorem hA_shiftFiltration {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    {a : ℕ} {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (a + t + 1)] (A t)) :
    ∀ t, MeasurableSet[shiftFiltration Filtration.piLE a (t + 1)] (A t) := fun t => by
  change MeasurableSet[Filtration.piLE (a + (t + 1))] (A t)
  rw [← add_assoc]
  exact hA t

/-- Specialization of `adaptedCount_stochasticallyDominates_poissonBinomial` to Ionescu-Tulcea
trajectories `ProbabilityTheory.Kernel.traj κ a x₀`. -/
theorem traj_adaptedCount_stochasticallyDominates_poissonBinomial
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i)
    {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (a + t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length), ∀ᵐ x ∂Kernel.traj κ a x₀,
      (ps[t] : ℝ) ≤ (Kernel.traj κ (a + t) (Preorder.frestrictLe (a + t) x)).real (A t)) :
    StochasticallyDominates ((Kernel.traj κ a x₀).map (adaptedCount A ps.length))
      (PMF.poissonBinomial ps).toMeasure := by
  refine adaptedCount_stochasticallyDominates_poissonBinomial
    (shiftFiltration Filtration.piLE a) (hA_shiftFiltration hA) ps ?_
  intro t ht
  have hce := traj_condExp_indicator_eq κ (Nat.le_add_right a t) x₀
    (Filtration.piLE.le (a + t + 1) _ (hA t))
  filter_upwards [hce, hp t ht] with x hx hpx
  exact hpx.trans_eq hx.symm

/-- Upper-envelope specialization of `poissonBinomial_stochasticallyDominates_adaptedCount` to
`ProbabilityTheory.Kernel.traj κ a x₀`. -/
theorem poissonBinomial_stochasticallyDominates_traj_adaptedCount
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {a : ℕ} (x₀ : Π i : Finset.Iic a, X i)
    {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (a + t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length), ∀ᵐ x ∂Kernel.traj κ a x₀,
      (Kernel.traj κ (a + t) (Preorder.frestrictLe (a + t) x)).real (A t) ≤ (ps[t] : ℝ)) :
    StochasticallyDominates (PMF.poissonBinomial ps).toMeasure
      ((Kernel.traj κ a x₀).map (adaptedCount A ps.length)) := by
  refine poissonBinomial_stochasticallyDominates_adaptedCount
    (shiftFiltration Filtration.piLE a) (hA_shiftFiltration hA) ps ?_
  intro t ht
  have hce := traj_condExp_indicator_eq κ (Nat.le_add_right a t) x₀
    (Filtration.piLE.le (a + t + 1) _ (hA t))
  filter_upwards [hce, hp t ht] with x hx hpx
  exact hx.trans_le hpx

private theorem measurable_traj_real {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (t + 1)] (A t)) (t : ℕ) :
    Measurable fun x => (Kernel.traj κ t (Preorder.frestrictLe t x)).real (A t) :=
  ENNReal.measurable_toReal.comp
    ((Kernel.measurable_coe _ (Filtration.piLE.le (t + 1) _ (hA t))).comp
      (Preorder.measurable_frestrictLe t))

private noncomputable abbrev trajInitMeasure {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) : Measure (Π i : Finset.Iic 0, X i) :=
  μ₀.map (MeasurableEquiv.piUnique fun i : Finset.Iic 0 => X i).symm

private instance trajInitMeasure_isProbability {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀] :
    IsProbabilityMeasure (trajInitMeasure μ₀) :=
  ⟨by
    rw [trajInitMeasure, Measure.map_apply (MeasurableEquiv.measurable _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private theorem trajMeasure_ae_traj {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) {Q : (t : ℕ) → t < n → (Π n, X n) → Prop}
    (hQm : ∀ t (ht : t < n), MeasurableSet {x | ¬ Q t ht x})
    (hq : ∀ t (ht : t < n), ∀ᵐ x ∂Kernel.trajMeasure μ₀ κ, Q t ht x) :
    ∀ᵐ x₀ ∂trajInitMeasure μ₀,
      ∀ t (ht : t < n), ∀ᵐ x ∂Kernel.traj κ 0 x₀, Q t ht x := by
  rw [ae_all_iff]
  intro t
  rw [ae_all_iff]
  intro ht
  have hzero : (Kernel.trajMeasure μ₀ κ) {x | ¬ Q t ht x} = 0 := ae_iff.mp (hq t ht)
  change ((Kernel.traj κ 0) ∘ₘ trajInitMeasure μ₀) {x | ¬ Q t ht x} = 0 at hzero
  rw [Measure.bind_apply (hQm t ht) (Kernel.traj κ 0).measurable.aemeasurable,
    lintegral_eq_zero_iff (Kernel.measurable_coe (Kernel.traj κ 0) (hQm t ht))] at hzero
  filter_upwards [hzero] with x₀ hx₀
  exact ae_iff.mpr hx₀

private theorem trajMeasure_map_apply {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0))
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] {f : (Π n, X n) → ℕ} (hf : Measurable f)
    {U : Set ℕ} (hU : MeasurableSet U) :
    ((Kernel.trajMeasure μ₀ κ).map f) U =
      ∫⁻ x₀, ((Kernel.traj κ 0 x₀).map f) U ∂trajInitMeasure μ₀ := by
  rw [Measure.map_apply hf hU]
  have hbind : (Kernel.trajMeasure μ₀ κ) (f ⁻¹' U) =
      ∫⁻ x₀, (Kernel.traj κ 0 x₀) (f ⁻¹' U) ∂trajInitMeasure μ₀ := by
    change ((Kernel.traj κ 0) ∘ₘ trajInitMeasure μ₀) (f ⁻¹' U) = _
    exact Measure.bind_apply (hf hU) (Kernel.traj κ 0).measurable.aemeasurable
  rw [hbind]
  exact lintegral_congr fun x₀ => (Measure.map_apply hf hU).symm

/-- Specialization of `adaptedCount_stochasticallyDominates_poissonBinomial` to
`ProbabilityTheory.Kernel.trajMeasure μ₀ κ` for events measurable at step `t + 1`. -/
theorem trajMeasure_adaptedCount_stochasticallyDominates_poissonBinomial
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)]
    {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length), ∀ᵐ x ∂Kernel.trajMeasure μ₀ κ,
      (ps[t] : ℝ) ≤ (Kernel.traj κ t (Preorder.frestrictLe t x)).real (A t)) :
    StochasticallyDominates ((Kernel.trajMeasure μ₀ κ).map (adaptedCount A ps.length))
      (PMF.poissonBinomial ps).toMeasure := by
  have hm : Measurable (adaptedCount A ps.length) :=
    (measurable_adaptedCount Filtration.piLE hA ps.length).mono (Filtration.piLE.le _) le_rfl
  have hae_x₀ := trajMeasure_ae_traj μ₀ κ ps.length
    (fun t _ => (measurableSet_le measurable_const (measurable_traj_real κ hA t)).compl) hp
  intro U hUm hU
  rw [trajMeasure_map_apply μ₀ κ hm hUm]
  refine (by rw [lintegral_const, measure_univ, mul_one] : (PMF.poissonBinomial ps).toMeasure U =
      ∫⁻ _ : Π i : Finset.Iic 0, X i,
        (PMF.poissonBinomial ps).toMeasure U ∂trajInitMeasure μ₀).trans_le ?_
  refine lintegral_mono_ae <| hae_x₀.mono fun x₀ hx₀ =>
    traj_adaptedCount_stochasticallyDominates_poissonBinomial κ x₀
      (fun t => by
        rw [Nat.zero_add]
        exact hA t) ps
      (fun t ht => by
        rw [Nat.zero_add]
        exact hx₀ t ht) U hUm hU

/-- Upper-envelope specialization of `poissonBinomial_stochasticallyDominates_adaptedCount` to
`ProbabilityTheory.Kernel.trajMeasure μ₀ κ` for events measurable at step `t + 1`. -/
theorem poissonBinomial_stochasticallyDominates_trajMeasure_adaptedCount
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (μ₀ : Measure (X 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)]
    {A : ℕ → Set (Π n, X n)}
    (hA : ∀ t, MeasurableSet[Filtration.piLE (t + 1)] (A t)) (ps : List I)
    (hp : ∀ t (ht : t < ps.length), ∀ᵐ x ∂Kernel.trajMeasure μ₀ κ,
      (Kernel.traj κ t (Preorder.frestrictLe t x)).real (A t) ≤ (ps[t] : ℝ)) :
    StochasticallyDominates (PMF.poissonBinomial ps).toMeasure
      ((Kernel.trajMeasure μ₀ κ).map (adaptedCount A ps.length)) := by
  have hm : Measurable (adaptedCount A ps.length) :=
    (measurable_adaptedCount Filtration.piLE hA ps.length).mono (Filtration.piLE.le _) le_rfl
  have hae_x₀ := trajMeasure_ae_traj μ₀ κ ps.length
    (fun t _ => (measurableSet_le (measurable_traj_real κ hA t) measurable_const).compl) hp
  intro U hUm hU
  rw [trajMeasure_map_apply μ₀ κ hm hUm]
  refine (lintegral_mono_ae <| hae_x₀.mono fun x₀ hx₀ =>
    poissonBinomial_stochasticallyDominates_traj_adaptedCount κ x₀
      (fun t => by
        rw [Nat.zero_add]
        exact hA t) ps
      (fun t ht => by
        rw [Nat.zero_add]
        exact hx₀ t ht) U hUm hU).trans_eq ?_
  rw [lintegral_const, measure_univ, mul_one]

end KernelTraj

end Cslib.Probability

namespace Cslib.Probability.PMF

open MeasureTheory
open scoped BigOperators ENNReal unitInterval

open Classical in
/-- Cumulative number of successes along a history `h : Fin n → α` for predicates
`E t : (Fin t → α) → Set α`. -/
@[expose]
noncomputable def seqCount {α : Type*} (E : ∀ t : ℕ, (Fin t → α) → Set α) (n : ℕ)
    (h : Fin n → α) : ℕ :=
  ∑ t : Fin n,
    if h t ∈ E t.val (fun j : Fin t.val => h (Fin.castLT j (lt_trans j.isLt t.isLt))) then 1 else 0

@[simp]
theorem seqCount_zero {α : Type*} (E : ∀ t : ℕ, (Fin t → α) → Set α) (h : Fin 0 → α) :
    seqCount E 0 h = 0 := by
  simp [seqCount]

private theorem snoc_castLT {α : Type*} {n : ℕ} (h : Fin n → α) (a : α)
    (k : ℕ) (hk : k < n) (hk' : k < n + 1) :
    Fin.snoc (α := fun _ => α) h a ⟨k, hk'⟩ = h ⟨k, hk⟩ := by
  simp [Fin.snoc, hk]

theorem seqCount_snoc {α : Type*} (E : ∀ t : ℕ, (Fin t → α) → Set α) (n : ℕ)
    (h : Fin n → α) (a : α) :
    seqCount E (n + 1) (Fin.snoc h a) =
      seqCount E n h + by classical exact if a ∈ E n h then 1 else 0 := by
  classical
  simp only [seqCount, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last, Fin.val_castSucc,
    Fin.snoc_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (fun p => if h t ∈ E t.val p then 1 else 0)
      (funext fun j => snoc_castLT h a j.val (lt_trans j.isLt t.isLt) _)
  · exact congrArg (fun p => if a ∈ E n p then 1 else 0)
      (funext fun j => snoc_castLT h a j.val j.isLt _)

private theorem tsum_indicator_pmf_toReal {α : Type*} (p : _root_.PMF α) (s : Set α) :
    (∑' a : α, (p a).toReal * s.indicator (fun _ => (1 : ℝ)) a) = (p.toOuterMeasure s).toReal := by
  simp_rw [← Set.indicator_mul_right s (fun a => (p a).toReal), mul_one, PMF.toOuterMeasure_apply]
  ennreal_to_real

private theorem seqCount_stochasticallyDominates_poissonBinomial_of_length {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (n : ℕ) (ps : List I) (hlen : ps.length = n)
    (hp : ∀ t (ht : t < ps.length) (h : Fin t → α),
      (ps[t] : ℝ) ≤ ((step t h).toOuterMeasure (E t h)).toReal) :
    StochasticallyDominates ((seqProcess step n).map (seqCount E n))
      (poissonBinomial ps) := by
  induction n generalizing ps with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    rw [seqProcess, PMF.pure_map, seqCount_zero, poissonBinomial_nil]
  | succ n ih =>
    rcases List.eq_nil_or_concat ps with rfl | ⟨qs, p, rfl⟩
    · simp at hlen
    rw [List.concat_eq_append] at hlen hp ⊢
    have hqlen : qs.length = n := by simpa using hlen
    have hih := ih qs hqlen fun t ht h => by
      have := hp t (by simp [Nat.lt_succ_of_lt ht]) h
      simpa only [List.getElem_append_left ht] using this
    have hb_p : poissonBinomial [p] = (coin p).map fun b => if b then 1 else 0 := by
      rw [poissonBinomial_cons, poissonBinomial_nil]
      simp_rw [PMF.pure_map]
      rfl
    rw [poissonBinomial_append]
    refine StochasticallyDominates.trans ?_ (hih.bind_add (StochasticallyDominates.refl _))
    classical
    intro U hU
    rw [seqProcess, PMF.map_bind, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply]
    refine tsum_le_tsum fun h => mul_le_mul_right ?_ _
    have hdom_b :
        StochasticallyDominates ((step n h).map fun a => decide (a ∈ E n h)) (coin p) := by
      rw [stochasticallyDominates_bool_iff, coin_apply, ite_eq_left rfl, map_decide_apply_true]
      exact ENNReal.ofReal_le_of_le_toReal (by simpa [hqlen] using hp n (by omega) h)
    have hstep := hdom_b.map (f := fun b : Bool => seqCount E n h + if b then 1 else 0)
      fun b₁ b₂ hb => by
        cases b₁ <;> cases b₂
        exacts [le_rfl, Nat.le_succ _, absurd hb (by decide), le_rfl]
    simpa only [hb_p, PMF.map_comp, Function.comp_def, seqCount_snoc, decide_eq_true_eq] using
      hstep U hU

/-- **Sequential finite-horizon Poisson-binomial domination**: if at every step `t < ps.length` and
every prefix `h`, the conditional event probability `((step t h).toOuterMeasure (E t h)).toReal` is
at least `ps[t]`, then `seqCount E ps.length` under `seqProcess step ps.length` stochastically
dominates `poissonBinomial ps`. -/
theorem seqCount_stochasticallyDominates_poissonBinomial {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α) (ps : List I)
    (hp : ∀ t (ht : t < ps.length) (h : Fin t → α),
      (ps[t] : ℝ) ≤ ((step t h).toOuterMeasure (E t h)).toReal) :
    StochasticallyDominates ((seqProcess step ps.length).map (seqCount E ps.length))
      (poissonBinomial ps) :=
  seqCount_stochasticallyDominates_poissonBinomial_of_length step E ps.length ps rfl hp

/-- **Active-before-target sequential `PMF` bound**: if `((step t h).toOuterMeasure (E t h)).toReal`
is at least `p` whenever `t < n` and `seqCount E t h < r`, then the probability of strictly fewer
than `r` successes after `n` steps is at most
`(ProbabilityTheory.binomial n p).real (Set.Iio r)`. -/
theorem seqCount_active_toReal_Iio_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (n r : ℕ) (p : I)
    (hp : ∀ t, t < n → ∀ h : Fin t → α,
      seqCount E t h < r → (p : ℝ) ≤ ((step t h).toOuterMeasure (E t h)).toReal) :
    (((seqProcess step n).map (seqCount E n)).toOuterMeasure (Set.Iio r)).toReal ≤
      (ProbabilityTheory.binomial n p).real (Set.Iio r) := by
  let E' : ∀ t : ℕ, (Fin t → α) → Set α :=
    fun t h => if r ≤ seqCount E t h then Set.univ else E t h
  have hp' : ∀ t (ht : t < (List.replicate n p).length) (h : Fin t → α),
      ((List.replicate n p)[t] : ℝ) ≤ ((step t h).toOuterMeasure (E' t h)).toReal := by
    intro t ht h
    by_cases hreach : r ≤ seqCount E t h
    · simpa [E', hreach, ← Set.compl_empty, toOuterMeasure_compl] using p.property.2
    · simpa [E', hreach] using hp t (by simpa using ht) h (not_le.mp hreach)
  have hIio := (seqCount_stochasticallyDominates_poissonBinomial_of_length step E' n
    (List.replicate n p) List.length_replicate hp').le_Iio r
  have hmin (k : ℕ) (h₀ : Fin k → α) : min (seqCount E k h₀) r = min (seqCount E' k h₀) r := by
    induction k with
    | zero => simp
    | succ k ih =>
      classical
      rw [← Fin.snoc_init_self h₀, seqCount_snoc, seqCount_snoc]
      have ihk := ih (Fin.init h₀)
      by_cases hreach : r ≤ seqCount E k (Fin.init h₀)
      · omega
      · have hE' : E' k (Fin.init h₀) = E k (Fin.init h₀) := by simp [E', hreach]
        rw [hE']
        omega
  have hL : ((seqProcess step n).map (seqCount E n)).toOuterMeasure (Set.Iio r) =
      ((seqProcess step n).map (seqCount E' n)).toOuterMeasure (Set.Iio r) := by
    simp only [PMF.toOuterMeasure_map_apply]
    exact congrArg _ (Set.ext fun h => by
      have := hmin n h
      simp only [Set.mem_preimage, Set.mem_Iio]
      omega)
  rw [← hL, ← PMF.toMeasure_apply_eq_toOuterMeasure_apply (poissonBinomial (List.replicate n p))
      measurableSet_Iio, PMF.toMeasure_poissonBinomial_replicate] at hIio
  ennreal_to_real using hIio

private theorem tsum_seqCount_sub_step {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α) (p : ℕ → ℝ) (k : ℕ) (h : Fin k → α) :
    ∑' x : α, ((step k h) x).toReal *
        ((seqCount E (k + 1) (Fin.snoc h x) : ℝ) - ∑ t ∈ Finset.range (k + 1), p t) =
      ((seqCount E k h : ℝ) - ∑ t ∈ Finset.range k, p t) - p k +
        ((step k h).toOuterMeasure (E k h)).toReal := by
  classical
  have heq (x : α) :
      (seqCount E (k + 1) (Fin.snoc h x) : ℝ) - ∑ t ∈ Finset.range (k + 1), p t =
        ((seqCount E k h : ℝ) - ∑ t ∈ Finset.range k, p t) - p k +
          1 * (E k h).indicator (fun _ => (1 : ℝ)) x := by
    rw [seqCount_snoc, Finset.sum_range_succ]
    by_cases hx : x ∈ E k h <;> simp [hx] <;> ring
  simp_rw [heq]
  rw [tsum_toReal_mul_affine (step k h) _ 1 (summable_toReal_mul_of_abs_le (C := 1) _ _
      fun a _ => by by_cases ha : a ∈ E k h <;> simp [ha]),
    one_mul, tsum_indicator_pmf_toReal]

private theorem seqCount_sub_step_range {α : Type*}
    (E : ∀ t : ℕ, (Fin t → α) → Set α) (p : ℕ → ℝ) (k : ℕ) (h : Fin k → α) (s : Set α) :
    ∃ a b : ℝ, b - a ≤ 1 ∧ ∀ x ∈ s,
      (seqCount E (k + 1) (Fin.snoc h x) : ℝ) - ∑ t ∈ Finset.range (k + 1), p t ∈ Set.Icc a b := by
  classical
  refine ⟨(seqCount E k h : ℝ) - ∑ t ∈ Finset.range (k + 1), p t,
    (seqCount E k h : ℝ) + 1 - ∑ t ∈ Finset.range (k + 1), p t, by linarith, fun x _ => ?_⟩
  rw [seqCount_snoc]
  split_ifs <;> push_cast <;> exact ⟨by linarith, by linarith⟩

/-- **Azuma–Hoeffding upper tail for sequential event counts**: if `0 < n` and at every step
`t < n` and supported prefix `h`, the conditional probability of `E t h` is at most `p t`, then
`seqCount E n` exceeds `∑ t < n, p t + ε` (`ε ≥ 0`) with probability at most
`exp (-2 ε² / n)`. -/
theorem seqCount_ge_le {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α) (p : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hp : ∀ t, t < n → ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal ≤ p t)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((seqProcess step n).toOuterMeasure
      {h | (∑ t ∈ Finset.range n, p t) + ε ≤ (seqCount E n h : ℝ)}).toReal ≤
      Real.exp (-2 * ε ^ 2 / n) := by
  let X : ∀ k : ℕ, (Fin k → α) → ℝ :=
    fun k h => (seqCount E k h : ℝ) - ∑ t ∈ Finset.range k, p t
  have hset : {h : Fin n → α | (∑ t ∈ Finset.range n, p t) + ε ≤ (seqCount E n h : ℝ)} =
      {h : Fin n → α | X 0 Fin.elim0 + ε ≤ X n h} := Set.ext fun _ => by
    simp only [Set.mem_ofPred_eq, X, seqCount_zero, Nat.cast_zero, Finset.sum_range_zero, sub_zero,
      zero_add, le_sub_iff_add_le']
  rw [hset]
  refine (seqProcess_ge_le step X (fun _ => 1) n (fun k hk h hh => ?_)
    (fun k _ h _ => seqCount_sub_step_range E p k h _)
    (by simpa using hn) hε).trans_eq (by simp)
  rw [tsum_seqCount_sub_step]
  linarith [hp k hk h hh]

/-- **Azuma–Hoeffding lower tail for sequential event counts**: if `0 < n` and at every step
`t < n` and supported prefix `h`, the conditional probability of `E t h` is at least `p t`, then
`seqCount E n` falls at or below `∑ t < n, p t - ε` (`ε ≥ 0`) with probability at most
`exp (-2 ε² / n)`. -/
theorem seqCount_le_le {α : Type*} (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α) (p : ℕ → ℝ) (n : ℕ) (hn : 0 < n)
    (hp : ∀ t, t < n → ∀ h ∈ (seqProcess step t).support,
      p t ≤ ((step t h).toOuterMeasure (E t h)).toReal)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((seqProcess step n).toOuterMeasure
      {h | (seqCount E n h : ℝ) ≤ (∑ t ∈ Finset.range n, p t) - ε}).toReal ≤
      Real.exp (-2 * ε ^ 2 / n) := by
  let X : ∀ k : ℕ, (Fin k → α) → ℝ :=
    fun k h => (seqCount E k h : ℝ) - ∑ t ∈ Finset.range k, p t
  have hset : {h : Fin n → α | (seqCount E n h : ℝ) ≤ (∑ t ∈ Finset.range n, p t) - ε} =
      {h : Fin n → α | X n h ≤ X 0 Fin.elim0 - ε} := Set.ext fun _ => by
    simp only [Set.mem_ofPred_eq, X, seqCount_zero, Nat.cast_zero, Finset.sum_range_zero, sub_zero,
      zero_sub, sub_le_iff_le_add, neg_add_eq_sub]
  rw [hset]
  refine (seqProcess_le_le step X (fun _ => 1) n (fun k hk h hh => ?_)
    (fun k _ h _ => seqCount_sub_step_range E p k h _)
    (by simpa using hn) hε).trans_eq (by simp)
  rw [tsum_seqCount_sub_step]
  linarith [hp k hk h hh]

end Cslib.Probability.PMF
