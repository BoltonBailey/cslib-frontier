/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Probability.Moments.SubGaussian

/-!
# Abstract Gaussian trial framework for lattice filtration recovery

This module formalizes the abstract trial framework from Section 6 (and the companion differences
and adaptive-martingale bounds from Lemma 8.2 and Remark 8.6) of the second paper of
`anthropics/formal-math/lattices` (*Approximate search SVP reduces to SIS and SIVP and, quantumly,
to LWE and GapSVP*).

A single trial on an `n`-dimensional lattice `M ≤ EuclideanSpace ℝ (Fin n)` with target subspace
`W` (in the paper, `W = span ℝ M_(s/P)`) returns a real `n × n` matrix `R` and optionally a short
lattice vector `u ∈ M` (`TrialOut n V`). A law `μ` satisfies `IsTrialLaw` (Definition 6.1) when:

* almost surely the columns of `R` lie in `span ℝ M`, every entry satisfies `|R i j| ≤ K`, and any
  returned vector `u` lies in `M` with `‖u‖ ≤ r`;
* **(Orthogonality)** `‖(E[R])ᵀ w‖ ≤ κ ‖w‖ / (100 n²)` for every `w ∈ W`;
* **(Subspace avoidance)** for every subspace `S` not containing `W`,
  `κ ≤ tr E[R] + 10 · Pr[u ∉ S]`.

Repeating `J ≥ 14400 n⁵ (n + l) K² / κ²` trials — either independently under `Measure.pi`
(Proposition 6.3) or adaptively where each conditional law belongs to a family `L` of valid trial
laws (Remark 8.6) — yields `PhaseGood` with failure probability at most `exp (-l)`:

* if `tr R̂ ≥ κ / 4`, any column of the empirical mean `R̂` with maximal diagonal entry is nonzero,
  lies in `span ℝ M`, and is nearly orthogonal (`NearOrth`, Definition 4.1) to `W`;
* if `tr R̂ < κ / 4`, the returned vectors span `W`.

Under the additional `(Differences)` hypothesis `IsSpread` (Definition 6.2), repeating
`J ≥ 200 (r ‖f‖ + l) / κ` trials also produces two returned vectors with `⟪f, u⟫ - ⟪f, u'⟫ = 1`
(`StepGood`, Lemma 8.2) with total failure probability at most `2 exp (-l)`.

Finally, `PassStep` models the four-branch single-phase transition of Algorithm 6.4
(IterateTrials), `passStep_correct` and `startIdx_bound` give single-step deterministic lemmas
toward Proposition 6.5 (branch correctness `CorrectAnswer` and the starting-index bound `i₀ < n`),
and `trialL`, `trialJ`, `trialL_le`, `trialJ_le`, `trialL_spec` provide the quantitative parameter
schedule and core numeric inequality underlying Theorem 6.6.

The module is parameterized over an arbitrary target subspace `W` and vector carrier `V`, keeping
it decoupled from concrete smoothing-filtration definitions and concrete oracle encodings.

## Main definitions

* `Cslib.Crypto.GaussianTrials.Rare`, `historyLaws`, `adaptiveLIntegral`: supermartingale
  rare-event certificates unifying independent (`Measure.pi`) and adaptive trial sequences.
* `Cslib.Crypto.GaussianTrials.NearOrth`: near-orthogonality to a subspace (Definition 4.1).
* `Cslib.Crypto.GaussianTrials.TrialRet`, `TrialOut`, `Outside`, `meanMat`, `meanOut`, `setOut`:
  trial output space, empirical matrix mean, and returned vector set.
* `Cslib.Crypto.GaussianTrials.TrialParams`, `IsTrialLaw`, `IsSpread`: standing trial parameters,
  Definition 6.1 trial laws, and Definition 6.2 differences condition.
* `Cslib.Crypto.GaussianTrials.PhaseGood`, `StepGood`, `phaseC`, `stepC`: conclusions and sample
  constants of Proposition 6.3 and Lemma 8.2.
* `Cslib.Crypto.GaussianTrials.CorrectAnswer`, `PassStep`: Definition 4.3 answer predicate and
  Algorithm 6.4 phase transition.
* `Cslib.Crypto.GaussianTrials.trialL`, `trialJ`: Theorem 6.6 error-parameter and sample-count
  schedule.

## Main results

* `Cslib.Crypto.GaussianTrials.Rare.adaptive_le`, `Rare.measure_pi_le`, `Rare.azuma`: adaptive and
  product-measure bounds from supermartingales, plus Azuma–Hoeffding concentration.
* `Cslib.Crypto.GaussianTrials.nearOrth_col_of_close`: deterministic matrix-perturbation bound
  producing a nonzero `NearOrth` column from entrywise approximation and large trace.
* `Cslib.Crypto.GaussianTrials.rare_not_phaseGood`, `measure_pi_not_phaseGood_le`,
  `adaptive_not_phaseGood_le`: Proposition 6.3 and Remark 8.6 concentration bounds.
* `Cslib.Crypto.GaussianTrials.rare_not_stepGood`, `measure_pi_not_stepGood_le`: Lemma 8.2
  differences concentration bounds.
* `Cslib.Crypto.GaussianTrials.passStep_correct`, `startIdx_bound`: single-step deterministic
  lemmas toward Proposition 6.5 (branch correctness and starting-index bound for Algorithm 6.4).
* `Cslib.Crypto.GaussianTrials.trialL_spec`, `trialL_le`, `trialJ_le`: quantitative parameter
  schedule and core numeric inequality (`9 n⁵ exp (-trialL n) ≤ 2⁻¹ ^ (n + 2)`) toward Theorem 6.6.

## References

* The second paper of the `anthropics/formal-math/lattices` collection, *Approximate search SVP
  reduces to SIS and SIVP and, quantumly, to LWE and GapSVP* (Sections 4, 6, and 8), and its Lean
  formalization
  [P02/Trial](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P02/Trial)
  (Apache-2.0); adapted here to `CslibFrontier` over abstract target subspaces.
-/

public section

namespace Cslib.Crypto.GaussianTrials

open MeasureTheory ProbabilityTheory Real Matrix Submodule Module
open scoped ENNReal RealInnerProductSpace

/-! ### Section 1: Supermartingale Rare-Event Engine (Remark 8.6) -/

section Rare

variable {Ω ι : Type*} [MeasurableSpace Ω] {L : Set (Measure Ω)} {J : ℕ} {c c' : ℝ≥0∞}
  {A B : (Fin J → Measure Ω) → (Fin J → Ω) → Prop}

/-- A nonnegative supermartingale certifying that event `A` occurs with probability at most `c`
after `J` successive runs whose conditional laws lie in `L` (latest run indexed by `0`). -/
@[expose] def Rare (L : Set (Measure Ω)) (J : ℕ)
    (A : (Fin J → Measure Ω) → (Fin J → Ω) → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ F : ∀ k, (Fin k → Measure Ω) → (Fin k → Ω) → ℝ≥0∞,
    (∀ k μ, Measurable (F k μ)) ∧
    (∀ k μ ω, ∀ ν ∈ L, ∫⁻ a, F (k + 1) (Fin.cons ν μ) (Fin.cons a ω) ∂ν ≤ F k μ ω) ∧
    (∀ μ ω, F 0 μ ω ≤ c) ∧
    ∀ μ ω, A μ ω → 1 ≤ F J μ ω

/-- Sequence of conditional laws chosen by an adaptive kernel `step` along history `ω`
(latest step first). -/
@[expose] def historyLaws (step : ∀ k, (Fin k → Ω) → Measure Ω) :
    ∀ {k}, (Fin k → Ω) → (Fin k → Measure Ω)
  | 0, _ => Fin.elim0
  | _ + 1, ω => Fin.cons (step _ (Fin.tail ω)) (historyLaws step (Fin.tail ω))

/-- Iterated Lebesgue expectation over `k` adaptive steps starting from the empty history. -/
@[expose] noncomputable def adaptiveLIntegral (step : ∀ k, (Fin k → Ω) → Measure Ω) :
    ∀ k, ((Fin k → Ω) → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f Fin.elim0
  | k + 1, f => adaptiveLIntegral step k fun ω => ∫⁻ a, f (Fin.cons a ω) ∂step k ω

private theorem adaptiveLIntegral_mono (step : ∀ k, (Fin k → Ω) → Measure Ω) :
    ∀ {k} {f g : (Fin k → Ω) → ℝ≥0∞}, (∀ ω, f ω ≤ g ω) →
      adaptiveLIntegral step k f ≤ adaptiveLIntegral step k g
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h =>
    adaptiveLIntegral_mono step (k := k) fun ω => lintegral_mono fun a => h (Fin.cons a ω)

/-- Monotonicity of rare-event certificates in both event inclusion and probability bound. -/
theorem Rare.mono (h : Rare L J A c) (hle : ∀ μ ω, B μ ω → A μ ω) (hc : c ≤ c') :
    Rare L J B c' :=
  have ⟨F, hm, hs, hz, hl⟩ := h
  ⟨F, hm, hs, fun μ ω => (hz μ ω).trans hc, fun μ ω hb => hl μ ω (hle μ ω hb)⟩

/-- An impossible event is rare with any bound `c`. -/
theorem Rare.never (h : ∀ μ ω, ¬ A μ ω) : Rare L J A c :=
  ⟨fun _ _ _ => 0, fun _ _ => measurable_zero, fun _ _ _ _ _ => by simp,
    fun _ _ => zero_le, fun μ ω ha => (h μ ω ha).elim⟩

private theorem measurable_fin_cons {k : ℕ} :
    Measurable fun p : Ω × (Fin k → Ω) => (Fin.cons p.1 p.2 : Fin (k + 1) → Ω) :=
  measurable_pi_iff.2 fun i => Fin.cases (by simpa only [Fin.cons_zero] using measurable_fst)
    (fun j => by simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i

/-- Finite union bound for supermartingale rare-event certificates. -/
theorem Rare.exists_fintype [Fintype ι]
    {A : ι → (Fin J → Measure Ω) → (Fin J → Ω) → Prop} {c : ι → ℝ≥0∞}
    (h : ∀ i, Rare L J (A i) (c i)) :
    Rare L J (fun μ ω => ∃ i, A i μ ω) (∑ i, c i) := by
  choose F hm hs hz hl using h
  refine ⟨fun k μ ω => ∑ i, F i k μ ω,
    fun _ _ => Finset.measurable_fun_sum _ fun _ _ => hm .., fun k μ ω ν hν =>
      (lintegral_finsetSum _ fun i _ =>
        (hm i (k + 1) _).comp
          (measurable_fin_cons.comp (measurable_id.prodMk measurable_const))).trans_le
        (Finset.sum_le_sum fun i _ => hs i k μ ω ν hν),
    fun _ _ => Finset.sum_le_sum fun _ _ => hz .., fun μ ω ⟨i, ha⟩ =>
      (hl i μ ω ha).trans (Finset.single_le_sum (f := fun j => F j J μ ω) (fun _ _ => zero_le)
        (Finset.mem_univ i))⟩

/-- Binary union bound for supermartingale rare-event certificates. -/
theorem Rare.or (h : Rare L J A c) (h' : Rare L J B c') :
    Rare L J (fun μ ω => A μ ω ∨ B μ ω) (c + c') := by
  simpa [or_comm] using Rare.exists_fintype (A := fun b : Bool => cond b A B)
    (c := fun b : Bool => cond b c c') (Bool.rec h' h)

/-- Adaptive expectation bound: for any adaptive step kernel choosing conditional laws in `L`,
the iterated Lebesgue expectation of the indicator of a `Rare` event is at most `c`. -/
theorem Rare.adaptive_le (h : Rare L J A c) (step : ∀ k, (Fin k → Ω) → Measure Ω)
    (hstep : ∀ k ω, step k ω ∈ L) :
    adaptiveLIntegral step J (fun ω =>
      @ite ℝ≥0∞ (A (historyLaws step ω) ω) (Classical.propDecidable _) 1 0) ≤ c := by
  obtain ⟨F, _, hs, hz, hl⟩ := h
  have hle : ∀ k, adaptiveLIntegral step k (fun ω => F k (historyLaws step ω) ω) ≤ c := by
    intro k
    induction k with
    | zero => exact hz _ _
    | succ k ih =>
      dsimp only [adaptiveLIntegral]
      exact (adaptiveLIntegral_mono step fun ω => by
        simpa only [historyLaws, Fin.tail_cons] using
          hs k (historyLaws step ω) ω (step k ω) (hstep k ω)).trans ih
  exact (adaptiveLIntegral_mono step fun ω => by
    split_ifs with hA
    · exact hl _ ω hA
    · exact zero_le).trans (hle J)

/-- Independent product-measure bound: any `Rare` certificate bounds `Measure.pi μ` whenever
every factor `μ j` is a probability measure in `L`. -/
theorem Rare.measure_pi_le (h : Rare L J A c) (μ : Fin J → Measure Ω)
    [∀ j, IsProbabilityMeasure (μ j)] (hμ : ∀ j, μ j ∈ L) :
    Measure.pi μ {ω | A μ ω} ≤ c := by
  obtain ⟨F, hm, hs, hz, hl⟩ := h
  have hstep : ∀ (k : ℕ) (ν : Fin k → Measure Ω) [∀ j, IsProbabilityMeasure (ν j)],
      (∀ j, ν j ∈ L) → ∫⁻ ω, F k ν ω ∂Measure.pi ν ≤ c := by
    intro k
    induction k with
    | zero => intro ν _ _; exact (lintegral_mono fun ω => hz ν ω).trans (by simp)
    | succ k ih =>
      intro ν _ hν
      rw [← (measurePreserving_piFinSuccAbove ν 0).symm.lintegral_comp (hm (k + 1) ν)]
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_zero,
        Fin.insertNthEquiv_apply, Fin.insertNth_zero, cast_eq]
      change ∫⁻ p, F (k + 1) ν (Fin.cons p.1 p.2) ∂(ν 0).prod (Measure.pi fun j => ν j.succ) ≤ c
      rw [lintegral_prod_symm _ (show Measurable fun p : Ω × (Fin k → Ω) =>
          F (k + 1) ν (Fin.cons p.1 p.2) from (hm (k + 1) ν).comp measurable_fin_cons).aemeasurable]
      refine (lintegral_mono fun ω => ?_).trans
        (ih (fun j => ν j.succ) fun j => hν j.succ)
      simpa only [show Fin.cons (ν 0) (fun j => ν j.succ) = ν from Fin.cons_self_tail ν] using
        hs k (fun j => ν j.succ) ω (ν 0) (hν 0)
  have hmarkov : Measure.pi μ {ω | 1 ≤ F J μ ω} ≤ ∫⁻ ω, F J μ ω ∂Measure.pi μ := by
    simpa using mul_meas_ge_le_lintegral₀ (hm J μ).aemeasurable 1
  exact (measure_mono fun ω hω => hl μ ω hω).trans (hmarkov.trans (hstep J μ hμ))

/-- Exponential supermartingale certificate. -/
theorem Rare.of_exp {g : Measure Ω → Ω → ℝ} (hg : ∀ ν, Measurable (g ν))
    (h : ∀ ν ∈ L, ∫⁻ a, ENNReal.ofReal (exp (g ν a)) ∂ν ≤ 1) (x : ℝ) :
    Rare L J (fun μ ω => x ≤ ∑ j, g (μ j) (ω j)) (ENNReal.ofReal (exp (-x))) := by
  refine ⟨fun k μ ω => ENNReal.ofReal (exp (∑ j, g (μ j) (ω j) - x)),
    fun _ _ => by fun_prop, fun k μ ω ν hν => ?_, by simp,
    fun μ ω ha => ENNReal.one_le_ofReal.2 (one_le_exp (sub_nonneg.2 ha))⟩
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_sub_assoc, exp_add,
    ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_mul_const _ (by fun_prop)]
  exact mul_le_of_le_one_left' (h ν hν)

/-- Azuma–Hoeffding upper tail for adaptive/independent bounded observations `|Y a| ≤ K`. -/
theorem Rare.azuma_upper {Y : Ω → ℝ} {K t : ℝ} (hY : Measurable Y) (hK : 0 < K) (ht : 0 ≤ t)
    (h : ∀ ν ∈ L, IsProbabilityMeasure ν ∧ ∀ᵐ a ∂ν, |Y a| ≤ K) :
    Rare L J (fun μ ω => J * t ≤ ∑ j, (Y (ω j) - ∫ a, Y a ∂μ j))
      (ENNReal.ofReal (exp (-(J * t ^ 2 / (2 * K ^ 2))))) := by
  let c := t / K ^ 2
  refine (Rare.of_exp (g := fun ν a => c * (Y a - ∫ x, Y x ∂ν) - c ^ 2 * K ^ 2 / 2)
    (fun _ => by fun_prop) (fun ν hν => ?_) (J * t ^ 2 / (2 * K ^ 2))).mono
    (fun μ ω hle => ?_) le_rfl
  · obtain ⟨_, hbd⟩ := h ν hν
    have hsg := hasSubgaussianMGF_of_mem_Icc hY.aemeasurable (hbd.mono fun _ h => abs_le.1 h)
    have hmgf : ∫ a, exp (c * (Y a - ∫ x, Y x ∂ν)) ∂ν ≤ exp (c ^ 2 * K ^ 2 / 2) := by
      refine (hsg.mgf_le c).trans_eq (congrArg exp ?_)
      rw [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add,
        ← two_mul, Real.norm_of_nonneg (by positivity)]
      field_simp
    have hInt : Integrable (fun a => exp (c * (Y a - ∫ x, Y x ∂ν) - c ^ 2 * K ^ 2 / 2)) ν := by
      simpa only [sub_eq_add_neg, exp_add] using
        (hsg.integrable_exp_mul c).mul_const (exp (-(c ^ 2 * K ^ 2 / 2)))
    rw [← ofReal_integral_eq_lintegral_ofReal hInt (.of_forall fun _ => (exp_pos _).le),
      ENNReal.ofReal_le_one]
    simp only [sub_eq_add_neg, exp_add, integral_mul_const]
    exact (mul_le_mul_of_nonneg_right hmgf (exp_pos _).le).trans_eq
      (by rw [← exp_add, add_neg_cancel, exp_zero])
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hc : 0 ≤ c := by positivity
    exact (by simp only [c]; field_simp; ring :
        (J : ℝ) * t ^ 2 / (2 * K ^ 2) = c * (J * t) - J * (c ^ 2 * K ^ 2 / 2)).le.trans
      (by gcongr)

/-- Two-sided Azuma–Hoeffding inequality for adaptive/independent bounded observations. -/
theorem Rare.azuma {Y : Ω → ℝ} {K t : ℝ} (hY : Measurable Y) (hK : 0 < K) (ht : 0 ≤ t)
    (h : ∀ ν ∈ L, IsProbabilityMeasure ν ∧ ∀ᵐ a ∂ν, |Y a| ≤ K) :
    Rare L J (fun μ ω => J * t ≤ |∑ j, (Y (ω j) - ∫ a, Y a ∂μ j)|)
      (ENNReal.ofReal (2 * exp (-(J * t ^ 2 / (2 * K ^ 2))))) := by
  have hlower := Rare.azuma_upper (J := J) (Y := fun a => -Y a) hY.neg hK ht fun ν hν => by
    simpa using h ν hν
  refine ((Rare.azuma_upper hY hK ht h).or hlower).mono
    (fun μ ω hle => (le_abs.1 hle).imp id fun h => ?_)
    (by rw [two_mul (exp _), ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le])
  simpa only [← Finset.sum_neg_distrib, integral_neg, neg_sub, neg_sub_neg] using h

end Rare

/-! ### Section 2: Abstract Trial Definitions (Definitions 4.1, 6.1, 6.2) -/

section Defs

variable {n : ℕ} {V : Type*}

/-- Paper 2 Definition 4.1: vector `a` is nearly orthogonal to real subspace `W`. -/
@[expose] def NearOrth (a : EuclideanSpace ℝ (Fin n))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y ∈ W, |⟪a, y⟫| ≤ 1 / (8 * (n : ℝ)) * ‖a‖ * ‖y‖

/-- Near-orthogonality is antitone in the target subspace. -/
theorem NearOrth.mono {a : EuclideanSpace ℝ (Fin n)}
    {W W' : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (h : NearOrth a W) (hle : W' ≤ W) :
    NearOrth a W' :=
  fun y hy => h y (hle hy)

/-- Any vector orthogonal to `W` is nearly orthogonal to `W`. -/
theorem nearOrth_of_mem_orthogonal {a : EuclideanSpace ℝ (Fin n)}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (ha : a ∈ Wᗮ) : NearOrth a W := by
  intro y hy
  rw [Submodule.mem_orthogonal' W a] at ha
  rw [ha y hy, abs_zero]
  positivity

/-- Optional discrete trial vector return carrier with discrete measurable space. -/
structure TrialRet (V : Type*) where
  /-- Returned vector, or `none` if the trial returned no vector. -/
  val : Option V
deriving DecidableEq

instance {V : Type*} : MeasurableSpace (TrialRet V) := ⊤

instance {V : Type*} : DiscreteMeasurableSpace (TrialRet V) := ⟨fun _ => trivial⟩

instance {V : Type*} [Countable V] : Countable (TrialRet V) :=
  Function.Injective.countable (f := TrialRet.val) fun ⟨_⟩ ⟨_⟩ h => congrArg TrialRet.mk h

/-- Output of a single trial: an `n × n` real matrix together with an optional vector in `V`. -/
abbrev TrialOut (n : ℕ) (V : Type*) : Type _ := Matrix (Fin n) (Fin n) ℝ × TrialRet V

/-- Event that a trial returns a vector outside a set `X ⊆ ℝⁿ`. -/
@[expose] def Outside (toVec : V → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : Set (TrialOut n V) :=
  {o | ∃ u, o.2.val = some u ∧ toVec u ∉ X}

private theorem measurableSet_outside (toVec : V → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n))) : MeasurableSet (Outside toVec X) :=
  measurable_snd (MeasurableSet.of_discrete (s := {r : TrialRet V | ∃ u, r.val = some u ∧
    toVec u ∉ X}))

private theorem measurable_outEntry (i j : Fin n) : Measurable fun o : TrialOut n V => o.1 i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)

/-- Entrywise expectation matrix `E[R]` of a trial output measure `μ`. -/
@[expose] noncomputable def meanMat (μ : Measure (TrialOut n V)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ o, o.1 i j ∂μ

/-- Empirical mean matrix `(1 / J) ∑ j, R_j` of `J` trial outputs. -/
@[expose] noncomputable def meanOut {J : ℕ} (ω : Fin J → TrialOut n V) :
    Matrix (Fin n) (Fin n) ℝ :=
  (J : ℝ)⁻¹ • ∑ j, (ω j).1

/-- Set of vectors returned across `J` trial outputs. -/
@[expose] def setOut (toVec : V → EuclideanSpace ℝ (Fin n)) {J : ℕ}
    (ω : Fin J → TrialOut n V) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ j u, (ω j).2.val = some u ∧ toVec u = v}

/-- Standing numeric parameters for Section 6 trial concentration (`2 ≤ n`, `κ ∈ (0, 1]`,
`1 ≤ K`). -/
structure TrialParams (n : ℕ) (κ K : ℝ) : Prop where
  /-- Ambient dimension is at least `2`. -/
  two_le : 2 ≤ n
  /-- Trace / escape dichotomy parameter `κ` is positive. -/
  kappa_pos : 0 < κ
  /-- Dichotomy parameter `κ` is at most `1`. -/
  kappa_le : κ ≤ 1
  /-- Matrix entry bound `K` is at least `1`. -/
  one_le_K : 1 ≤ K

/-- Paper 2 Definition 6.1: `μ` is a valid trial law for lattice `M` and target subspace `W`
with vector norm bound `r` and parameters `(κ, K)`. -/
structure IsTrialLaw (toVec : V → EuclideanSpace ℝ (Fin n))
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (r κ K : ℝ) (μ : Measure (TrialOut n V)) : Prop where
  /-- `μ` is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- Almost surely every matrix column lies in `span ℝ M`. -/
  cols : ∀ᵐ o ∂μ, ∀ j, WithLp.toLp 2 (o.1.col j) ∈ Submodule.span ℝ (M : Set _)
  /-- Almost surely every returned vector lies in `M` and has norm at most `r`. -/
  vec : ∀ᵐ o ∂μ, ∀ u, o.2.val = some u → toVec u ∈ M ∧ ‖toVec u‖ ≤ r
  /-- Paper 2 Definition 6.1 (Orthogonality). -/
  blind : ∀ w ∈ W, ‖Matrix.toEuclideanLin (meanMat μ)ᵀ w‖ ≤ κ * ‖w‖ / (100 * (n : ℝ) ^ 2)
  /-- Paper 2 Definition 6.1 (Subspace avoidance). -/
  dich : ∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)), ¬ W ≤ S →
    κ ≤ (meanMat μ).trace + 10 * μ.real (Outside toVec (S : Set _))
  /-- Paper 2 Definition 6.1 (Boundedness). -/
  mom : ∀ᵐ o ∂μ, ∀ i j, |o.1 i j| ≤ K

/-- Paper 2 Definition 6.2 (Differences): for a shift `v`, every `v`-difference-free subset `X`
of `M` satisfies `κ ≤ tr E[R] + 10 · Pr[u ∉ X]`. -/
@[expose] def IsSpread (toVec : V → EuclideanSpace ℝ (Fin n))
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (μ : Measure (TrialOut n V)) : Prop :=
  ∀ X ⊆ (M : Set (EuclideanSpace ℝ (Fin n))), (∀ x ∈ X, x + v ∉ X) →
    κ ≤ (meanMat μ).trace + 10 * μ.real (Outside toVec X)

/-- Conclusions (a) and (b) of Paper 2 Proposition 6.3 for empirical mean matrix `R` and returned
vector set `S`. -/
structure PhaseGood (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (κ : ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop where
  /-- Case (a): if `tr R ≥ κ / 4`, any column with maximal diagonal entry is nonzero, lies in
  `span ℝ M`, and is nearly orthogonal to `W`. -/
  dir : κ / 4 ≤ R.trace → ∀ j, (∀ i, R i i ≤ R j j) →
    WithLp.toLp 2 (R.col j) ≠ 0 ∧
      WithLp.toLp 2 (R.col j) ∈ Submodule.span ℝ (M : Set _) ∧
      NearOrth (WithLp.toLp 2 (R.col j)) W
  /-- Case (b): if `tr R < κ / 4`, `S` spans the target subspace `W`. -/
  span : R.trace < κ / 4 → W ≤ Submodule.span ℝ S

/-- Additional conclusion of Paper 2 Lemma 8.2: when `tr R < κ / 4`, two returned vectors differ
by `1` under `⟪f, ·⟫`. -/
@[expose] def StepGood (κ : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  R.trace < κ / 4 → ∃ u ∈ S, ∃ u' ∈ S, ⟪f, u⟫ - ⟪f, u'⟫ = 1

/-- Leading sample-count constant in Paper 2 Proposition 6.3. -/
@[expose] def phaseC : ℕ := 14400

/-- Leading sample-count constant in Paper 2 Lemma 8.2. -/
@[expose] def stepC : ℕ := 200

/-- Sample-regularity predicate for a history of `J` trial laws and outputs. -/
@[expose] def Regular (toVec : V → EuclideanSpace ℝ (Fin n))
    (L : Set (Measure (TrialOut n V)))
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (r : ℝ)
    {J : ℕ} (μ : Fin J → Measure (TrialOut n V)) (ω : Fin J → TrialOut n V) : Prop :=
  ∀ j, μ j ∈ L ∧
    (∀ i, WithLp.toLp 2 ((ω j).1.col i) ∈ Submodule.span ℝ (M : Set _)) ∧
    ∀ u, (ω j).2.val = some u → toVec u ∈ M ∧ ‖toVec u‖ ≤ r

end Defs

/-! ### Section 3: Proposition 6.3, Lemma 8.2, and Remark 8.6 Concentration -/

section Concentration

variable {n J : ℕ} {V : Type*} {toVec : V → EuclideanSpace ℝ (Fin n)}
  {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {W : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
  {r κ K l : ℝ} {L : Set (Measure (TrialOut n V))}

private structure Grows (done : Set (EuclideanSpace ℝ (Fin n)) → Prop)
    (φ : Set (EuclideanSpace ℝ (Fin n)) → ℕ)
    (X : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n))) : Prop where
  done : Monotone done
  le : ∀ {S S'}, S ⊆ S' → S'.Finite → φ S ≤ φ S'
  lt : ∀ {S S'}, S ⊆ S' → S'.Finite → ∀ u ∈ S', u ∉ X S → φ S < φ S'

private theorem grows_span (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    Grows (fun S => W ≤ Submodule.span ℝ S) (fun S => finrank ℝ (Submodule.span ℝ S))
      fun S => (Submodule.span ℝ S : Set _) where
  done _ _ hle h := h.trans (Submodule.span_mono hle)
  le hle _ := Submodule.finrank_mono (Submodule.span_mono hle)
  lt hle _ _ hu hfresh :=
    Submodule.finrank_lt_finrank_of_lt
      ((Submodule.span_mono hle).lt_of_ne fun he => hfresh (he ▸ Submodule.subset_span hu))

private abbrev HasStep (f : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ u ∈ S, ∃ u' ∈ S, ⟪f, u⟫ - ⟪f, u'⟫ = 1

private theorem grows_values (f : EuclideanSpace ℝ (Fin n)) :
    Grows (HasStep f) (fun S => ((⟪f, ·⟫) '' S).ncard)
      fun S => {y | ⟪f, y⟫ ∈ (⟪f, ·⟫) '' S} where
  done _ _ hle := fun ⟨u, hu, u', hu', he⟩ => ⟨u, hle hu, u', hle hu', he⟩
  le hle hfin := Set.ncard_le_ncard (Set.image_mono hle) (hfin.image _)
  lt hle hfin u hu hfresh :=
    Set.ncard_lt_ncard
      ((Set.ssubset_iff_of_subset (Set.image_mono hle)).2 ⟨_, ⟨u, hu, rfl⟩, hfresh⟩)
      (hfin.image _)

private def earlier (toVec : V → EuclideanSpace ℝ (Fin n))
    (ω : Fin J → TrialOut n V) (j : Fin J) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∃ i, j < i ∧ ∃ u, (ω i).2.val = some u ∧ toVec u = v}

open Classical in
private noncomputable def escapes (toVec : V → EuclideanSpace ℝ (Fin n))
    (X : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)))
    (ω : Fin J → TrialOut n V) : ℕ :=
  ∑ j, if ω j ∈ Outside toVec (X (earlier toVec ω j)) then 1 else 0

private theorem setOut_subset_cons (a : TrialOut n V) (ω : Fin J → TrialOut n V) :
    setOut toVec ω ⊆ setOut toVec (Fin.cons a ω) :=
  fun _ ⟨j, h⟩ => ⟨j.succ, h⟩

private theorem finite_setOut (ω : Fin J → TrialOut n V) : (setOut toVec ω).Finite := by
  have hsub : setOut toVec ω ⊆ Set.range fun j =>
      ((ω j).2.val.map toVec).getD 0 := by
    rintro v ⟨j, u, hu, rfl⟩
    exact ⟨j, by simp [hu]⟩
  exact (Set.finite_range _).subset hsub

private theorem earlier_cons_zero (a : TrialOut n V) (ω : Fin J → TrialOut n V) :
    earlier toVec (Fin.cons a ω) 0 = setOut toVec ω := by
  ext v
  simp [earlier, setOut, Fin.exists_fin_succ]

private theorem earlier_cons_succ (a : TrialOut n V) (ω : Fin J → TrialOut n V) (j : Fin J) :
    earlier toVec (Fin.cons a ω) j.succ = earlier toVec ω j := by
  ext v
  simp [earlier, Fin.exists_fin_succ]

open Classical in
private theorem escapes_cons (X : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)))
    (a : TrialOut n V) (ω : Fin J → TrialOut n V) :
    escapes toVec X (Fin.cons a ω) =
      (if a ∈ Outside toVec (X (setOut toVec ω)) then 1 else 0) + escapes toVec X ω := by
  simp only [escapes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, earlier_cons_zero,
    earlier_cons_succ]

open Classical in
private theorem lintegral_half_le {ν : Measure (TrialOut n V)} [IsProbabilityMeasure ν]
    {E : Set (TrialOut n V)} (hE : MeasurableSet E) (x : ℝ) (e : ℕ) :
    ∫⁻ a, ENNReal.ofReal (exp (x + ν.real E / 2) * 2⁻¹ ^ ((if a ∈ E then 1 else 0) + e)) ∂ν ≤
      ENNReal.ofReal (exp x * 2⁻¹ ^ e) := by
  set p := ν.real E
  set C := exp (x + p / 2) * (2⁻¹ : ℝ) ^ e with hC
  have heq : (fun a => ENNReal.ofReal
      (exp (x + p / 2) * (2⁻¹ : ℝ) ^ ((if a ∈ E then 1 else 0) + e))) =
      fun a => ENNReal.ofReal (C * (if a ∈ E then 2⁻¹ else 1)) := funext fun a =>
    congrArg ENNReal.ofReal <| by split_ifs <;> simp only [hC, pow_add, pow_one, zero_add] <;> ring
  rw [heq, ← lintegral_add_compl _ hE,
    (setLIntegral_congr_fun hE (g := fun _ => ENNReal.ofReal (C * 2⁻¹)) fun _ ha => by
      simp [ha]).trans (setLIntegral_const E _),
    (setLIntegral_congr_fun hE.compl (g := fun _ => ENNReal.ofReal C) fun _ ha => by
      simp [show _ ∉ E from ha]).trans (setLIntegral_const Eᶜ _)]
  ennreal_to_real
  rw [show (ν Eᶜ).toReal = 1 - p from probReal_compl_eq_one_sub hE]
  calc C * 2⁻¹ * p + C * (1 - p) = (1 - p / 2) * C := by ring
    _ ≤ exp (-(p / 2)) * C := by gcongr; linarith [Real.add_one_le_exp (-(p / 2))]
    _ = exp x * 2⁻¹ ^ e := by rw [hC, ← mul_assoc, ← exp_add, neg_add_cancel_comm_assoc]

private theorem rare_escapes [Countable V]
    (X : Set (EuclideanSpace ℝ (Fin n)) → Set (EuclideanSpace ℝ (Fin n)))
    (A m : ℝ) (h : ∀ μ ∈ L, IsProbabilityMeasure μ) :
    Rare L J (fun μ ω =>
      A ≤ ∑ j, (μ j).real (Outside toVec (X (earlier toVec ω j))) ∧
        (escapes toVec X ω : ℝ) ≤ m)
      (ENNReal.ofReal (exp (m - A / 2))) := by
  let F {k} (μ : Fin k → Measure (TrialOut n V)) (ω : Fin k → TrialOut n V) : ℝ≥0∞ :=
    ENNReal.ofReal (exp (m - A / 2 +
      ∑ j, (μ j).real (Outside toVec (X (earlier toVec ω j))) / 2) *
      (2⁻¹ : ℝ) ^ escapes toVec X ω)
  refine ⟨fun _ => F, fun k μ => ?_, fun k μ ω ν hν => ?_, fun _ _ => by simp [F, escapes],
    fun μ ω ⟨hsum, hfew⟩ => ?_⟩
  · exact (Measurable.of_discrete (f := fun r : Fin k → TrialRet V => F μ fun j => (0, r j))).comp
      (measurable_pi_iff.2 fun j => (measurable_pi_apply j).snd)
  · have := h ν hν
    simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, earlier_cons_zero,
      earlier_cons_succ, escapes_cons, add_comm ((ν.real _) / 2), ← add_assoc]
    exact lintegral_half_le (measurableSet_outside toVec _) ..
  · simp only [F, ENNReal.one_le_ofReal, ← Finset.sum_div]
    exact (show (1 : ℝ) ≤ exp (m - A / 2 +
        (∑ i, (μ i).real (Outside toVec (X (earlier toVec ω i)))) / 2) *
        exp (-(escapes toVec X ω : ℝ)) by rw [← exp_add]; exact one_le_exp (by linarith)).trans
      (mul_le_mul_of_nonneg_left (one_div (2 : ℝ) ▸ Real.exp_le_half_pow _ le_rfl) (exp_pos _).le)

private def SmallTraces (κ : ℝ) (μ : Fin J → Measure (TrialOut n V)) : Prop :=
  ∑ j, (meanMat (μ j)).trace ≤ (J : ℝ) * (0.26 * κ)

private theorem Grows.escapes {done φ X} (hg : Grows done φ X) (hκ : 0 < κ)
    {μ : Fin J → Measure (TrialOut n V)}
    (h : ∀ j S, ¬ done S → κ ≤ (meanMat (μ j)).trace + 10 * (μ j).real (Outside toVec (X S)))
    (hsmall : SmallTraces κ μ) {ω : Fin J → TrialOut n V} (hopen : ¬ done (setOut toVec ω)) :
    (J : ℝ) * (κ / 14) ≤ ∑ j, (μ j).real (Outside toVec (X (earlier toVec ω j))) ∧
      escapes toVec X ω ≤ φ (setOut toVec ω) := by
  constructor
  · have htr : (J : ℝ) * (κ / 14) ≤ ∑ j, (κ - (meanMat (μ j)).trace) / 10 := by
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      unfold SmallTraces at hsmall
      linarith [mul_nonneg (Nat.cast_nonneg J) hκ.le]
    exact htr.trans (Finset.sum_le_sum fun j _ => by
      linarith [h j (earlier toVec ω j) fun hr =>
        hopen (hg.done (a := earlier toVec ω j) (b := setOut toVec ω)
          (fun _ ⟨i, _, hr'⟩ => ⟨i, hr'⟩) hr)])
  · clear h hsmall hopen μ
    induction ω using Fin.consInduction with
    | elim0 => exact Nat.zero_le _
    | cons a ω ih =>
      rw [escapes_cons]
      split_ifs with hout
      · obtain ⟨u, hu, hnot⟩ := hout
        have := hg.lt (setOut_subset_cons a ω) (finite_setOut _) _ ⟨0, u, hu, rfl⟩ hnot
        omega
      · exact (zero_add _).trans_le (ih.trans (hg.le (setOut_subset_cons a ω) (finite_setOut _)))

private noncomputable def tol (n : ℕ) (κ : ℝ) : ℝ := κ / (60 * (n : ℝ) ^ 2 * √n)

private theorem tol_pos (hp : TrialParams n κ K) : 0 < tol n κ := by
  have : 0 < n := by have := hp.two_le; omega
  have := hp.kappa_pos; unfold tol; positivity

/-- Deterministic matrix perturbation (Paper 2 Section 6): if `R` approximates `E` along column `j`
within `κ / (60 n² √n)`, `‖Eᵀ w‖ ≤ κ ‖w‖ / (100 n²)` on `W`, and `tr R ≥ κ / 4`, then column `j`
of `R` (when `R j j` is maximal on the diagonal) is nonzero and `NearOrth` to `W`. -/
theorem nearOrth_col_of_close (hκ : 0 < κ) {E R : Matrix (Fin n) (Fin n) ℝ} {j : Fin n}
    (hclose : ∀ i, |R i j - E i j| ≤ κ / (60 * (n : ℝ) ^ 2 * √n))
    (hblind : ∀ w ∈ W, ‖Matrix.toEuclideanLin Eᵀ w‖ ≤ κ * ‖w‖ / (100 * (n : ℝ) ^ 2))
    (hlarge : κ / 4 ≤ R.trace) (htop : ∀ i, R i i ≤ R j j) :
    WithLp.toLp 2 (R.col j) ≠ 0 ∧ NearOrth (WithLp.toLp 2 (R.col j)) W := by
  have hn' : (0 : ℝ) < n := mod_cast Fin.pos j
  set a : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (R.col j)
  have hlong : κ / (4 * n) ≤ ‖a‖ :=
    ((by rw [← div_div, div_le_iff₀' hn']; simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      using hlarge.trans (Finset.sum_le_sum fun i _ => htop i) : κ / (4 * n) ≤ R j j)).trans
      ((le_abs_self _).trans (by simpa [a] using PiLp.norm_apply_le a j))
  refine ⟨norm_pos_iff.1 (hlong.trans_lt' (by positivity)), fun w hw => ?_⟩
  set d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => R i j - E i j
  have hsplit : ⟪a, w⟫ = Matrix.toEuclideanLin Eᵀ w j + ⟪d, w⟫ := by
    simp only [a, d, PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply,
      RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hshort : ‖d‖ ≤ √n * (κ / (60 * (n : ℝ) ^ 2 * √n)) := by
    rw [EuclideanSpace.norm_eq, ← sqrt_sq (by positivity : 0 ≤ κ / (60 * (n : ℝ) ^ 2 * √n)),
      ← sqrt_mul hn'.le]
    gcongr
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Real.norm_eq_abs] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => pow_le_pow_left₀ (abs_nonneg _) (hclose i) 2
  have herr : |⟪d, w⟫| ≤ κ * ‖w‖ / (60 * (n : ℝ) ^ 2) :=
    ((abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hshort (norm_nonneg w))).trans_eq
      (by field_simp [(Real.sqrt_pos.2 hn').ne'])
  calc |⟪a, w⟫| ≤ κ * ‖w‖ / (100 * (n : ℝ) ^ 2) + κ * ‖w‖ / (60 * (n : ℝ) ^ 2) :=
        hsplit ▸ (abs_add_le ..).trans
          (add_le_add ((PiLp.norm_apply_le _ j).trans (hblind w hw)) herr)
    _ ≤ 1 / (8 * (n : ℝ)) * (κ / (4 * n)) * ‖w‖ := by
        rw [show κ * ‖w‖ / (100 * (n : ℝ) ^ 2) + κ * ‖w‖ / (60 * (n : ℝ) ^ 2) =
            (1 / 100 + 1 / 60) * (κ * ‖w‖ / (n : ℝ) ^ 2) by ring,
          show 1 / (8 * (n : ℝ)) * (κ / (4 * n)) * ‖w‖ =
            1 / 32 * (κ * ‖w‖ / (n : ℝ) ^ 2) by field_simp; ring]
        gcongr; norm_num
    _ ≤ 1 / (8 * (n : ℝ)) * ‖a‖ * ‖w‖ := by gcongr

private theorem trace_le_of_close (hp : TrialParams n κ K) {E R : Matrix (Fin n) (Fin n) ℝ}
    (hclose : ∀ i j, |R i j - E i j| ≤ tol n κ) (hsmall : R.trace < κ / 4) :
    E.trace ≤ 0.26 * κ := by
  have hdiff : E.trace - R.trace ≤ (n : ℝ) * tol n κ := by
    simpa [Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (by linarith [(abs_sub_le_iff.1 (hclose i i)).2] : E i i - R i i ≤ tol n κ)
  have hn : (2 : ℝ) ≤ n := by cast_linarith [hp.two_le]
  have hsq : (1 : ℝ) ≤ √n := Real.one_le_sqrt.2 (by linarith)
  have herr : (n : ℝ) * tol n κ ≤ 0.01 * κ := by
    unfold tol
    have hκ := hp.kappa_pos
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (n : ℝ) ≤ 0.6 * (n : ℝ) ^ 2 * √n := by
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg (n : ℝ))]
    nlinarith
  linarith

private theorem sum_le_exp_neg (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J) :
    ∑ _p : Fin n × Fin n, ENNReal.ofReal (2 * exp (-(J * tol n κ ^ 2 / (2 * K ^ 2)))) +
      ENNReal.ofReal (exp (n - J * (κ / 14) / 2)) ≤ ENNReal.ofReal (exp (-l)) := by
  have ⟨hn, hκ0, hκ1, hK1⟩ := hp
  have hmul : 14400 * ((n : ℝ) + l) * ((n : ℝ) ^ 5 * K ^ 2) ≤ J * κ ^ 2 := by
    linarith [(div_le_iff₀ (pow_pos hκ0 2)).1 (by simpa only [phaseC, Nat.cast_ofNat] using hJ)]
  have hexp : 2 * ((n : ℝ) + l) ≤ (J : ℝ) * tol n κ ^ 2 / (2 * K ^ 2) := by
    rw [tol, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      le_div_iff₀ (by positivity), mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hq : 2 * (n : ℝ) ≤ exp (n / 2) ^ 2 := by
    nlinarith [add_one_le_exp (n / 2 : ℝ), sq_nonneg ((n : ℝ) / 2 - 1), Nat.cast_nonneg (α := ℝ) n]
  have hhoeff := (mul_le_mul (by
    simpa [← pow_mul, ← Real.exp_natCast_mul] using show 4 * (n : ℝ) ^ 2 ≤ (exp (n / 2) ^ 2) ^ 2
      by nlinarith) (exp_le_exp.2 (show -(J * tol n κ ^ 2 / (2 * K ^ 2)) ≤ -(2 * (n : ℝ)) + -l
        by linarith)) (exp_pos _).le (exp_pos _).le).trans_eq
    (by rw [← exp_add, show 2 * (2 * ((n : ℝ) / 2)) + (-(2 * (n : ℝ)) + -l) = -l by ring])
  have hJk : 100 * ((n : ℝ) + l) ≤ J * κ := by
    nlinarith [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 5)
      (Nat.one_le_cast.2 (Nat.le_of_succ_le hn))) (one_le_pow₀ (n := 2) hK1),
      mul_nonneg (Nat.cast_nonneg J) hκ0.le]
  ennreal_to_real
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    ← sq, Nat.cast_pow]
  linarith [((exp_le_exp.2 (show (n : ℝ) - J * (κ / 14) / 2 ≤ -1 + -l by linarith)).trans_eq
    (exp_add (-1) (-l))).trans (mul_le_mul_of_nonneg_right
      (by simpa only [Nat.cast_one, pow_one] using Real.exp_le_half_pow 1 le_rfl) (exp_pos _).le)]

private theorem pos_runs (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J) : (0 : ℝ) < J := by
  have : 0 < n := by have := hp.two_le; omega
  have := hp.kappa_pos; have : 0 < K := zero_lt_one.trans_le hp.one_le_K
  exact lt_of_lt_of_le (by unfold phaseC; positivity) hJ

private theorem cover (hp : TrialParams n κ K) (hpos : (0 : ℝ) < J)
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ)
    {μ : Fin J → Measure (TrialOut n V)} {ω : Fin J → TrialOut n V}
    (hok : Regular toVec L M r μ ω) {G : Set (EuclideanSpace ℝ (Fin n)) → Prop}
    (hbad : ¬ (PhaseGood M W κ (meanOut ω) (setOut toVec ω) ∧
      ((meanOut ω).trace < κ / 4 → G (setOut toVec ω)))) :
    ((∃ p : Fin n × Fin n,
        J * tol n κ < |∑ j, ((ω j).1 p.1 p.2 - ∫ o, o.1 p.1 p.2 ∂μ j)|) ∨
      SmallTraces κ μ ∧ ¬ W ≤ Submodule.span ℝ (setOut toVec ω)) ∨
    SmallTraces κ μ ∧ ¬ G (setOut toVec ω) ∧
      ∀ u ∈ setOut toVec ω, u ∈ M ∧ ‖u‖ ≤ r := by
  by_contra hgood
  simp only [not_or, not_exists, not_and, not_lt, Prod.forall] at hgood
  set E := (J : ℝ)⁻¹ • ∑ j, meanMat (μ j) with hE
  have hentries (i i') : |meanOut ω i i' - E i i'| ≤ tol n κ := by
    simpa only [meanOut, hE, meanMat, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
      smul_eq_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.2 hpos),
      inv_mul_le_iff₀ hpos] using hgood.1.1 i i'
  have hblind (w) (hw : w ∈ W) : ‖Matrix.toEuclideanLin Eᵀ w‖ ≤ κ * ‖w‖ / (100 * (n : ℝ) ^ 2) := by
    rw [hE, transpose_smul, transpose_sum, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hpos]
    simpa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => (h _ (hok j).1).blind w hw)
  have hsmall (htr : (meanOut ω).trace < κ / 4) : SmallTraces κ μ := by
    simpa [hE, SmallTraces, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, inv_mul_le_iff₀ hpos]
      using trace_le_of_close hp hentries htr
  refine hbad ⟨⟨fun hlarge j htop => ?_, fun t => by_contra fun hm => hgood.1.2 (hsmall t) hm⟩,
    fun t => by_contra fun hG => hgood.2 (hsmall t) hG fun _ ⟨j, u, hu, e⟩ => e ▸ (hok j).2.2 u hu⟩
  have hdir := nearOrth_col_of_close hp.kappa_pos (fun i => hentries i j) hblind hlarge htop
  exact ⟨hdir.1, (PiLp.ext fun k => by simp [meanOut, Matrix.sum_apply] :
      WithLp.toLp 2 ((meanOut ω).col j) = (J : ℝ)⁻¹ • ∑ i, WithLp.toLp 2 ((ω i).1.col j)) ▸
    smul_mem _ _ (sum_mem fun i _ => (hok i).2.1 j), hdir.2⟩

private theorem rare_of_further [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ)
    {G : Set (EuclideanSpace ℝ (Fin n)) → Prop} {e : ℝ≥0∞}
    (hG : Rare L J (fun μ ω => (∀ j, μ j ∈ L) ∧ SmallTraces κ μ ∧ ¬ G (setOut toVec ω) ∧
      ∀ u ∈ setOut toVec ω, u ∈ M ∧ ‖u‖ ≤ r) e) :
    Rare L J (fun μ ω => Regular toVec L M r μ ω ∧
      ¬ (PhaseGood M W κ (meanOut ω) (setOut toVec ω) ∧
        ((meanOut ω).trace < κ / 4 → G (setOut toVec ω))))
      (ENNReal.ofReal (exp (-l)) + e) :=
  (((Rare.exists_fintype fun p : Fin n × Fin n =>
    Rare.azuma (J := J) (measurable_outEntry p.1 p.2) (zero_lt_one.trans_le hp.one_le_K)
      (tol_pos hp).le fun μ hμ => ⟨(h μ hμ).prob, (h μ hμ).mom.mono fun _ h => h p.1 p.2⟩).or
    (rare_escapes (toVec := toVec) (J := J) (fun S => (Submodule.span ℝ S : Set _))
      (J * (κ / 14)) n fun μ hμ => (h μ hμ).prob)).or hG).mono (fun _ ω ⟨hok, hbad⟩ =>
    (cover hp (pos_runs hp hl hJ) h hok hbad).imp (Or.imp (fun ⟨p, hlt⟩ => ⟨p, hlt.le⟩)
      fun ⟨hsmall, hmiss⟩ =>
        let hesc := (grows_span W).escapes (toVec := toVec) hp.kappa_pos
          (fun j S hS => (h _ (hok j).1).dich (Submodule.span ℝ S) hS) hsmall hmiss
        ⟨hesc.1, Nat.cast_le.2 (hesc.2.trans_lt ((Submodule.finrank_lt_finrank_of_lt
          (lt_top_iff_ne_top.2 fun (ht : Submodule.span ℝ (setOut toVec ω) = ⊤) =>
            hmiss (ht ▸ le_top))).trans_eq
              ((finrank_top ℝ _).trans finrank_euclideanSpace_fin))).le⟩)
      fun hrest => ⟨fun j => (hok j).1, hrest⟩) (add_le_add (sum_le_exp_neg hp hl hJ) le_rfl)

private theorem ae_regular_pi {μ : Fin J → Measure (TrialOut n V)}
    (h : ∀ j, IsTrialLaw toVec M W r κ K (μ j)) :
    ∀ᵐ ω ∂Measure.pi μ, Regular toVec (Set.range μ) M r μ ω := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => (h j).prob
  refine ae_all_iff.2 fun j => ?_
  filter_upwards [(measurePreserving_eval μ j).quasiMeasurePreserving.ae
    ((h j).cols.and (h j).vec)] with ω hok
  exact ⟨⟨j, rfl⟩, hok⟩

private theorem adaptiveLIntegral_congr_regular
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ)
    (step : ∀ k, (Fin k → TrialOut n V) → Measure (TrialOut n V))
    (hstep : ∀ k ω, step k ω ∈ L) :
    ∀ {k} {f g : (Fin k → TrialOut n V) → ℝ≥0∞},
      (∀ ω, Regular toVec L M r (historyLaws step ω) ω → f ω = g ω) →
      adaptiveLIntegral step k f = adaptiveLIntegral step k g
  | 0, _, _, hfg => hfg Fin.elim0 fun j => Fin.elim0 j
  | k + 1, _, _, hfg => by
    refine adaptiveLIntegral_congr_regular h step hstep (k := k) fun ω hok =>
      lintegral_congr_ae ?_
    filter_upwards [(h _ (hstep k ω)).cols.and (h _ (hstep k ω)).vec] with a ha
    refine hfg (Fin.cons a ω) (Fin.cases ?_ fun j => ?_)
    · simpa only [historyLaws, Fin.tail_cons, Fin.cons_zero] using ⟨hstep k ω, ha⟩
    · simpa only [historyLaws, Fin.tail_cons, Fin.cons_succ] using hok j

/-- Paper 2 Proposition 6.3 in the adaptive supermartingale form of Remark 8.6. -/
theorem rare_not_phaseGood [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ) :
    Rare L J (fun μ ω => Regular toVec L M r μ ω ∧
      ¬ PhaseGood M W κ (meanOut ω) (setOut toVec ω))
      (ENNReal.ofReal (exp (-l))) := by
  simpa using rare_of_further hp hl hJ h (G := fun _ => True) (e := 0) (Rare.never (by simp))

private theorem measure_pi_le_of_rare_regular {μ : Fin J → Measure (TrialOut n V)}
    {P : (Fin J → TrialOut n V) → Prop} {c : ℝ≥0∞}
    (h : ∀ j, IsTrialLaw toVec M W r κ K (μ j))
    (hrare : Rare (Set.range μ) J (fun ν ω => Regular toVec (Set.range μ) M r ν ω ∧ P ω) c) :
    Measure.pi μ {ω | P ω} ≤ c := by
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j => (h j).prob
  exact (measure_mono_ae (t := {ω | Regular toVec (Set.range μ) M r μ ω ∧ P ω})
      ((ae_regular_pi h).mono fun _ hok hbad => ⟨hok, hbad⟩)).trans
    (hrare.measure_pi_le μ fun j => ⟨j, rfl⟩)

/-- Paper 2 Proposition 6.3 for independent runs (`Measure.pi`): repeating `J` valid trials fails
to satisfy `PhaseGood` with probability at most `exp (-l)`. -/
theorem measure_pi_not_phaseGood_le [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    {μ : Fin J → Measure (TrialOut n V)} (h : ∀ j, IsTrialLaw toVec M W r κ K (μ j)) :
    Measure.pi μ {ω | ¬ PhaseGood M W κ (meanOut ω) (setOut toVec ω)} ≤
      ENNReal.ofReal (exp (-l)) :=
  measure_pi_le_of_rare_regular h (rare_not_phaseGood hp hl hJ fun _ ⟨j, hj⟩ => hj ▸ h j)

/-- Paper 2 Proposition 6.3 / Remark 8.6 for an arbitrary adaptive step kernel choosing conditional
trial laws in `L`: the iterated Lebesgue expectation of failing `PhaseGood` is at most
`exp (-l)`. -/
theorem adaptive_not_phaseGood_le [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ)
    (step : ∀ k, (Fin k → TrialOut n V) → Measure (TrialOut n V))
    (hstep : ∀ k ω, step k ω ∈ L) :
    adaptiveLIntegral step J (fun ω =>
      @ite ℝ≥0∞ (¬ PhaseGood M W κ (meanOut ω) (setOut toVec ω))
        (Classical.propDecidable _) 1 0) ≤ ENNReal.ofReal (exp (-l)) :=
  (adaptiveLIntegral_congr_regular h step hstep fun ω hok => by
    by_cases hP : PhaseGood M W κ (meanOut ω) (setOut toVec ω) <;> simp [hok, hP]).trans_le
    ((rare_not_phaseGood hp hl hJ h).adaptive_le step hstep)

private theorem ncard_le_of_not_consecutive {V₀ : Set ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ v ∈ V₀, (∃ z : ℤ, (z : ℝ) = v) ∧ |v| ≤ x)
    (h' : ∀ v ∈ V₀, ∀ v' ∈ V₀, v - v' ≠ 1) : (V₀.ncard : ℝ) ≤ x + 1 := by
  have hfl (v) (hv : v ∈ V₀) : (⌊v⌋ : ℝ) = v ∧ -(⌊x⌋₊ : ℤ) ≤ ⌊v⌋ ∧ ⌊v⌋ ≤ ⌊x⌋₊ := by
    obtain ⟨⟨z, rfl⟩, hle⟩ := h v hv
    have habs : z.natAbs ≤ ⌊x⌋₊ := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
    rw [Int.floor_intCast]
    exact ⟨rfl, by omega, by omega⟩
  have hne {v v'} (hv : v ∈ V₀) (hv' : v' ∈ V₀) : ⌊v⌋ - ⌊v'⌋ ≠ 1 := fun he =>
    h' v hv v' hv' (by rw [← (hfl v hv).1, ← (hfl v' hv').1]; exact_mod_cast he)
  let half (v : ℝ) : ℕ := ((⌊v⌋ + ⌊x⌋₊) / 2).toNat
  have hcard : V₀.ncard ≤ ⌊x⌋₊ + 1 := by
    rw [← Finset.card_range (⌊x⌋₊ + 1), ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn half (fun v hv => by
        obtain ⟨-, hlo, hhi⟩ := hfl v hv; simp only [half, Finset.coe_range, Set.mem_Iio]; omega)
      fun v hv v' hv' he => ?_
    obtain ⟨heq, hlo, -⟩ := hfl v hv
    obtain ⟨heq', hlo', -⟩ := hfl v' hv'
    rw [← heq, ← heq', show ⌊v⌋ = ⌊v'⌋ by
      have := hne hv hv'; have := hne hv' hv; simp only [half] at he; omega]
  cast_linarith [hcard, Nat.floor_le hx]

private theorem spread_values {μ : Measure (TrialOut n V)}
    {f v : EuclideanSpace ℝ (Fin n)}
    (h : IsTrialLaw toVec M W r κ K μ) (hs : IsSpread toVec M v κ μ)
    (he : ⟪f, v⟫ = 1) {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ HasStep f S) :
    κ ≤ (meanMat μ).trace + 10 * μ.real (Outside toVec {y | ⟪f, y⟫ ∈ (⟪f, ·⟫) '' S}) := by
  have := h.prob
  set X := {y : EuclideanSpace ℝ (Fin n) | ⟪f, y⟫ ∈ (⟪f, ·⟫) '' S}
  have hfree : ∀ x ∈ X ∩ (M : Set _), x + v ∉ X ∩ (M : Set _) := by
    rintro x ⟨⟨u', hu', he' : ⟪f, u'⟫ = ⟪f, x⟫⟩, -⟩
      ⟨⟨u, hu, he'' : ⟪f, u⟫ = ⟪f, x + v⟫⟩, -⟩
    exact hS ⟨u, hu, u', hu', by rw [he', he'', inner_add_right, he, add_sub_cancel_left]⟩
  have hout : μ.real (Outside toVec (X ∩ (M : Set _))) ≤ μ.real (Outside toVec X) :=
    ENNReal.toReal_mono (measure_ne_top μ _) <| measure_mono_ae <|
      h.vec.mono fun _ ho ⟨u, hu, hnot⟩ =>
      ⟨u, hu, fun hx => hnot ⟨hx, (ho u hu).1⟩⟩
  linarith [hs (X ∩ (M : Set _)) Set.inter_subset_right hfree]

/-- Paper 2 Lemma 8.2 in adaptive supermartingale form (Remark 8.6): under `IsTrialLaw` and
`IsSpread`, repeating `J ≥ 200 (r ‖f‖ + l) / κ` trials also achieves `StepGood`. -/
theorem rare_not_stepGood [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l) (hr : 0 ≤ r)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    {f v : EuclideanSpace ℝ (Fin n)} (hf : ∀ u ∈ M, ∃ z : ℤ, (z : ℝ) = ⟪f, u⟫)
    (he : ⟪f, v⟫ = 1) (hJ' : (stepC : ℝ) * (r * ‖f‖ + l) / κ ≤ J)
    (h : ∀ μ ∈ L, IsTrialLaw toVec M W r κ K μ ∧ IsSpread toVec M v κ μ) :
    Rare L J (fun μ ω => Regular toVec L M r μ ω ∧
      ¬ (PhaseGood M W κ (meanOut ω) (setOut toVec ω) ∧
        StepGood κ f (meanOut ω) (setOut toVec ω)))
      (ENNReal.ofReal (2 * exp (-l))) := by
  have hvalues : Rare L J (fun μ ω => (∀ j, μ j ∈ L) ∧ SmallTraces κ μ ∧
      ¬ HasStep f (setOut toVec ω) ∧ ∀ u ∈ setOut toVec ω, u ∈ M ∧ ‖u‖ ≤ r)
      (ENNReal.ofReal (exp (r * ‖f‖ + 1 - J * (κ / 14) / 2))) :=
    (rare_escapes (toVec := toVec) (fun S => {y | ⟪f, y⟫ ∈ (⟪f, ·⟫) '' S}) _ _
      fun μ hμ => (h μ hμ).1.prob).mono (fun μ ω ⟨hmem, hsmall, hopen, hshort⟩ =>
        let hesc := (grows_values f).escapes (toVec := toVec) hp.kappa_pos
          (fun j _ => spread_values (h _ (hmem j)).1 (h _ (hmem j)).2 he) hsmall hopen
        ⟨hesc.1, (Nat.cast_le.2 hesc.2).trans <| ncard_le_of_not_consecutive
          (mul_nonneg hr (norm_nonneg f))
          (fun _ ⟨u, hu, e⟩ => e ▸ ⟨hf u (hshort u hu).1, (abs_real_inner_le_norm ..).trans <|
            (mul_le_mul_of_nonneg_left (hshort u hu).2 (norm_nonneg f)).trans_eq (mul_comm ..)⟩)
          fun _ ⟨u, hu, e⟩ _ ⟨u', hu', e'⟩ hd => hopen ⟨u, hu, u', hu', by
            dsimp only at e e'
            rwa [e, e']⟩⟩) le_rfl
  refine (rare_of_further hp hl hJ (fun μ hμ => (h μ hμ).1) hvalues).mono (fun _ _ => id) ?_
  rw [stepC, Nat.cast_ofNat, div_le_iff₀ hp.kappa_pos] at hJ'
  ennreal_to_real
  linarith [exp_le_exp.2 (show r * ‖f‖ + 1 - J * (κ / 14) / 2 ≤ -l by
    linarith [mul_nonneg hr (norm_nonneg f)])]

/-- Paper 2 Lemma 8.2 for independent runs (`Measure.pi`). -/
theorem measure_pi_not_stepGood_le [Countable V] (hp : TrialParams n κ K) (hl : 1 ≤ l) (hr : 0 ≤ r)
    (hJ : (phaseC : ℝ) * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    {f v : EuclideanSpace ℝ (Fin n)} (hf : ∀ u ∈ M, ∃ z : ℤ, (z : ℝ) = ⟪f, u⟫)
    (he : ⟪f, v⟫ = 1) (hJ' : (stepC : ℝ) * (r * ‖f‖ + l) / κ ≤ J)
    {μ : Fin J → Measure (TrialOut n V)}
    (h : ∀ j, IsTrialLaw toVec M W r κ K (μ j) ∧ IsSpread toVec M v κ (μ j)) :
    Measure.pi μ {ω | ¬ (PhaseGood M W κ (meanOut ω) (setOut toVec ω) ∧
      StepGood κ f (meanOut ω) (setOut toVec ω))} ≤ ENNReal.ofReal (2 * exp (-l)) :=
  measure_pi_le_of_rare_regular (fun j => (h j).1)
    (rare_not_stepGood hp hl hr hJ hf he hJ' fun _ ⟨j, hj⟩ => hj ▸ h j)

end Concentration

/-! ### Section 4: Single-Step Algorithm 6.4 Lemmas and Theorem 6.6 Parameter Schedule -/

section IterateTrials

variable {n : ℕ}

/-- Paper 2 Definition 4.3: a correct answer for lattice `M` and target subspace `W₀` at norm
bound `bound` is either a set of lattice vectors of norm at most `bound` spanning `span ℝ M`
(`.inl S`), or a nonzero vector in `span ℝ M` nearly orthogonal to `W₀` (`.inr a`). -/
@[expose] def CorrectAnswer (M : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (W₀ : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (bound : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) ⊕ EuclideanSpace ℝ (Fin n) → Prop
  | .inl S => (∀ u ∈ S, u ∈ M ∧ ‖u‖ ≤ bound) ∧ Submodule.span ℝ S = Submodule.span ℝ (M : Set _)
  | .inr a => a ≠ 0 ∧ a ∈ Submodule.span ℝ (M : Set _) ∧ NearOrth a W₀

/-- The four branches of Step 2 of Algorithm 6.4 (IterateTrials) at phase index `i` given
empirical mean matrix `R` and returned vector set `S`:
* `column`: `tr R ≥ κ / 4` → return a column of `R` with maximal diagonal entry;
* `outside`: `tr R < κ / 4` and some `u ∈ M` lies outside `span ℝ S` → return its projection onto
  `(span ℝ S)ᗮ`;
* `finish`: `tr R < κ / 4`, `span ℝ M ≤ span ℝ S`, and `i = 0` → return `S`;
* `next`: `tr R < κ / 4`, `span ℝ M ≤ span ℝ S`, and `i ≠ 0` → continue to phase `i - 1`. -/
inductive PassStep (M : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (κ : ℝ) (i : ℕ)
    (R : Matrix (Fin n) (Fin n) ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    Option (Set (EuclideanSpace ℝ (Fin n)) ⊕ EuclideanSpace ℝ (Fin n)) → Prop
  | column {j : Fin n} : κ / 4 ≤ R.trace → (∀ l, R l l ≤ R j j) →
      PassStep M κ i R S (some (.inr (WithLp.toLp 2 (R.col j))))
  | outside {u : EuclideanSpace ℝ (Fin n)} : R.trace < κ / 4 → u ∈ M → u ∉ Submodule.span ℝ S →
      PassStep M κ i R S (some (.inr ((Submodule.span ℝ S)ᗮ.starProjection u)))
  | finish : R.trace < κ / 4 → Submodule.span ℝ (M : Set _) ≤ Submodule.span ℝ S → i = 0 →
      PassStep M κ i R S (some (.inl S))
  | next : R.trace < κ / 4 → Submodule.span ℝ (M : Set _) ≤ Submodule.span ℝ S → i ≠ 0 →
      PassStep M κ i R S none

/-- Single-step deterministic correctness lemma toward Paper 2 Proposition 6.5: whenever phase `i`
at scale `2^i * s₀` (with monotone target subspace `W₀ ≤ Wᵢ`) satisfies `PhaseGood` and all vectors
of `S` lie in `M` with norm at most `b * (2^i * s₀)`, any terminating branch of `PassStep` returns
a `CorrectAnswer` at norm bound `b * s₀`. -/
theorem passStep_correct {M : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {W₀ Wᵢ : Submodule ℝ (EuclideanSpace ℝ (Fin n))} {b s₀ κ : ℝ} {i : ℕ}
    {R : Matrix (Fin n) (Fin n) ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {ans : Set (EuclideanSpace ℝ (Fin n)) ⊕ EuclideanSpace ℝ (Fin n)}
    (hW : W₀ ≤ Wᵢ) (hS : ∀ u ∈ S, u ∈ M ∧ ‖u‖ ≤ b * (2 ^ i * s₀))
    (hgood : PhaseGood M Wᵢ κ R S) (hstep : PassStep M κ i R S (some ans)) :
    CorrectAnswer M W₀ (b * s₀) ans := by
  cases hstep with
  | @column j htr hmax =>
    obtain ⟨hne, hmem, horth⟩ := hgood.dir htr j hmax
    exact ⟨hne, hmem, horth.mono hW⟩
  | @outside u htr hu hout =>
    have hle : Submodule.span ℝ S ≤ Submodule.span ℝ (M : Set _) :=
      Submodule.span_le.2 fun v hv => Submodule.subset_span (hS v hv).1
    have hdecomp :=
      Submodule.starProjection_add_starProjection_orthogonal (K := Submodule.span ℝ S) u
    exact ⟨fun ha0 =>
        hout ((by simpa [ha0] using hdecomp) ▸ Submodule.starProjection_apply_mem _ u),
      (eq_sub_of_add_eq' hdecomp) ▸
        sub_mem (Submodule.subset_span hu) (hle (Submodule.starProjection_apply_mem _ u)),
      (nearOrth_of_mem_orthogonal (Submodule.starProjection_apply_mem (Submodule.span ℝ S)ᗮ u)).mono
        (hW.trans (hgood.span htr))⟩
  | finish _ hspan hi0 =>
    subst hi0
    exact ⟨fun u hu => by simpa only [pow_zero, one_mul] using hS u hu,
      le_antisymm (Submodule.span_le.2 fun v hv => Submodule.subset_span (hS v hv).1) hspan⟩

/-- Single-step deterministic phase-count bound toward Paper 2 Proposition 6.5: for a basis with
maximum Gram–Schmidt norm `g ≤ √2 ^ (n - 1) * d` and `d ≤ r₀` with `0 ≤ r₀`, the starting index
`i₀ = (n - 1) / 2` satisfies `g ≤ 2 ^ (i₀ + 1) * r₀` and `i₀ < n`. -/
theorem startIdx_bound {g d r₀ : ℝ} (hn : 1 ≤ n) (hr₀ : 0 ≤ r₀) (hr : d ≤ r₀)
    (hg : g ≤ √2 ^ (n - 1) * d) :
    g ≤ (2 : ℝ) ^ ((n - 1) / 2 + 1) * r₀ ∧ (n - 1) / 2 < n :=
  ⟨(hg.trans (mul_le_mul_of_nonneg_left hr (by positivity))).trans <|
      (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (n := 2 * ((n - 1) / 2 + 1)) (Real.one_le_sqrt.2 one_le_two) (by omega))
        hr₀).trans_eq
        (by rw [pow_mul, Real.sq_sqrt zero_le_two]),
    by omega⟩

/-- Error exponent `l(n) = n + 2 + ⌈log₂(9 n⁵)⌉` for the Paper 2 Theorem 6.6 parameter schedule. -/
@[expose] def trialL (n : ℕ) : ℕ := n + 2 + Nat.clog 2 (9 * n ^ 5)

/-- Per-phase trial count `J(n, κ, K) = ⌈14400 n⁵ (n + l(n)) K² / κ²⌉` for the Paper 2 Theorem 6.6
parameter schedule. -/
@[expose] noncomputable def trialJ (n : ℕ) (κ K : ℝ) : ℕ :=
  ⌈(phaseC : ℝ) * n ^ 5 * (n + trialL n) * K ^ 2 / κ ^ 2⌉₊

/-- Linear upper bound `trialL n ≤ 13 * n` for all `n ≥ 1`. -/
theorem trialL_le (hn : 1 ≤ n) : trialL n ≤ 13 * n := by
  have hclog : Nat.clog 2 (9 * n ^ 5) ≤ 5 * n + 4 := Nat.clog_le_of_le_pow <|
    (Nat.mul_le_mul (by norm_num : 9 ≤ 2 ^ 4)
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5)).trans_eq
      (by rw [← pow_mul, ← pow_add]; ring_nf)
  unfold trialL
  omega

/-- Polynomial bound on the per-phase trial count `trialJ n κ K`. -/
theorem trialJ_le {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K) :
    trialJ n κ K ≤ 14 * phaseC * n ^ 6 * ⌈K⌉₊ ^ 2 * ⌈κ⁻¹⌉₊ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trialJ]
  have hl : (trialL n : ℝ) ≤ 13 * n := by exact_mod_cast trialL_le hn
  refine Nat.ceil_le.2 ?_
  rw [div_eq_mul_inv, ← inv_pow]
  have hK' := Nat.le_ceil K
  have hκ' := Nat.le_ceil κ⁻¹
  exact (show (phaseC : ℝ) * n ^ 5 * (n + trialL n) * K ^ 2 * (κ⁻¹) ^ 2 ≤
      (phaseC : ℝ) * n ^ 5 * (n + 13 * n) * (⌈K⌉₊ : ℝ) ^ 2 * (⌈κ⁻¹⌉₊ : ℝ) ^ 2 by gcongr).trans_eq
    (by push_cast; ring)

/-- Core numeric inequality underlying Paper 2 Theorem 6.6:
`9 n⁵ exp (-trialL n) ≤ 2⁻¹ ^ (n + 2)`. -/
theorem trialL_spec (n : ℕ) :
    9 * (n : ℝ) ^ 5 * exp (-(trialL n : ℝ)) ≤ (2⁻¹ : ℝ) ^ (n + 2) := by
  have hdiv : 9 * (n : ℝ) ^ 5 * ((2 : ℝ) ^ Nat.clog 2 (9 * n ^ 5))⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ (by positivity)).2 <| by
      simpa only [one_mul] using
        (by exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (9 * n ^ 5) :
          (9 * n ^ 5 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (9 * n ^ 5))
  exact (mul_le_mul_of_nonneg_left
      (one_div (2 : ℝ) ▸ Real.exp_le_half_pow (trialL n) le_rfl) (by positivity)).trans <|
    (by unfold trialL; rw [pow_add, mul_comm ((2⁻¹ : ℝ) ^ (n + 2)), ← mul_assoc,
          inv_pow (2 : ℝ) (Nat.clog 2 (9 * n ^ 5))] :
      _ = (9 * (n : ℝ) ^ 5 * ((2 : ℝ) ^ Nat.clog 2 (9 * n ^ 5))⁻¹) * (2⁻¹ : ℝ) ^ (n + 2)).le.trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv (by positivity))

end IterateTrials

/-! ### Section 5: Concrete Non-Vacuity Witnesses (`n = 2`, `ℤ² ⊂ ℝ²`) -/

private example :
    let toVec : (Fin 2 → ℚ) → EuclideanSpace ℝ (Fin 2) := fun u =>
      WithLp.toLp 2 (fun i => (u i : ℝ))
    let q₀ : Fin 2 → ℚ := ![1, 0]
    let e₀ : EuclideanSpace ℝ (Fin 2) := toVec q₀
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let M : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀, e₁}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    let μ : Measure (TrialOut 2 (Fin 2 → ℚ)) := Measure.dirac (R₀, ⟨some q₀⟩)
    TrialParams 2 (1 / 2) 1 ∧
      IsTrialLaw toVec M W 1 (1 / 2) 1 μ ∧
      (Measure.pi fun _ : Fin (trialJ 2 (1 / 2) 1) => μ)
        {ω | ¬ PhaseGood M W (1 / 2) (meanOut ω) (setOut toVec ω)} ≤
        ENNReal.ofReal (exp (-(trialL 2 : ℝ))) := by
  intro toVec q₀ e₀ e₁ M W R₀ μ
  have hp : TrialParams 2 (1 / 2) 1 := ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩
  have hM_top : Submodule.span ℝ (M : Set (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    refine eq_top_iff.2 fun x _ => (show x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ by
      ext i
      fin_cases i <;> simp [e₀, toVec, q₀, e₁]) ▸
      add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span (Or.inl rfl))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Submodule.subset_span (Or.inr rfl))))
  have hmean : meanMat μ = R₀ := Matrix.ext fun _ _ => by simp [meanMat, μ, integral_dirac]
  have htrial : IsTrialLaw toVec M W 1 (1 / 2) 1 μ := by
    refine ⟨inferInstance, .of_forall fun _ _ => hM_top ▸ Submodule.mem_top, ?_, ?_, ?_, ?_⟩
    · have hm : MeasurableSet {o : TrialOut 2 (Fin 2 → ℚ) |
          ∀ u, o.2.val = some u → toVec u ∈ M ∧ ‖toVec u‖ ≤ 1} :=
        measurable_snd (MeasurableSet.of_discrete
          (s := {r : TrialRet (Fin 2 → ℚ) | ∀ u, r.val = some u → toVec u ∈ M ∧ ‖toVec u‖ ≤ 1}))
      dsimp only [μ]
      rw [ae_dirac_iff hm]
      intro u hu
      obtain rfl := Option.some.inj hu
      refine ⟨Submodule.subset_span (Or.inl rfl), ?_⟩
      rw [EuclideanSpace.norm_eq]
      simp [toVec, q₀, Fin.sum_univ_two]
    · intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [hmean, show Matrix.toEuclideanLin R₀ᵀ (c • e₀) = 0 by
        ext i
        fin_cases i <;> simp [R₀, e₀, toVec, q₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two], norm_zero]
      positivity
    · intro S _
      rw [show (meanMat μ).trace = 1 by
        simp [hmean, R₀, Matrix.trace, Matrix.diag, Fin.sum_univ_two]]
      linarith [measureReal_nonneg (μ := μ) (s := Outside toVec (S : Set _))]
    · have hm : MeasurableSet {o : TrialOut 2 (Fin 2 → ℚ) | ∀ i j, |o.1 i j| ≤ 1} :=
        (show {o : TrialOut 2 (Fin 2 → ℚ) | ∀ i j, |o.1 i j| ≤ 1} =
            ⋂ i, ⋂ j, (fun o : TrialOut 2 (Fin 2 → ℚ) => |o.1 i j|) ⁻¹' Set.Iic 1 from
          Set.ext fun _ => by simp) ▸
        MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          (continuous_abs.measurable.comp (measurable_outEntry i j)) measurableSet_Iic
      dsimp only [μ]
      rw [ae_dirac_iff hm]
      intro i j
      fin_cases i <;> fin_cases j <;> simp [R₀]
  have hl : (1 : ℝ) ≤ trialL 2 := by
    exact_mod_cast (show 1 ≤ trialL 2 by
      unfold trialL
      omega)
  exact ⟨hp, htrial, measure_pi_not_phaseGood_le hp hl (Nat.le_ceil _)
    (fun _ : Fin (trialJ 2 (1 / 2) 1) => htrial)⟩

private example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let M : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀, e₁}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
    CorrectAnswer M W 1 (.inr (WithLp.toLp 2 (R₀.col 1))) ∧
      CorrectAnswer M W 1 (.inr ((Submodule.span ℝ {e₀})ᗮ.starProjection e₁)) := by
  intro e₀ e₁ M W R₀
  have hS : ∀ u ∈ ({e₀} : Set _), u ∈ M ∧ ‖u‖ ≤ 1 * (2 ^ 0 * 1) := by
    rintro u rfl
    refine ⟨Submodule.subset_span (Or.inl rfl), ?_⟩
    rw [EuclideanSpace.norm_eq]
    simp [e₀, Fin.sum_univ_two]
  have hgood₀ : PhaseGood M W (1 / 2) R₀ {e₀} := by
    refine ⟨fun _ j hmax => ?_, fun htr => by
      simp [R₀, Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr
      linarith⟩
    have hj1 : j = 1 := by
      fin_cases j
      · have h01 := hmax 1
        simp [R₀] at h01
        norm_num at h01
      · rfl
    subst hj1
    refine ⟨fun h0 => by
        simpa [R₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) h0,
      (show WithLp.toLp 2 (R₀.col 1) = e₁ by
        ext i
        fin_cases i <;> simp [R₀, e₁]) ▸ Submodule.subset_span (Submodule.subset_span (Or.inr rfl)),
      fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [show ⟪WithLp.toLp 2 (R₀.col 1), c • e₀⟫ = 0 by simp [R₀, e₀, PiLp.inner_apply], abs_zero]
    positivity
  have hcol := passStep_correct (W₀ := W) (Wᵢ := W) (b := 1) (s₀ := 1) (i := 0) le_rfl hS hgood₀
    (PassStep.column (j := 1) (by
        simp only [R₀, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.diagonal_apply_eq]
        norm_num)
      (fun i => by fin_cases i <;> simp [R₀]))
  have hgood₁ : PhaseGood M W (1 / 2) (0 : Matrix (Fin 2) (Fin 2) ℝ) {e₀} :=
    ⟨fun htr => by
        simp only [Matrix.trace_zero] at htr
        linarith,
      fun _ => le_rfl⟩
  have hout := passStep_correct (W₀ := W) (Wᵢ := W) (b := 1) (s₀ := 1) (i := 0) le_rfl hS hgood₁
    (PassStep.outside (by
        simp only [Matrix.trace_zero]
        norm_num)
      (Submodule.subset_span (Or.inr rfl)) fun hmem => by
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
        simpa [e₀, e₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp 1) hc)
  exact ⟨hcol, hout⟩

private example :
    let toVec : (Fin 2 → ℚ) → EuclideanSpace ℝ (Fin 2) := fun u =>
      WithLp.toLp 2 (fun i => (u i : ℝ))
    let q₀ : Fin 2 → ℚ := ![1, 0]
    let e₀ : EuclideanSpace ℝ (Fin 2) := toVec q₀
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let M : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ {e₀, e₁}
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    let p₀ : TrialOut 2 (Fin 2 → ℚ) := (0, ⟨some 0⟩)
    let p₁ : TrialOut 2 (Fin 2 → ℚ) := (0, ⟨some q₀⟩)
    let μ : Measure (TrialOut 2 (Fin 2 → ℚ)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac p₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac p₁
    IsTrialLaw toVec M W 1 (1 / 2) 1 μ ∧ IsSpread toVec M e₀ (1 / 2) μ ∧
      (Measure.pi fun _ : Fin (trialJ 2 (1 / 2) 1) => μ)
        {ω | ¬ (PhaseGood M W (1 / 2) (meanOut ω) (setOut toVec ω) ∧
          StepGood (1 / 2) e₀ (meanOut ω) (setOut toVec ω))} ≤
        ENNReal.ofReal (2 * exp (-(trialL 2 : ℝ))) := by
  intro toVec q₀ e₀ e₁ M W p₀ p₁ μ
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e₀, toVec, q₀, Fin.sum_univ_two]
  have hae : ∀ᵐ o ∂μ, o = p₀ ∨ o = p₁ := by simp [ae_iff, μ]
  have hmean : meanMat μ = 0 := Matrix.ext fun i j =>
    integral_eq_zero_of_ae (hae.mono fun o ho => by rcases ho with rfl | rfl <;> rfl)
  have hhalf (p) (s : Set (TrialOut 2 (Fin 2 → ℚ))) (hp : p ∈ s)
      (hle : (1 / 2 : ℝ≥0∞) • Measure.dirac p ≤ μ) : (1 / 2 : ℝ) ≤ μ.real s :=
    (by rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] :
      (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞).toReal) ▸ ENNReal.toReal_mono (measure_ne_top μ s)
        (by simpa [Measure.dirac_apply_of_mem hp] using hle s)
  have hto0 : toVec 0 = 0 := PiLp.ext fun _ => by simp [toVec]
  have hcol0 (j : Fin 2) : WithLp.toLp 2 ((0 : Matrix (Fin 2) (Fin 2) ℝ).col j) = 0 :=
    PiLp.ext fun _ => rfl
  have htrial : IsTrialLaw toVec M W 1 (1 / 2) 1 μ := by
    refine ⟨hprob, hae.mono fun o ho j => by
        rcases ho with rfl | rfl <;> exact hcol0 j ▸ zero_mem _,
      hae.mono fun o ho u hu => ?_,
      fun w _ => (by simp [hmean] : ‖Matrix.toEuclideanLin (meanMat μ)ᵀ w‖ = 0) ▸ by positivity,
      fun S hW => ?_, hae.mono fun o ho i j => by rcases ho with rfl | rfl <;> simp [p₀, p₁]⟩
    · rcases ho with rfl | rfl
      · obtain rfl := Option.some.inj hu
        exact ⟨hto0 ▸ zero_mem _, by simp [hto0]⟩
      · obtain rfl := Option.some.inj hu
        exact ⟨Submodule.subset_span (Or.inl rfl), he₀_norm.le⟩
    · have hout : p₁ ∈ Outside toVec (S : Set _) :=
        ⟨q₀, rfl, fun hm => hW (Submodule.span_le.2 (Set.singleton_subset_iff.2 hm))⟩
      linarith [hhalf p₁ _ hout (Measure.le_add_left le_rfl),
        show (meanMat μ).trace = 0 by simp [hmean]]
  have hspread : IsSpread toVec M e₀ (1 / 2) μ := fun S _ hfree => by
    have hge : (1 / 2 : ℝ) ≤ μ.real (Outside toVec S) := by
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S
      · exact hhalf p₁ _ ⟨q₀, rfl, by simpa [e₀] using hfree 0 h0⟩ (Measure.le_add_left le_rfl)
      · exact hhalf p₀ _ ⟨0, rfl, hto0.symm ▸ h0⟩ (Measure.le_add_right le_rfl)
    linarith [show (meanMat μ).trace = 0 by simp [hmean]]
  have hf : ∀ u ∈ M, ∃ z : ℤ, (z : ℝ) = ⟪e₀, u⟫ := fun u hu => Submodule.span_induction
    (fun _ hx => hx.elim
      (fun h => ⟨1, by rw [h, real_inner_self_eq_norm_sq, he₀_norm, one_pow, Int.cast_one]⟩)
      (fun h => ⟨0, by
        simp [Set.mem_singleton_iff.1 h, e₀, e₁, toVec, q₀, PiLp.inner_apply, Fin.sum_univ_two]⟩))
    ⟨0, by simp⟩
    (fun _ _ _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩ => ⟨zx + zy, by simp [inner_add_right, ← hzx, ← hzy]⟩)
    (fun c _ _ ⟨zx, hzx⟩ => ⟨c * zx, by simp [inner_smul_right_eq_smul, zsmul_eq_mul, ← hzx]⟩) hu
  have hp : TrialParams 2 (1 / 2) 1 := ⟨le_rfl, by norm_num, by norm_num, le_rfl⟩
  have hl : (1 : ℝ) ≤ trialL 2 := Nat.one_le_cast.2 (Nat.le_add_right_of_le (by omega))
  have hJ' : (stepC : ℝ) * (1 * ‖e₀‖ + trialL 2) / (1 / 2) ≤ trialJ 2 (1 / 2) 1 := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [he₀_norm, stepC, phaseC]
    norm_num
    linarith
  exact ⟨htrial, hspread, measure_pi_not_stepGood_le hp hl zero_le_one (Nat.le_ceil _) hf
    (by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]) hJ'
    (fun _ => ⟨htrial, hspread⟩)⟩

end Cslib.Crypto.GaussianTrials
