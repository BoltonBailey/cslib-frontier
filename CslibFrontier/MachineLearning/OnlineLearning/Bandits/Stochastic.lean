/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.Bandits.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Tactic.Linarith

/-!
# Stochastic multi-armed bandits and Wald's regret decomposition

Following [AuerCesaBianchiFischer2002, §2] (locator not re-verified against primary PDF), a
stationary `[0, 1]`-**reward** stochastic `K`-armed bandit (`StochasticBandit ι`) equips each arm
`i : ι` with an arbitrary probability measure `B.law i` on `ℝ` supported a.e. in `[0, 1]`, and
successive plays of arm `i` yield independent draws from `B.law i` (`B.sampleMeasure T`).

**Loss vs. reward convention:** `StochasticBandit` uses `[0, 1]`-bounded **rewards**, so
`StochasticBandit.pseudoRegret` measures reward gap-weighted pulls `∑ i, (μ* - μ_i) * 𝔼[N_i(T)]`
(contrast `ObliviousBandit.pseudoRegret` in `Bandits.Oblivious`, which uses `[0, 1]`-bounded
**losses**). A `[0, 1]`-loss stochastic bandit enters this interface via
`StochasticBandit.ofLossLaw`, pushing each arm's loss measure forward along `x ↦ 1 - x` so that
reward gaps equal loss suboptimality gaps (`ofLossLaw_gap`).

For every Borel-measurable deterministic policy (`MeasurablePolicy`, extending
`DeterministicPolicy` with `DeterministicPolicy.IsMeasurable`), the arm decisions, pull counts, and
observed rewards along `runStochastic pol X t` are measurable and Bochner-integrable
(`measurable_runStochastic_arms_and_vals`, `measurableSet_choose_runStochastic`,
`measurable_pullCount`, `StochasticBandit.integrable_pullCount`,
`StochasticBandit.integrable_reward`), and Wald's identity
(`StochasticBandit.expectedReward_eq_sum_mean`, `StochasticBandit.stochasticRegret_eq_pseudoRegret`)
identifies expected cumulative regret `T * μ* - 𝔼[∑_{t < T} r_t]` with the gap-weighted pull sum
`∑ i, Δ_i * 𝔼[N_i(T)]`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.Bandits.DeterministicPolicy.IsMeasurable`: Borel
  measurability of a deterministic bandit policy on finite-length transcripts.
* `Cslib.MachineLearning.OnlineLearning.Bandits.MeasurablePolicy`: a `DeterministicPolicy` bundled
  with `DeterministicPolicy.IsMeasurable`, ensuring well-defined Bochner integrals for pull counts
  and cumulative rewards.
* `Cslib.MachineLearning.OnlineLearning.Bandits.StochasticBandit`: stationary `[0, 1]`-reward
  stochastic bandit environment, successive-play sample space, reward-convention expected /
  pseudo-regret, and loss-law conversion `StochasticBandit.ofLossLaw`.
* `Cslib.MachineLearning.OnlineLearning.Bandits.runStochastic`: deterministic execution against a
  successive-play reward stack.

## Main results

* `Cslib.MachineLearning.OnlineLearning.Bandits.measurable_runStochastic_arms_and_vals`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.measurableSet_choose_runStochastic`: measurability
  of trajectories and round-by-round arm choices.
* `Cslib.MachineLearning.OnlineLearning.Bandits.StochasticBandit.ofLossLaw_mean`,
  `Cslib.MachineLearning.OnlineLearning.Bandits.StochasticBandit.ofLossLaw_gap`: mean and
  suboptimality-gap conversion from `[0, 1]`-loss laws to `[0, 1]`-reward bandits.
* `Cslib.MachineLearning.OnlineLearning.Bandits.StochasticBandit.expectedReward_eq_sum_mean`:
  Wald's identity for stochastic bandits.
* `Cslib.MachineLearning.OnlineLearning.Bandits.StochasticBandit.stochasticRegret_eq_pseudoRegret`:
  gap decomposition of stochastic regret.

## References

* [P. Auer, N. Cesa-Bianchi, P. Fischer, *Finite-Time Analysis of the Multiarmed Bandit
  Problem*][AuerCesaBianchiFischer2002]
* [S. Bubeck, N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-Armed Bandit
  Problems*][BubeckCesaBianchi2012]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.Bandits

open Finset MeasureTheory
open scoped BigOperators

/-! ### Policy measurability -/

/-- A deterministic bandit policy is Borel-measurable if, for every history length `t` and past arm
sequence `arms : Fin t → ι`, each decision fiber `{vals : Fin t → ℝ | pol.choose ... = i}` is
measurable. -/
def DeterministicPolicy.IsMeasurable {ι : Type*} (pol : DeterministicPolicy ι) : Prop :=
  ∀ (t : ℕ) (arms : Fin t → ι) (i : ι),
    MeasurableSet {vals : Fin t → ℝ | pol.choose (List.ofFn fun r => ⟨arms r, vals r⟩) = i}

theorem DeterministicPolicy.isMeasurable_def {ι : Type*} (pol : DeterministicPolicy ι) :
    pol.IsMeasurable = ∀ (t : ℕ) (arms : Fin t → ι) (i : ι),
      MeasurableSet {vals : Fin t → ℝ | pol.choose (List.ofFn fun r => ⟨arms r, vals r⟩) = i} := by
  rw [IsMeasurable]

/-- Flipping feedback polarity via `v ↦ 1 - v` preserves Borel measurability of deterministic
bandit policies. -/
theorem DeterministicPolicy.IsMeasurable.flipFeedback {ι : Type*}
    {pol : DeterministicPolicy ι} (hpol : pol.IsMeasurable) :
    pol.flipFeedback.IsMeasurable := by
  rw [isMeasurable_def] at hpol ⊢
  intro t arms i
  have hpre :
      {vals : Fin t → ℝ | pol.flipFeedback.choose (List.ofFn fun r => ⟨arms r, vals r⟩) = i} =
        (fun (vals : Fin t → ℝ) (r : Fin t) => 1 - vals r) ⁻¹'
          {vals : Fin t → ℝ | pol.choose (List.ofFn fun r => ⟨arms r, vals r⟩) = i} := by
    ext vals
    simp [DeterministicPolicy.flipFeedback_choose, List.map_ofFn, Function.comp_def]
  rw [hpre]
  exact (Measurable.of_eval fun r => measurable_const.sub (measurable_pi_apply r)) (hpol t arms i)

/-- A Borel-measurable deterministic partial-information bandit policy: extends
`DeterministicPolicy` with measurability of every history-to-arm decision fiber
(`DeterministicPolicy.IsMeasurable`). Bundling measurability ensures that pull counts and
cumulative rewards along `runStochastic` are Bochner-integrable under
`StochasticBandit.sampleMeasure`, preventing `MeasureTheory.integral_undef` from silently
collapsing non-measurable policies to `0`. -/
structure MeasurablePolicy (ι : Type*) extends DeterministicPolicy ι where
  /-- Every decision fiber `{vals : Fin t → ℝ | choose ... = i}` is Borel measurable. -/
  isMeasurable : toDeterministicPolicy.IsMeasurable

instance {ι : Type*} : CoeOut (MeasurablePolicy ι) (DeterministicPolicy ι) :=
  ⟨MeasurablePolicy.toDeterministicPolicy⟩

/-! ### Stochastic bandit protocol and Wald's regret decomposition -/

section Stochastic

/-- A stationary stochastic `K`-armed bandit problem with `[0, 1]`-bounded rewards
([AuerCesaBianchiFischer2002, §2, Theorem 1]; [BubeckCesaBianchi2012, §2.1], locators not
re-verified against primary PDF): each arm `i : ι` has a probability measure `law i` on `ℝ`
supported almost surely in `[0, 1]`. -/
structure StochasticBandit (ι : Type*) where
  /-- Reward probability distribution of each arm `i`. -/
  law : ι → Measure ℝ
  /-- Each arm's reward law is a probability measure. -/
  isProb : ∀ i, IsProbabilityMeasure (law i)
  /-- Rewards lie almost surely in `[0, 1]`. -/
  mem_unitInterval : ∀ i, ∀ᵐ x ∂(law i), x ∈ Set.Icc (0 : ℝ) 1

attribute [instance] StochasticBandit.isProb

/-- Execute deterministic policy `pol` for `t` rounds against a successive-play reward table
`X : ι × Fin T → ℝ` ([AuerCesaBianchiFischer2002, §2]): the `(s + 1)`-th pull of arm `a`
(`s = pullCount hist a < T`) yields reward `X (a, ⟨s, hs⟩)`. -/
def runStochastic {ι : Type*} [DecidableEq ι] (pol : DeterministicPolicy ι) {T : ℕ}
    (X : ι × Fin T → ℝ) : ℕ → List (BanditStep ι)
  | 0 => []
  | t + 1 =>
      let hist := runStochastic pol X t
      let a := pol.choose hist
      let s := pullCount hist a
      hist ++ [⟨a, if hs : s < T then X (a, ⟨s, hs⟩) else 0⟩]

section RunProperties

variable {ι : Type*} [DecidableEq ι] (pol : DeterministicPolicy ι) {T : ℕ} (X : ι × Fin T → ℝ)

@[simp]
theorem runStochastic_zero : runStochastic pol X 0 = [] := by
  rw [runStochastic]

theorem runStochastic_succ (t : ℕ) :
    runStochastic pol X (t + 1) =
      let hist := runStochastic pol X t
      let a := pol.choose hist
      let s := pullCount hist a
      hist ++ [⟨a, if hs : s < T then X (a, ⟨s, hs⟩) else 0⟩] := by
  rw [runStochastic]

@[simp]
theorem length_runStochastic (t : ℕ) : (runStochastic pol X t).length = t := by
  induction t with
  | zero => simp [runStochastic_zero]
  | succ t ih => simp [runStochastic_succ, ih]

theorem runStochastic_succ_of_lt {t : ℕ} (ht : t < T) :
    runStochastic pol X (t + 1) =
      let hist := runStochastic pol X t
      let a := pol.choose hist
      hist ++ [⟨a, X (a, ⟨pullCount hist a,
        (pullCount_le_length hist a).trans_lt
          (ht.trans_eq' (length_runStochastic pol X t).symm)⟩)⟩] := by
  have hs : pullCount (runStochastic pol X t) (pol.choose (runStochastic pol X t)) < T :=
    (pullCount_le_length _ _).trans_lt (ht.trans_eq' (length_runStochastic pol X t).symm)
  simp only [runStochastic_succ, hs, ↓reduceDIte]

theorem pullCount_runStochastic_mono {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : ι) :
    pullCount (runStochastic pol X t₁) i ≤ pullCount (runStochastic pol X t₂) i := by
  induction h with
  | refl => exact le_rfl
  | @step _ _ ih =>
    rw [runStochastic_succ, pullCount_append]
    exact ih.trans (Nat.le_add_right _ _)

/-- Pull count of arm `i` after `n` rounds equals the number of earlier rounds `t < n` in which
`pol` chose `i`. -/
theorem pullCount_runStochastic_eq_card_filter (n : ℕ) (i : ι) :
    pullCount (runStochastic pol X n) i =
      ((range n).filter fun t => pol.choose (runStochastic pol X t) = i).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [runStochastic_succ, pullCount_append, pullCount_singleton, range_add_one, filter_insert, ih]
    split_ifs <;> simp [card_insert_of_notMem]

/-- If `pol` chooses arm `i` at round `a`, arm `i`'s pull count strictly increases by any later
round `b > a`. -/
theorem pullCount_runStochastic_lt_of_choose {a b : ℕ} {i : ι}
    (hch : pol.choose (runStochastic pol X a) = i) (hlt : a < b) :
    pullCount (runStochastic pol X a) i < pullCount (runStochastic pol X b) i := by
  have hstep : pullCount (runStochastic pol X a) i + 1 ≤
      pullCount (runStochastic pol X (a + 1)) i := by
    simp only [runStochastic_succ, pullCount_append, pullCount_singleton, hch, ↓reduceIte, le_rfl]
  exact (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hstep).trans_le
    (pullCount_runStochastic_mono pol X (Nat.succ_le_of_lt hlt) i)

/-- Per-arm cumulative reward in `runStochastic pol X t` (`t ≤ T`) equals the sum of the first
`pullCount` entries of arm `i`'s reward stack `X (i, ·)`. -/
theorem feedbackSum_runStochastic_eq {t : ℕ} (ht : t ≤ T) (i : ι) :
    feedbackSum (runStochastic pol X t) i =
      ∑ s : Fin T, if (s : ℕ) < pullCount (runStochastic pol X t) i then X (i, s) else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < T := Nat.lt_of_succ_le ht
    rw [runStochastic_succ_of_lt pol X ht', feedbackSum_append, ih ht'.le, feedbackSum_singleton,
      pullCount_append, pullCount_singleton]
    set a := pol.choose (runStochastic pol X t)
    by_cases ha : a = i
    · subst ha
      have hu : pullCount (runStochastic pol X t) a < T :=
        (pullCount_le_length _ a).trans_lt (ht'.trans_eq' (length_runStochastic pol X t).symm)
      rw [ite_eq_left rfl, ite_eq_left rfl, Fin.sum_ite_lt_eq_sum_fin (Nat.succ_le_of_lt hu),
        Fin.sum_ite_lt_eq_sum_fin hu.le, Fin.sum_univ_castSucc]
      rfl
    · simp [ha]

/-- If arm `i` is pulled at most `s` times in the first `t` rounds (`t ≤ T`), modifying `X` at
`(i, s)` does not affect the transcript `runStochastic pol X t`. -/
theorem runStochastic_update_eq_of_pullCount_le {t : ℕ} (ht : t ≤ T) (i : ι) (s : Fin T) (z : ℝ)
    (hle : pullCount (runStochastic pol X t) i ≤ s) :
    runStochastic pol (Function.update X (i, s) z) t = runStochastic pol X t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < T := Nat.lt_of_succ_le ht
    rw [runStochastic_succ_of_lt _ _ ht', runStochastic_succ_of_lt _ _ ht']
    simp only [ih ht'.le ((pullCount_runStochastic_mono pol X (Nat.le_succ t) i).trans hle)]
    rw [Function.update_of_ne]
    rintro hpair
    rcases Prod.mk.inj hpair with ⟨rfl, hfin⟩
    rw [runStochastic_succ_of_lt pol X ht', pullCount_append, pullCount_singleton, ite_eq_left rfl]
      at hle
    have hval : pullCount (runStochastic pol X t) _ = (s : ℕ) := congrArg Fin.val hfin
    omega

/-- Crucial stopping-event invariance: whether arm `i` is pulled at least `s + 1` times in `t ≤ T`
rounds does not depend on the `(s + 1)`-th reward `X (i, s)` of arm `i`. -/
theorem lt_pullCount_runStochastic_update_iff {t : ℕ} (ht : t ≤ T) (i : ι) (s : Fin T) (z : ℝ) :
    (s : ℕ) < pullCount (runStochastic pol (Function.update X (i, s) z) t) i ↔
      (s : ℕ) < pullCount (runStochastic pol X t) i := by
  have hfwd (Y : ι × Fin T → ℝ) (w : ℝ)
      (h : (s : ℕ) < pullCount (runStochastic pol (Function.update Y (i, s) w) t) i) :
      (s : ℕ) < pullCount (runStochastic pol Y t) i :=
    not_le.mp fun hle => (runStochastic_update_eq_of_pullCount_le pol Y ht i s w hle ▸ h).not_ge hle
  exact ⟨hfwd X z, fun h => hfwd (Function.update X (i, s) z) (X (i, s))
    (by simpa only [Function.update_idem, Function.update_eq_self] using h)⟩

/-- Measurability of `{X | pullCount (runStochastic pol X t) a = s}` given measurability of the
individual arm fibers up to round `t`. -/
private theorem measurableSet_pullCount_eq_of_arms {t : ℕ}
    (hA : ∀ r : Fin t, ∀ i : ι,
      MeasurableSet {X : ι × Fin T → ℝ | ((runStochastic pol X t)[r.val]'(by simp)).arm = i})
    (a : ι) (s : ℕ) :
    MeasurableSet {X : ι × Fin T → ℝ | pullCount (runStochastic pol X t) a = s} := by
  have hfun : (fun X : ι × Fin T → ℝ => pullCount (runStochastic pol X t) a) =
      fun X => ∑ r : Fin t,
        if ((runStochastic pol X t)[r.val]'(by simp)).arm = a then 1 else 0 := funext fun X => by
    conv_lhs =>
      rw [show runStochastic pol X t =
        List.ofFn (fun r : Fin t => (runStochastic pol X t)[r.val]'(by simp)) from
          List.ext_getElem (by simp) fun _ _ _ => by simp]
    rw [pullCount_ofFn, card_filter]
  exact (hfun ▸ Finset.measurable_sum univ fun r _ =>
    Measurable.ite (hA r a) measurable_const measurable_const) (measurableSet_singleton s)

/-- Measurability of the round-`t` decision fiber `{X | pol.choose (runStochastic pol X t) = i}`
from measurability of the earlier `t` arms and values. -/
private theorem measurableSet_choose_of_arms_and_vals [Finite ι] (hpol : pol.IsMeasurable) {t : ℕ}
    (hA : ∀ r : Fin t, ∀ i : ι,
      MeasurableSet {X : ι × Fin T → ℝ | ((runStochastic pol X t)[r.val]'(by simp)).arm = i})
    (hV : ∀ r : Fin t,
      Measurable fun X : ι × Fin T → ℝ => ((runStochastic pol X t)[r.val]'(by simp)).value)
    (i : ι) :
    MeasurableSet {X : ι × Fin T → ℝ | pol.choose (runStochastic pol X t) = i} := by
  let _ := Fintype.ofFinite ι
  rw [show {X : ι × Fin T → ℝ | pol.choose (runStochastic pol X t) = i} =
      ⋃ arms : Fin t → ι,
        (⋂ r : Fin t, {X | ((runStochastic pol X t)[r.val]'(by simp)).arm = arms r}) ∩
          (fun X r => ((runStochastic pol X t)[r.val]'(by simp)).value) ⁻¹'
            {vals : Fin t → ℝ | pol.choose (List.ofFn fun r => ⟨arms r, vals r⟩) = i} by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage]
    have hlist (arms : Fin t → ι)
        (harms : ∀ r : Fin t, ((runStochastic pol X t)[r.val]'(by simp)).arm = arms r) :
        (List.ofFn fun r : Fin t =>
          (⟨arms r, ((runStochastic pol X t)[r.val]'(by simp)).value⟩ : BanditStep ι)) =
            runStochastic pol X t :=
      List.ext_getElem (by simp) fun n _ hn2 => by simp [← harms ⟨n, by simpa using hn2⟩]
    exact ⟨fun hX => ⟨_, fun _ => rfl, by simpa [hlist _ fun _ => rfl] using hX⟩,
      fun ⟨arms, harms, hval⟩ => by simpa [hlist arms harms] using hval⟩]
  exact MeasurableSet.iUnion fun arms => (MeasurableSet.iInter fun r => hA r (arms r)).inter
    ((Measurable.of_eval hV) (hpol t arms i))

/-- Indicator-sum decomposition of the reward observed at round `t` of `runStochastic`. -/
private theorem runStochastic_last_value_eq_sum_indicator [Fintype ι] (t : ℕ)
    (X : ι × Fin T → ℝ) :
    ((runStochastic pol X (t + 1))[(Fin.last t).val]'(by simp)).value =
      ∑ a : ι, ∑ s : Fin T,
        Set.indicator ({X | pol.choose (runStochastic pol X t) = a} ∩
          {X | pullCount (runStochastic pol X t) a = s.val}) (fun X => X (a, s)) X := by
  simp only [runStochastic_succ, List.getElem_append_right, length_runStochastic, Fin.val_last,
    le_refl, Nat.sub_self, List.getElem_singleton, Set.indicator_apply, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  rw [sum_eq_single (pol.choose (runStochastic pol X t))
    (fun _ _ ha => sum_eq_zero fun _ _ => ite_eq_right fun h => ha h.1.symm) (by simp)]
  split_ifs with hs₀
  · rw [sum_eq_single ⟨_, hs₀⟩ (fun _ _ hs => ite_eq_right fun h => hs (Fin.ext h.2.symm))
      (by simp)]
    simp only [and_self, ↓reduceIte]
  · exact (sum_eq_zero fun s _ => ite_eq_right fun ⟨_, h2⟩ => hs₀ (h2 ▸ s.isLt)).symm

/-- Measurability of the arm-tuple and value-tuple of `runStochastic pol · t` when
`pol.IsMeasurable`. -/
theorem measurable_runStochastic_arms_and_vals [Finite ι]
    (hpol : pol.IsMeasurable) (t : ℕ) :
    (∀ r : Fin t, ∀ i : ι,
      MeasurableSet {X : ι × Fin T → ℝ | ((runStochastic pol X t)[r.val]'(by simp)).arm = i}) ∧
    (∀ r : Fin t,
      Measurable fun X : ι × Fin T → ℝ => ((runStochastic pol X t)[r.val]'(by simp)).value) := by
  let _ := Fintype.ofFinite ι
  induction t with
  | zero => exact ⟨fun r => r.elim0, fun r => r.elim0⟩
  | succ t ih =>
    obtain ⟨hA, hV⟩ := ih
    have hchoose := measurableSet_choose_of_arms_and_vals pol hpol hA hV
    have hpull := measurableSet_pullCount_eq_of_arms pol hA
    refine ⟨fun r i => Fin.lastCases (by simpa [runStochastic_succ] using hchoose i)
        (fun r₀ => by simpa [runStochastic_succ] using hA r₀ i) r,
      fun r => Fin.lastCases ?_ (fun r₀ => by simpa [runStochastic_succ] using hV r₀) r⟩
    rw [show (fun X : ι × Fin T → ℝ =>
          ((runStochastic pol X (t + 1))[(Fin.last t).val]'(by simp)).value) = _ from
        funext (runStochastic_last_value_eq_sum_indicator pol t)]
    exact Finset.measurable_sum univ fun a _ => Finset.measurable_sum univ fun s _ =>
      (measurable_pi_apply (a, s)).indicator ((hchoose a).inter (hpull a s.val))

/-- Measurability of the round-`t` decision event `{X | pol.choose (runStochastic pol X t) = i}`
when `pol.IsMeasurable`. -/
theorem measurableSet_choose_runStochastic [Finite ι] (hpol : pol.IsMeasurable) (t : ℕ) (i : ι) :
    MeasurableSet {X : ι × Fin T → ℝ | pol.choose (runStochastic pol X t) = i} :=
  let ⟨hA, hV⟩ := measurable_runStochastic_arms_and_vals pol hpol t
  measurableSet_choose_of_arms_and_vals pol hpol hA hV i

theorem measurableSet_pullCount_eq [Finite ι] (hpol : pol.IsMeasurable) (t : ℕ) (i : ι)
    (s : ℕ) :
    MeasurableSet {X : ι × Fin T → ℝ | pullCount (runStochastic pol X t) i = s} :=
  measurableSet_pullCount_eq_of_arms pol (measurable_runStochastic_arms_and_vals pol hpol t).1 i s

theorem measurable_pullCount [Finite ι] (hpol : pol.IsMeasurable) (t : ℕ) (i : ι) :
    Measurable fun X : ι × Fin T → ℝ => pullCount (runStochastic pol X t) i :=
  measurable_to_countable' fun s => measurableSet_pullCount_eq pol (T := T) hpol t i s

theorem measurableSet_lt_pullCount [Finite ι] (hpol : pol.IsMeasurable) (t : ℕ) (i : ι)
    (s : ℕ) :
    MeasurableSet {X : ι × Fin T → ℝ | s < pullCount (runStochastic pol X t) i} :=
  (measurable_pullCount pol (T := T) hpol t i) measurableSet_Ioi

end RunProperties

namespace StochasticBandit

variable {ι : Type*} (B : StochasticBandit ι)

/-- Expected reward `μ_i = ∫ x ∂(B.law i)` of arm `i`. -/
noncomputable def mean (i : ι) : ℝ :=
  ∫ x, x ∂(B.law i)

theorem mean_def (i : ι) : B.mean i = ∫ x, x ∂(B.law i) := by
  rw [mean]

/-- Highest expected reward `μ* = max_i μ_i` among all arms. -/
noncomputable def bestMean [Fintype ι] [Nonempty ι] : ℝ :=
  univ.sup' univ_nonempty B.mean

/-- Suboptimality gap `Δ_i = μ* - μ_i` of arm `i`. -/
noncomputable def gap [Fintype ι] [Nonempty ι] (i : ι) : ℝ :=
  B.bestMean - B.mean i

theorem gap_def [Fintype ι] [Nonempty ι] (i : ι) : B.gap i = B.bestMean - B.mean i := by
  rw [gap]

theorem integrable_id (i : ι) : Integrable id (B.law i) :=
  Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (B.mem_unitInterval i)

theorem mean_mem_Icc (i : ι) : B.mean i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by simpa [mean] using integral_mono_ae (integrable_const (0 : ℝ)) (B.integrable_id i)
        ((B.mem_unitInterval i).mono fun _ hx => hx.1),
    by simpa [mean] using integral_mono_ae (B.integrable_id i) (integrable_const (1 : ℝ))
        ((B.mem_unitInterval i).mono fun _ hx => hx.2)⟩

theorem bestMean_mem_Icc [Fintype ι] [Nonempty ι] : B.bestMean ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty B.mean
  simpa [bestMean, ← hi] using B.mean_mem_Icc i

theorem mean_le_bestMean [Fintype ι] [Nonempty ι] (i : ι) : B.mean i ≤ B.bestMean :=
  le_sup' B.mean (mem_univ i)

theorem gap_nonneg [Fintype ι] [Nonempty ι] (i : ι) : 0 ≤ B.gap i :=
  sub_nonneg.mpr (B.mean_le_bestMean i)

theorem gap_le_one [Fintype ι] [Nonempty ι] (i : ι) : B.gap i ≤ 1 := by
  unfold gap
  linarith [(B.bestMean_mem_Icc).2, (B.mean_mem_Icc i).1]

theorem exists_optimal_arm [Fintype ι] [Nonempty ι] :
    ∃ iStar : ι, B.mean iStar = B.bestMean ∧ B.gap iStar = 0 := by
  obtain ⟨iStar, _, hi⟩ := exists_mem_eq_sup' univ_nonempty B.mean
  exact ⟨iStar, hi.symm, by simp [gap, bestMean, hi]⟩

/-- Product measure on successive-play reward stacks `X : ι × Fin T → ℝ`
([AuerCesaBianchiFischer2002, §2]). -/
noncomputable def sampleMeasure [Fintype ι] (T : ℕ) : Measure (ι × Fin T → ℝ) :=
  Measure.pi fun p => B.law p.1

theorem sampleMeasure_def [Fintype ι] (T : ℕ) :
    B.sampleMeasure T = Measure.pi fun p => B.law p.1 := by
  rw [sampleMeasure]

instance [Fintype ι] (T : ℕ) : IsProbabilityMeasure (B.sampleMeasure T) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun p : ι × Fin T => B.law p.1))

/-- Expected number of times measurable policy `pol` pulls arm `i` over `T` rounds. -/
noncomputable def expectedPulls [Fintype ι] [DecidableEq ι] (pol : MeasurablePolicy ι)
    (T : ℕ) (i : ι) : ℝ :=
  ∫ X, (pullCount (runStochastic pol.toDeterministicPolicy X T) i : ℝ) ∂(B.sampleMeasure T)

theorem expectedPulls_def [Fintype ι] [DecidableEq ι] (pol : MeasurablePolicy ι)
    (T : ℕ) (i : ι) :
    B.expectedPulls pol T i =
      ∫ X, (pullCount (runStochastic pol.toDeterministicPolicy X T) i : ℝ)
        ∂(B.sampleMeasure T) := by
  rw [expectedPulls]

/-- Expected cumulative reward collected by measurable policy `pol` over `T` rounds. -/
noncomputable def expectedReward [Fintype ι] [DecidableEq ι] (pol : MeasurablePolicy ι)
    (T : ℕ) : ℝ :=
  ∫ X, ((runStochastic pol.toDeterministicPolicy X T).map BanditStep.value).sum
    ∂(B.sampleMeasure T)

/-- Expected cumulative regret `T * μ* - 𝔼[∑_{t < T} r_t]` of measurable policy `pol` over `T`
rounds ([AuerCesaBianchiFischer2002, §2]). -/
noncomputable def stochasticRegret [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (pol : MeasurablePolicy ι) (T : ℕ) : ℝ :=
  T * B.bestMean - B.expectedReward pol T

/-- **Reward-convention** pseudo-regret `∑ i, (μ* - μ_i) * 𝔼[N_i(T)]` of measurable policy `pol`
over `T` rounds on the `[0, 1]`-reward stochastic bandit `B`.

Contrast `ObliviousBandit.pseudoRegret` (which uses `[0, 1]`-bounded **losses**); to evaluate a
`[0, 1]`-loss stochastic bandit in this interface, convert via `StochasticBandit.ofLossLaw` (whose
reward gap `gap i` equals the loss gap `λ_i - min_j λ_j`, by `ofLossLaw_gap`). -/
noncomputable def pseudoRegret [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (pol : MeasurablePolicy ι) (T : ℕ) : ℝ :=
  ∑ i : ι, B.gap i * B.expectedPulls pol T i

theorem pseudoRegret_def [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (pol : MeasurablePolicy ι) (T : ℕ) :
    B.pseudoRegret pol T = ∑ i : ι, B.gap i * B.expectedPulls pol T i := by
  rw [pseudoRegret]

/-- Construct a `[0, 1]`-reward `StochasticBandit` from per-arm `[0, 1]`-loss probability measures
`lossLaw` by pushing each arm's loss distribution forward along `x ↦ 1 - x`. -/
noncomputable def ofLossLaw (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1) :
    StochasticBandit ι where
  law i := (lossLaw i).map (fun x : ℝ => 1 - x)
  isProb i := by
    have := hprob i
    have hmeas : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    exact ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  mem_unitInterval i := by
    have hmeas : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    rw [ae_map_iff hmeas.aemeasurable (p := (· ∈ Set.Icc (0 : ℝ) 1)) measurableSet_Icc]
    exact (hmem i).mono fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩

@[simp, scoped grind =]
theorem ofLossLaw_law (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (ofLossLaw lossLaw hprob hmem).law i = (lossLaw i).map (fun x : ℝ => 1 - x) := by
  rw [ofLossLaw]

/-- Under `ofLossLaw`, arm `i`'s expected reward is `1 - λ_i`, where `λ_i = ∫ x ∂(lossLaw i)` is
its expected loss. -/
theorem ofLossLaw_mean (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (ofLossLaw lossLaw hprob hmem).mean i = 1 - ∫ x, x ∂(lossLaw i) := by
  have := hprob i
  rw [mean_def, ofLossLaw_law,
    integral_map (show Measurable (fun x : ℝ => 1 - x) from
        measurable_const.sub measurable_id).aemeasurable
      (f := fun x : ℝ => x) aestronglyMeasurable_id,
    integral_sub (integrable_const (1 : ℝ))
      (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable (hmem i) :
        Integrable (fun x : ℝ => x) _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- Under `ofLossLaw`, the highest expected reward `μ*` equals `1 - min_i λ_i`. -/
theorem ofLossLaw_bestMean [Fintype ι] [Nonempty ι] (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1) :
    (ofLossLaw lossLaw hprob hmem).bestMean =
      1 - univ.inf' univ_nonempty fun i => ∫ x, x ∂(lossLaw i) := by
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ => ?_) ?_
  · rw [ofLossLaw_mean]
    linarith [inf'_le (fun j => ∫ x, x ∂(lossLaw j)) (mem_univ i)]
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_inf' univ_nonempty fun j => ∫ x, x ∂(lossLaw j)
    simpa only [ofLossLaw_mean, hi₀] using (ofLossLaw lossLaw hprob hmem).mean_le_bestMean i₀

/-- Under `ofLossLaw`, arm `i`'s reward suboptimality gap `μ* - μ_i` equals its loss suboptimality
gap `λ_i - min_j λ_j`. -/
theorem ofLossLaw_gap [Fintype ι] [Nonempty ι] (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1) (i : ι) :
    (ofLossLaw lossLaw hprob hmem).gap i =
      (∫ x, x ∂(lossLaw i)) - univ.inf' univ_nonempty fun j => ∫ x, x ∂(lossLaw j) := by
  rw [gap_def, ofLossLaw_bestMean, ofLossLaw_mean]
  linarith

/-- Under `ofLossLaw`, `StochasticBandit.pseudoRegret` equals the loss-gap-weighted expected pull
sum `∑ i, (λ_i - min_j λ_j) * 𝔼[N_i(T)]`. -/
theorem ofLossLaw_pseudoRegret [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (lossLaw : ι → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (lossLaw i))
    (hmem : ∀ i, ∀ᵐ x ∂(lossLaw i), x ∈ Set.Icc (0 : ℝ) 1)
    (pol : MeasurablePolicy ι) (T : ℕ) :
    (ofLossLaw lossLaw hprob hmem).pseudoRegret pol T =
      ∑ i : ι,
        ((∫ x, x ∂(lossLaw i)) - univ.inf' univ_nonempty fun j => ∫ x, x ∂(lossLaw j)) *
          (ofLossLaw lossLaw hprob hmem).expectedPulls pol T i := by
  rw [pseudoRegret_def]
  exact sum_congr rfl fun i _ => by rw [ofLossLaw_gap]

section Wald

variable [Fintype ι] [DecidableEq ι]

/-- Per-arm pull counts of a `MeasurablePolicy` are Bochner-integrable under `B.sampleMeasure T`. -/
theorem integrable_pullCount (pol : MeasurablePolicy ι) (T : ℕ) (i : ι) :
    Integrable (fun X => (pullCount (runStochastic pol.toDeterministicPolicy X T) i : ℝ))
      (B.sampleMeasure T) := by
  refine Integrable.of_mem_Icc 0 T ?_ (ae_of_all _ fun X => ⟨Nat.cast_nonneg _, ?_⟩)
  · exact ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pullCount pol.toDeterministicPolicy pol.isMeasurable T i)).aemeasurable
  · exact_mod_cast (pullCount_le_length _ i).trans_eq
      (length_runStochastic pol.toDeterministicPolicy X T)

theorem expectedPulls_nonneg (pol : MeasurablePolicy ι) (T : ℕ) (i : ι) :
    0 ≤ B.expectedPulls pol T i :=
  integral_nonneg fun _ => Nat.cast_nonneg _

theorem sum_expectedPulls_eq (pol : MeasurablePolicy ι) (T : ℕ) :
    ∑ i : ι, B.expectedPulls pol T i = T := by
  simp_rw [expectedPulls]
  rw [← integral_finsetSum univ fun i _ => B.integrable_pullCount pol T i,
    integral_congr_ae (g := fun _ => (T : ℝ)) (ae_of_all _ fun X =>
      (Nat.cast_sum univ _).symm.trans <| congrArg (Nat.cast : ℕ → ℝ) <|
        (sum_pullCount_eq_length _).trans (length_runStochastic pol.toDeterministicPolicy X T))]
  simp

omit [Fintype ι] in
/-- Pull count as a sum of tail indicators `∑_{s < T} 1_{s < N_i(T)}`. -/
private theorem natCast_pullCount_eq_sum_ite (pol : DeterministicPolicy ι) {T : ℕ}
    (X : ι × Fin T → ℝ) (i : ι) :
    (pullCount (runStochastic pol X T) i : ℝ) =
      ∑ s : Fin T, if (s : ℕ) < pullCount (runStochastic pol X T) i then (1 : ℝ) else 0 := by
  rw [sum_boole,
    Fin.card_filter_lt ((pullCount_le_length _ i).trans_eq (length_runStochastic pol X T))]

/-- Integrability of each stopped reward summand `1_{s < N_i(T)} * X(i, s)` for a
`MeasurablePolicy`. -/
private theorem integrable_rewardTerm (pol : MeasurablePolicy ι) (T : ℕ) (i : ι) (s : Fin T) :
    Integrable (fun X : ι × Fin T → ℝ =>
      if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i then X (i, s) else 0)
      (B.sampleMeasure T) :=
  ((measurePreserving_eval (fun p : ι × Fin T => B.law p.1) (i, s)).integrable_comp_of_integrable
    (B.integrable_id i)).norm.mono'
    (Measurable.ite (measurableSet_lt_pullCount pol.toDeterministicPolicy pol.isMeasurable T i s)
      (measurable_pi_apply (i, s)) measurable_const).aestronglyMeasurable
    (ae_of_all _ fun X => by split_ifs <;> simp [abs_nonneg])

/-- Cumulative reward collected by a `MeasurablePolicy` is Bochner-integrable under
`B.sampleMeasure T`. -/
theorem integrable_reward (pol : MeasurablePolicy ι) (T : ℕ) :
    Integrable (fun X : ι × Fin T → ℝ =>
      ((runStochastic pol.toDeterministicPolicy X T).map BanditStep.value).sum)
      (B.sampleMeasure T) := by
  have hfun : (fun X : ι × Fin T → ℝ =>
        ((runStochastic pol.toDeterministicPolicy X T).map BanditStep.value).sum) =
      fun X => ∑ i : ι, ∑ s : Fin T,
        if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i then X (i, s)
        else 0 :=
    funext fun X => (sum_feedbackSum_eq _).symm.trans <|
      sum_congr rfl fun i _ => feedbackSum_runStochastic_eq pol.toDeterministicPolicy X le_rfl i
  rw [hfun]
  exact integrable_finsetSum univ fun i _ =>
    integrable_finsetSum univ fun s _ => B.integrable_rewardTerm pol T i s

/-- **Wald's identity for stochastic bandits**: for every Borel-measurable deterministic policy
`pol`, the expected cumulative reward over `T` rounds is `∑ i, μ_i * 𝔼[N_i(T)]`. -/
theorem expectedReward_eq_sum_mean (pol : MeasurablePolicy ι) (T : ℕ) :
    B.expectedReward pol T = ∑ i : ι, B.mean i * B.expectedPulls pol T i := by
  unfold expectedReward
  simp_rw [show ∀ X : ι × Fin T → ℝ,
      ((runStochastic pol.toDeterministicPolicy X T).map BanditStep.value).sum =
      ∑ i : ι, ∑ s : Fin T,
        if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i then X (i, s) else 0
    from fun X => (sum_feedbackSum_eq _).symm.trans <|
      sum_congr rfl fun i _ => feedbackSum_runStochastic_eq pol.toDeterministicPolicy X le_rfl i]
  rw [integral_finsetSum univ fun i _ =>
    integrable_finsetSum univ fun s _ => B.integrable_rewardTerm pol T i s]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum univ fun s _ => B.integrable_rewardTerm pol T i s,
    sum_congr rfl (g := fun s : Fin T => B.mean i *
        ∫ X, (if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i
            then (1 : ℝ) else 0)
          ∂B.sampleMeasure T) fun s _ => by
      rw [sampleMeasure_def, integral_apply_eval_eq_integral_integral
        (μ := fun p : ι × Fin T => B.law p.1) (i := (i, s))
        (Φ := fun X z =>
          if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i then z else 0)
        (fun X z => funext fun _ => by
          simp [lt_pullCount_runStochastic_update_iff pol.toDeterministicPolicy X le_rfl i s z])
        (B.integrable_rewardTerm pol T i s)]
      simpa only [show ∀ X : ι × Fin T → ℝ,
          (∫ z, (if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i
              then z else 0) ∂B.law i) =
            B.mean i * (if (s : ℕ) < pullCount (runStochastic pol.toDeterministicPolicy X T) i
              then (1 : ℝ) else 0)
        from fun X => by split_ifs <;> simp [mean]] using integral_const_mul _ _, ← mul_sum,
    ← integral_finsetSum (univ : Finset (Fin T)) fun s _ => Integrable.of_mem_Icc 0 1
      (Measurable.ite (measurableSet_lt_pullCount pol.toDeterministicPolicy pol.isMeasurable T i s)
        measurable_const measurable_const).aemeasurable
      (ae_of_all _ fun _ => by split_ifs <;> norm_num)]
  exact congrArg _ (integral_congr_ae (ae_of_all _ fun X =>
    (natCast_pullCount_eq_sum_ite pol.toDeterministicPolicy X i).symm))

/-- **Stochastic regret decomposition** ([AuerCesaBianchiFischer2002, §2]): for every
Borel-measurable deterministic policy `pol`, expected cumulative regret equals the gap-weighted sum
of expected pull counts `∑ i, Δ_i * 𝔼[N_i(T)]`. -/
theorem stochasticRegret_eq_pseudoRegret [Nonempty ι] (pol : MeasurablePolicy ι) (T : ℕ) :
    B.stochasticRegret pol T = B.pseudoRegret pol T := by
  unfold stochasticRegret pseudoRegret gap
  rw [B.expectedReward_eq_sum_mean pol T, ← B.sum_expectedPulls_eq pol T,
    mul_comm _ B.bestMean, mul_sum]
  simp only [sub_mul, sum_sub_distrib]

end Wald

end StochasticBandit

end Stochastic

end Cslib.MachineLearning.OnlineLearning.Bandits
