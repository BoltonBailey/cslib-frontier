/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Dominance
public import CslibFrontier.GameTheory.Strategic.SwapRegretDynamics
public import CslibFrontier.MachineLearning.OnlineLearning.RegretMatching
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Empirical play, internal/swap regret bridges, and Hart–Mas-Colell regret-matching dynamics

This module connects **external, internal, and swap regret** to **approximate coarse correlated and
correlated equilibria** of repeated normal-form games ([HartMasColell2000] §§2–4, pp. 1129–1139;
[BlumMansour2007AGT] §4.4, Theorems 4.12 and 4.13), extending
`CslibFrontier.GameTheory.Strategic.Correlated`, `Dominance`, `NoRegret`, and `SwapRegretDynamics`
without duplication:

1. **Approximate coarse correlated and pairwise correlated equilibria**: complements
   `CostGame.IsApproxCorrelatedEquilibrium` (`Correlated.lean`, [BlumMansour2007AGT] Definition
   4.11) with `CostGame.IsApproxCoarseCorrelatedEquilibrium` (`ε`-CCE) and
   `CostGame.IsApproxInternalCorrelatedEquilibrium` (Hart and Mas-Colell's pairwise correlated
   `ε`-equilibrium, [HartMasColell2000] §2, p. 1129). At `ε = 0`, both reduce to their exact
   counterparts (`IsCoarseCorrelatedEquilibrium` and `IsCorrelatedEquilibrium`), while for general
   slack `ε`, swap-`ε`-CE implies internal-`ε`-CE and internal-`ε`-CE implies
   `(|S i| * ε i)`-CE (`IsApproxInternalCorrelatedEquilibrium.isApproxCorrelatedEquilibrium`).
2. **Empirical joint distribution of pure play and exact deterministic bridges**: for a pure action
   trajectory `s : ℕ → ∀ i, S i` and `0 < T`, `empiricalDist s T hT` ([HartMasColell2000] eq.
   `(2.3)`, p. 1131) is the uniform time average of the point masses at `s 0, …, s (T - 1)`. We
   prove:
   - `CostGame.timeAverage_isApproxCorrelatedEquilibrium` ([BlumMansour2007AGT] Theorem 4.12): for
     *any* sequence of joint distributions `σ t`, cumulative swap regret at most `R i` makes
     `timeAverage σ T hT` an `(R i / T)`-correlated equilibrium.
   - **Exact bidirectional characterizations (`↔`)** on `empiricalDist s T hT`:
     `empiricalDist_isApproxCorrelatedEquilibrium_iff` (average swap regret `≤ ε i` ↔ `ε`-CE),
     `empiricalDist_isApproxInternalCorrelatedEquilibrium_iff` (average pairwise internal regret
     `≤ ε i` ↔ Hart–Mas-Colell correlated `ε`-equilibrium, finite-horizon Proposition of
     [HartMasColell2000] §3, pp. 1133–1134), and
     `empiricalDist_isApproxCoarseCorrelatedEquilibrium_iff` (average external regret `≤ ε i` ↔
     `ε`-CCE).
3. **Deterministic coupled anytime multi-player mixed-strategy regret-matching dynamics**: unlike
   `hedgeProb` (`Hedge.lean`) and `blumMansourDynamics` (`SwapRegretDynamics.lean`), which depend
   on a pre-selected horizon `T` and require `T ≥ m_i ln m_i`, both `extRegretMatchingDynamics`
   (deterministic expected-play core after [HartMasColell2000] `(4.2)`, Theorem B) and
   `intRegretMatchingDynamics` (deterministic expected-play core after [HartMasColell2000] `(3.1)`,
   Theorem A and Corollary) define a **single horizon-free, parameter-free deterministic trajectory
   of mixed strategies** updating from expected deviation costs (`G.deviationCost`), without
   pure-action sampling or martingale / almost-sure convergence of empirical play. The time average
   of their product mixed distributions at *every* `T > 0` is respectively a
   `2 M √(|S i| / T)`-CCE and a `2 M √(|S i| (|S i| - 1) / T)`-CE (and
   `2 M √((|S i| - 1) / T)` pairwise correlated `ε`-equilibrium) whenever `|G.cost i s| ≤ M`.
   Combining this swap-regret bound with `Dominance.lean`'s Theorem 4.13
   (`timeAverage_weight_isEpsStrictlyDominatedMixed_set_le`),
   `intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le` gives an anytime
   `2 M √(|S i| (|S i| - 1) / T) / ε` upper bound on the time-averaged weight placed on any finite
   set of `ε`-strictly dominated strategies (by mixed, and in particular pure, dominators).

## Main definitions

* `Cslib.GameTheory.empiricalDist`: the empirical joint distribution `(1 / T) ∑_{t < T} δ_{s t}` of
  a pure-play sequence ([HartMasColell2000] eq. `(2.3)`).
* `Cslib.GameTheory.CostGame.IsApproxCoarseCorrelatedEquilibrium`: `ε`-approximate coarse correlated
  equilibria.
* `Cslib.GameTheory.CostGame.IsApproxInternalCorrelatedEquilibrium`: Hart and Mas-Colell's pairwise
  correlated `ε`-equilibrium ([HartMasColell2000] §2, p. 1129).
* `Cslib.GameTheory.CostGame.extRegretMatchingDynamics`,
  `Cslib.GameTheory.CostGame.intRegretMatchingDynamics`: horizon-free coupled multi-player external
  and stationary internal regret-matching dynamics.

## Main results

* `Cslib.GameTheory.CostGame.timeAverage_isApproxCorrelatedEquilibrium`: Theorem 4.12 of
  [BlumMansour2007AGT] for arbitrary joint outcome distributions.
* `Cslib.GameTheory.CostGame.empiricalDist_isApproxCorrelatedEquilibrium_iff`,
  `Cslib.GameTheory.CostGame.empiricalDist_isApproxInternalCorrelatedEquilibrium_iff`,
  `Cslib.GameTheory.CostGame.empiricalDist_isApproxCoarseCorrelatedEquilibrium_iff`: exact
  bidirectional deterministic bridges from swap, internal, and external regret to `ε`-CE, pairwise
  `ε`-CE ([HartMasColell2000] §3 Proposition), and `ε`-CCE.
* `Cslib.GameTheory.CostGame.extRegretMatching_isApproxCoarseCorrelatedEquilibrium`: anytime
  `O(1 / √T)` convergence of the time-averaged product mixed distributions of deterministic coupled
  external regret-matching to `ε`-CCE (expected-play core after [HartMasColell2000] Theorem B; no
  sampled pure play or almost-sure convergence).
* `Cslib.GameTheory.CostGame.intRegretMatching_isApproxInternalCorrelatedEquilibrium`,
  `Cslib.GameTheory.CostGame.intRegretMatching_isApproxCorrelatedEquilibrium`: anytime `O(1 / √T)`
  convergence of the time-averaged product mixed distributions of deterministic coupled stationary
  internal regret-matching to pairwise and swap `ε`-CE (expected-play core after
  [HartMasColell2000] Theorem A and Corollary; no sampled pure play or almost-sure convergence).
* `Cslib.GameTheory.CostGame.intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le`:
  anytime `O(1 / (ε √T))` decay of weight on strategies `ε`-strictly dominated by mixed (and in
  particular pure) strategies under coupled internal regret-matching ([BlumMansour2007AGT]
  Theorem 4.13).

## References

* [A. Blum and Y. Mansour, *Learning, Regret Minimization, and Equilibria*][BlumMansour2007AGT]
* [S. Hart and A. Mas-Colell, *A Simple Adaptive Procedure Leading to Correlated
  Equilibrium*][HartMasColell2000]
-/

public section

namespace Cslib.GameTheory

open Finset Function Real Cslib.MachineLearning.OnlineLearning.Experts

/-! ### Empirical joint distribution of pure play -/

section EmpiricalDist

variable {X : Type*}

/-- The **empirical joint distribution** `(1 / T) ∑_{t < T} δ_{s t}` of a pure-outcome sequence
`s : ℕ → X` over `T > 0` rounds ([HartMasColell2000] §2, eq. `(2.3)`, p. 1131). -/
noncomputable def empiricalDist (s : ℕ → X) (T : ℕ) (hT : 0 < T) : Convexity.StdSimplex ℝ X :=
  timeAverage (fun t => Convexity.StdSimplex.single (s t)) T hT

/-- Expectation under `empiricalDist s T hT` equals the sample mean `(∑ t ∈ range T, f (s t)) / T`.
-/
theorem empiricalDist_sum (s : ℕ → X) {T : ℕ} (hT : 0 < T) (f : X → ℝ) :
    (empiricalDist s T hT).weights.sum (fun x w => w * f x) = (∑ t ∈ range T, f (s t)) / T := by
  rw [empiricalDist, timeAverage_sum]
  exact congrArg (· / (T : ℝ)) <| sum_congr rfl fun t _ => by
    simp only [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul, one_mul]

end EmpiricalDist

namespace CostGame

/-! ### Approximate coarse correlated and pairwise correlated equilibria -/

section ApproxEquilibria

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] (G : CostGame ι S)

/-- A finitely supported distribution `σ` on profiles is an **`ε`-approximate coarse correlated
equilibrium (`ε`-CCE)** if committing to any fixed strategy `a : S i` reduces player `i`'s expected
cost by at most `ε i`. -/
@[expose] def IsApproxCoarseCorrelatedEquilibrium (ε : ι → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) : Prop :=
  ∀ i (a : S i), σ.weights.sum (fun s w => w * G.cost i s)
    ≤ σ.weights.sum (fun s w => w * G.cost i (update s i a)) + ε i

/-- A finitely supported distribution `σ` on profiles is a **pairwise approximate correlated
equilibrium** (a **correlated `ε`-equilibrium** in [HartMasColell2000] §2, p. 1129; cf.
[BlumMansour2007AGT] Definition 4.10) if replacing recommendation `a` by `b` reduces player `i`'s
expected cost on the event `s i = a` by at most `ε i`. -/
@[expose] def IsApproxInternalCorrelatedEquilibrium [∀ i, DecidableEq (S i)] (ε : ι → ℝ)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) : Prop :=
  ∀ i (a b : S i),
    σ.weights.sum (fun s w => w * if s i = a then G.cost i s else 0)
      ≤ σ.weights.sum (fun s w => w * if s i = a then G.cost i (update s i b) else 0) + ε i

variable {G}

theorem isApproxCoarseCorrelatedEquilibrium_zero_iff
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} :
    G.IsApproxCoarseCorrelatedEquilibrium 0 σ ↔ G.IsCoarseCorrelatedEquilibrium σ := by
  simp only [IsApproxCoarseCorrelatedEquilibrium, IsCoarseCorrelatedEquilibrium, Pi.zero_apply,
    add_zero]

/-- Every `ε`-approximate correlated equilibrium is an `ε`-approximate coarse correlated
equilibrium, via constant switching functions `fun _ => a`. -/
theorem IsApproxCorrelatedEquilibrium.isApproxCoarseCorrelatedEquilibrium
    {ε : ι → ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (h : G.IsApproxCorrelatedEquilibrium ε σ) :
    G.IsApproxCoarseCorrelatedEquilibrium ε σ :=
  fun i a => h i fun _ => a

/-- Pairwise correlated `ε`-equilibrium is equivalent to bounding unilateral deviations of the form
`switchAction a b` by `ε i`. -/
theorem isApproxInternalCorrelatedEquilibrium_iff_switchAction [∀ i, DecidableEq (S i)]
    {ε : ι → ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, S i)} :
    G.IsApproxInternalCorrelatedEquilibrium ε σ ↔
      ∀ i (a b : S i),
        σ.weights.sum (fun s w => w * G.cost i s) ≤
          σ.weights.sum (fun s w => w * G.cost i (update s i (switchAction a b (s i)))) + ε i := by
  refine forall₃_congr fun i a b => ?_
  rw [← sub_le_iff_le_add', ← sub_le_iff_le_add', ← Finsupp.sum_sub, ← Finsupp.sum_sub]
  refine (congrArg (· ≤ ε i) (Finsupp.sum_congr fun s _ => ?_)).to_iff
  split_ifs with hs
  · rw [hs, switchAction_self]
  · rw [switchAction_of_ne hs, update_eq_self]; ring

/-- At zero slack, Hart and Mas-Colell's pairwise correlated `0`-equilibrium coincides with
`IsCorrelatedEquilibrium`. -/
theorem isApproxInternalCorrelatedEquilibrium_zero_iff [∀ i, DecidableEq (S i)]
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} :
    G.IsApproxInternalCorrelatedEquilibrium 0 σ ↔ G.IsCorrelatedEquilibrium σ := by
  simp only [isCorrelatedEquilibrium_iff, IsApproxInternalCorrelatedEquilibrium, Pi.zero_apply,
    add_zero]

/-- Every `ε`-approximate correlated equilibrium is a pairwise correlated `ε`-equilibrium. -/
theorem IsApproxCorrelatedEquilibrium.isApproxInternalCorrelatedEquilibrium
    [∀ i, DecidableEq (S i)] {ε : ι → ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (h : G.IsApproxCorrelatedEquilibrium ε σ) :
    G.IsApproxInternalCorrelatedEquilibrium ε σ :=
  isApproxInternalCorrelatedEquilibrium_iff_switchAction.mpr fun i a b => h i (switchAction a b)

/-- Every pairwise correlated `ε`-equilibrium is a `(|S i| * ε i)`-approximate correlated
equilibrium against all `|S i| ^ |S i|` switching functions ([BlumMansour2007AGT] Exercise 4.1). -/
theorem IsApproxInternalCorrelatedEquilibrium.isApproxCorrelatedEquilibrium
    [∀ i, DecidableEq (S i)] [∀ i, Fintype (S i)]
    {ε : ι → ℝ} {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (h : G.IsApproxInternalCorrelatedEquilibrium ε σ) :
    G.IsApproxCorrelatedEquilibrium (fun i => Fintype.card (S i) * ε i) σ := by
  rw [isApproxCorrelatedEquilibrium_iff]
  intro i δ
  calc ∑ a, σ.weights.sum (fun s w => w * if s i = a then G.cost i s else 0)
      ≤ ∑ a, (σ.weights.sum
          (fun s w => w * if s i = a then G.cost i (update s i (δ a)) else 0) + ε i) :=
        sum_le_sum fun a _ => h i a (δ a)
    _ = (∑ a, σ.weights.sum
          (fun s w => w * if s i = a then G.cost i (update s i (δ a)) else 0)) +
          Fintype.card (S i) * ε i := by
        simp [sum_add_distrib, sum_const, nsmul_eq_mul]

end ApproxEquilibria

/-! ### Deterministic bridges from swap, internal, and external regret to `ε`-CE and `ε`-CCE -/

section DeterministicBridges

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] {G : CostGame ι S}

/-- **Theorem 4.12** of [BlumMansour2007AGT] (§4.4) for arbitrary sequences of joint distributions:
if over `T > 0` rounds each player `i` has cumulative swap regret at most `R i`, then
`timeAverage σ T hT` is an `(R i / T)`-approximate correlated equilibrium. -/
theorem timeAverage_isApproxCorrelatedEquilibrium
    {σ : ℕ → Convexity.StdSimplex ℝ (∀ i, S i)} {T : ℕ} (hT : 0 < T) {R : ι → ℝ}
    (hR : ∀ i (δ : S i → S i),
      ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i s)
        ≤ ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i (update s i (δ (s i)))) + R i) :
    G.IsApproxCorrelatedEquilibrium (fun i => R i / T) (timeAverage σ T hT) := by
  intro i δ
  rw [timeAverage_sum, timeAverage_sum, ← add_div]
  exact div_le_div_of_nonneg_right (hR i δ) (Nat.cast_nonneg T)

/-- External-regret counterpart of `timeAverage_isApproxCorrelatedEquilibrium` (packaging
`NoRegret.timeAverage_le_add` into `IsApproxCoarseCorrelatedEquilibrium`): cumulative external
regret at most `R i` makes `timeAverage σ T hT` an `(R i / T)`-CCE. -/
theorem timeAverage_isApproxCoarseCorrelatedEquilibrium
    {σ : ℕ → Convexity.StdSimplex ℝ (∀ i, S i)} {T : ℕ} (hT : 0 < T) {R : ι → ℝ}
    (hR : ∀ i (a : S i),
      ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i s)
        ≤ ∑ t ∈ range T, (σ t).weights.sum (fun s w => w * G.cost i (update s i a)) + R i) :
    G.IsApproxCoarseCorrelatedEquilibrium (fun i => R i / T) (timeAverage σ T hT) :=
  timeAverage_le_add hT hR

/-- **Exact deterministic swap-regret bridge**: for any pure-play trajectory `s : ℕ → ∀ i, S i` and
`0 < T`, the empirical joint distribution `empiricalDist s T hT` is an `ε`-correlated equilibrium
if and only if every player `i`'s time-averaged swap regret along `s` is at most `ε i`. -/
theorem empiricalDist_isApproxCorrelatedEquilibrium_iff
    {s : ℕ → ∀ i, S i} {T : ℕ} (hT : 0 < T) {ε : ι → ℝ} :
    G.IsApproxCorrelatedEquilibrium ε (empiricalDist s T hT) ↔
      ∀ i (δ : S i → S i),
        (∑ t ∈ range T, (G.cost i (s t) - G.cost i (update (s t) i (δ (s t i))))) / T ≤ ε i := by
  refine forall_congr' fun i => forall_congr' fun δ => ?_
  rw [empiricalDist_sum, empiricalDist_sum, sum_sub_distrib, sub_div, sub_le_iff_le_add']

/-- Zero-slack specialization: `empiricalDist s T hT` is an exact correlated equilibrium iff every
player has nonpositive swap regret along `s 0, …, s (T - 1)`. -/
theorem empiricalDist_isCorrelatedEquilibrium_iff {s : ℕ → ∀ i, S i} {T : ℕ} (hT : 0 < T) :
    G.IsCorrelatedEquilibrium (empiricalDist s T hT) ↔
      ∀ i (δ : S i → S i),
        ∑ t ∈ range T, G.cost i (s t) ≤ ∑ t ∈ range T, G.cost i (update (s t) i (δ (s t i))) := by
  rw [← isApproxCorrelatedEquilibrium_zero_iff, empiricalDist_isApproxCorrelatedEquilibrium_iff hT]
  refine forall_congr' fun i => forall_congr' fun δ => ?_
  rw [Pi.zero_apply, div_le_iff₀ (Nat.cast_pos.mpr hT), zero_mul, sum_sub_distrib, sub_nonpos]

/-- **Finite-horizon Proposition of [HartMasColell2000]** (§3, pp. 1133–1134):
`empiricalDist s T hT` is a pairwise correlated `ε`-equilibrium if and only if every player `i`'s
time-averaged internal regret `D_T^i(a, b)` along `s` is at most `ε i` for all actions `a, b : S i`.
-/
theorem empiricalDist_isApproxInternalCorrelatedEquilibrium_iff [∀ i, DecidableEq (S i)]
    {s : ℕ → ∀ i, S i} {T : ℕ} (hT : 0 < T) {ε : ι → ℝ} :
    G.IsApproxInternalCorrelatedEquilibrium ε (empiricalDist s T hT) ↔
      ∀ i (a b : S i),
        (∑ t ∈ range T,
          if s t i = a then G.cost i (s t) - G.cost i (update (s t) i b) else 0) / T ≤ ε i := by
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [empiricalDist_sum, empiricalDist_sum, ← sub_le_iff_le_add', ← sub_div, ← sum_sub_distrib]
  refine (congrArg (fun x => x / T ≤ ε i) (sum_congr rfl fun t _ => ?_)).to_iff
  split_ifs <;> ring

/-- **Exact deterministic external-regret bridge**: `empiricalDist s T hT` is an `ε`-coarse
correlated equilibrium if and only if every player `i`'s time-averaged external regret along `s` is
at most `ε i`. -/
theorem empiricalDist_isApproxCoarseCorrelatedEquilibrium_iff
    {s : ℕ → ∀ i, S i} {T : ℕ} (hT : 0 < T) {ε : ι → ℝ} :
    G.IsApproxCoarseCorrelatedEquilibrium ε (empiricalDist s T hT) ↔
      ∀ i (a : S i),
        (∑ t ∈ range T, (G.cost i (s t) - G.cost i (update (s t) i a))) / T ≤ ε i := by
  refine forall_congr' fun i => forall_congr' fun a => ?_
  rw [empiricalDist_sum, empiricalDist_sum, sum_sub_distrib, sub_div, sub_le_iff_le_add']

/-- Zero-slack specialization: `empiricalDist s T hT` is an exact coarse correlated equilibrium iff
every player has nonpositive external regret along `s 0, …, s (T - 1)`. -/
theorem empiricalDist_isCoarseCorrelatedEquilibrium_iff
    {s : ℕ → ∀ i, S i} {T : ℕ} (hT : 0 < T) :
    G.IsCoarseCorrelatedEquilibrium (empiricalDist s T hT) ↔
      ∀ i (a : S i),
        ∑ t ∈ range T, G.cost i (s t) ≤ ∑ t ∈ range T, G.cost i (update (s t) i a) := by
  rw [← isApproxCoarseCorrelatedEquilibrium_zero_iff,
    empiricalDist_isApproxCoarseCorrelatedEquilibrium_iff hT]
  refine forall_congr' fun i => forall_congr' fun a => ?_
  rw [Pi.zero_apply, div_le_iff₀ (Nat.cast_pos.mpr hT), zero_mul, sum_sub_distrib, sub_nonpos]

end DeterministicBridges

/-! ### Coupled anytime multi-player regret-matching dynamics -/

section RegretMatchingDynamics

variable {ι : Type*} {S : ι → Type*} [DecidableEq ι] [Fintype ι] [∀ i, Fintype (S i)]
  (G : CostGame ι S)

/-- Deterministic coupled horizon-free **external regret-matching mixed-strategy dynamics**
(expected-play core after [HartMasColell2000] §4(c), eqs. `(4.2a)`-`(4.2b)`, Theorem B, p. 1139,
in the cost convention of [BlumMansour2007AGT] §4.2): in round `t`, each player `i` runs
`regretMatchingProb` deterministically against its expected deviation cost vectors
`G.deviationCost` from rounds `< t`, without pure-action sampling. -/
noncomputable def extRegretMatchingDynamics : ℕ → ∀ i, S i → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t p i =>
    regretMatchingProb (fun s c => if h : s < t then G.deviationCost (p s h) i c else 0) t

/-- Each player in `extRegretMatchingDynamics` runs the single-learner `regretMatchingProb` against
its realized expected cost sequence. -/
theorem extRegretMatchingDynamics_eq_regretMatchingProb (t : ℕ) (i : ι) :
    G.extRegretMatchingDynamics t i =
      regretMatchingProb (fun s c => G.deviationCost (G.extRegretMatchingDynamics s) i c) t := by
  refine (congrFun (WellFounded.fix_eq _ _ t) i).trans (regretMatchingProb_congr fun _ hs => ?_)
  exact funext fun _ => dite_eq_left hs

theorem extRegretMatchingDynamics_nonneg (t : ℕ) (i : ι) (a : S i) :
    0 ≤ G.extRegretMatchingDynamics t i a :=
  G.extRegretMatchingDynamics_eq_regretMatchingProb t i ▸ regretMatchingProb_nonneg _ _ _

theorem sum_extRegretMatchingDynamics [∀ i, Nonempty (S i)] (t : ℕ) (i : ι) :
    ∑ a, G.extRegretMatchingDynamics t i a = 1 :=
  G.extRegretMatchingDynamics_eq_regretMatchingProb t i ▸ sum_regretMatchingProb _ _

/-- Outcome distribution in round `t` of `extRegretMatchingDynamics`. -/
noncomputable def extRegretMatchingDist [∀ i, Nonempty (S i)] (t : ℕ) :
    Convexity.StdSimplex ℝ (∀ i, S i) :=
  productDist (G.extRegretMatchingDynamics_nonneg t) (G.sum_extRegretMatchingDynamics t)

variable [∀ i, DecidableEq (S i)]

/-- Deterministic coupled horizon-free **stationary internal regret-matching mixed-strategy
dynamics** (expected-play core after [HartMasColell2000] §3, eq. `(3.1)`, Theorem A and Corollary,
pp. 1133-1134, in the cost convention of [BlumMansour2007AGT] §4.2): in round `t`, each player `i`
runs `internalRegretMatchingProb` deterministically against its expected deviation cost vectors
`G.deviationCost` from rounds `< t`, without pure-action sampling. -/
noncomputable def intRegretMatchingDynamics : ℕ → ∀ i, S i → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun t p i =>
    internalRegretMatchingProb (fun s c => if h : s < t then G.deviationCost (p s h) i c else 0) t

/-- Each player in `intRegretMatchingDynamics` runs the single-learner `internalRegretMatchingProb`
against its realized expected cost sequence. -/
theorem intRegretMatchingDynamics_eq_internalRegretMatchingProb (t : ℕ) (i : ι) :
    G.intRegretMatchingDynamics t i =
      internalRegretMatchingProb
        (fun s c => G.deviationCost (G.intRegretMatchingDynamics s) i c) t := by
  refine (congrFun (WellFounded.fix_eq _ _ t) i).trans
    (internalRegretMatchingProb_congr fun _ hs => ?_)
  exact funext fun _ => dite_eq_left hs

variable [∀ i, Nonempty (S i)]

theorem intRegretMatchingDynamics_nonneg (t : ℕ) (i : ι) (a : S i) :
    0 ≤ G.intRegretMatchingDynamics t i a :=
  G.intRegretMatchingDynamics_eq_internalRegretMatchingProb t i ▸
    internalRegretMatchingProb_nonneg _ _ _

theorem sum_intRegretMatchingDynamics (t : ℕ) (i : ι) :
    ∑ a, G.intRegretMatchingDynamics t i a = 1 :=
  G.intRegretMatchingDynamics_eq_internalRegretMatchingProb t i ▸ sum_internalRegretMatchingProb _ _

/-- Outcome distribution in round `t` of `intRegretMatchingDynamics`. -/
noncomputable def intRegretMatchingDist (t : ℕ) : Convexity.StdSimplex ℝ (∀ i, S i) :=
  productDist (G.intRegretMatchingDynamics_nonneg t) (G.sum_intRegretMatchingDynamics t)

variable {G}

omit [∀ i, DecidableEq (S i)] in
/-- **Anytime `O(1 / √T)` convergence of deterministic coupled external regret-matching to
`ε`-CCE** (deterministic product-mixed-distribution core after [HartMasColell2000] §4(c),
Theorem B, p. 1139, using expected deviation costs without pure-action sampling or almost-sure
convergence): if game costs satisfy `|G.cost i s| ≤ M` (`0 ≤ M`), then at *every* horizon `T > 0`
(without any lower bound on `T`), the time average of the product mixed distributions
`extRegretMatchingDist` is a `(fun i => 2 * M * √(|S i| / T))`-approximate coarse correlated
equilibrium. -/
theorem extRegretMatching_isApproxCoarseCorrelatedEquilibrium {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i s, |G.cost i s| ≤ M) {T : ℕ} (hT : 0 < T) :
    G.IsApproxCoarseCorrelatedEquilibrium
      (fun i => 2 * M * √(Fintype.card (S i) / T))
      (timeAverage G.extRegretMatchingDist T hT) := by
  have hslack (i : ι) : 2 * M * √(Fintype.card (S i) / T) =
      (2 * M * √((T : ℝ) * Fintype.card (S i))) / T := by
    rw [mul_div_assoc (2 * M), Real.sqrt_mul_div_self (Nat.cast_pos.mpr hT)]
  simp only [hslack]
  refine timeAverage_isApproxCoarseCorrelatedEquilibrium hT fun i a => ?_
  have hbd := regretMatching_externalRegret_le_of_abs_le
    (ℓ := fun s c => G.deviationCost (G.extRegretMatchingDynamics s) i c)
    (T := T) hM
    (fun s _ b => G.abs_deviationCost_le (G.extRegretMatchingDynamics_nonneg s)
      (G.sum_extRegretMatchingDynamics s) (hc i) b) a
  simp only [← G.extRegretMatchingDynamics_eq_regretMatchingProb, externalRegretOf,
    sum_sub_distrib] at hbd
  simp only [extRegretMatchingDist, productDist_sum,
    ← sum_mul_deviationCost G _ (G.sum_extRegretMatchingDynamics _ i), ← deviationCost_def,
    mul_comm (T : ℝ) (Fintype.card (S i))]
  linarith

private theorem abs_deviationCost_sub_le {M : ℝ} (hc : ∀ i s, |G.cost i s| ≤ M)
    (s : ℕ) (i : ι) (c d : S i) :
    |G.deviationCost (G.intRegretMatchingDynamics s) i c -
      G.deviationCost (G.intRegretMatchingDynamics s) i d| ≤ 2 * M := by
  have hc1 := G.abs_deviationCost_le (G.intRegretMatchingDynamics_nonneg s)
    (G.sum_intRegretMatchingDynamics s) (hc i) c
  have hd1 := G.abs_deviationCost_le (G.intRegretMatchingDynamics_nonneg s)
    (G.sum_intRegretMatchingDynamics s) (hc i) d
  calc |G.deviationCost (G.intRegretMatchingDynamics s) i c -
          G.deviationCost (G.intRegretMatchingDynamics s) i d|
      ≤ |G.deviationCost (G.intRegretMatchingDynamics s) i c| +
          |-G.deviationCost (G.intRegretMatchingDynamics s) i d| := abs_add_le _ _
    _ ≤ M + M := by rw [abs_neg]; exact add_le_add hc1 hd1
    _ = 2 * M := by ring

/-- **Anytime `O(1 / √T)` convergence of deterministic coupled internal regret-matching to
pairwise `ε`-CE** (deterministic product-mixed-distribution core after [HartMasColell2000] §3,
Theorem A and Corollary, pp. 1133-1134, 1138, using expected deviation costs without pure-action
sampling or almost-sure convergence of empirical play): if `|G.cost i s| ≤ M` (`0 ≤ M`), then at
*every* horizon `T > 0`, the time average of the product mixed distributions
`intRegretMatchingDist` is a `(fun i => 2 * M * √((|S i| - 1) / T))` pairwise correlated
`ε`-equilibrium. -/
theorem intRegretMatching_isApproxInternalCorrelatedEquilibrium {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i s, |G.cost i s| ≤ M) {T : ℕ} (hT : 0 < T) :
    G.IsApproxInternalCorrelatedEquilibrium
      (fun i => 2 * M * √((Fintype.card (S i) - 1 : ℕ) / T))
      (timeAverage G.intRegretMatchingDist T hT) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  intro i a b
  rw [timeAverage_sum, timeAverage_sum]
  have hbd := internalRegretMatching_pairInternalRegret_le
    (ℓ := fun s c => G.deviationCost (G.intRegretMatchingDynamics s) i c)
    (T := T) (by positivity) (fun s _ c d => abs_deviationCost_sub_le hc s i c d) a b
  simp only [← G.intRegretMatchingDynamics_eq_internalRegretMatchingProb, pairInternalRegret,
    mul_sub, sum_sub_distrib] at hbd
  have hterm (c : S i) : ∑ t ∈ range T, (G.intRegretMatchingDist t).weights.sum
        (fun s w => w * if s i = a then G.cost i (update s i c) else 0) =
      ∑ t ∈ range T, G.intRegretMatchingDynamics t i a *
        G.deviationCost (G.intRegretMatchingDynamics t) i c :=
    sum_congr rfl fun t _ => by
      rw [intRegretMatchingDist, productDist_sum,
        sum_ite_productWeight G _ (G.sum_intRegretMatchingDynamics t i) a c]
  rw [(sum_congr rfl fun _ _ => Finsupp.sum_congr fun s _ => by
    split_ifs with hs
    exacts [by rw [← hs, update_eq_self], rfl]).trans (hterm a), hterm b]
  dsimp only
  rw [← Real.sqrt_mul_div_self hT', mul_comm (T : ℝ), ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hT'.le

private theorem intRegretMatching_swapRegret_le {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i s, |G.cost i s| ≤ M) (T : ℕ) (i : ι) (δ : S i → S i) :
    ∑ t ∈ range T, ∑ a, G.intRegretMatchingDynamics t i a *
        G.deviationCost (G.intRegretMatchingDynamics t) i a ≤
      ∑ t ∈ range T, ∑ a, G.intRegretMatchingDynamics t i a *
        G.deviationCost (G.intRegretMatchingDynamics t) i (δ a) +
        2 * M * √((T : ℝ) * (Fintype.card (S i) * (Fintype.card (S i) - 1 : ℕ))) := by
  have hbd := internalRegretMatching_swapRegret_le
    (ℓ := fun s c => G.deviationCost (G.intRegretMatchingDynamics s) i c)
    (T := T) (by positivity) (fun s _ c d => abs_deviationCost_sub_le hc s i c d) δ
  simp only [← G.intRegretMatchingDynamics_eq_internalRegretMatchingProb, swapRegretOf,
    mul_sub, sum_sub_distrib] at hbd
  rw [mul_comm (T : ℝ)]
  linarith

/-- **Anytime `O(1 / √T)` convergence of deterministic coupled stationary regret-matching to
`ε`-CE** (full swap-regret correlated equilibrium on time-averaged product mixed distributions,
[BlumMansour2007AGT] Definition 4.11 and Theorem 4.12): if `|G.cost i s| ≤ M` (`0 ≤ M`), then at
*every* horizon `T > 0`, the time average of `intRegretMatchingDist` is a
`(fun i => 2 * M * √(|S i| * (|S i| - 1) / T))`-approximate correlated equilibrium. -/
theorem intRegretMatching_isApproxCorrelatedEquilibrium {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i s, |G.cost i s| ≤ M) {T : ℕ} (hT : 0 < T) :
    G.IsApproxCorrelatedEquilibrium
      (fun i => 2 * M * √(Fintype.card (S i) * (Fintype.card (S i) - 1 : ℕ) / T))
      (timeAverage G.intRegretMatchingDist T hT) := by
  have hslack (i : ι) :
      2 * M * √(Fintype.card (S i) * (Fintype.card (S i) - 1 : ℕ) / T) =
        (2 * M * √((T : ℝ) * (Fintype.card (S i) * (Fintype.card (S i) - 1 : ℕ)))) / T := by
    rw [mul_div_assoc (2 * M), Real.sqrt_mul_div_self (Nat.cast_pos.mpr hT)]
  simp only [hslack]
  exact timeAverage_productDist_isApproxCorrelatedEquilibrium G hT
    G.intRegretMatchingDynamics_nonneg G.sum_intRegretMatchingDynamics
    (fun i δ => intRegretMatching_swapRegret_le hM hc T i δ)

/-- **Anytime `O(1 / (ε √T))` decay of `ε`-strictly dominated strategies under coupled internal
regret-matching** ([HartMasColell2000] §3 + [BlumMansour2007AGT] Theorem 4.13): if
`|G.cost j s| ≤ M` (`0 ≤ M`), then at *every* horizon `T > 0`, the time-averaged probability mass
player `i` places under `intRegretMatchingDynamics` on any finite set `D` of strategies each
`ε`-strictly dominated by some mixed (and in particular pure) strategy (`0 < ε`) is at most
`2 * M * √(|S i| * (|S i| - 1) / T) / ε`. -/
theorem intRegretMatching_weight_isEpsStrictlyDominatedMixed_set_le
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ j s, |G.cost j s| ≤ M) {T : ℕ} (hT : 0 < T)
    {i : ι} {ε : ℝ} (hε : 0 < ε) (D : Finset (S i))
    (hD : ∀ a ∈ D, G.IsEpsStrictlyDominatedMixed ε i a) :
    (∑ t ∈ range T, ∑ a ∈ D, G.intRegretMatchingDynamics t i a) / (T : ℝ) ≤
      2 * M * √(Fintype.card (S i) * (Fintype.card (S i) - 1 : ℕ) / T) / ε := by
  have hbd := G.timeAverage_weight_isEpsStrictlyDominatedMixed_set_le hT
    (fun t j => isMixedStrategy_iff.2
      ⟨G.intRegretMatchingDynamics_nonneg t j, G.sum_intRegretMatchingDynamics t j⟩)
    hε (fun δ => intRegretMatching_swapRegret_le hM hc T i δ) D hD
  refine hbd.trans_eq ?_
  rw [← div_div, div_right_comm, mul_div_assoc (2 * M),
    Real.sqrt_mul_div_self (Nat.cast_pos.mpr hT)]

end RegretMatchingDynamics

end CostGame

end Cslib.GameTheory
