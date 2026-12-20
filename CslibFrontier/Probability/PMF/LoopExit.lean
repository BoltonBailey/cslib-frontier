/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Absorbing Markov-chain exit distributions for discrete `while` loops

Given a guard predicate `cond : α → Prop` and a body transition kernel `μ_body : α → PMF α` on an
arbitrary state type `α : Type u`, this module builds the absorbing one-step kernel `loopStep`, its
`K`-step iterate `loopIter`, the active/exit loop invariant `LoopStateInv`, and the limiting exit
distribution `loopExit`, defined pointwise as the monotone supremum of `loopIter` restricted to
exiting states `{z | ¬cond z}` when those limiting masses satisfy `HasSum ... 1`, and falling back
to `PMF.pure x` otherwise.

Whenever each active iteration preserves `LoopStateInv cond I Q` on its support and exits with
probability at least `p_exit` (`0 < p_exit`), the limiting exit masses sum to `1`
(`hasSum_loopExitDensity`), `loopExit` satisfies its one-step fixed-point equation
(`loopExit_of_holds`, `loopExit_of_not_holds`), every supported exit state satisfies
`¬cond y ∧ Q y` (`mem_support_loopExit`), and both `loopIter` and `loopExit` commute with
guard-preserving state maps (`loopIter_map`, `loopExit_map`).

## Main definitions

* `Cslib.Probability.PMF.loopStep`, `Cslib.Probability.PMF.loopIter`: single-step absorbing kernel
  and `K`-step iterate for a discrete `while` loop.
* `Cslib.Probability.PMF.LoopStateInv`: combined active/exit state invariant.
* `Cslib.Probability.PMF.loopExit`: limiting exit distribution of a geometric `while` loop
  (falling back to `PMF.pure x` when the limiting exit density does not satisfy `HasSum ... 1`).

## Main results

* `Cslib.Probability.PMF.loopIter_support_of_preserves`: support preservation across loop iterates.
* `Cslib.Probability.PMF.loopStep_drift_bound`: one-step geometric drift inequality under a uniform
  exit-probability lower bound `p_exit`.
* `Cslib.Probability.PMF.hasSum_loopExitDensity`: total exit probability equals `1` when each
  active step exits with probability at least `p_exit > 0`.
* `Cslib.Probability.PMF.loopExit_of_holds`, `Cslib.Probability.PMF.loopExit_of_not_holds`,
  `Cslib.Probability.PMF.mem_support_loopExit`: fixed-point unfolding and support characterization.
* `Cslib.Probability.PMF.loopExit_bellman_le`: finite-horizon Bellman upper bound for a geometric
  `while` loop under a uniform exit-probability lower bound `p_exit > 0`.
* `Cslib.Probability.PMF.tsum_loopExit_mul_le`: continuation-weighted lower bound lifted across
  `loopExit` from one-step active and exit inequalities.
* `Cslib.Probability.PMF.loopExit_safe_within`: strong-induction horizon safety propagation across
  a geometric `while` loop.
* `Cslib.Probability.PMF.loopIter_map`, `Cslib.Probability.PMF.loopExit_map`,
  `Cslib.Probability.PMF.loopExit_map_inv`: pushforward along guard-preserving state maps
  commuting with the body kernel (unconditionally or under a `LoopStateInv` invariant).

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017], 2nd ed.,
  Cambridge University Press, 2017, Sections 2.1, 2.3, and 2.4.
-/

public section

open scoped ENNReal

namespace Cslib.Probability.PMF

universe u v

section

variable {α : Type u} {cond : α → Prop} {I Q : α → Prop} {μ_body : α → PMF α}

/-- One step of the stopped loop Markov kernel on `α`: active states (`cond x`) transition via
`μ_body x`, while exiting states (`¬cond x`) are absorbing. -/
noncomputable def loopStep (cond : α → Prop) (μ_body : α → PMF α) (x : α) : PMF α :=
  open Classical in
  if cond x then μ_body x else PMF.pure x

theorem loopStep_of_holds {x : α} (hc : cond x) : loopStep cond μ_body x = μ_body x := by
  classical
  simp only [loopStep, hc, ↓reduceIte]

theorem loopStep_of_not_holds {x : α} (hc : ¬cond x) : loopStep cond μ_body x = PMF.pure x := by
  classical
  simp only [loopStep, hc, ↓reduceIte]

/-- `K`-step iterate of `loopStep`. -/
noncomputable def loopIter (cond : α → Prop) (μ_body : α → PMF α) : ℕ → α → PMF α
  | 0, x => PMF.pure x
  | K + 1, x => (loopStep cond μ_body x).bind (loopIter cond μ_body K)

@[simp]
theorem loopIter_zero (cond : α → Prop) (μ_body : α → PMF α) (x : α) :
    loopIter cond μ_body 0 x = PMF.pure x := by
  rfl

theorem loopIter_succ (cond : α → Prop) (μ_body : α → PMF α) (K : ℕ) (x : α) :
    loopIter cond μ_body (K + 1) x = (loopStep cond μ_body x).bind (loopIter cond μ_body K) := by
  rfl

theorem loopIter_of_not_holds {x : α} (hc : ¬cond x) (K : ℕ) :
    loopIter cond μ_body K x = PMF.pure x := by
  induction K with
  | zero => rfl
  | succ K ih => rw [loopIter_succ, loopStep_of_not_holds hc, PMF.pure_bind, ih]

private theorem loopIter_succ_right (cond : α → Prop) (μ_body : α → PMF α) (K : ℕ) (x : α) :
    loopIter cond μ_body (K + 1) x = (loopIter cond μ_body K x).bind (loopStep cond μ_body) := by
  induction K generalizing x with
  | zero => simp [loopIter]
  | succ K ih =>
    rw [loopIter_succ (K := K), PMF.bind_bind]
    exact congrArg ((loopStep cond μ_body x).bind ·) (funext ih)

theorem loopIter_indicator_mono (cond : α → Prop) (μ_body : α → PMF α) (x y : α) :
    Monotone fun K => Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y := by
  refine monotone_nat_of_le_succ fun K => ?_
  by_cases hy : y ∈ {z | ¬cond z}
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, loopIter_succ_right, PMF.bind_apply]
    simpa [loopStep_of_not_holds hy] using
      le_tsum (f := fun z => loopIter cond μ_body K x z * loopStep cond μ_body z y) y
  · simp [Set.indicator_of_notMem hy]

/-- Combined loop state invariant: either active (`cond x ∧ I x`) or exited (`¬cond x ∧ Q x`). -/
@[expose] def LoopStateInv (cond I Q : α → Prop) (x : α) : Prop :=
  (cond x ∧ I x) ∨ (¬cond x ∧ Q x)

/-- A predicate preserved by every active body step holds on the support of every loop iterate. -/
theorem loopIter_support_of_preserves {S : α → Prop}
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hS : ∀ x, I x → cond x → S x → ∀ y ∈ (μ_body x).support, S y)
    (K : ℕ) {x : α} (hx : LoopStateInv cond I Q x) (hSx : S x) :
    ∀ y ∈ (loopIter cond μ_body K x).support, S y := by
  induction K generalizing x with
  | zero => simp [loopIter_zero, hSx]
  | succ K ih =>
    rcases hx with ⟨hcx, hIx⟩ | ⟨hcx, _⟩
    · rw [loopIter_succ, loopStep_of_holds hcx, forall_mem_support_bind]
      exact fun z hz => ih (hinv x hIx hcx z hz) (hS x hIx hcx hSx z hz)
    · simp [loopIter_of_not_holds hcx, hSx]

private theorem loopIter_support_inv
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (K : ℕ) {x : α} (hx : LoopStateInv cond I Q x) :
    ∀ y ∈ (loopIter cond μ_body K x).support, LoopStateInv cond I Q y :=
  loopIter_support_of_preserves hinv (fun u hIu hcu _ => hinv u hIu hcu) K hx hx

/-- One-step geometric drift bound under a uniform exit-probability lower bound `p_exit`. -/
theorem loopStep_drift_bound (μ : PMF α) (cond : α → Prop) [DecidablePred cond]
    {C p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hp_exit : p_exit ≤ μ.toOuterMeasure {y | ¬cond y}) :
    C + ∑' y, μ y * (if cond y then C / p_exit else 0) ≤ C / p_exit := by
  have hp_top : p_exit ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hp_exit.trans (toOuterMeasure_le_one _ _))
  have hact : (∑' y, μ y * (if cond y then C / p_exit else 0)) =
      μ.toOuterMeasure {y | cond y} * (C / p_exit) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun y => by by_cases hc : cond y <;> simp [hc]
  calc C + ∑' y, μ y * (if cond y then C / p_exit else 0)
      = (p_exit + μ.toOuterMeasure {y | cond y}) * (C / p_exit) := by
        rw [hact, add_mul, mul_comm p_exit, ENNReal.div_mul_cancel hp_pos.ne' hp_top]
    _ ≤ (μ.toOuterMeasure {y | cond y}ᶜ + μ.toOuterMeasure {y | cond y}) * (C / p_exit) :=
        mul_le_mul_left (add_le_add hp_exit le_rfl) _
    _ = C / p_exit := by rw [add_comm, toOuterMeasure_add_compl_ennreal, one_mul]

private noncomputable def loopActiveSteps (cond : α → Prop) (μ_body : α → PMF α)
    (N : ℕ) (x : α) : ℝ≥0∞ :=
  ∑ K ∈ Finset.range N, (loopIter cond μ_body K x).toOuterMeasure {y | cond y}

private theorem loopActiveSteps_le [DecidablePred cond] {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    (N : ℕ) {x : α} (hx : LoopStateInv cond I Q x) :
    loopActiveSteps cond μ_body N x ≤ if cond x then 1 / p_exit else 0 := by
  induction N generalizing x with
  | zero => simp [loopActiveSteps]
  | succ N ih =>
    rcases hx with ⟨hcx, hIx⟩ | ⟨hcx, _⟩
    · simp only [hcx, ↓reduceIte, loopActiveSteps, Finset.sum_range_succ', loopIter_zero,
        PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq, add_comm]
      simp_rw [loopIter_succ, loopStep_of_holds hcx, PMF.toOuterMeasure_bind_apply]
      rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      simp_rw [← Finset.mul_sum]
      exact (add_le_add le_rfl (tsum_mul_mono_support (μ_body x) fun z hz =>
        ih (hinv x hIx hcx z hz))).trans
        (loopStep_drift_bound (μ_body x) cond hp_pos (hp_exit x hIx hcx))
    · simp [hcx, loopActiveSteps, loopIter_of_not_holds hcx, PMF.toOuterMeasure_pure_apply]

/-- Total limiting exit probability equals `1` when every active step exits with probability at
least `p_exit > 0`. -/
theorem hasSum_loopExitDensity {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hx : LoopStateInv cond I Q x) :
    HasSum (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1 := by
  classical
  rw [CompleteLattice.summable.hasSum_iff,
    ENNReal.tsum_iSup_of_monotone (loopIter_indicator_mono cond μ_body x)]
  simp_rw [← PMF.toOuterMeasure_apply]
  set b := ⨆ K : ℕ, (loopIter cond μ_body K x).toOuterMeasure {z | ¬cond z}
  refine le_antisymm (iSup_le fun _ => toOuterMeasure_le_one _ _)
    (tsub_eq_zero_iff_le.mp <| by_contra fun hne => ?_)
  have hN (N : ℕ) : (N : ℝ≥0∞) * (1 - b) ≤ 1 / p_exit := by
    calc (N : ℝ≥0∞) * (1 - b) = ∑ _K ∈ Finset.range N, (1 - b) := by simp
      _ ≤ loopActiveSteps cond μ_body N x := Finset.sum_le_sum fun K _ =>
          one_sub_le_toOuterMeasure_of_compl_le _ _ <|
            le_iSup (fun J => (loopIter cond μ_body J x).toOuterMeasure {z | ¬cond z}) K
      _ ≤ 1 / p_exit := (loopActiveSteps_le hp_pos hinv hp_exit N hx).trans (by split_ifs <;> simp)
  exact ENNReal.div_ne_top ENNReal.one_ne_top hp_pos.ne' <| top_le_iff.mp <| by
    rw [← ENNReal.top_mul hne, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    exact iSup_le hN

/-- Limiting exit distribution of the stopped Markov kernel from `x` under `μ_body`; falls back to
`PMF.pure x` when the limiting exit density does not satisfy `HasSum ... 1`. -/
noncomputable def loopExit (cond : α → Prop) (μ_body : α → PMF α) (x : α) : PMF α :=
  open Classical in
  if h : HasSum (fun y => ⨆ K : ℕ,
      Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1 then
    ⟨_, h⟩
  else PMF.pure x

theorem loopExit_apply_of_hasSum {x : α}
    (h : HasSum (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) 1)
    (y : α) :
    loopExit cond μ_body x y =
      ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y := by
  classical
  simp only [loopExit, h, ↓reduceDIte]
  rfl

theorem loopExit_of_not_holds {x : α} (hc : ¬cond x) : loopExit cond μ_body x = PMF.pure x := by
  have hfun : (fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y) =
      PMF.pure x := funext fun y => by
    have hk (K : ℕ) : Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y = PMF.pure x y := by
      rw [loopIter_of_not_holds hc]
      by_cases hyx : y = x <;> simp [hyx, hc, PMF.pure_apply]
    simp [hk]
  ext y
  rw [loopExit_apply_of_hasSum (hfun ▸ (PMF.pure x).property), congrFun hfun y]

theorem loopExit_of_holds {p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hIx : I x) (hcx : cond x) :
    loopExit cond μ_body x = (μ_body x).bind (loopExit cond μ_body) := by
  ext y
  rw [loopExit_apply_of_hasSum
    (hasSum_loopExitDensity hp_pos hinv hp_exit (Or.inl ⟨hcx, hIx⟩)), PMF.bind_apply,
    ← (loopIter_indicator_mono cond μ_body x y).iSup_nat_add 1]
  have hstep (K : ℕ) : Set.indicator {z | ¬cond z} (loopIter cond μ_body (K + 1) x) y =
      ∑' z, μ_body x z * Set.indicator {w' | ¬cond w'} (loopIter cond μ_body K z) y := by
    rw [loopIter_succ, loopStep_of_holds hcx]
    by_cases hy : ¬cond y <;> simp [hy, PMF.bind_apply]
  simp_rw [hstep]
  rw [← ENNReal.tsum_iSup_of_monotone
    (f := fun K z => μ_body x z * Set.indicator {w' | ¬cond w'} (loopIter cond μ_body K z) y)
    (fun z _ _ hK => mul_le_mul_right (loopIter_indicator_mono cond μ_body z y hK) _)]
  simp_rw [← ENNReal.mul_iSup]
  exact tsum_mul_congr_support (μ_body x) fun z hz =>
    (loopExit_apply_of_hasSum
      (hasSum_loopExitDensity hp_pos hinv hp_exit (hinv x hIx hcx z hz)) y).symm

theorem mem_support_loopExit {p_exit : ℝ≥0∞} (hp_pos : 0 < p_exit)
    (hinv : ∀ x, I x → cond x → ∀ y ∈ (μ_body x).support, LoopStateInv cond I Q y)
    (hp_exit : ∀ x, I x → cond x → p_exit ≤ (μ_body x).toOuterMeasure {y | ¬cond y})
    {x : α} (hx : LoopStateInv cond I Q x) {y : α} (hy : y ∈ (loopExit cond μ_body x).support) :
    (¬cond y ∧ Q y) ∧ ∃ K, y ∈ (loopIter cond μ_body K x).support := by
  rw [PMF.mem_support_iff,
    loopExit_apply_of_hasSum (hasSum_loopExitDensity hp_pos hinv hp_exit hx)] at hy
  obtain ⟨K, hK⟩ : ∃ K, Set.indicator {z | ¬cond z} (loopIter cond μ_body K x) y ≠ 0 := by
    by_contra! hzero
    exact hy (nonpos_iff_eq_zero.mp (iSup_le fun K => (hzero K).le))
  rw [Set.indicator_apply_ne_zero] at hK
  rcases loopIter_support_inv hinv K hx y hK.2 with ⟨hcy, _⟩ | ⟨_, hQy⟩
  · exact absurd hcy hK.1
  · exact ⟨⟨hK.1, hQy⟩, K, hK.2⟩

/-- Finite-horizon Bellman upper bound for a geometric `while` loop: if `F 0 = 0`, each active step
satisfies `F (n + 1) z ≤ C + ∑' u, μ_body z u * F n u`, and each exiting step satisfying `Q`
satisfies `F (n + 1) z ≤ D + K_cont z`, then
`F N x ≤ C / p_exit + D + ∑' y, loopExit cond μ_body x y * K_cont y`. -/
theorem loopExit_bellman_le {F : ℕ → α → ℝ≥0∞} {K_cont : α → ℝ≥0∞} {C D p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ z, I z → cond z → ∀ u ∈ (μ_body z).support, LoopStateInv cond I Q u)
    (hp_exit : ∀ z, I z → cond z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond y})
    {N : ℕ}
    (hzero : ∀ z, F 0 z = 0)
    (hstep : ∀ n < N, ∀ z, I z → cond z → F (n + 1) z ≤ C + ∑' u, μ_body z u * F n u)
    (hexit : ∀ n < N, ∀ z, ¬cond z → Q z → F (n + 1) z ≤ D + K_cont z)
    {x : α} (hx : LoopStateInv cond I Q x) :
    F N x ≤ C / p_exit + D + ∑' y, loopExit cond μ_body x y * K_cont y := by
  classical
  have hmain : ∀ n ≤ N, ∀ z, LoopStateInv cond I Q z →
      F n z ≤ (if cond z then C / p_exit else 0) + D +
        ∑' y, loopExit cond μ_body z y * K_cont y := by
    intro n
    induction n with
    | zero => intro _ z _; simp [hzero z]
    | succ n ih =>
      intro hn z hz
      rcases hz with ⟨hcz, hIz⟩ | ⟨hcz, hQz⟩
      · simp only [hcz, ↓reduceIte]
        have hih : (∑' u, μ_body z u * F n u) ≤
            (∑' u, μ_body z u * (if cond u then C / p_exit else 0)) + D +
              ∑' y, loopExit cond μ_body z y * K_cont y :=
          (tsum_mul_mono_support (μ_body z) fun u hu =>
            ih (Nat.le_of_succ_le hn) u (hinv z hIz hcz u hu)).trans_eq <| by
            simp_rw [mul_add, tsum_add, tsum_mul_const,
              loopExit_of_holds hp_pos hinv hp_exit hIz hcz, tsum_bind_mul]
        calc F (n + 1) z ≤ C + ∑' u, μ_body z u * F n u := hstep n hn z hIz hcz
          _ ≤ (C + ∑' u, μ_body z u * (if cond u then C / p_exit else 0)) + D +
                ∑' y, loopExit cond μ_body z y * K_cont y :=
              (add_le_add le_rfl hih).trans_eq (by ac_rfl)
          _ ≤ C / p_exit + D + ∑' y, loopExit cond μ_body z y * K_cont y :=
              add_le_add (add_le_add
                (loopStep_drift_bound (μ_body z) cond hp_pos (hp_exit z hIz hcz)) le_rfl) le_rfl
      · simp only [hcz, ↓reduceIte, zero_add, loopExit_of_not_holds hcz, tsum_pure_mul]
        exact hexit n hn z hcz hQz
  exact (hmain N le_rfl x hx).trans (add_le_add (add_le_add (by split_ifs <;> simp) le_rfl) le_rfl)

/-- Continuation-weighted lower bound lifted across `loopExit`: if `H_loop` is superharmonic on
active states and dominates `H_exit` on exiting states satisfying `Q`, then the `loopExit`-weighted
expectation of `H_exit` is at most `H_loop x`. -/
theorem tsum_loopExit_mul_le {H_loop H_exit : α → ℝ≥0∞} {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ z, I z → cond z → ∀ u ∈ (μ_body z).support, LoopStateInv cond I Q u)
    (hp_exit : ∀ z, I z → cond z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond y})
    (hstep : ∀ z, I z → cond z → (∑' u, μ_body z u * H_loop u) ≤ H_loop z)
    (hexit : ∀ z, ¬cond z → Q z → H_exit z ≤ H_loop z)
    {x : α} (hx : LoopStateInv cond I Q x) :
    (∑' y, loopExit cond μ_body x y * H_exit y) ≤ H_loop x := by
  have hiter_le : ∀ K z, LoopStateInv cond I Q z →
      (∑' y, loopIter cond μ_body K z y * H_loop y) ≤ H_loop z := by
    intro K
    induction K with
    | zero => intro z _; simp
    | succ K ih =>
      rintro z (⟨hcz, hIz⟩ | ⟨hcz, _⟩)
      · rw [loopIter_succ, loopStep_of_holds hcz, tsum_bind_mul]
        exact (tsum_mul_mono_support (μ_body z) fun u hu =>
          ih u (hinv z hIz hcz u hu)).trans (hstep z hIz hcz)
      · simp [loopIter_of_not_holds hcz]
  simp_rw [loopExit_apply_of_hasSum (hasSum_loopExitDensity hp_pos hinv hp_exit hx),
    ENNReal.iSup_mul]
  rw [ENNReal.tsum_iSup_of_monotone fun y _ _ hK =>
    mul_le_mul_left (loopIter_indicator_mono cond μ_body x y hK) (H_exit y)]
  refine iSup_le fun K => (tsum_le_tsum fun y => ?_).trans (hiter_le K x hx)
  dsimp only
  by_cases hy : y ∈ (loopIter cond μ_body K x).support
  · rcases loopIter_support_inv hinv K hx y hy with ⟨hc, _⟩ | ⟨hcy, hQy⟩
    · simp [Set.indicator_of_notMem, hc]
    · rw [Set.indicator_of_mem (show y ∈ {z | ¬cond z} from hcy)]
      exact mul_le_mul_right (hexit y hcy hQy) _
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hy]

/-- Strong-induction horizon safety propagation across a geometric `while` loop, threading exit
predicate `E` on `(loopExit cond μ_body x).support` through active body steps. -/
theorem loopExit_safe_within {P : ℕ → α → Prop} {E : α → Prop} {p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit)
    (hinv : ∀ z, I z → cond z → ∀ u ∈ (μ_body z).support, LoopStateInv cond I Q u)
    (hp_exit : ∀ z, I z → cond z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond y})
    {N : ℕ}
    (hstep : ∀ n ≤ N, ∀ z, I z → cond z →
      (∀ m < n, ∀ u ∈ (μ_body z).support, P m u) → P n z)
    (hexit : ∀ n ≤ N, ∀ z, ¬cond z → Q z → E z → P n z)
    {x : α} (hx : LoopStateInv cond I Q x)
    (hcont : ∀ y ∈ (loopExit cond μ_body x).support, E y) :
    ∀ n ≤ N, P n x := by
  suffices ∀ n ≤ N, ∀ z, LoopStateInv cond I Q z →
      (∀ y ∈ (loopExit cond μ_body z).support, E y) → P n z from
    fun n hn => this n hn x hx hcont
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro hn z (⟨hcz, hIz⟩ | ⟨hcz, hQz⟩) hcz_cont
    · refine hstep n hn z hIz hcz fun m hm u hu =>
        ih m hm (hm.le.trans hn) u (hinv z hIz hcz u hu) fun y hy => hcz_cont y ?_
      rw [loopExit_of_holds hp_pos hinv hp_exit hIz hcz, PMF.mem_support_bind_iff]
      exact ⟨u, hu, hy⟩
    · exact hexit n hn z hcz hQz (hcz_cont z (by simp [loopExit_of_not_holds hcz]))

end

private theorem loopStateInv_true {α : Type u} {cond : α → Prop} (x : α) :
    LoopStateInv cond (fun _ => True) (fun _ => True) x :=
  (em (cond x)).imp (⟨·, trivial⟩) (⟨·, trivial⟩)

private theorem loopIter_map_inv {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop}
    {I Q : α → Prop} {g : α → β} {μ_body : α → PMF α} {μ_body' : β → PMF β}
    (hinv : ∀ u, I u → cond u → ∀ v ∈ (μ_body u).support, LoopStateInv cond I Q v)
    (hcond : ∀ u, LoopStateInv cond I Q u → (cond' (g u) ↔ cond u))
    (hμ : ∀ u, I u → cond u → μ_body' (g u) = (μ_body u).map g)
    (K : ℕ) {u : α} (hu : LoopStateInv cond I Q u) :
    loopIter cond' μ_body' K (g u) = (loopIter cond μ_body K u).map g := by
  induction K generalizing u with
  | zero => simp [loopIter, PMF.pure_map]
  | succ K ih =>
    rcases hu with ⟨hcu, hIu⟩ | ⟨hcu, hQu⟩
    · rw [loopIter_succ, loopStep_of_holds ((hcond u (Or.inl ⟨hcu, hIu⟩)).mpr hcu),
        hμ u hIu hcu, loopIter_succ, loopStep_of_holds hcu, PMF.bind_map, PMF.map_bind]
      exact bind_congr_on_support _ _ _ fun v hv => ih (hinv u hIu hcu v hv)
    · rw [loopIter_of_not_holds (mt (hcond u (Or.inr ⟨hcu, hQu⟩)).mp hcu),
        loopIter_of_not_holds hcu, PMF.pure_map]

/-- Pushing `loopIter` forward along a state map `g` that preserves the loop guard and commutes
with the body transition kernel on active states. -/
theorem loopIter_map {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop} {g : α → β}
    (hcond : ∀ u, cond' (g u) ↔ cond u) {μ_body : α → PMF α} {μ_body' : β → PMF β}
    (hμ : ∀ u, cond u → μ_body' (g u) = (μ_body u).map g) (K : ℕ) (u : α) :
    loopIter cond' μ_body' K (g u) = (loopIter cond μ_body K u).map g :=
  loopIter_map_inv (fun _ _ _ v _ => loopStateInv_true v) (fun v _ => hcond v)
    (fun v _ hc => hμ v hc) K (loopStateInv_true u)

/-- Pushing `loopExit` forward along a (possibly non-injective) state map `g` that preserves the
loop guard and commutes with the body transition kernel on states satisfying `LoopStateInv`. -/
theorem loopExit_map_inv {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop}
    {I Q : α → Prop} {g : α → β} {μ_body : α → PMF α} {μ_body' : β → PMF β}
    (hinv : ∀ u, I u → cond u → ∀ v ∈ (μ_body u).support, LoopStateInv cond I Q v)
    (hcond : ∀ u, LoopStateInv cond I Q u → (cond' (g u) ↔ cond u))
    (hμ : ∀ u, I u → cond u → μ_body' (g u) = (μ_body u).map g)
    {a : α} (ha : LoopStateInv cond I Q a) :
    loopExit cond' μ_body' (g a) = (loopExit cond μ_body a).map g := by
  classical
  let d : α → ℝ≥0∞ := fun y => ⨆ K : ℕ, Set.indicator {z | ¬cond z} (loopIter cond μ_body K a) y
  let d' : β → ℝ≥0∞ :=
    fun y' => ⨆ K : ℕ, Set.indicator {z | ¬cond' z} (loopIter cond' μ_body' K (g a)) y'
  have hd' (y' : β) : d' y' = ∑' y, if y' = g y then d y else 0 := by
    simp_rw [show ∀ y, (if y' = g y then d y else 0) = ⨆ K : ℕ,
        if y' = g y then Set.indicator {z | ¬cond z} (loopIter cond μ_body K a) y else 0 from
      fun y => by split_ifs <;> simp [d]]
    rw [ENNReal.tsum_iSup_of_monotone fun y _ _ hK => by
      split_ifs
      · exact loopIter_indicator_mono cond μ_body a y hK
      · exact le_rfl]
    refine iSup_congr fun K => ?_
    rw [loopIter_map_inv hinv hcond hμ K ha, Set.indicator_apply, PMF.map_apply]
    trans ∑' y, if y' ∈ {z | ¬cond' z} then
        (if y' = g y then loopIter cond μ_body K a y else 0) else 0
    · split_ifs <;> simp
    · refine tsum_congr fun y => ?_
      by_cases hys : y ∈ (loopIter cond μ_body K a).support
      · by_cases heq : y' = g y <;>
          simp [heq, Set.indicator_apply, hcond y (loopIter_support_inv hinv K ha y hys)]
      · simp [Set.indicator_apply, (PMF.apply_eq_zero_iff _ _).mpr hys]
  have hsum : HasSum d' 1 ↔ HasSum d 1 := by
    simp_rw [CompleteLattice.summable.hasSum_iff, hd']
    rw [tsum_comm]
    simp_rw [tsum_ite_eq]
  by_cases h : HasSum d 1
  · ext y'
    rw [loopExit_apply_of_hasSum (hsum.mpr h)]
    change d' y' = _
    rw [hd', PMF.map_apply]
    exact tsum_congr fun y => by split_ifs <;> simp [loopExit_apply_of_hasSum h, d]
  · dsimp only [d, d'] at hsum h
    simp only [loopExit, hsum.not.mpr h, h, ↓reduceDIte, PMF.pure_map]

/-- Pushing `loopExit` forward along a state map `g` that preserves the loop guard and commutes
with the body transition kernel on active states. -/
theorem loopExit_map {α : Type u} {β : Type v} {cond : α → Prop} {cond' : β → Prop} {g : α → β}
    (hcond : ∀ u, cond' (g u) ↔ cond u) {μ_body : α → PMF α} {μ_body' : β → PMF β}
    (hμ : ∀ u, cond u → μ_body' (g u) = (μ_body u).map g) (a : α) :
    loopExit cond' μ_body' (g a) = (loopExit cond μ_body a).map g :=
  loopExit_map_inv (fun _ _ _ v _ => loopStateInv_true v) (fun v _ => hcond v)
    (fun v _ hc => hμ v hc) (loopStateInv_true a)

end Cslib.Probability.PMF
