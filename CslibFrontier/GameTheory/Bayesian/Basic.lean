/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.Payoff
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Bayesian games, Bayesian Nash equilibria, and `k`-resilience

This module formalizes finite **games with incomplete information (Bayesian games)** following
[TardosVazirani2007], Section 1.6 (pp. 18–19), and [DodisRabin2007], Sections 8.2 and 8.4.1
(pp. 187–188, 191–192), extending `Cslib.GameTheory.BayesianGame`
(`CslibFrontier.GameTheory.Mechanism.Indirect`, which models independent priors and private-value
utilities) to:

* **Arbitrary correlated joint type priors** `prior : PMF (∀ i, T i)` and **interdependent-value
  utilities** `payoff : ι → (∀ j, T j) → (∀ j, S j) → ℝ` depending on the full type profile `t`
  (`Game`), embedding complete-information strategic games via `Game.ofPayoffGame`.
* **Kernel-based expected payoffs** (`Game.expectedPayoff`), together with a statistical-distance
  stability bound (`Game.abs_expectedPayoff_sub_le`) used by statistical and computational
  mediator-removal arguments.
* **Behavioral Bayesian Nash equilibria** (`Game.IsBayesianNash`), characterized by interim
  optimality (`Game.isBayesianNash_iff_interim`) and pure-deviation optimality
  (`Game.isBayesianNash_iff_pure`), bridged to `CostGame.IsMixedNash` on complete-information
  games (`Game.ofPayoffGame_isBayesianNash_iff_isMixedNash`), and proved to exist in every finite
  Bayesian game with nonempty action sets (`Game.exists_isBayesianNash`, via Harsanyi's
  agent-normal-form reduction to `CostGame.exists_isMixedNash`).
* **`k`-resilient Bayesian Nash equilibria** (`Game.IsKResilientBayesianNash`, [DodisRabin2007],
  Section 8.4.1, p. 192): stability against arbitrary correlated type-pooling deviations by
  coalitions of cardinality at most `k` where no member of the coalition strictly benefits,
  antitone in `k`, coinciding with `Game.IsBayesianNash` at `k = 1`, and equivalent to pure
  coalition deviations (`Game.isKResilientBayesianNash_iff_pure`).

## Main definitions

* `Cslib.GameTheory.Bayesian.Game`: finite Bayesian game with correlated joint type prior and
  type-profile-dependent utilities.
* `Cslib.GameTheory.Bayesian.Game.ofPayoffGame`: complete-information embedding of a `PayoffGame`.
* `Cslib.GameTheory.Bayesian.Game.expectedPayoff`: ex-ante expected utility under a
  type-conditioned action-profile kernel.
* `Cslib.GameTheory.Bayesian.behavioralKernel`,
  `Cslib.GameTheory.Bayesian.pureProfileToBehavioral`,
  `Cslib.GameTheory.Bayesian.coalitionKernel`: action-profile kernels induced by independent
  behavioral strategies, pure strategies, and correlated coalition deviations.
* `Cslib.GameTheory.Bayesian.Game.interimPayoff`,
  `Cslib.GameTheory.Bayesian.Game.IsBayesianNash`: weighted interim payoff and Bayesian Nash
  equilibrium.
* `Cslib.GameTheory.Bayesian.Game.IsKResilientBayesianNash`: `k`-resilient Bayesian Nash
  equilibrium against correlated coalitional deviations ([DodisRabin2007], Section 8.4.1, p. 192).

## Main results

* `Cslib.GameTheory.Bayesian.Game.abs_expectedPayoff_sub_le`: bounded-utility perturbation under
  pointwise statistical distance of action kernels.
* `Cslib.GameTheory.Bayesian.Game.isBayesianNash_iff_interim`,
  `Cslib.GameTheory.Bayesian.Game.isBayesianNash_iff_pure`: equivalence of ex-ante, interim, and
  pure-deviation Bayesian Nash equilibrium.
* `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isBayesianNash_iff_isMixedNash`,
  `Cslib.GameTheory.Bayesian.Game.ofPayoffGame_isBayesianNash_pure_iff_isPureNash`: bridges to
  `CostGame.IsMixedNash` and `PayoffGame.IsPureNash`.
* `Cslib.GameTheory.Bayesian.Game.exists_isBayesianNash`: existence of a behavioral Bayesian Nash
  equilibrium in every finite Bayesian game with nonempty action sets.
* `Cslib.GameTheory.Bayesian.Game.IsKResilientBayesianNash.anti`,
  `Cslib.GameTheory.Bayesian.Game.isKResilientBayesianNash_one_iff`,
  `Cslib.GameTheory.Bayesian.Game.isKResilientBayesianNash_iff_pure`: antitonicity, `k = 1`
  recovery of `IsBayesianNash`, and equivalence with deterministic pooled-type coalition deviations.

## References

* [Y. Dodis and T. Rabin, *Cryptography and Game Theory*][DodisRabin2007], Section 8.2
  (pp. 187–188) and Section 8.4.1 (pp. 191–192)
* [J. C. Harsanyi, *Games with incomplete information played by ``Bayesian'' players*][Harsanyi1967]
* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007], Section 1.6 (pp. 18–19)
-/

public section

namespace Cslib.GameTheory.Bayesian

open Cslib.GameTheory Cslib.Probability Cslib.Probability.PMF
open Finset Function

/-! ### Core definitions: Bayesian games and action-profile kernels -/

/-- A **finite game with incomplete information (Bayesian game)** ([TardosVazirani2007],
Section 1.6, pp. 18–19; [DodisRabin2007], Section 8.2, pp. 187–188):
* `prior` is a publicly known joint distribution on the type profiles `∀ i, T i` (not restricted to
  independent product distributions);
* `payoff i t s` is player `i`'s real-valued utility at full type profile `t` and action profile
  `s`. -/
structure Game (ι : Type*) (T S : ι → Type*) where
  /-- Joint prior distribution over players' private type profiles. -/
  prior : PMF (∀ i, T i)
  /-- Real-valued utility of player `i` given the full type profile `t` and action profile `s`. -/
  payoff : ι → (∀ j, T j) → (∀ j, S j) → ℝ

namespace Game

/-- Embed a complete-information `PayoffGame ι S` as a Bayesian game with trivial types `Unit` and
a point-mass prior ([DodisRabin2007], Section 8.2, p. 188). -/
@[expose] noncomputable def ofPayoffGame {ι : Type*} {S : ι → Type*} (G : PayoffGame ι S) :
    Game ι (fun _ => Unit) S where
  prior := PMF.pure (fun _ => ())
  payoff i _ s := G.payoff i s

@[simp]
theorem ofPayoffGame_prior {ι : Type*} {S : ι → Type*} (G : PayoffGame ι S) :
    (ofPayoffGame G).prior = PMF.pure (fun _ => ()) :=
  rfl

@[simp]
theorem ofPayoffGame_payoff {ι : Type*} {S : ι → Type*} (G : PayoffGame ι S)
    (i : ι) (t : ι → Unit) (s : ∀ j, S j) :
    (ofPayoffGame G).payoff i t s = G.payoff i s :=
  rfl

/-- Ex-ante **expected payoff** of player `i` under a type-conditioned action-profile kernel
`K : (∀ j, T j) → PMF (∀ j, S j)`: `E_{t ∼ prior}[E_{s ∼ K t}[payoff i t s]]`. -/
noncomputable def expectedPayoff {ι : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) (K : (∀ j, T j) → PMF (∀ j, S j)) (i : ι) : ℝ :=
  ∑ t : ∀ j, T j, (G.prior t).toReal * ∑ s : ∀ j, S j, (K t s).toReal * G.payoff i t s

theorem expectedPayoff_eq {ι : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) (K : (∀ j, T j) → PMF (∀ j, S j)) (i : ι) :
    G.expectedPayoff K i =
      ∑ t : ∀ j, T j, (G.prior t).toReal * ∑ s : ∀ j, S j, (K t s).toReal * G.payoff i t s := by
  rfl

/-- Expected payoff on a complete-information game `ofPayoffGame G` evaluates the kernel at the
unique type profile `fun _ => ()`. -/
theorem ofPayoffGame_expectedPayoff {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (S j)]
    (G : PayoffGame ι S) (K : (ι → Unit) → PMF (∀ j, S j)) (i : ι) :
    (ofPayoffGame G).expectedPayoff K i =
      ∑ s : ∀ j, S j, (K (fun _ => ()) s).toReal * G.payoff i s := by
  rw [expectedPayoff_eq, ofPayoffGame_prior]
  exact sum_pure_toReal_mul (Finset.mem_univ _) _

/-- Expected payoff depends on the kernel `K` only on the support of `G.prior`. -/
theorem expectedPayoff_congr {ι : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) {K₁ K₂ : (∀ j, T j) → PMF (∀ j, S j)}
    (hK : ∀ t ∈ G.prior.support, K₁ t = K₂ t) (i : ι) :
    G.expectedPayoff K₁ i = G.expectedPayoff K₂ i := by
  rw [expectedPayoff_eq, expectedPayoff_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t ∈ G.prior.support
  · rw [hK t ht]
  · have hzero : G.prior t = 0 := (PMF.apply_eq_zero_iff G.prior t).mpr ht
    simp [hzero]

/-- **Statistical-distance stability of expected payoff**: if player `i`'s utility is bounded in
absolute value by `B` and kernels `K₁`, `K₂` have statistical distance at most `ε` on every type
profile in `G.prior.support`, then the ex-ante expected payoffs differ by at most `2 * B * ε`. -/
theorem abs_expectedPayoff_sub_le {ι : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) (K₁ K₂ : (∀ j, T j) → PMF (∀ j, S j)) (i : ι) {B ε : ℝ}
    (hB : ∀ t s, |G.payoff i t s| ≤ B)
    (hdist : ∀ t ∈ G.prior.support, dist (K₁ t) (K₂ t) ≤ ε) :
    |G.expectedPayoff K₁ i - G.expectedPayoff K₂ i| ≤ 2 * B * ε := by
  have hB0 : 0 ≤ B := by
    obtain ⟨t₀, _⟩ := G.prior.support_nonempty
    obtain ⟨s₀, _⟩ := (K₁ t₀).support_nonempty
    exact (abs_nonneg _).trans (hB t₀ s₀)
  rw [expectedPayoff_eq, expectedPayoff_eq, ← Finset.sum_sub_distrib]
  calc
    |∑ t, ((G.prior t).toReal * ∑ s, (K₁ t s).toReal * G.payoff i t s -
        (G.prior t).toReal * ∑ s, (K₂ t s).toReal * G.payoff i t s)|
      ≤ ∑ t, |(G.prior t).toReal * ∑ s, (K₁ t s).toReal * G.payoff i t s -
          (G.prior t).toReal * ∑ s, (K₂ t s).toReal * G.payoff i t s| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t, (G.prior t).toReal * (2 * B * ε) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases ht : t ∈ G.prior.support
        · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          exact (PMF.abs_sum_mul_sub_le (K₁ t) (K₂ t) (G.payoff i t) (hB t)).trans
            (mul_le_mul_of_nonneg_left (hdist t ht) (by linarith))
        · have hzero : G.prior t = 0 := (PMF.apply_eq_zero_iff G.prior t).mpr ht
          simp [hzero]
    _ = 2 * B * ε := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]

/-- Averaging a family of kernels `K a` over a finite distribution `μ` averages the expected
payoff. -/
theorem expectedPayoff_bind {ι α : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) (μ : PMF α) (K : α → (∀ j, T j) → PMF (∀ j, S j)) (i : ι) :
    G.expectedPayoff (fun t => μ.bind fun a => K a t) i =
      ∑ a, (μ a).toReal * G.expectedPayoff (K a) i := by
  simp only [expectedPayoff_eq]
  simp_rw [PMF.sum_bind_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  refine Finset.sum_congr rfl fun s _ => by ring

/-- If every kernel `K a` achieves expected payoff at most `c` for player `i`, then any mixture
`fun t => μ.bind fun a => K a t` over an arbitrary probability mass function `μ : PMF α` also
achieves expected payoff at most `c`. -/
theorem expectedPayoff_bind_le {ι α : Type*} {T S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
    (G : Game ι T S) (μ : PMF α) (K : α → (∀ j, T j) → PMF (∀ j, S j)) (i : ι) {c : ℝ}
    (hc : ∀ a, G.expectedPayoff (K a) i ≤ c) :
    G.expectedPayoff (fun t => μ.bind fun a => K a t) i ≤ c := by
  have hμ_sum : Summable fun a : α => (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  have hμ_tsum : ∑' a : α, (μ a).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun a => μ.apply_ne_top a), μ.tsum_coe, ENNReal.toReal_one]
  have hterm_sum (t : ∀ j, T j) (s : ∀ j, S j) :
      Summable fun a : α => (μ a).toReal * ((K a t s).toReal * G.payoff i t s) := by
    refine Summable.of_norm_bounded (g := fun a => (μ a).toReal * |G.payoff i t s|)
      (hμ_sum.mul_right _) fun a => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (PMF.toReal_apply_le_one (K a t) s))
      ENNReal.toReal_nonneg
  have hbind_eq (t : ∀ j, T j) (s : ∀ j, S j) :
      ((μ.bind fun a => K a t) s).toReal * G.payoff i t s =
        ∑' a : α, (μ a).toReal * ((K a t s).toReal * G.payoff i t s) := by
    rw [PMF.bind_apply, ENNReal.tsum_toReal_eq fun a =>
      ENNReal.mul_ne_top (μ.apply_ne_top a) ((K a t).apply_ne_top s), ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [ENNReal.toReal_mul, mul_assoc]
  have htsum_eq :
      G.expectedPayoff (fun t => μ.bind fun a => K a t) i =
        ∑' a : α, (μ a).toReal * G.expectedPayoff (K a) i := by
    rw [expectedPayoff_eq]
    simp_rw [hbind_eq]
    have hinner (t : ∀ j, T j) :
        (G.prior t).toReal * ∑ s : ∀ j, S j,
            ∑' a : α, (μ a).toReal * ((K a t s).toReal * G.payoff i t s) =
          ∑' a : α, (μ a).toReal *
            ((G.prior t).toReal * ∑ s : ∀ j, S j, (K a t s).toReal * G.payoff i t s) := by
      rw [← Summable.tsum_finsetSum (fun s _ => hterm_sum t s), ← tsum_mul_left]
      refine tsum_congr fun a => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hinner]
    have houter_sum (t : ∀ j, T j) :
        Summable fun a : α => (μ a).toReal *
          ((G.prior t).toReal * ∑ s : ∀ j, S j, (K a t s).toReal * G.payoff i t s) := by
      have hrewrite : (fun a : α => (μ a).toReal *
            ((G.prior t).toReal * ∑ s : ∀ j, S j, (K a t s).toReal * G.payoff i t s)) =
          fun a => ∑ s : ∀ j, S j,
            (G.prior t).toReal * ((μ a).toReal * ((K a t s).toReal * G.payoff i t s)) := by
        funext a; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hrewrite]
      exact summable_sum fun s _ => (hterm_sum t s).mul_left _
    rw [← Summable.tsum_finsetSum (fun t _ => houter_sum t)]
    refine tsum_congr fun a => ?_
    rw [expectedPayoff_eq, Finset.mul_sum]
  have hsum_pay : Summable fun a : α => (μ a).toReal * G.expectedPayoff (K a) i := by
    have hrewrite : (fun a : α => (μ a).toReal * G.expectedPayoff (K a) i) =
        fun a => ∑ t : ∀ j, T j, ∑ s : ∀ j, S j,
          (G.prior t).toReal * ((μ a).toReal * ((K a t s).toReal * G.payoff i t s)) := by
      funext a
      rw [expectedPayoff_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hrewrite]
    exact summable_sum fun t _ => summable_sum fun s _ => (hterm_sum t s).mul_left _
  rw [htsum_eq]
  calc
    ∑' a : α, (μ a).toReal * G.expectedPayoff (K a) i
      ≤ ∑' a : α, (μ a).toReal * c :=
        hsum_pay.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (hc a) ENNReal.toReal_nonneg)
          (hμ_sum.mul_right c)
    _ = c := by rw [tsum_mul_right, hμ_tsum, one_mul]

end Game

/-! ### Behavioral strategies, coalition deviations, and equilibrium concepts -/

section Behavioral

variable {ι : Type*} {T S : ι → Type*}

/-- Embed a pure Bayesian strategy profile `σ : ∀ i, T i → S i` as a behavioral profile placing
point mass on `σ i (t i)`. -/
@[expose] noncomputable def pureProfileToBehavioral (σ : ∀ i, T i → S i) :
    ∀ i, T i → PMF (S i) :=
  fun i ti => PMF.pure (σ i ti)

/-- Replace coordinates in coalition `C` of a profile `s` by `sC`. -/
@[expose] def patchCoalition [DecidableEq ι] {α : ι → Type*} (C : Finset ι)
    (sC : ∀ j : C, α j.val) (s : ∀ j, α j) : ∀ j, α j :=
  fun j => if h : j ∈ C then sC ⟨j, h⟩ else s j

@[simp]
theorem patchCoalition_mem [DecidableEq ι] {α : ι → Type*} {C : Finset ι}
    (sC : ∀ j : C, α j.val) (s : ∀ j, α j) {j : ι} (hj : j ∈ C) :
    patchCoalition C sC s j = sC ⟨j, hj⟩ := by
  simp [patchCoalition, hj]

@[simp]
theorem patchCoalition_notMem [DecidableEq ι] {α : ι → Type*} {C : Finset ι}
    (sC : ∀ j : C, α j.val) (s : ∀ j, α j) {j : ι} (hj : j ∉ C) :
    patchCoalition C sC s j = s j := by
  simp [patchCoalition, hj]

@[simp]
theorem patchCoalition_self [DecidableEq ι] {α : ι → Type*} (C : Finset ι) (s : ∀ j, α j) :
    patchCoalition C (fun j : C => s j.val) s = s := by
  funext j
  by_cases hj : j ∈ C <;> simp [patchCoalition, hj]

@[simp]
theorem patchCoalition_singleton [DecidableEq ι] {α : ι → Type*} (i : ι)
    (sC : ∀ j : ({i} : Finset ι), α j.val) (s : ∀ j, α j) :
    patchCoalition {i} sC s = Function.update s i (sC ⟨i, Finset.mem_singleton_self i⟩) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [patchCoalition]
  · simp [patchCoalition, hj]

variable [Fintype ι] [∀ j, Fintype (S j)]

/-- The type-conditioned action-profile kernel induced by an independent behavioral strategy
profile `β : ∀ i, T i → PMF (S i)`: at type profile `t`, player `j` samples its action
independently from `β j (t j)`. -/
noncomputable def behavioralKernel (β : ∀ i, T i → PMF (S i)) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  PMF.pi (fun j => β j (t j))

@[simp]
theorem behavioralKernel_apply (β : ∀ i, T i → PMF (S i)) (t : ∀ j, T j) (s : ∀ j, S j) :
    behavioralKernel β t s = ∏ j, β j (t j) (s j) :=
  PMF.pi_apply (fun j => β j (t j)) s

/-- Pure behavioral strategies induce point-mass action profiles. -/
theorem behavioralKernel_pureProfile (σ : ∀ i, T i → S i) (t : ∀ j, T j) :
    behavioralKernel (pureProfileToBehavioral σ) t = PMF.pure (fun j => σ j (t j)) := by
  classical
  ext s
  rw [behavioralKernel_apply, PMF.pure_apply]
  by_cases hs : s = fun j => σ j (t j)
  · subst hs
    simp [pureProfileToBehavioral]
  · rw [ite_eq_right (fun h => absurd h hs)]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pureProfileToBehavioral, hj])

/-- The type-conditioned action-profile kernel when coalition `C` pools its types `t|_C` and plays
a correlated randomized action strategy `δC`, while outsiders `j ∉ C` play independently according
to `β` ([DodisRabin2007], Section 8.4.1, p. 192). -/
noncomputable def coalitionKernel [DecidableEq ι] (β : ∀ i, T i → PMF (S i)) (C : Finset ι)
    (δC : (∀ j : C, T j.val) → PMF (∀ j : C, S j.val)) (t : ∀ j, T j) : PMF (∀ j, S j) :=
  (δC fun j : C => t j.val).bind fun sC =>
    (behavioralKernel β t).map fun s => patchCoalition C sC s

/-- Expectation under `coalitionKernel` separates coalition `C`'s correlated draw from outsiders'
independent draws. -/
theorem sum_coalitionKernel_mul [DecidableEq ι] (β : ∀ i, T i → PMF (S i)) (C : Finset ι)
    (δC : (∀ j : C, T j.val) → PMF (∀ j : C, S j.val)) (t : ∀ j, T j) (f : (∀ j, S j) → ℝ) :
    ∑ s, (coalitionKernel β C δC t s).toReal * f s =
      ∑ sC : ∀ j : C, S j.val, (δC (fun j => t j.val) sC).toReal *
        ∑ s : ∀ j, S j, (behavioralKernel β t s).toReal * f (patchCoalition C sC s) := by
  rw [coalitionKernel, PMF.sum_bind_mul]
  refine Finset.sum_congr rfl fun sC _ => ?_
  rw [PMF.sum_map_mul]

/-- A singleton coalition deviation coincides with unilateral strategy replacement in
`behavioralKernel`. -/
theorem coalitionKernel_singleton [DecidableEq ι] (β : ∀ i, T i → PMF (S i)) (i : ι)
    (βi : T i → PMF (S i)) (t : ∀ j, T j) :
    coalitionKernel β {i}
      (fun tC => (βi (tC ⟨i, Finset.mem_singleton_self i⟩)).map
        fun a (j : ({i} : Finset ι)) => (Finset.mem_singleton.mp j.property).symm ▸ a) t =
      behavioralKernel (Function.update β i βi) t := by
  classical
  ext s
  simp only [coalitionKernel, PMF.bind_apply, PMF.map_apply, behavioralKernel_apply, tsum_fintype]
  have hinner (a : S i) :
      (∑ s' : ∀ j, S j,
          (if s = patchCoalition {i}
                (fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ a) s'
            then ∏ j, β j (t j) (s' j) else 0)) =
        (if s i = a then 1 else 0) * ∏ j ∈ Finset.univ.erase i, β j (t j) (s j) := by
    have hcond (s' : ∀ j, S j) :
        (s = patchCoalition {i}
          (fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ a) s') ↔
        (s i = a ∧ ∀ j, j ≠ i → s' j = s j) := by
      rw [patchCoalition_singleton]
      simp only [funext_iff]
      constructor
      · intro h
        refine ⟨by simpa using h i, fun j hj => ?_⟩
        simpa [hj] using (h j).symm
      · rintro ⟨hi, hne⟩ j
        by_cases hj : j = i
        · subst hj; simpa using hi
        · simp [hj, hne j hj]
    simp_rw [hcond]
    by_cases hsi : s i = a
    · simp only [hsi, true_and, ↓reduceIte, one_mul]
      rw [← Finset.sum_filter]
      have hbij :
          ∑ s' ∈ Finset.univ.filter (fun s' : ∀ j, S j => ∀ j, j ≠ i → s' j = s j),
              ∏ j, β j (t j) (s' j) =
            ∑ b : S i, ∏ j, β j (t j) (Function.update s i b j) := by
        refine Finset.sum_nbij' (fun s' => s' i) (fun b => Function.update s i b) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj; simp [hj]
        · intro s' hs'
          have hne := (Finset.mem_filter.mp hs').2
          funext j
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, hne j hj]
        · intro b _; simp
        · intro s' hs'
          have hne := (Finset.mem_filter.mp hs').2
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj, hne j hj]
      rw [hbij]
      have hfactor (b : S i) :
          ∏ j, β j (t j) (Function.update s i b j) =
            β i (t i) b * ∏ j ∈ Finset.univ.erase i, β j (t j) (s j) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp_rw [hfactor]
      rw [← Finset.sum_mul]
      have hsum1 : ∑ b : S i, β i (t i) b = 1 := by
        simpa only [tsum_fintype] using (β i (t i)).tsum_coe
      rw [hsum1, one_mul]
    · simp [hsi]
  have hstep :
      ∑ sC : ∀ j : ({i} : Finset ι), S j.val,
        (∑ a : S i,
            if sC = fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ a
            then βi (t i) a else 0) *
          (∑ s' : ∀ j, S j,
            if s = patchCoalition {i} sC s' then ∏ j, β j (t j) (s' j) else 0) =
        ∑ a : S i, βi (t i) a *
          ((if s i = a then 1 else 0) * ∏ j ∈ Finset.univ.erase i, β j (t j) (s j)) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single
      (fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ a)]
    · simp only [↓reduceIte]
      rw [hinner a]
    · intro sC _ hsC
      simp [hsC]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans ∑ a : S i, βi (t i) a *
      ((if s i = a then 1 else 0) * ∏ j ∈ Finset.univ.erase i, β j (t j) (s j))
  · refine (Finset.sum_congr rfl fun sC _ => congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun a _ => by congr)
      (Finset.sum_congr rfl fun s' _ => by congr)).trans hstep
  rw [Finset.sum_eq_single (s i)]
  · simp only [↓reduceIte, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

end Behavioral

namespace Game

section Equilibrium

variable {ι : Type*} {T S : ι → Type*}
  [Fintype ι] [DecidableEq ι] [∀ j, Fintype (T j)] [∀ j, Fintype (S j)]
  (G : Game ι T S)

/-- Division-free **weighted interim payoff** of player `i` at type `ti` when playing pure action
`a` while the remaining players follow behavioral profile `β`:
`∑_{t : t i = ti} prior(t) · E_{s ∼ β(t)}[payoff i t (update s i a)]`. -/
noncomputable def interimPayoff (β : ∀ j, T j → PMF (S j))
    (i : ι) [DecidableEq (T i)] (ti : T i) (a : S i) : ℝ :=
  ∑ t : ∀ j, T j,
    if t i = ti then
      (G.prior t).toReal *
        ∑ s : ∀ j, S j, (behavioralKernel β t s).toReal * G.payoff i t (Function.update s i a)
    else 0

theorem interimPayoff_eq (β : ∀ j, T j → PMF (S j))
    (i : ι) [DecidableEq (T i)] (ti : T i) (a : S i) :
    G.interimPayoff β i ti a =
      ∑ t : ∀ j, T j,
        if t i = ti then
          (G.prior t).toReal *
            ∑ s : ∀ j, S j, (behavioralKernel β t s).toReal * G.payoff i t (Function.update s i a)
        else 0 := by
  rfl

/-- Regroup a double sum `∑ x, w x * ∑ y, μ (key x) y * f x y` by fibers `key x = k`. -/
theorem sum_fiber_mul_sum {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ]
    (key : α → κ) (w : α → ℝ) (μ : κ → β → ℝ) (f : α → β → ℝ) :
    ∑ x : α, w x * ∑ y : β, μ (key x) y * f x y =
      ∑ k : κ, ∑ y : β, μ k y * ∑ x : α, if key x = k then w x * f x y else 0 := by
  have hgroup :
      ∑ x : α, w x * ∑ y : β, μ (key x) y * f x y =
        ∑ k : κ, ∑ x : α,
          if key x = k then w x * ∑ y : β, μ k y * f x y else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (key x)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hgroup]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : key x = k
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_congr rfl fun y _ => by ring
  · simp [hx]

/-- Unilateral replacement of player `i`'s behavioral strategy decomposes `expectedPayoff` as the
sum over types `ti : T i` of the `βi ti`-average of `interimPayoff`. -/
theorem expectedPayoff_update_eq_sum_interimPayoff
    (β : ∀ j, T j → PMF (S j)) (i : ι) [DecidableEq (T i)] (βi : T i → PMF (S i)) :
    G.expectedPayoff (behavioralKernel (Function.update β i βi)) i =
      ∑ ti : T i, ∑ a : S i, (βi ti a).toReal * G.interimPayoff β i ti a := by
  have hkern (t : ∀ j, T j) :
      ∑ s, (behavioralKernel (Function.update β i βi) t s).toReal * G.payoff i t s =
        ∑ a : S i, (βi (t i) a).toReal *
          ∑ s, (behavioralKernel β t s).toReal * G.payoff i t (Function.update s i a) := by
    rw [← coalitionKernel_singleton β i βi t, sum_coalitionKernel_mul]
    rw [PMF.sum_map_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [patchCoalition_singleton]
  rw [expectedPayoff_eq]
  simp_rw [hkern]
  simpa only [interimPayoff_eq] using sum_fiber_mul_sum
    (fun t : ∀ j, T j => t i)
    (fun t => (G.prior t).toReal)
    (fun ti a => (βi ti a).toReal)
    (fun t a => ∑ s, (behavioralKernel β t s).toReal * G.payoff i t (Function.update s i a))

/-- In particular, player `i`'s honest ex-ante payoff is the sum over `ti` of its `β i ti`-average
interim payoff. -/
theorem expectedPayoff_behavioralKernel_eq_sum_interimPayoff
    (β : ∀ j, T j → PMF (S j)) (i : ι) [DecidableEq (T i)] :
    G.expectedPayoff (behavioralKernel β) i =
      ∑ ti : T i, ∑ a : S i, (β i ti a).toReal * G.interimPayoff β i ti a := by
  simpa only [Function.update_eq_self] using
    G.expectedPayoff_update_eq_sum_interimPayoff β i (β i)

/-- A behavioral strategy profile `β : ∀ i, T i → PMF (S i)` is a **Bayesian Nash equilibrium**
([TardosVazirani2007], Section 1.6, pp. 18–19; [DodisRabin2007], Section 8.2, p. 187) if no player
can strictly increase its ex-ante expected payoff by deviating unilaterally to any behavioral
strategy. -/
@[expose] def IsBayesianNash (β : ∀ i, T i → PMF (S i)) : Prop :=
  ∀ (i : ι) (βi : T i → PMF (S i)),
    G.expectedPayoff (behavioralKernel (Function.update β i βi)) i ≤
      G.expectedPayoff (behavioralKernel β) i

/-- **Ex-ante / interim equivalence**: a behavioral profile `β` is a Bayesian Nash equilibrium if
and only if at every player `i` and every type `ti`, every pure action `a` yields weighted interim
payoff at most player `i`'s equilibrium interim payoff at `ti`. -/
theorem isBayesianNash_iff_interim [∀ j, DecidableEq (T j)] {β : ∀ j, T j → PMF (S j)} :
    G.IsBayesianNash β ↔
      ∀ (i : ι) (ti : T i) (a : S i),
        G.interimPayoff β i ti a ≤
          ∑ b : S i, (β i ti b).toReal * G.interimPayoff β i ti b := by
  constructor
  · intro hbn i ti a
    have hdev := hbn i (Function.update (β i) ti (PMF.pure a))
    rw [G.expectedPayoff_update_eq_sum_interimPayoff,
      G.expectedPayoff_behavioralKernel_eq_sum_interimPayoff] at hdev
    have hsplit (f : T i → ℝ) : ∑ x : T i, f x = f ti + ∑ x ∈ Finset.univ.erase ti, f x :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ti)).symm
    rw [hsplit, hsplit] at hdev
    have herase :
        ∑ x ∈ Finset.univ.erase ti,
            ∑ b : S i, (Function.update (β i) ti (PMF.pure a) x b).toReal *
              G.interimPayoff β i x b =
          ∑ x ∈ Finset.univ.erase ti,
            ∑ b : S i, (β i x b).toReal * G.interimPayoff β i x b :=
      Finset.sum_congr rfl fun x hx => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [herase, Function.update_self, PMF.sum_pure_toReal_mul (Finset.mem_univ a)] at hdev
    linarith
  · intro hint i βi
    rw [G.expectedPayoff_update_eq_sum_interimPayoff,
      G.expectedPayoff_behavioralKernel_eq_sum_interimPayoff]
    refine Finset.sum_le_sum fun ti _ => ?_
    exact PMF.sum_mul_le (βi ti) (G.interimPayoff β i ti) _ (hint i ti)

/-- Unilateral behavioral deviations gain no more than pure deviations: `β` is a Bayesian Nash
equilibrium iff no player can strictly improve by deviating to a pure strategy `σi : T i → S i`. -/
theorem isBayesianNash_iff_pure {β : ∀ j, T j → PMF (S j)} :
    G.IsBayesianNash β ↔
      ∀ (i : ι) (σi : T i → S i),
        G.expectedPayoff (behavioralKernel (Function.update β i fun ti => PMF.pure (σi ti))) i ≤
          G.expectedPayoff (behavioralKernel β) i := by
  classical
  refine ⟨fun h i σi => h i fun ti => PMF.pure (σi ti), fun h => ?_⟩
  rw [G.isBayesianNash_iff_interim]
  intro i ti a
  have hne : ∀ x : T i, Nonempty (S i) := fun x =>
    let ⟨b, _⟩ := (β i x).support_nonempty; ⟨b⟩
  have hmax (x : T i) : ∃ b : S i,
      ∑ c : S i, (β i x c).toReal * G.interimPayoff β i x c ≤ G.interimPayoff β i x b := by
    have := hne x
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (G.interimPayoff β i x)
      Finset.univ_nonempty
    exact ⟨b, PMF.sum_mul_le (β i x) (G.interimPayoff β i x) (G.interimPayoff β i x b)
      fun c => hb c (Finset.mem_univ c)⟩
  let σi : T i → S i := fun x => if x = ti then a else (hmax x).choose
  have hpure := h i σi
  rw [G.expectedPayoff_update_eq_sum_interimPayoff,
    G.expectedPayoff_behavioralKernel_eq_sum_interimPayoff] at hpure
  have hsplit (f : T i → ℝ) : ∑ x : T i, f x = f ti + ∑ x ∈ Finset.univ.erase ti, f x :=
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ ti)).symm
  rw [hsplit, hsplit] at hpure
  have hti_eq : ∑ b : S i, (PMF.pure (σi ti) b).toReal * G.interimPayoff β i ti b =
      G.interimPayoff β i ti a := by
    rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _)]
    simp [σi]
  have hrest :
      ∑ x ∈ Finset.univ.erase ti, ∑ b : S i, (β i x b).toReal * G.interimPayoff β i x b ≤
        ∑ x ∈ Finset.univ.erase ti,
          ∑ b : S i, (PMF.pure (σi x) b).toReal * G.interimPayoff β i x b := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _)]
    simp only [σi, Finset.ne_of_mem_erase hx, ↓reduceIte]
    exact (hmax x).choose_spec
  linarith

/-! ### Complete-information bridges to `CostGame.IsMixedNash` and `PayoffGame.IsPureNash` -/

/-- On a complete-information game `ofPayoffGame G`, behavioral Bayesian Nash equilibria coincide
with mixed Nash equilibria of `G.toCostGame`. -/
theorem ofPayoffGame_isBayesianNash_iff_isMixedNash (G₀ : PayoffGame ι S)
    (β : ∀ i, Unit → PMF (S i)) :
    (ofPayoffGame G₀).IsBayesianNash β ↔
      G₀.toCostGame.IsMixedNash (fun i a => (β i () a).toReal) := by
  have hmix (i : ι) : IsMixedStrategy (fun a => (β i () a).toReal) :=
    isMixedStrategy_iff.mpr ⟨fun _ => ENNReal.toReal_nonneg, PMF.sum_toReal (β i ())⟩
  have hprod (s : ∀ j, S j) :
      (behavioralKernel β (fun _ => ()) s).toReal =
        productWeight (fun j a => (β j () a).toReal) s := by
    rw [behavioralKernel_apply, productWeight_def, ENNReal.toReal_prod]
  have hinterim (i : ι) (a : S i) :
      (ofPayoffGame G₀).interimPayoff β i () a =
        -G₀.toCostGame.deviationCost (fun j b => (β j () b).toReal) i a := by
    rw [interimPayoff_eq, CostGame.deviationCost_def, ofPayoffGame_prior]
    have hunit : ∀ t : ι → Unit, t = fun _ => () := fun t => funext fun _ => rfl
    rw [Finset.sum_eq_single (fun _ => ())]
    · simp only [↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        ofPayoffGame_payoff, PayoffGame.toCostGame_cost, mul_neg, Finset.sum_neg_distrib, neg_neg]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hprod s]
    · intro t _ ht; exact absurd (hunit t) ht
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp (i : ι) :
      ∑ b : S i, (β i () b).toReal * (ofPayoffGame G₀).interimPayoff β i () b =
        -G₀.toCostGame.expectedCost (fun j b => (β j () b).toReal) i := by
    simp_rw [hinterim, mul_neg, Finset.sum_neg_distrib]
    congr 1
    exact CostGame.sum_mul_deviationCost_eq_expectedCost G₀.toCostGame
      (fun j b => (β j () b).toReal) (hmix i).sum_eq_one
  rw [(ofPayoffGame G₀).isBayesianNash_iff_interim, CostGame.IsMixedNash]
  constructor
  · intro h
    refine ⟨hmix, fun i a => ?_⟩
    have h' := h i () a
    rw [hinterim, hexp, neg_le_neg_iff] at h'
    exact h'
  · rintro ⟨-, h⟩ i ⟨⟩ a
    rw [hinterim, hexp, neg_le_neg_iff]
    exact h i a

/-- On a complete-information game `ofPayoffGame G₀`, pure Bayesian Nash equilibria coincide with
`PayoffGame.IsPureNash`. -/
theorem ofPayoffGame_isBayesianNash_pure_iff_isPureNash
    (G₀ : PayoffGame ι S) (s : ∀ i, S i) :
    (ofPayoffGame G₀).IsBayesianNash (pureProfileToBehavioral fun i _ => s i) ↔
      G₀.IsPureNash s := by
  classical
  rw [ofPayoffGame_isBayesianNash_iff_isMixedNash, ← G₀.isPureNash_toCostGame_iff,
    ← CostGame.isMixedNash_single_iff]
  have heq : (fun i a => (pureProfileToBehavioral (fun j (_ : Unit) => s j) i () a).toReal) =
      fun i => Pi.single (s i) (1 : ℝ) := by
    funext i a
    by_cases h : a = s i
    · subst h; simp [pureProfileToBehavioral]
    · simp [pureProfileToBehavioral, PMF.pure_apply_of_ne _ _ h, Pi.single_eq_of_ne h]
  rw [heq]

/-! ### Existence of Bayesian Nash equilibria (Harsanyi's agent-normal-form theorem) -/

/-- **Existence of Bayesian Nash equilibria** ([Harsanyi1967]; [TardosVazirani2007], Section 1.6):
every finite Bayesian game with nonempty action sets admits a behavioral Bayesian Nash
equilibrium. Proved via Harsanyi's agent-normal-form reduction to `CostGame.exists_isMixedNash`,
treating each player-type pair `⟨i, ti⟩ : Σ j, T j` as an independent agent. -/
theorem exists_isBayesianNash [∀ j, Nonempty (S j)] :
    ∃ β : ∀ i, T i → PMF (S i), G.IsBayesianNash β := by
  classical
  let agentGame : CostGame (Σ i, T i) (fun p => S p.1) :=
    { cost := fun p a =>
        -∑ t : ∀ j, T j,
          if t p.1 = p.2 then (G.prior t).toReal * G.payoff p.1 t (fun j => a ⟨j, t j⟩) else 0 }
  obtain ⟨p, hp⟩ := agentGame.exists_isMixedNash
  let β : ∀ i, T i → PMF (S i) := fun i ti =>
    PMF.ofFintype (fun a => ENNReal.ofReal (p ⟨i, ti⟩ a)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hp.1 ⟨i, ti⟩).nonneg a),
        (hp.1 ⟨i, ti⟩).sum_eq_one, ENNReal.ofReal_one])
  have hβ_toReal (i : ι) (ti : T i) (a : S i) : (β i ti a).toReal = p ⟨i, ti⟩ a := by
    simp only [β, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((hp.1 ⟨i, ti⟩).nonneg a)]
  have hmarg (t : ∀ j, T j) (g : (∀ j, S j) → ℝ) :
      ∑ a : ∀ q : Σ j, T j, S q.1, productWeight p a * g (fun j => a ⟨j, t j⟩) =
        ∑ s : ∀ j, S j, (behavioralKernel β t s).toReal * g s := by
    let pPMF : ∀ q : Σ j, T j, PMF (S q.1) := fun q => β q.1 q.2
    have hpw (a : ∀ q : Σ j, T j, S q.1) :
        productWeight p a = (PMF.pi pPMF a).toReal := by
      rw [PMF.pi_apply, productWeight_def, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun q _ => (hβ_toReal q.1 q.2 (a q)).symm
    simp_rw [hpw]
    rw [← PMF.sum_map_mul (PMF.pi pPMF) (fun a j => a ⟨j, t j⟩) g]
    have hmap : (PMF.pi pPMF).map (fun a j => a ⟨j, t j⟩) = behavioralKernel β t := by
      ext s'
      rw [PMF.map_apply, behavioralKernel_apply, tsum_fintype]
      let A : Finset (Σ j, T j) := Finset.univ.image fun j => ⟨j, t j⟩
      have hA_mem (j : ι) : (⟨j, t j⟩ : Σ m, T m) ∈ A :=
        Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hcond (a : ∀ q : Σ j, T j, S q.1) :
          (s' = fun j => a ⟨j, t j⟩) ↔ ∀ j : ι, a ⟨j, t j⟩ = s' j := by
        simp [funext_iff, eq_comm]
      simp_rw [hcond, PMF.pi_apply]
      rw [← Finset.sum_filter]
      let f_other : ∀ q : { q : Σ j, T j // q ∉ A }, S q.val.1 → ENNReal :=
        fun q x => pPMF q.val x
      have hbij :
          ∑ a ∈ Finset.univ.filter (fun a : ∀ q : Σ j, T j, S q.1 => ∀ j, a ⟨j, t j⟩ = s' j),
              ∏ q : Σ j, T j, pPMF q (a q) =
            (∏ j : ι, β j (t j) (s' j)) *
              ∑ b : ∀ q : { q : Σ j, T j // q ∉ A }, S q.val.1,
                ∏ q : { q : Σ j, T j // q ∉ A }, f_other q (b q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij'
          (fun a q => a q.val)
          (fun b q => if hq : q ∈ A then s' q.1 else b ⟨q, hq⟩) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro b _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro j
          simp only [hA_mem j, ↓reduceDIte]
        · intro a ha
          have hfa := (Finset.mem_filter.mp ha).2
          funext q
          by_cases hq : q ∈ A
          · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hq
            subst hj
            simp [hA_mem j, hfa j]
          · simp [hq]
        · intro b _
          funext q
          simp [q.property]
        · intro a ha
          have hfa := (Finset.mem_filter.mp ha).2
          rw [← Finset.prod_mul_prod_compl A (f := fun q => pPMF q (a q))]
          congr 1
          · rw [Finset.prod_image (fun j₁ _ j₂ _ h => by injection h)]
            exact Finset.prod_congr rfl fun j _ => by simp [pPMF, hfa j]
          · exact Finset.prod_subtype (s := Aᶜ) (p := fun q => q ∉ A)
              (fun _ => Finset.mem_compl) (fun q => pPMF q (a q))
      rw [hbij, ← Fintype.prod_sum f_other]
      have hsum_one (q : { q : Σ j, T j // q ∉ A }) : ∑ x, f_other q x = 1 := by
        simpa only [f_other, tsum_fintype] using (pPMF q.val).tsum_coe
      simp [hsum_one]
    rw [hmap]
  refine ⟨β, G.isBayesianNash_iff_interim.mpr fun i ti c => ?_⟩
  have hdev_eq (b : S i) :
      agentGame.deviationCost p ⟨i, ti⟩ b = -G.interimPayoff β i ti b := by
    rw [CostGame.deviationCost_def, interimPayoff_eq]
    simp only [agentGame, mul_neg, Finset.sum_neg_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hti : t i = ti
    · simp only [hti, ↓reduceIte]
      rw [show (∑ a : ∀ q : Σ j, T j, S q.1,
            productWeight p a * ((G.prior t).toReal *
              G.payoff i t (fun j => Function.update a ⟨i, ti⟩ b ⟨j, t j⟩))) =
          (G.prior t).toReal *
            ∑ a : ∀ q : Σ j, T j, S q.1,
              productWeight p a * G.payoff i t (Function.update (fun j => a ⟨j, t j⟩) i b) by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hupd : (fun j => Function.update a ⟨i, ti⟩ b ⟨j, t j⟩) =
            Function.update (fun j => a ⟨j, t j⟩) i b := by
          funext j
          by_cases hj : j = i
          · subst hj; rw [hti, Function.update_self, Function.update_self]
          · simp [hj]
        rw [hupd]; ring]
      rw [hmarg t (fun s => G.payoff i t (Function.update s i b)), Finset.mul_sum]
    · simp [hti]
  have hexp_eq :
      agentGame.expectedCost p ⟨i, ti⟩ =
        -∑ b : S i, (β i ti b).toReal * G.interimPayoff β i ti b := by
    rw [← CostGame.sum_mul_deviationCost_eq_expectedCost agentGame p (hp.1 ⟨i, ti⟩).sum_eq_one]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hβ_toReal, ← mul_neg, ← hdev_eq b]
  have hle := hp.2 ⟨i, ti⟩ c
  rw [hexp_eq, hdev_eq c, neg_le_neg_iff] at hle
  exact hle

/-! ### `k`-resilient Bayesian Nash equilibria (§8.4.1, p. 192) -/

/-- A behavioral profile `β` is a **`k`-resilient Bayesian Nash equilibrium** of `G`
([DodisRabin2007], Section 8.4.1, p. 192) if for every coalition `C` of cardinality at most `k`,
every correlated type-pooling deviation `δC : (∀ j : C, T j.1) → PMF (∀ j : C, S j.1)` of `C`,
and every member `i ∈ C`, player `i`'s expected payoff under `δC` is at most its equilibrium
expected payoff. -/
@[expose] def IsKResilientBayesianNash (k : ℕ) (β : ∀ i, T i → PMF (S i)) : Prop :=
  ∀ (C : Finset ι), C.card ≤ k →
    ∀ (δC : (∀ j : C, T j.val) → PMF (∀ j : C, S j.val)),
      ∀ i ∈ C,
        G.expectedPayoff (coalitionKernel β C δC) i ≤ G.expectedPayoff (behavioralKernel β) i

/-- `k`-resilient Bayesian Nash equilibrium is antitone in the coalition bound `k`. -/
theorem IsKResilientBayesianNash.anti {G : Game ι T S} {k₁ k₂ : ℕ} {β : ∀ i, T i → PMF (S i)}
    (h : G.IsKResilientBayesianNash k₂ β) (hk : k₁ ≤ k₂) :
    G.IsKResilientBayesianNash k₁ β :=
  fun C hC δC i hi => h C (hC.trans hk) δC i hi

/-- `1`-resilient Bayesian Nash equilibrium coincides with `IsBayesianNash`. -/
theorem isKResilientBayesianNash_one_iff {β : ∀ i, T i → PMF (S i)} :
    G.IsKResilientBayesianNash 1 β ↔ G.IsBayesianNash β := by
  constructor
  · intro h i βi
    have h1 := h {i} (by simp)
      (fun tC => (βi (tC ⟨i, Finset.mem_singleton_self i⟩)).map
        fun a (j : ({i} : Finset ι)) => (Finset.mem_singleton.mp j.property).symm ▸ a)
      i (Finset.mem_singleton_self i)
    rwa [show coalitionKernel β {i} _ = behavioralKernel (Function.update β i βi) from
      funext (coalitionKernel_singleton β i βi)] at h1
  · intro h C hC δC i hi
    have hCeq : C = {i} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun j hj => by
        by_contra hne
        have h2 : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨j, hj, i, hi, hne⟩
        omega⟩)
    subst hCeq
    let βi : T i → PMF (S i) := fun ti =>
      (δC fun j : ({i} : Finset ι) => (Finset.mem_singleton.mp j.property).symm ▸ ti).map
        fun sC => sC ⟨i, Finset.mem_singleton_self i⟩
    have hkern : coalitionKernel β {i} δC = behavioralKernel (Function.update β i βi) := by
      funext t
      rw [← coalitionKernel_singleton β i βi t]
      congr 1
      funext tC
      have htC : tC = fun j : ({i} : Finset ι) =>
          (Finset.mem_singleton.mp j.property).symm ▸ tC ⟨i, Finset.mem_singleton_self i⟩ := by
        funext j
        obtain ⟨j, hj⟩ := j
        obtain rfl := Finset.mem_singleton.mp hj
        rfl
      rw [show βi (tC ⟨i, Finset.mem_singleton_self i⟩) =
          (δC tC).map (fun sC => sC ⟨i, Finset.mem_singleton_self i⟩) by
        simp only [βi]; exact congrArg (PMF.map _) (congrArg δC htC.symm)]
      rw [PMF.map_comp]
      have hid : ((fun a (j : ({i} : Finset ι)) => (Finset.mem_singleton.mp j.property).symm ▸ a) ∘
          fun sC : ∀ j : ({i} : Finset ι), S j.val => sC ⟨i, Finset.mem_singleton_self i⟩) =
          id := by
        funext sC j
        obtain ⟨j, hj⟩ := j
        obtain rfl := Finset.mem_singleton.mp hj
        rfl
      rw [hid, PMF.map_id]
    rw [hkern]
    exact h i βi

/-- **Linearity of coalition deviations**: a behavioral profile `β` is a `k`-resilient Bayesian
Nash equilibrium iff no coalition of size at most `k` can strictly improve any member via a
deterministic pooled-type deviation `dC : (∀ j : C, T j.1) → (∀ j : C, S j.1)`. -/
theorem isKResilientBayesianNash_iff_pure {k : ℕ} {β : ∀ i, T i → PMF (S i)} :
    G.IsKResilientBayesianNash k β ↔
      ∀ (C : Finset ι), C.card ≤ k →
        ∀ (dC : (∀ j : C, T j.val) → ∀ j : C, S j.val),
          ∀ i ∈ C,
            G.expectedPayoff (coalitionKernel β C fun tC => PMF.pure (dC tC)) i ≤
              G.expectedPayoff (behavioralKernel β) i := by
  classical
  constructor
  · intro h C hC dC i hi
    exact h C hC (fun tC => PMF.pure (dC tC)) i hi
  · intro h C hC δC i hi
    let fiberVal (tC : ∀ j : C, T j.val) (sC : ∀ j : C, S j.val) : ℝ :=
      ∑ t : ∀ j, T j,
        if (fun j : C => t j.val) = tC then
          (G.prior t).toReal *
            ∑ s : ∀ j, S j, (behavioralKernel β t s).toReal *
              G.payoff i t (patchCoalition C sC s)
        else 0
    have hdecomp (μ : (∀ j : C, T j.val) → PMF (∀ j : C, S j.val)) :
        G.expectedPayoff (coalitionKernel β C μ) i =
          ∑ tC : ∀ j : C, T j.val,
            ∑ sC : ∀ j : C, S j.val, (μ tC sC).toReal * fiberVal tC sC := by
      rw [expectedPayoff_eq]
      simp_rw [sum_coalitionKernel_mul]
      simpa only [fiberVal] using sum_fiber_mul_sum
        (fun t : ∀ j, T j => fun j : C => t j.val)
        (fun t => (G.prior t).toReal)
        (fun tC sC => (μ tC sC).toReal)
        (fun t sC => ∑ s, (behavioralKernel β t s).toReal * G.payoff i t (patchCoalition C sC s))
    have hbest (tC : ∀ j : C, T j.val) :
        ∃ sC : ∀ j : C, S j.val,
          ∑ aC, (δC tC aC).toReal * fiberVal tC aC ≤ fiberVal tC sC := by
      obtain ⟨s₀, _⟩ := (δC tC).support_nonempty
      have : Nonempty (∀ j : C, S j.val) := ⟨s₀⟩
      obtain ⟨sC, -, hsC⟩ := Finset.exists_max_image Finset.univ (fiberVal tC) Finset.univ_nonempty
      exact ⟨sC, PMF.sum_mul_le (δC tC) (fiberVal tC) (fiberVal tC sC)
        fun aC => hsC aC (Finset.mem_univ aC)⟩
    let dC : (∀ j : C, T j.val) → ∀ j : C, S j.val := fun tC => (hbest tC).choose
    calc
      G.expectedPayoff (coalitionKernel β C δC) i
        = ∑ tC, ∑ sC, (δC tC sC).toReal * fiberVal tC sC := hdecomp δC
      _ ≤ ∑ tC, fiberVal tC (dC tC) :=
          Finset.sum_le_sum fun tC _ => (hbest tC).choose_spec
      _ = ∑ tC, ∑ sC, (PMF.pure (dC tC) sC).toReal * fiberVal tC sC := by
          refine Finset.sum_congr rfl fun tC _ => ?_
          exact (PMF.sum_pure_toReal_mul (Finset.mem_univ (dC tC)) (fiberVal tC)).symm
      _ = G.expectedPayoff (coalitionKernel β C fun tC => PMF.pure (dC tC)) i :=
          (hdecomp fun tC => PMF.pure (dC tC)).symm
      _ ≤ G.expectedPayoff (behavioralKernel β) i := h C hC dC i hi

end Equilibrium

end Game

end Cslib.GameTheory.Bayesian
