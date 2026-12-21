/-
Copyright (c) 2026 Samuel Schlesinger, Matthew Doty, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Matthew Doty, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Simplex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Probability.Minimax.Value
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal

/-!
# Averaging and the minimax principle for finite distributions

Think of a two-player game in which one player picks a strategy `a` and the other an input `b`,
with loss `loss a b`; for an algorithm, `loss a b` may be whether `a` errs on `b`. Drawing the
strategy from a distribution `μ` and the input from a distribution `ν` relates the two classical
guarantees of randomized algorithms [Yao1977]. Distributions appear in two forms: finitely
supported ones as points of the standard simplex (`Convexity.StdSimplex`), and probability mass
functions (`PMF`), whose supports may be infinite. On a finite type the two correspond
(`Probability.PMF.ofStdSimplex`, `Probability.PMF.toStdSimplex`).

* *The averaging argument*: some outcome of a distribution is at most the mean
  (`Convexity.StdSimplex.exists_mem_support_le_sum_mul`,
  `Probability.PMF.exists_mem_support_le_tsum_mul`). So if a strategy drawn from `μ` has expected
  loss at most `ε` on every input, then for every `ν` some single strategy has expected loss at
  most `ε` on inputs drawn from `ν` (`Probability.PMF.exists_mem_support_tsum_mul_le`; for the
  probability of failing, `Probability.PMF.exists_mem_support_toOuterMeasure_le`). This is the easy
  direction of Yao's principle.
* *The minimax theorem* [vonNeumann1928]: for finitely many strategies and inputs, the converse
  holds. If against every distribution `ν` on the inputs some strategy has expected loss at most
  `ε`, then some distribution `μ` on the strategies has expected loss at most `ε` on every input
  (`Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le`, over every linearly
  ordered field, from the existence of the value of a finite game,
  `Cslib.Probability.exists_isMinimaxValue`, which is proved by linear-programming duality;
  `Probability.PMF.exists_forall_sum_mul_le` for distributions as probability mass functions).
  For the probability of failing, only the inputs need to be finite: strategies failing on the same
  inputs are interchangeable, so `μ` can be taken with finite support
  (`Probability.PMF.exists_forall_toOuterMeasure_le`). This is the hard direction of Yao's
  principle.

## Main definitions

* `Cslib.Probability.PMF.ofStdSimplex`, `Cslib.Probability.PMF.toStdSimplex`: distributions on a
  finite type as points of the standard simplex.
* `Convexity.StdSimplex.maxCost`, `Convexity.StdSimplex.errorProb`,
  `Cslib.Probability.PMF.maxCost`, `Cslib.Probability.PMF.errorProb`: maximum cost over the support
  and failure probability of a randomized strategy or input distribution.

## Main results

* `Convexity.StdSimplex.exists_mem_support_le_sum_mul`,
  `Convexity.StdSimplex.exists_mem_support_two_bounds`,
  `Cslib.Probability.PMF.exists_mem_support_le_tsum_mul`,
  `Cslib.Probability.PMF.exists_mem_support_two_bounds`: some outcome is at most the mean, and
  simultaneous two-budget Markov coin fixing.
* `Cslib.Probability.PMF.exists_mem_support_sum_mul_le`: some possible outcome is at least the
  mean of a real-valued function on a finite type.
* `Cslib.Probability.PMF.exists_mem_support_tsum_mul_le_tsum_mul`,
  `Cslib.Probability.PMF.exists_mem_support_tsum_mul_le`,
  `Cslib.Probability.PMF.exists_mem_support_toOuterMeasure_le`,
  `Convexity.StdSimplex.exists_errorProb_le`, `Cslib.Probability.PMF.exists_errorProb_le`: the
  averaging argument.
* `Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le`,
  `Cslib.Probability.PMF.exists_forall_sum_mul_le`: the minimax theorem for finite games.
* `Convexity.StdSimplex.exists_forall_errorProb_le`,
  `Cslib.Probability.PMF.exists_forall_toOuterMeasure_le`,
  `Convexity.StdSimplex.exists_maxCost_le_and_forall_errorProb_le`,
  `Cslib.Probability.PMF.exists_maxCost_le_and_forall_errorProb_le`: Yao's minimax principle for
  failure probabilities on finitely many inputs.

## References

* [A. C.-C. Yao, *Probabilistic computations: toward a unified measure of complexity*][Yao1977]
* [J. von Neumann, *Zur Theorie der Gesellschaftsspiele*][vonNeumann1928]
-/

@[expose] public section

namespace Convexity.StdSimplex

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Finitely supported distributions -/

section Averaging

variable {α : Type*} {μ : StdSimplex K α} {g : α → K} {c : K}

/-- An average under a finitely supported distribution is at most any bound on the support. -/
theorem sum_mul_le_of_forall_le (h : ∀ a ∈ μ.weights.support, g a ≤ c) :
    (μ.weights.sum fun a w => w * g a) ≤ c :=
  (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.weights_nonneg a)).trans_eq
    (by simpa only [Finset.sum_mul, Finsupp.sum, one_mul] using congrArg (· * c) μ.total)

/-- **The averaging argument**: some point of the support of a finitely supported distribution is
at most the average. -/
theorem exists_mem_support_le_sum_mul (μ : StdSimplex K α) (g : α → K) :
    ∃ a ∈ μ.weights.support, g a ≤ μ.weights.sum fun a w => w * g a := by
  by_contra! h
  have heq : (μ.weights.sum fun _ w => w * μ.weights.sum fun a w => w * g a) =
      μ.weights.sum fun a w => w * g a := by rw [← Finsupp.sum_mul, μ.total, one_mul]
  exact lt_irrefl _ <| heq.symm.trans_lt <|
    Finset.sum_lt_sum_of_nonempty μ.support_weights_nonempty fun a ha =>
      mul_lt_mul_of_pos_left (h a ha)
        ((μ.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.mp ha))

/-- **Simultaneous weighted two-budget Markov coin fixing**: for two nonnegative observables `g, h`
on the support of `μ` with expectations at most `a` and `b`, and any `0 < δ < 1`, some point
`ω ∈ μ.weights.support` satisfies `g ω ≤ a / δ` and `h ω ≤ b / (1 - δ)`. -/
theorem exists_mem_support_two_bounds (μ : StdSimplex K α) {g h : α → K} {a b δ : K}
    (hg0 : ∀ ω ∈ μ.weights.support, 0 ≤ g ω) (hh0 : ∀ ω ∈ μ.weights.support, 0 ≤ h ω)
    (hg : (μ.weights.sum fun ω w => w * g ω) ≤ a)
    (hh : (μ.weights.sum fun ω w => w * h ω) ≤ b)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ ω ∈ μ.weights.support, g ω ≤ a / δ ∧ h ω ≤ b / (1 - δ) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hnn {u : α → K} (hu0 : ∀ ω ∈ μ.weights.support, 0 ≤ u ω) :
      0 ≤ μ.weights.sum fun ω w => w * u ω :=
    Finset.sum_nonneg fun x hx => mul_nonneg (μ.weights_nonneg x) (hu0 x hx)
  have h0 {u : α → K} (hu0 : ∀ ω ∈ μ.weights.support, 0 ≤ u ω)
      (hu : (μ.weights.sum fun ω w => w * u ω) ≤ 0) {ω} (hω : ω ∈ μ.weights.support) : u ω = 0 :=
    (mul_eq_zero.mp <| (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg
        (μ.weights_nonneg x) (hu0 x hx)).mp (le_antisymm hu (hnn hu0)) ω hω).resolve_left
      (Finsupp.mem_support_iff.mp hω)
  rcases ((hnn hg0).trans hg).eq_or_lt with rfl | hap
  · exact (μ.exists_mem_support_le_sum_mul h).imp fun ω ⟨hω, hle⟩ =>
      ⟨hω, by rw [h0 hg0 hg hω, zero_div], (le_div_iff₀ h1δ).mpr (by nlinarith [hnn hh0])⟩
  rcases ((hnn hh0).trans hh).eq_or_lt with rfl | hbp
  · exact (μ.exists_mem_support_le_sum_mul g).imp fun ω ⟨hω, hle⟩ =>
      ⟨hω, (le_div_iff₀ hδ0).mpr (by nlinarith [hnn hg0]), by rw [h0 hh0 hh hω, zero_div]⟩
  obtain ⟨ω, hω, hle⟩ := μ.exists_mem_support_le_sum_mul fun x => δ * b * g x + (1 - δ) * a * h x
  simp only [Finsupp.sum, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_left_comm (μ.weights _)] at hle
  rw [Finsupp.sum] at hg hh
  have htot : δ * b * g ω + (1 - δ) * a * h ω ≤ a * b := by
    nlinarith [mul_pos hδ0 hbp, mul_pos h1δ hap]
  exact ⟨ω, hω,
    (le_div_iff₀ hδ0).mpr (le_of_mul_le_mul_left (by nlinarith [hh0 ω hω, mul_pos h1δ hap]) hbp),
    (le_div_iff₀ h1δ).mpr (le_of_mul_le_mul_left (by nlinarith [hg0 ω hω, mul_pos hδ0 hbp]) hap)⟩

end Averaging

/-! ### The minimax theorem for finite games -/

/-- **The minimax theorem for finite two-player zero-sum games** [vonNeumann1928], over every
linearly ordered field `K`, in the form used by Yao's principle. A row player picks `i : I`, a
column player picks `j : J`, and the row player pays `M i j`. If against every mixed strategy `q`
of the column player some row `i` has expected payment at most `c`, then some mixed strategy `p` of
the row player has expected payment at most `c` against every column `j`. It follows from the
existence of the value (`Cslib.Probability.exists_isMinimaxValue`), so the proof is
linear-programming duality, with no topology. -/
theorem exists_forall_sum_le_of_forall_exists_sum_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] (M : I → J → K) {c : K}
    (h : ∀ q : StdSimplex K J, ∃ i, ∑ j, q.weights j * M i j ≤ c) :
    ∃ p : StdSimplex K I, ∀ j, ∑ i, p.weights i * M i j ≤ c := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨.single (Classical.arbitrary I), isEmptyElim⟩
  obtain ⟨_, ⟨p, hp⟩, q, hq⟩ := Cslib.Probability.exists_isMinimaxValue M
  exact (h q).elim fun i hi => ⟨p, fun j => (hp j).trans ((hq i).trans hi)⟩

/-! ### Randomized strategies and distributional error on `StdSimplex` -/

section Strategies

variable {α β γ : Type*}

/-- The maximum of `cost` over the support of a finitely supported distribution `μ`. -/
def maxCost (cost : α → ℕ) (μ : StdSimplex ℝ α) : ℕ :=
  μ.weights.support.sup cost

theorem maxCost_le_iff {cost : α → ℕ} {μ : StdSimplex ℝ α} {d : ℕ} :
    μ.maxCost cost ≤ d ↔ ∀ a ∈ μ.weights.support, cost a ≤ d :=
  Finset.sup_le_iff

theorem le_maxCost {cost : α → ℕ} {μ : StdSimplex ℝ α} {a : α} (ha : a ∈ μ.weights.support) :
    cost a ≤ μ.maxCost cost :=
  Finset.le_sup ha

@[simp] theorem maxCost_single (cost : α → ℕ) (a : α) :
    (StdSimplex.single a : StdSimplex ℝ α).maxCost cost = cost a := by
  simp [maxCost]

/-- Every element in the support of `StdSimplex.map φ μ` is the image of some element in the
support of `μ`. -/
theorem exists_of_mem_support_map {φ : α → β} {μ : StdSimplex ℝ α} {b : β}
    (hb : b ∈ (StdSimplex.map φ μ).weights.support) :
    ∃ a ∈ μ.weights.support, φ a = b := by
  classical
  exact Finset.mem_image.mp (Finsupp.mapDomain_support (by simpa [StdSimplex.weights_map] using hb))

/-- If `φ` adds at most `d` to the cost of every strategy in the support, so does `map φ`. -/
theorem maxCost_map_le (cost : α → ℕ) (cost' : β → ℕ) (φ : α → β) (μ : StdSimplex ℝ α) {d : ℕ}
    (hφ : ∀ a, cost' (φ a) ≤ cost a + d) :
    (StdSimplex.map φ μ).maxCost cost' ≤ μ.maxCost cost + d :=
  maxCost_le_iff.mpr fun _ hb => (exists_of_mem_support_map hb).elim fun a ⟨ha, h⟩ =>
    h ▸ (hφ a).trans (Nat.add_le_add_right (le_maxCost ha) d)

open Classical in
/-- The probability under `μ` that `Acc` fails. -/
noncomputable def errorProb (Acc : α → Prop) (μ : StdSimplex ℝ α) : ℝ :=
  μ.weights.sum fun a w => w * if Acc a then 0 else 1

/-- `errorProb` with any decidable predicate `Acc`. -/
theorem errorProb_eq_sum (Acc : α → Prop) [DecidablePred Acc] (μ : StdSimplex ℝ α) :
    μ.errorProb Acc = μ.weights.sum fun a w => w * if Acc a then 0 else 1 :=
  Finsupp.sum_congr fun _ _ => by congr!

open Classical in
theorem errorProb_nonneg {Acc : α → Prop} {μ : StdSimplex ℝ α} : 0 ≤ μ.errorProb Acc :=
  Finset.sum_nonneg fun a _ => mul_nonneg (μ.weights_nonneg a) (ite_nonneg le_rfl zero_le_one)

open Classical in
theorem errorProb_le_one {Acc : α → Prop} {μ : StdSimplex ℝ α} : μ.errorProb Acc ≤ 1 :=
  sum_mul_le_of_forall_le fun _ _ => ite_le_one zero_le_one le_rfl

theorem errorProb_eq_zero_iff {Acc : α → Prop} {μ : StdSimplex ℝ α} :
    μ.errorProb Acc = 0 ↔ ∀ a ∈ μ.weights.support, Acc a := by
  classical
  rw [errorProb, Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    mul_nonneg (μ.weights_nonneg a) (ite_nonneg le_rfl zero_le_one)]
  exact forall₂_congr fun a ha => by simp [Finsupp.mem_support_iff.mp ha]

open Classical in
@[simp] theorem errorProb_single (Acc : α → Prop) (a : α) :
    (StdSimplex.single a : StdSimplex ℝ α).errorProb Acc = if Acc a then 0 else 1 := by
  simp [errorProb]

theorem errorProb_single_of_pos {Acc : α → Prop} {a : α} (ha : Acc a) :
    (StdSimplex.single a : StdSimplex ℝ α).errorProb Acc = 0 := by
  simp [ha]

theorem errorProb_single_of_neg {Acc : α → Prop} {a : α} (ha : ¬Acc a) :
    (StdSimplex.single a : StdSimplex ℝ α).errorProb Acc = 1 := by
  simp [ha]

/-- Mapping strategies by `φ` that preserves acceptance cannot increase the failure probability. -/
theorem errorProb_map_le (Acc : α → Prop) (Acc' : β → Prop) (φ : α → β) (μ : StdSimplex ℝ α)
    (hφ : ∀ a, Acc a → Acc' (φ a)) :
    (StdSimplex.map φ μ).errorProb Acc' ≤ μ.errorProb Acc := by
  classical
  rw [errorProb_eq_sum, errorProb_eq_sum, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (by by_cases h : Acc a <;> split_ifs <;> first | exact absurd (hφ a h) ‹_› | linarith)
    (μ.weights_nonneg a)

/-- **The averaging argument** for failure probabilities under `StdSimplex`: if `μ` fails on every
input `b` with probability at most `ε`, then for every input distribution `ν` some strategy in the
support of `μ` fails on `ν` with probability at most `ε`. -/
theorem exists_errorProb_le (Acc : α → β → Prop) (μ : StdSimplex ℝ α) (ν : StdSimplex ℝ β)
    {ε : ℝ} (h : ∀ b, μ.errorProb (fun a => Acc a b) ≤ ε) :
    ∃ a ∈ μ.weights.support, ν.errorProb (fun b => Acc a b) ≤ ε := by
  classical
  obtain ⟨a, ha, hle⟩ := exists_mem_support_le_sum_mul μ fun a => ν.errorProb (fun b => Acc a b)
  refine ⟨a, ha, hle.trans <| (le_of_eq ?_).trans (sum_mul_le_of_forall_le (μ := ν) fun b _ => h b)⟩
  simpa only [errorProb, Finsupp.sum, Finset.mul_sum, mul_left_comm] using Finset.sum_comm

/-- **Yao's minimax principle** for failure probabilities on a finite input space: if against every
input distribution `ν` some strategy in `α` fails with probability at most `ε`, then some finitely
supported distribution `μ` on `α` fails with probability at most `ε` on every input. Strategies
with the same failure set on `β` are interchangeable, so only finitely many representative
strategies are needed even when `α` is infinite. -/
theorem exists_forall_errorProb_le [Finite β] [Nonempty α] (Acc : α → β → Prop) {ε : ℝ}
    (h : ∀ ν : StdSimplex ℝ β, ∃ a : α, ν.errorProb (fun b => Acc a b) ≤ ε) :
    ∃ μ : StdSimplex ℝ α, ∀ b, μ.errorProb (fun a => Acc a b) ≤ ε := by
  classical
  have := Fintype.ofFinite β
  have := Fintype.ofFinite (Set.range Acc)
  have : Nonempty (Set.range Acc) := ⟨⟨Acc (Classical.arbitrary α), _, rfl⟩⟩
  obtain ⟨p, hp⟩ := exists_forall_sum_le_of_forall_exists_sum_le
    (fun (s : Set.range Acc) b => if s.val b then (0 : ℝ) else 1) (c := ε) fun q =>
      (h q).elim fun a hq => ⟨⟨Acc a, a, rfl⟩, by
        rwa [errorProb_eq_sum, Finsupp.sum_fintype _ _ fun _ => zero_mul _] at hq⟩
  refine ⟨p.map fun s => s.property.choose, fun b => ?_⟩
  rw [errorProb_eq_sum, StdSimplex.weights_map,
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _]
  simpa only [fun s : Set.range Acc => congrFun s.property.choose_spec b] using hp b

/-- **Yao's minimax principle** for bounded-cost finitely supported randomized strategies on a
finite nonempty input space: if against every input distribution `ν` some strategy of cost at most
`d` fails with probability at most `ε`, then some finitely supported distribution `μ` over
strategies of cost at most `d` fails with probability at most `ε` on every input. -/
theorem exists_maxCost_le_and_forall_errorProb_le [Finite β] [Nonempty β]
    (cost : α → ℕ) (Acc : α → β → Prop) {d : ℕ} {ε : ℝ}
    (h : ∀ ν : StdSimplex ℝ β, ∃ a : α, cost a ≤ d ∧ ν.errorProb (fun b => Acc a b) ≤ ε) :
    ∃ μ : StdSimplex ℝ α, (∀ b, μ.errorProb (fun a => Acc a b) ≤ ε) ∧ μ.maxCost cost ≤ d := by
  classical
  have : Nonempty {a : α // cost a ≤ d} :=
    (h (.single (Classical.arbitrary β))).elim fun a ha => ⟨⟨a, ha.1⟩⟩
  exact (exists_forall_errorProb_le (α := {a : α // cost a ≤ d}) (fun a b => Acc a.val b)
    fun ν => (h ν).elim fun a ha => ⟨⟨a, ha.1⟩, ha.2⟩).elim fun μ hμ =>
    ⟨μ.map Subtype.val, fun b => (errorProb_map_le _ _ Subtype.val μ fun _ => id).trans (hμ b),
      maxCost_le_iff.mpr fun _ ha =>
        (exists_of_mem_support_map ha).elim fun a' ⟨_, h⟩ => h ▸ a'.property⟩

end Strategies

end Convexity.StdSimplex

namespace Cslib.Probability.PMF

open scoped ENNReal
open Convexity Finset

/-! ### Probability mass functions -/

variable {α β : Type*}

/-- **Some possible outcome is at most the mean**: for every distribution `μ` and every function
`g` with values in `[0, ∞]`, some outcome `a` that `μ` can produce has `g a` at most the mean of `g`
under `μ`. The sample space may be infinite. -/
theorem exists_mem_support_le_tsum_mul (μ : PMF α) (g : α → ℝ≥0∞) :
    ∃ a ∈ μ.support, g a ≤ ∑' a, μ a * g a := by
  classical
  by_contra! hlt
  exact μ.support_nonempty.elim fun a₀ ha₀ => lt_irrefl _ <| by
    simpa only [tsum_mul_const] using ENNReal.tsum_lt_tsum (i := a₀)
      (by simpa only [tsum_mul_const] using ne_top_of_lt (hlt a₀ ha₀))
      (fun a => if ha : a ∈ μ.support then mul_le_mul_right (hlt a ha).le _ else by
        simp [(μ.apply_eq_zero_iff a).mpr ha])
      (ENNReal.mul_lt_mul_right ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀) (hlt a₀ ha₀))

/-- **Simultaneous two-budget coin fixing (Markov over `μ`):** any `ℝ≥0∞`-valued observables
`f₁, f₂` with `E_μ[f₁] ≤ B₁` and `E_μ[f₂] ≤ B₂` (`B₁, B₂ < ⊤`) are jointly bounded at some single
`a ∈ μ.support` by `f₁ a ≤ 2 * B₁` and `f₂ a ≤ 2 * B₂`. -/
theorem exists_mem_support_two_bounds (μ : PMF α)
    (f₁ f₂ : α → ℝ≥0∞) {B₁ B₂ : ℝ≥0∞} (hB₁ : B₁ ≠ ⊤) (hB₂ : B₂ ≠ ⊤)
    (h₁ : ∑' a, μ a * f₁ a ≤ B₁) (h₂ : ∑' a, μ a * f₂ a ≤ B₂) :
    ∃ a ∈ μ.support, f₁ a ≤ 2 * B₁ ∧ f₂ a ≤ 2 * B₂ := by
  have hzero {f g : α → ℝ≥0∞} {B : ℝ≥0∞} (hf : ∑' a, μ a * f a ≤ 0)
      (hg : ∑' a, μ a * g a ≤ B) : ∃ a ∈ μ.support, f a ≤ 2 * 0 ∧ g a ≤ 2 * B :=
    (exists_mem_support_le_tsum_mul μ g).imp fun a ⟨ha, hga⟩ =>
      ⟨ha, by rw [(mul_eq_zero.mp (tsum_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hf) a)).resolve_left
            ((PMF.mem_support_iff μ a).mp ha), mul_zero],
        (hga.trans hg).trans (by simpa using mul_le_mul_left one_le_two B)⟩
  rcases eq_or_ne B₁ 0 with rfl | hz₁
  · exact hzero h₁ h₂
  rcases eq_or_ne B₂ 0 with rfl | hz₂
  · exact (hzero h₂ h₁).imp fun _ ⟨ha, h2, h1⟩ => ⟨ha, h1, h2⟩
  exact (exists_mem_support_le_tsum_mul μ fun a => B₂ * f₁ a + B₁ * f₂ a).imp fun a ⟨ha, hga⟩ =>
    have hga' : B₂ * f₁ a + B₁ * f₂ a ≤ 2 * (B₁ * B₂) := hga.trans <| by
      simpa only [mul_add, tsum_add, mul_left_comm (μ _), ENNReal.tsum_mul_left] using
        (add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)).trans_eq (by ring)
    ⟨ha, (ENNReal.mul_le_mul_iff_right hz₂ hB₂).mp (le_self_add.trans <| hga'.trans_eq (by ring)),
      (ENNReal.mul_le_mul_iff_right hz₁ hB₁).mp (le_add_self.trans <| hga'.trans_eq (by ring))⟩

/-- **The averaging argument**, the easy direction of Yao's principle: for any strategy
distribution `μ`, input distribution `ν`, and `[0, ∞]`-valued loss `loss`, some strategy in the
support of `μ` has `ν`-expected loss at most the `ν`-expectation of the `μ`-expected loss. The
sample spaces may be infinite. -/
theorem exists_mem_support_tsum_mul_le_tsum_mul (μ : PMF α) (ν : PMF β) (loss : α → β → ℝ≥0∞) :
    ∃ a ∈ μ.support, ∑' b, ν b * loss a b ≤ ∑' b, ν b * ∑' a, μ a * loss a b :=
  (exists_mem_support_le_tsum_mul μ fun a => ∑' b, ν b * loss a b).imp fun _ ⟨ha, hle⟩ =>
    ⟨ha, hle.trans_eq <| by
      simpa only [← ENNReal.tsum_mul_left, mul_left_comm (μ _)] using tsum_comm⟩

/-- **The averaging argument**, the easy direction of Yao's principle. Let `loss a b` be the loss
of a strategy `a` on an input `b`. If drawing the strategy from `μ` has expected loss at most `ε` on
every input that `ν` can produce, then some strategy that `μ` can produce has expected loss at most
`ε` on inputs drawn from `ν`. The sample spaces may be infinite. -/
theorem exists_mem_support_tsum_mul_le (μ : PMF α) (ν : PMF β) (loss : α → β → ℝ≥0∞)
    {ε : ℝ≥0∞} (h : ∀ b ∈ ν.support, ∑' a, μ a * loss a b ≤ ε) :
    ∃ a ∈ μ.support, ∑' b, ν b * loss a b ≤ ε := by
  obtain ⟨a, ha, hle⟩ := exists_mem_support_tsum_mul_le_tsum_mul μ ν loss
  exact ⟨a, ha, hle.trans (tsum_mul_le_of_support ν h)⟩

/-- The probability of an event as the mean of its indicator. -/
private theorem toOuterMeasure_eq_tsum_mul_ite {γ : Type*} (π : PMF γ) (s : Set γ)
    [DecidablePred (· ∈ s)] : π.toOuterMeasure s = ∑' c, π c * if c ∈ s then 1 else 0 := by
  simp only [toOuterMeasure_eq_tsum_mul_indicator, Set.indicator_apply, Pi.one_apply]

/-- **The averaging argument** for events, the easy direction of Yao's principle: if a strategy
drawn from `μ` fails on every input that `ν` can produce with probability at most `ε`, then some
strategy that `μ` can produce fails on an input drawn from `ν` with probability at most `ε`. The
sample spaces may be infinite. -/
theorem exists_mem_support_toOuterMeasure_le (μ : PMF α) (ν : PMF β) (E : α → β → Prop)
    {ε : ℝ} (h : ∀ b ∈ ν.support, (μ.toOuterMeasure {a | E a b}).toReal ≤ ε) :
    ∃ a ∈ μ.support, (ν.toOuterMeasure {b | E a b}).toReal ≤ ε := by
  classical
  have hε : 0 ≤ ε := ν.support_nonempty.elim fun b₀ hb₀ => ENNReal.toReal_nonneg.trans (h b₀ hb₀)
  exact (exists_mem_support_tsum_mul_le μ ν (fun a b => if E a b then 1 else 0)
    (ε := ENNReal.ofReal ε) fun b hb => by
      simpa only [toOuterMeasure_eq_tsum_mul_ite, Set.mem_ofPred_eq] using
        (ENNReal.ofReal_toReal (toOuterMeasure_ne_top μ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal (h b hb))).imp
    fun _ ⟨ha, hle⟩ => ⟨ha, ENNReal.toReal_le_of_le_ofReal hε <| by
      simpa only [toOuterMeasure_eq_tsum_mul_ite, Set.mem_ofPred_eq] using hle⟩

/-! ### The minimax theorem for probability mass functions -/

section Minimax

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The real-valued outer measure of `{i | P i}` under `ofStdSimplex p` equals
`p.errorProb (fun i => ¬P i)`. -/
theorem toOuterMeasure_toReal_ofStdSimplex_setOf {I : Type*} (p : StdSimplex ℝ I) (P : I → Prop) :
    ((ofStdSimplex p).toOuterMeasure {i | P i}).toReal = p.errorProb (fun i => ¬P i) := by
  classical
  rw [toOuterMeasure_eq_tsum_mul_ite, tsum_eq_sum (s := p.weights.support) fun i hi =>
    mul_eq_zero_of_left (by simp [Finsupp.notMem_support_iff.mp hi]) _,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp),
    StdSimplex.errorProb_eq_sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : P i <;> simp [hi, p.weights_nonneg i]

/-- **Some possible outcome is at least the mean** of a real-valued function on a finite type:
the averaging argument that fixes a choice at least as good as a random one. This is
`Convexity.StdSimplex.exists_mem_support_le_sum_mul` applied to `-g`. -/
theorem exists_mem_support_sum_mul_le (μ : PMF I) (g : I → ℝ) :
    ∃ i ∈ μ.support, ∑ j, (μ j).toReal * g j ≤ g i :=
  (StdSimplex.exists_mem_support_le_sum_mul (toStdSimplex μ) (-g)).imp fun _ ⟨hi, hle⟩ =>
    ⟨by simpa [toStdSimplex, PMF.mem_support_iff, ENNReal.toReal_eq_zero_iff, PMF.apply_ne_top]
          using hi,
      neg_le_neg_iff.mp <| by
        rw [Finsupp.sum_fintype _ _ (by simp)] at hle
        simpa only [Pi.neg_apply, weights_toStdSimplex, mul_neg, Finset.sum_neg_distrib] using hle⟩

/-- **The minimax theorem for finite games** [vonNeumann1928], for distributions. Let `M i j` be
the loss of a strategy `i` on an input `j`. If against every distribution `ν` on the inputs some
strategy has expected loss at most `ε`, then some distribution `μ` on the strategies has expected
loss at most `ε` on every input. This is the hard direction of Yao's principle; it is
`Convexity.StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le` read through `ofStdSimplex`.
-/
theorem exists_forall_sum_mul_le [Nonempty I] (M : I → J → ℝ) {ε : ℝ}
    (h : ∀ ν : PMF J, ∃ i, ∑ j, (ν j).toReal * M i j ≤ ε) :
    ∃ μ : PMF I, ∀ j, ∑ i, (μ i).toReal * M i j ≤ ε :=
  (StdSimplex.exists_forall_sum_le_of_forall_exists_sum_le M fun q => by
    simpa using h (ofStdSimplex q)).elim fun p hp => ⟨ofStdSimplex p, by simpa using hp⟩

/-- **Yao's minimax principle** for finite sets of inputs. Let `E i j` say that a strategy `i`
fails on an input `j`, where there may be infinitely many strategies but only finitely many inputs.
If against every distribution `ν` on the inputs some strategy fails with probability at most `ε`,
then some distribution `μ` on finitely many strategies fails with probability at most `ε` on every
input. This is `Convexity.StdSimplex.exists_forall_errorProb_le` read through `ofStdSimplex`. -/
theorem exists_forall_toOuterMeasure_le {I J : Type*} [Finite J] [Nonempty I] (E : I → J → Prop)
    {ε : ℝ} (h : ∀ ν : PMF J, ∃ i, (ν.toOuterMeasure {j | E i j}).toReal ≤ ε) :
    ∃ μ : PMF I, μ.support.Finite ∧ ∀ j, (μ.toOuterMeasure {i | E i j}).toReal ≤ ε := by
  obtain ⟨p, hp⟩ := StdSimplex.exists_forall_errorProb_le (fun i j => ¬E i j) (ε := ε) fun q => by
    simpa only [toOuterMeasure_toReal_ofStdSimplex_setOf] using h (ofStdSimplex q)
  exact ⟨ofStdSimplex p, finite_support_ofStdSimplex p, fun j => by
    simpa only [toOuterMeasure_toReal_ofStdSimplex_setOf] using hp j⟩

end Minimax

/-! ### Public-coin cost, error probability, and Yao's minimax bridge on `PMF` -/

section PublicCoin

/-- The supremum of `cost` over the support of `μ`, in `ℕ∞`. -/
noncomputable def maxCost (cost : α → ℕ) (μ : PMF α) : ℕ∞ :=
  ⨆ a ∈ μ.support, (cost a : ℕ∞)

theorem maxCost_le_iff {cost : α → ℕ} {μ : PMF α} {c : ℕ∞} :
    maxCost cost μ ≤ c ↔ ∀ a ∈ μ.support, (cost a : ℕ∞) ≤ c :=
  iSup₂_le_iff

theorem le_maxCost {cost : α → ℕ} {μ : PMF α} {a : α} (ha : a ∈ μ.support) :
    (cost a : ℕ∞) ≤ maxCost cost μ :=
  le_iSup₂ (f := fun a (_ : a ∈ μ.support) => (cost a : ℕ∞)) a ha

@[simp] theorem maxCost_pure (cost : α → ℕ) (a : α) :
    maxCost cost (PMF.pure a) = cost a := by
  simp [maxCost]

theorem maxCost_map_le {γ : Type*} (cost : α → ℕ) (cost' : γ → ℕ) (f : γ → α) (μ : PMF γ)
    (hf : ∀ c ∈ μ.support, cost (f c) ≤ cost' c) :
    maxCost cost (μ.map f) ≤ maxCost cost' μ :=
  maxCost_le_iff.mpr fun _ ha => ((μ.mem_support_map_iff f _).mp ha).elim fun c ⟨hc, h⟩ =>
    h ▸ (Nat.cast_le.mpr (hf c hc)).trans (le_maxCost hc)

theorem maxCost_map_le_of_le {γ : Type*} (cost : α → ℕ) (f : γ → α) (μ : PMF γ) {c : ℕ}
    (hf : ∀ x ∈ μ.support, cost (f x) ≤ c) :
    maxCost cost (μ.map f) ≤ c :=
  maxCost_le_iff.mpr fun _ ha => ((μ.mem_support_map_iff f _).mp ha).elim fun x ⟨hx, h⟩ =>
    h ▸ Nat.cast_le.mpr (hf x hx)

/-- The real-valued probability that a strategy `a` drawn from `μ` fails `Acc a b` on input `b`. -/
noncomputable def errorProb (Acc : α → β → Prop) (μ : PMF α) (b : β) : ℝ :=
  (μ.toOuterMeasure {a | ¬Acc a b}).toReal

theorem errorProb_eq_sum [Fintype α] (Acc : α → β → Prop) (μ : PMF α) (b : β)
    [DecidablePred fun a => Acc a b] :
    errorProb Acc μ b = ∑ a, if Acc a b then 0 else (μ a).toReal :=
  (PMF.toOuterMeasure_apply_toReal μ _).trans <|
    Finset.sum_congr rfl fun a _ => by by_cases h : Acc a b <;> simp [h]

theorem errorProb_nonneg {Acc : α → β → Prop} {μ : PMF α} {b : β} : 0 ≤ errorProb Acc μ b :=
  ENNReal.toReal_nonneg

theorem errorProb_le_one {Acc : α → β → Prop} {μ : PMF α} {b : β} : errorProb Acc μ b ≤ 1 :=
  toOuterMeasure_toReal_le_one μ _

open Classical in
theorem errorProb_pure (Acc : α → β → Prop) (a : α) (b : β) :
    errorProb Acc (PMF.pure a) b = if Acc a b then 0 else 1 := by
  by_cases h : Acc a b <;> simp [errorProb, h]

theorem errorProb_pure_le (Acc : α → β → Prop) {a : α} {b : β} {ε : ℝ} (ha : Acc a b)
    (hε : 0 ≤ ε) : errorProb Acc (PMF.pure a) b ≤ ε := by
  simpa [errorProb_pure, ha] using hε

theorem errorProb_map {γ : Type*} (Acc : α → β → Prop) (f : γ → α) (μ : PMF γ) (b : β) :
    errorProb Acc (μ.map f) b = errorProb (fun c b => Acc (f c) b) μ b :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_map_apply f μ _)

/-- **The averaging argument** in terms of `errorProb`: if `μ` errs with probability at most `ε`
on every input in the support of `ν`, then some strategy in the support of `μ` errs with
probability at most `ε` on inputs drawn from `ν`. -/
theorem exists_errorProb_le {Acc : α → β → Prop} {μ : PMF α} (ν : PMF β) {ε : ℝ}
    (h : ∀ b ∈ ν.support, errorProb Acc μ b ≤ ε) :
    ∃ a ∈ μ.support, errorProb (fun b a => Acc a b) ν a ≤ ε :=
  exists_mem_support_toOuterMeasure_le μ ν (fun a b => ¬Acc a b) h

/-- **Yao's minimax principle** for bounded-cost `PMF` strategies on a finite input domain `D`:
if under every distribution `ν` supported on `D` some strategy of cost at most `c` errs with
probability at most `ε`, then some distribution `μ` over strategies of cost at most `c` errs with
probability at most `ε` on every input of `D`. -/
theorem exists_maxCost_le_and_forall_errorProb_le {cost : α → ℕ} {Acc : α → β → Prop}
    {D : Set β} [Finite D] {c : ℕ} [Nonempty {a : α // cost a ≤ c}] {ε : ℝ}
    (h : ∀ ν : PMF β, (∀ b ∈ ν.support, b ∈ D) →
      ∃ a : α, cost a ≤ c ∧ errorProb (fun b a => Acc a b) ν a ≤ ε) :
    ∃ μ : PMF α, (∀ b ∈ D, errorProb Acc μ b ≤ ε) ∧ maxCost cost μ ≤ c :=
  (exists_forall_toOuterMeasure_le (I := {a : α // cost a ≤ c}) (J := D)
    (fun a b => ¬Acc a.val b.val) fun ν =>
      (h (ν.map Subtype.val) fun _ hb =>
        ((ν.mem_support_map_iff _ _).mp hb).elim fun b' ⟨_, h'⟩ => h' ▸ b'.property).elim
        fun a ⟨hc, hp⟩ => ⟨⟨a, hc⟩, by rwa [errorProb, PMF.toOuterMeasure_map_apply] at hp⟩).elim
    fun μ ⟨_, hμ⟩ => ⟨μ.map Subtype.val, fun b hb => (errorProb_map ..).trans_le (hμ ⟨b, hb⟩),
      maxCost_map_le_of_le cost Subtype.val μ fun a _ => a.property⟩

end PublicCoin

end Cslib.Probability.PMF
