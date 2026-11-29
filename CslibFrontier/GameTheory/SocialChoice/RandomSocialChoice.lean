/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.MixedStrategy
public import CslibFrontier.GameTheory.SocialChoice.GibbardSatterthwaite
public import CslibFrontier.GameTheory.SocialChoice.May

import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gibbard's 1977 theorem on strategy-proof random social choice functions

A *random social choice function* (`RandomSocialChoiceFunction V A`) assigns a probability
distribution (`Lottery A`) over a finite set of alternatives `A` to every strict preference profile
`Profile V A`. A rule `φ` is *stochastically-dominant strategy-proof* (`IsSDStrategyProof`) when no
voter can unilaterally deviate to obtain a lottery that fails to be first-order stochastically
dominated by the truthful outcome according to their true ranking (`SDDominates`)—equivalently,
truthful reporting maximizes expected utility for every strictly monotone utility function
representing the voter's ranking (`isSDStrategyProof_iff_forall_expectedUtility`).

**Gibbard's 1977 theorem** ([Gibbard1977]; primary paper not inspected, no theorem number claimed)
characterizes all SD-strategy-proof random social choice functions for finite electorates and
finite sets of alternatives: a rule is SD-strategy-proof if and only if it is a finite convex
combination (probability mixture) of SD-strategy-proof *unilateral* rules (depending only on a
single voter) and *duple* rules (always supported on at most two fixed alternatives).

**Proof overview.**
1. **Localization and adjacent-swap characterization:** SD-strategy-proofness is equivalent to
   requiring that whenever a single voter swaps two adjacent alternatives `(a, b)`, probabilities
   outside `{a, b}` do not change and probability mass moves only from `a` to `b`
   (`isSDStrategyProof_iff_adjacentSwap`).
2. **Cross-commutation and the braid equation:** Comparing commuting adjacent swaps by two distinct
   voters `i ≠ j` on distinct pairs `{a, b} ≠ {c, d}` shows that voter `i`'s swap transfer
   `Δ_i(P; a, b)` depends on `P j` only through whether `j` prefers `a` to `b`, and on `P i` only
   through the set `U` of alternatives ranked above `{a, b}`. Reversing a consecutive triple
   `a ≻ b ≻ c` along the two 3-swap paths of `S₃` then separates `Δ_i(a, b; U, S)` additively into
   a nonnegative unilateral transfer `α_i(a, b; U)` (independent of other voters) plus a
   nonnegative pairwise transfer `β_i(a, b; S)` (independent of `U`).
3. **Explicit mixture construction:** Integrating `β_i(a, b; S)` over the Boolean cube `2^V` yields
   monotone duple rules supported on each pair `{a, b}`. Subtracting their weighted sum leaves an
   additively separable remainder across voters whose per-voter terms shift by their
   unanimous-bottom minima into nonnegative unilateral SD-strategy-proof rules, leaving a
   nonnegative constant residual realized as a mixture of point-mass (duple) rules.

## Main definitions

* `Lottery`: a finite probability distribution over `A` (with `Lottery.pure`,
  `Lottery.convexComb`, `Lottery.expectedUtility`, `Lottery.upperMass`).
* `SDDominates`: first-order stochastic dominance of lotteries relative to a `Ranking A`.
* `Ranking.Adjacent`: immediate adjacency of two alternatives in a strict ranking.
* `RandomSocialChoiceFunction`: maps strict preference profiles to lotteries on `A`.
* `RandomSocialChoiceFunction.IsSDStrategyProof`: SD-strategy-proofness.
* `RandomSocialChoiceFunction.IsUnilateral`, `RandomSocialChoiceFunction.IsDuple`: unilateral and
  duple random social choice functions.
* `RandomSocialChoiceFunction.IsMixtureOf`: finite probability mixtures of a family of rules.
* `RandomSocialChoiceFunction.deterministic`, `RandomSocialChoiceFunction.convexComb`: embedding of
  deterministic social choice functions and convex mixtures of random rules.

## Main results

* `sdDominates_iff_forall_expectedUtility`, `isSDStrategyProof_iff_forall_expectedUtility`:
  equivalence of stochastic-dominance and expected-utility formulations.
* `isSDStrategyProof_deterministic_iff`: a deterministic rule is SD-strategy-proof iff it is
  strategy-proof in the deterministic sense.
* `isSDStrategyProof_iff_adjacentSwap`: localization and non-perversity characterization.
* `RandomSocialChoiceFunction.exists_mixture_unilateral_duple_of_isSDStrategyProof`,
  `RandomSocialChoiceFunction.isSDStrategyProof_iff_isMixture_unilateral_duple`: **Gibbard's 1977
  theorem** ([Gibbard1977]).

## References

* [A. Gibbard, *Manipulation of schemes that mix voting with chance*][Gibbard1977] (primary paper
  not inspected; no theorem number claimed)
-/

public section

namespace Cslib.GameTheory.SocialChoice

variable {V A : Type*}

/-! ### Lotteries and first-order stochastic dominance -/

/-- A **lottery** (probability distribution) over a finite set of alternatives `A`. -/
@[ext] structure Lottery (A : Type*) [Fintype A] where
  /-- Probability assigned to each alternative. -/
  prob : A → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ a, 0 ≤ prob a
  /-- Probabilities sum to `1`. -/
  sum_eq_one : ∑ a, prob a = 1

instance [Fintype A] : CoeFun (Lottery A) (fun _ => A → ℝ) := ⟨Lottery.prob⟩

namespace Lottery

variable [Fintype A]

/-- The underlying probability vector of a lottery is a mixed strategy. -/
theorem isMixedStrategy (p : Lottery A) : IsMixedStrategy p.prob :=
  isMixedStrategy_iff.2 ⟨p.nonneg, p.sum_eq_one⟩

/-- The degenerate (point-mass) lottery placing probability `1` on `a`. -/
@[expose] def pure [DecidableEq A] (a : A) : Lottery A where
  prob x := if x = a then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by simp

@[simp] theorem pure_apply [DecidableEq A] (a x : A) :
    pure a x = if x = a then 1 else 0 := rfl

/-- Finite convex combination (probability mixture) of lotteries. -/
@[expose] def convexComb {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : IsMixedStrategy w)
    (p : ι → Lottery A) : Lottery A where
  prob x := ∑ t, w t * p t x
  nonneg x := Finset.sum_nonneg fun t _ => mul_nonneg (hw.nonneg t) ((p t).nonneg x)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (p _).sum_eq_one, mul_one]
    exact hw.sum_eq_one

@[simp] theorem convexComb_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : IsMixedStrategy w)
    (p : ι → Lottery A) (x : A) :
    convexComb w hw p x = ∑ t, w t * p t x := rfl

/-- Expected utility of lottery `p` under utility function `u : A → ℝ`. -/
@[expose] def expectedUtility (u : A → ℝ) (p : Lottery A) : ℝ :=
  ∑ a, p a * u a

open Classical in
/-- Upper contour probability mass of `p` at `a` under strict ranking `r`: the total probability
assigned to alternatives ranked at least as high as `a`. -/
@[expose] noncomputable def upperMass (r : Ranking A) (p : Lottery A) (a : A) : ℝ :=
  ∑ x ∈ Finset.univ.filter fun x => x = a ∨ r.Prefers x a, p x

open Classical in
theorem upperMass_pure [DecidableEq A] (r : Ranking A) (a b : A) :
    upperMass r (pure a) b = if a = b ∨ r.Prefers a b then 1 else 0 := by
  unfold upperMass
  rw [Finset.sum_filter, Finset.sum_eq_single a]
  · simp
  · intro x _ hxa; simp [hxa]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

end Lottery

/-- **First-order stochastic dominance** relative to a strict ranking `r`: lottery `p` weakly
dominates `q` when every upper contour set `{x | x = a ∨ r.Prefers x a}` has at least as much
probability mass under `p` as under `q`. -/
@[expose] def SDDominates [Fintype A] (r : Ranking A) (p q : Lottery A) : Prop :=
  ∀ a : A, Lottery.upperMass r q a ≤ Lottery.upperMass r p a

theorem SDDominates.refl [Fintype A] (r : Ranking A) (p : Lottery A) :
    SDDominates r p p :=
  fun _ => le_rfl

theorem SDDominates.trans [Fintype A] {r : Ranking A} {p q s : Lottery A}
    (hpq : SDDominates r p q) (hqs : SDDominates r q s) :
    SDDominates r p s :=
  fun a => (hqs a).trans (hpq a)

theorem sdDominates_pure_iff [Fintype A] [DecidableEq A] (r : Ranking A) (a b : A) :
    SDDominates r (Lottery.pure a) (Lottery.pure b) ↔ ¬ r.Prefers b a := by
  classical
  constructor
  · intro h hba
    have hb := h b
    rw [Lottery.upperMass_pure, Lottery.upperMass_pure] at hb
    have h2 : ¬ (a = b ∨ r.Prefers a b) := fun hab =>
      hab.elim (fun he => r.irrefl b (he ▸ hba)) (r.asymm hba)
    simp only [true_or, h2, ite_true, ite_false] at hb
    linarith
  · intro h c
    rw [Lottery.upperMass_pure, Lottery.upperMass_pure]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      rcases eq_or_ne a b with rfl | hab
      · exact h1
      · have hpa : r.Prefers a b := r.prefers_of_not_prefers hab.symm h
        rcases h1 with rfl | hbc
        · exact Or.inr hpa
        · exact Or.inr (r.trans a b c hpa hbc)
    · norm_num
    · exact le_rfl

/-! ### Rank ordering and adjacent swaps on finite rankings -/

namespace Ranking

/-- Two alternatives `a, b` are **adjacent** in `r` with `a` immediately above `b`. -/
@[expose] def Adjacent (r : Ranking A) (a b : A) : Prop :=
  r.Prefers a b ∧ ∀ c, r.Prefers a c → ¬ r.Prefers c b

private theorem adjacent_relabel_swap_prefers [DecidableEq A] {r : Ranking A} {a b : A}
    (hadj : r.Adjacent a b) {x y : A} :
    (r.relabel (Equiv.swap a b)).Prefers x y ↔
      if x = a ∧ y = b then False
      else if x = b ∧ y = a then True
      else r.Prefers x y := by
  have hab : a ≠ b := r.ne_of_prefers hadj.1
  have hstep : ∀ z, z ≠ a → z ≠ b → (r.Prefers z a ↔ r.Prefers z b) := fun z hza hzb =>
    ⟨fun hza' => r.trans z a b hza' hadj.1, fun hzb' =>
      r.prefers_of_not_prefers hza.symm fun haz => hadj.2 z haz hzb'⟩
  have hstep' : ∀ z, z ≠ a → z ≠ b → (r.Prefers a z ↔ r.Prefers b z) := fun z hza hzb => by
    rw [← r.not_prefers_iff hza, ← r.not_prefers_iff hzb, hstep z hza hzb]
  rw [Ranking.relabel_prefers, Equiv.symm_swap]
  rcases eq_or_ne x a with rfl | hxa
  · rcases eq_or_ne y b with rfl | hyb
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, true_and, ite_true, iff_false]
      exact r.asymm hadj.1
    · rcases eq_or_ne y x with rfl | hya
      · simp only [Equiv.swap_apply_left, hab, false_and, ite_false]
        exact iff_of_false (r.irrefl b) (r.irrefl y)
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb,
          hyb, and_false, hab, false_and, ite_false]
        exact (hstep' y hya hyb).symm
  · rcases eq_or_ne x b with rfl | hxb
    · rcases eq_or_ne y a with rfl | hya
      · simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, hab.symm, false_and,
          true_and, ite_false, ite_true, iff_true]
        exact hadj.1
      · rcases eq_or_ne y x with rfl | hyb
        · simp only [Equiv.swap_apply_right, hxa, false_and, ite_false]
          exact iff_of_false (r.irrefl a) (r.irrefl y)
        · simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb,
            hxa, false_and, hya, and_false, ite_false]
          exact hstep' y hya hyb
    · rcases eq_or_ne y a with rfl | hya
      · simp only [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left,
          hxa, hxb, false_and, ite_false]
        exact (hstep x hxa hxb).symm
      · rcases eq_or_ne y b with rfl | hyb
        · simp only [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_right,
            hxa, hxb, false_and, ite_false]
          exact hstep x hxa hxb
        · simp only [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne hya hyb,
            hxa, hxb, false_and, ite_false]

private theorem adjacent_relabel_swap_symm [DecidableEq A] {r : Ranking A} {a b : A}
    (hadj : r.Adjacent a b) : (r.relabel (Equiv.swap a b)).Adjacent b a := by
  have hab : a ≠ b := r.ne_of_prefers hadj.1
  refine ⟨by rw [adjacent_relabel_swap_prefers hadj]; simp [hab.symm], fun c hbc hca => ?_⟩
  have hcb : c ≠ b := fun h => (r.relabel (Equiv.swap a b)).irrefl b (h ▸ hbc)
  have hca' : c ≠ a := fun h => (r.relabel (Equiv.swap a b)).irrefl a (h ▸ hca)
  rw [adjacent_relabel_swap_prefers hadj] at hbc hca
  simp only [hcb, hca', hab.symm, false_and, and_false, ite_false] at hbc hca
  exact hadj.2 c (r.trans a b c hadj.1 hbc) (r.trans c a b hca hadj.1)

private theorem relabel_swap_involutive [DecidableEq A] (r : Ranking A) (a b : A) :
    (r.relabel (Equiv.swap a b)).relabel (Equiv.swap a b) = r := by
  ext x y
  simp [Ranking.relabel_prefers]

private theorem relabel_swap_comm_disjoint [DecidableEq A] (r : Ranking A) {a b c d : A}
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    (r.relabel (Equiv.swap a b)).relabel (Equiv.swap c d) =
      (r.relabel (Equiv.swap c d)).relabel (Equiv.swap a b) := by
  have hsw : ∀ z : A, Equiv.swap a b (Equiv.swap c d z) = Equiv.swap c d (Equiv.swap a b z) := by
    intro z
    rcases eq_or_ne z a with rfl | hza
    · rw [Equiv.swap_apply_of_ne_of_ne hdisj.1 hdisj.2.1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1 hdisj.2.2.2]
    · rcases eq_or_ne z b with rfl | hzb
      · rw [Equiv.swap_apply_of_ne_of_ne hdisj.2.2.1 hdisj.2.2.2, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hdisj.1 hdisj.2.1]
      · rcases eq_or_ne z c with rfl | hzc
        · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.symm,
            Equiv.swap_apply_of_ne_of_ne hdisj.1.symm hdisj.2.2.1.symm, Equiv.swap_apply_left]
        · rcases eq_or_ne z d with rfl | hzd
          · rw [Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hdisj.1.symm hdisj.2.2.1.symm,
              Equiv.swap_apply_of_ne_of_ne hdisj.2.1.symm hdisj.2.2.2.symm, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hzc hzd, Equiv.swap_apply_of_ne_of_ne hza hzb,
              Equiv.swap_apply_of_ne_of_ne hzc hzd]
  ext x y
  simp only [Ranking.relabel_prefers, Equiv.symm_swap, hsw x, hsw y]

private theorem adjacent_relabel_swap_of_disjoint [DecidableEq A] {r : Ranking A} {a b c d : A}
    (hadj_ab : r.Adjacent a b) (hadj_cd : r.Adjacent c d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    (r.relabel (Equiv.swap c d)).Adjacent a b := by
  refine ⟨by rw [adjacent_relabel_swap_prefers hadj_cd]
             simp [hdisj.1, hdisj.2.1, hadj_ab.1], fun x hax hxb => ?_⟩
  rw [adjacent_relabel_swap_prefers hadj_cd] at hax hxb
  simp only [hdisj.1, hdisj.2.1, false_and, ite_false] at hax
  simp only [hdisj.2.2.2, hdisj.2.2.1, and_false, ite_false] at hxb
  exact hadj_ab.2 x hax hxb

private theorem relabel_swap_toTop_of_ne [DecidableEq A] (r : Ranking A) {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) :
    (r.toTop a).relabel (Equiv.swap b c) = (r.relabel (Equiv.swap b c)).toTop a := by
  ext x y
  rw [Ranking.relabel_prefers, Equiv.symm_swap]
  have hfix : Equiv.swap b c a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  rcases eq_or_ne x a with rfl | hxa
  · rw [hfix]
    rcases eq_or_ne y x with rfl | hya
    · rw [hfix]
      exact iff_of_false ((r.toTop y).irrefl y) (((r.relabel (Equiv.swap b c)).toTop y).irrefl y)
    · have hsy : Equiv.swap b c y ≠ x :=
        fun h => hya ((Equiv.swap b c).injective (h.trans hfix.symm))
      exact iff_of_true (r.isTop_toTop x _ hsy) ((r.relabel (Equiv.swap b c)).isTop_toTop x y hya)
  · rcases eq_or_ne y a with rfl | hya
    · rw [hfix]
      have hsx : Equiv.swap b c x ≠ y :=
        fun h => hxa ((Equiv.swap b c).injective (h.trans hfix.symm))
      exact iff_of_false ((r.toTop y).asymm (r.isTop_toTop y _ hsx))
        (((r.relabel (Equiv.swap b c)).toTop y).asymm
          ((r.relabel (Equiv.swap b c)).isTop_toTop y x hxa))
    · have hsx : Equiv.swap b c x ≠ a :=
        fun h => hxa ((Equiv.swap b c).injective (h.trans hfix.symm))
      have hsy : Equiv.swap b c y ≠ a :=
        fun h => hya ((Equiv.swap b c).injective (h.trans hfix.symm))
      rw [r.toTop_prefers_of_ne hsx hsy, (r.relabel (Equiv.swap b c)).toTop_prefers_of_ne hxa hya,
        Ranking.relabel_prefers, Equiv.symm_swap]

private theorem relabel_swap_toTop_toTop [DecidableEq A] (r : Ranking A) {a b : A} (hab : a ≠ b) :
    ((r.toTop b).toTop a).relabel (Equiv.swap a b) = (r.toTop a).toTop b := by
  ext x y
  rw [Ranking.relabel_prefers, Equiv.symm_swap]
  rcases eq_or_ne x a with rfl | hxa
  · rw [Equiv.swap_apply_left]
    rcases eq_or_ne y b with rfl | hyb
    · rw [Equiv.swap_apply_right]
      exact iff_of_false (((r.toTop y).toTop x).asymm ((r.toTop y).isTop_toTop x y hab.symm))
        (((r.toTop x).toTop y).asymm ((r.toTop x).isTop_toTop y x hab))
    · rcases eq_or_ne y x with rfl | hya
      · rw [Equiv.swap_apply_left]
        exact iff_of_false (((r.toTop b).toTop y).irrefl b) (((r.toTop y).toTop b).irrefl y)
      · rw [Equiv.swap_apply_of_ne_of_ne hya hyb,
          (r.toTop b).toTop_prefers_of_ne hab.symm hya, (r.toTop x).toTop_prefers_of_ne hab hyb]
        exact iff_of_true (r.isTop_toTop b y hyb) (r.isTop_toTop x y hya)
  · rcases eq_or_ne x b with rfl | hxb
    · rw [Equiv.swap_apply_right]
      rcases eq_or_ne y a with rfl | hya
      · rw [Equiv.swap_apply_left]
        exact iff_of_true ((r.toTop x).isTop_toTop y x hab.symm)
          ((r.toTop y).isTop_toTop x y hab)
      · rcases eq_or_ne y x with rfl | hyb
        · rw [Equiv.swap_apply_right]
          exact iff_of_false (((r.toTop y).toTop a).irrefl a) (((r.toTop a).toTop y).irrefl y)
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb]
          exact iff_of_true ((r.toTop x).isTop_toTop a y hya) ((r.toTop a).isTop_toTop x y hyb)
    · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
      rcases eq_or_ne y a with rfl | hya
      · rw [Equiv.swap_apply_left, (r.toTop b).toTop_prefers_of_ne hxa hab.symm,
          (r.toTop y).toTop_prefers_of_ne hxb hab]
        exact iff_of_false ((r.toTop b).asymm (r.isTop_toTop b x hxb))
          ((r.toTop y).asymm (r.isTop_toTop y x hxa))
      · rcases eq_or_ne y b with rfl | hyb
        · rw [Equiv.swap_apply_right]
          exact iff_of_false (((r.toTop y).toTop a).asymm ((r.toTop y).isTop_toTop a x hxa))
            (((r.toTop a).toTop y).asymm ((r.toTop a).isTop_toTop y x hxb))
        · rw [Equiv.swap_apply_of_ne_of_ne hya hyb, (r.toTop b).toTop_prefers_of_ne hxa hya,
            r.toTop_prefers_of_ne hxb hyb, (r.toTop a).toTop_prefers_of_ne hxb hyb,
            r.toTop_prefers_of_ne hxa hya]

private theorem relabel_swap_toTopSet [DecidableEq A] (r : Ranking A) (S : Set A) {a b : A}
    (haS : a ∉ S) (hbS : b ∉ S) :
    (r.toTopSet S).relabel (Equiv.swap a b) = (r.relabel (Equiv.swap a b)).toTopSet S := by
  have hmem : ∀ w : A, Equiv.swap a b w ∈ S ↔ w ∈ S := fun w => by
    rcases eq_or_ne w a with rfl | hwa
    · simp [haS, hbS]
    · rcases eq_or_ne w b with rfl | hwb
      · simp [haS, hbS]
      · simp [Equiv.swap_apply_of_ne_of_ne hwa hwb]
  ext x y
  simp only [Ranking.relabel_prefers, Equiv.symm_swap, Ranking.toTopSet_prefers_iff, hmem]

section FiniteRank

variable [Fintype A]

/-- The finite set of alternatives strictly ranked above `a` in `r`. -/
private noncomputable def aboveSet (r : Ranking A) (a : A) : Finset A :=
  letI := Classical.decPred fun x => r.Prefers x a
  Finset.univ.filter fun x => r.Prefers x a

private theorem mem_aboveSet (r : Ranking A) {a x : A} :
    x ∈ r.aboveSet a ↔ r.Prefers x a := by
  classical
  unfold aboveSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The 0-based position (rank) of `a` in `r`: the number of alternatives strictly above `a`. -/
private noncomputable def rankNat (r : Ranking A) (a : A) : ℕ :=
  (r.aboveSet a).card

private theorem rankNat_lt_card (r : Ranking A) (a : A) : r.rankNat a < Fintype.card A := by
  unfold rankNat
  have hsub : r.aboveSet a ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun h => ?_⟩
    have ha : a ∈ r.aboveSet a := h.symm ▸ Finset.mem_univ a
    exact r.irrefl a ((r.mem_aboveSet).1 ha)
  have hlt := Finset.card_lt_card hsub
  rwa [Finset.card_univ] at hlt

private theorem rankNat_lt_of_prefers (r : Ranking A) {a b : A} (h : r.Prefers a b) :
    r.rankNat a < r.rankNat b := by
  unfold rankNat
  have hsub : r.aboveSet a ⊂ r.aboveSet b := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, (r.mem_aboveSet).2 h, fun ha => r.irrefl a ((r.mem_aboveSet).1 ha)⟩
    · intro x hx
      exact (r.mem_aboveSet).2 (r.trans x a b ((r.mem_aboveSet).1 hx) h)
  exact Finset.card_lt_card hsub

private theorem rankNat_lt_iff (r : Ranking A) {a b : A} :
    r.rankNat a < r.rankNat b ↔ r.Prefers a b := by
  refine ⟨fun h => ?_, r.rankNat_lt_of_prefers⟩
  have hab : a ≠ b := fun he => (he ▸ h).false
  exact (r.total a b hab).resolve_right fun hba => (r.rankNat_lt_of_prefers hba).asymm h

private theorem rankNat_injective (r : Ranking A) : Function.Injective r.rankNat := by
  intro a b h
  by_contra hab
  rcases r.total a b hab with h' | h'
  · exact (r.rankNat_lt_of_prefers h').ne h
  · exact (r.rankNat_lt_of_prefers h').ne h.symm

/-- The unique order-preserving bijection `Fin (Fintype.card A) ≃ A` listing alternatives from top
(`0`) to bottom (`card A - 1`). -/
private noncomputable def rankEquiv (r : Ranking A) : Fin (Fintype.card A) ≃ A :=
  let f : A → Fin (Fintype.card A) := fun a => ⟨r.rankNat a, r.rankNat_lt_card a⟩
  have hf : Function.Injective f := fun _ _ h => r.rankNat_injective (congrArg Fin.val h)
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, (Fintype.card_fin _).symm⟩)).symm

private theorem rankEquiv_symm_val (r : Ranking A) (a : A) :
    (r.rankEquiv.symm a).val = r.rankNat a := by
  simp [rankEquiv]

private theorem rankEquiv_prefers_iff (r : Ranking A) {j k : Fin (Fintype.card A)} :
    r.Prefers (r.rankEquiv j) (r.rankEquiv k) ↔ j < k := by
  rw [← r.rankNat_lt_iff, ← r.rankEquiv_symm_val, ← r.rankEquiv_symm_val,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, Fin.lt_def]

private theorem adjacent_iff_rankNat (r : Ranking A) {a b : A} :
    r.Adjacent a b ↔ r.rankNat b = r.rankNat a + 1 := by
  constructor
  · rintro ⟨hab, hno⟩
    have hlt : r.rankNat a < r.rankNat b := r.rankNat_lt_of_prefers hab
    by_contra hne
    have hmid : r.rankNat a + 1 < r.rankNat b := by omega
    have hbd : r.rankNat a + 1 < Fintype.card A := hmid.trans (r.rankNat_lt_card b)
    let c := r.rankEquiv ⟨r.rankNat a + 1, hbd⟩
    have hc : r.rankNat c = r.rankNat a + 1 := by
      rw [← r.rankEquiv_symm_val]; simp [c]
    exact hno c (r.rankNat_lt_iff.1 (by omega)) (r.rankNat_lt_iff.1 (by omega))
  · intro h
    refine ⟨r.rankNat_lt_iff.1 (by omega), fun c hac hcb => ?_⟩
    have h1 := r.rankNat_lt_of_prefers hac
    have h2 := r.rankNat_lt_of_prefers hcb
    omega

/-- Number of ordered pairs inverted between `r` and `s`. -/
private noncomputable def invCount (r s : Ranking A) : ℕ :=
  letI := Classical.decPred fun p : A × A => r.Prefers p.fst p.snd ∧ s.Prefers p.snd p.fst
  (Finset.univ.filter fun p : A × A => r.Prefers p.fst p.snd ∧ s.Prefers p.snd p.fst).card

private theorem invCount_relabel_swap_lt [DecidableEq A] {r s : Ranking A} {a b : A}
    (hadj : r.Adjacent a b) (hinv : s.Prefers b a) :
    invCount (r.relabel (Equiv.swap a b)) s < invCount r s := by
  classical
  unfold invCount
  set S₁ := Finset.univ.filter fun p : A × A =>
    (r.relabel (Equiv.swap a b)).Prefers p.fst p.snd ∧ s.Prefers p.snd p.fst
  set S₂ := Finset.univ.filter fun p : A × A => r.Prefers p.fst p.snd ∧ s.Prefers p.snd p.fst
  have hsub : S₁ ⊂ S₂ := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hadj.1, hinv⟩, fun h => ?_⟩
      have h' := (Finset.mem_filter.1 h).2.1
      rw [adjacent_relabel_swap_prefers hadj] at h'
      simp at h'
    · intro p hp
      rcases (Finset.mem_filter.1 hp).2 with ⟨h1, h2⟩
      rw [adjacent_relabel_swap_prefers hadj] at h1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_, h2⟩
      by_cases h1' : p.fst = a ∧ p.snd = b
      · simp only [h1'] at h1
        exact h1.elim
      · by_cases h2' : p.fst = b ∧ p.snd = a
        · exact absurd (h2'.1 ▸ h2'.2 ▸ h2) (s.asymm hinv)
        · simp only [h1', h2', ite_false] at h1
          exact h1
  convert Finset.card_lt_card hsub

end FiniteRank

/-- If two rankings `r ≠ s` on a finite type differ, there is an adjacent pair `(a, b)` in `r`
that `s` inverts. -/
private theorem exists_adjacent_inversion [Finite A] {r s : Ranking A} (hne : r ≠ s) :
    ∃ a b : A, r.Adjacent a b ∧ s.Prefers b a := by
  have := Fintype.ofFinite A
  by_contra hno
  push Not at hno
  apply hne
  have hall : ∀ d (j k : Fin (Fintype.card A)), k.val = j.val + d → 0 < d →
      s.Prefers (r.rankEquiv j) (r.rankEquiv k) := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d ih =>
      intro j k hjk _
      cases d with
      | zero =>
        have hadj : r.Adjacent (r.rankEquiv j) (r.rankEquiv k) := by
          rw [r.adjacent_iff_rankNat, ← r.rankEquiv_symm_val, ← r.rankEquiv_symm_val,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          omega
        have hne' : r.rankEquiv j ≠ r.rankEquiv k := r.ne_of_prefers hadj.1
        exact s.prefers_of_not_prefers hne'.symm (hno _ _ hadj)
      | succ d' =>
        have hmid_lt : j.val + (d' + 1) < Fintype.card A := by omega
        let m : Fin (Fintype.card A) := ⟨j.val + (d' + 1), hmid_lt⟩
        have h1 : s.Prefers (r.rankEquiv j) (r.rankEquiv m) := ih j m rfl (by omega)
        have hadj : r.Adjacent (r.rankEquiv m) (r.rankEquiv k) := by
          rw [r.adjacent_iff_rankNat, ← r.rankEquiv_symm_val, ← r.rankEquiv_symm_val,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp only [m]; omega
        have hne' : r.rankEquiv m ≠ r.rankEquiv k := r.ne_of_prefers hadj.1
        exact s.trans _ _ _ h1 (s.prefers_of_not_prefers hne'.symm (hno _ _ hadj))
  have hdir : ∀ x y, r.Prefers x y → s.Prefers x y := fun x y hxy => by
    have hlt : r.rankEquiv.symm x < r.rankEquiv.symm y := by
      rw [← r.rankEquiv_prefers_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy
    have h := hall ((r.rankEquiv.symm y).val - (r.rankEquiv.symm x).val)
      (r.rankEquiv.symm x) (r.rankEquiv.symm y) (by rw [Fin.lt_def] at hlt; omega)
      (by rw [Fin.lt_def] at hlt; omega)
    simpa only [Equiv.apply_symm_apply] using h
  ext x y
  refine ⟨hdir x y, fun hxy =>
    r.prefers_of_not_prefers (s.ne_of_prefers hxy).symm fun hyx => s.asymm hxy (hdir y x hyx)⟩

/-- **Adjacent-swap induction principle**: to prove `P r` from `P s`, it suffices to show `P` is
preserved whenever we step backward across an adjacent pair `(a, b)` of `r` that `s` inverts. -/
private theorem induction_adjacent_swap [Finite A] [DecidableEq A] {P : Ranking A → Prop}
    (s : Ranking A) (hs : P s)
    (hstep : ∀ (r : Ranking A) (a b : A), r.Adjacent a b → s.Prefers b a →
      P (r.relabel (Equiv.swap a b)) → P r) :
    ∀ r : Ranking A, P r := by
  have := Fintype.ofFinite A
  intro r
  suffices ∀ n (r : Ranking A), invCount r s = n → P r from this (invCount r s) r rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hr
    by_cases hEq : r = s
    · exact hEq ▸ hs
    · obtain ⟨a, b, hadj, hinv⟩ := exists_adjacent_inversion hEq
      have hlt := hr ▸ invCount_relabel_swap_lt hadj hinv
      exact hstep r a b hadj hinv (ih _ hlt _ rfl)

end Ranking

/-! ### Expected-utility equivalence for first-order stochastic dominance -/

section ExpectedUtility

variable [Fintype A]

private theorem upperMass_rankEquiv (r : Ranking A) (p : Lottery A)
    (k : Fin (Fintype.card A)) :
    Lottery.upperMass r p (r.rankEquiv k) =
      ∑ j ∈ Finset.Iic k, p (r.rankEquiv j) := by
  classical
  unfold Lottery.upperMass
  refine Finset.sum_nbij' (fun x : A => r.rankEquiv.symm x)
    (fun j : Fin (Fintype.card A) => r.rankEquiv j)
    (fun x hx => ?_) (fun j hj => ?_) (fun x _ => Equiv.apply_symm_apply _ x)
    (fun j _ => Equiv.symm_apply_apply _ j) (fun x _ => by rw [Equiv.apply_symm_apply])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hx ⊢
    rcases hx with rfl | h
    · rw [Equiv.symm_apply_apply]
    · have h' : r.Prefers (r.rankEquiv (r.rankEquiv.symm x)) (r.rankEquiv k) := by
        simpa only [Equiv.apply_symm_apply] using h
      exact (r.rankEquiv_prefers_iff.1 h').le
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hj ⊢
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact Or.inr (r.rankEquiv_prefers_iff.2 hlt)
    · exact Or.inl rfl

private theorem prefix_sum_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j ∈ Finset.Iic (0 : Fin (n + 1)), f j = f 0 := by
  have h : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.le_zero_iff]
  rw [h, Finset.sum_singleton]

private theorem prefix_sum_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.Iic k.succ, f j = (∑ j ∈ Finset.Iic k.castSucc, f j) + f k.succ := by
  have h : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ, Fin.val_castSucc,
      Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert, add_comm]
  simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
  omega

private theorem upperMass_finCongr_rankEquiv (r : Ranking A) {m : ℕ}
    (hm : Fintype.card A = m + 1) (L : Lottery A) (k : Fin (m + 1)) :
    let e : Fin (m + 1) ≃ A := (finCongr hm.symm).trans r.rankEquiv
    Lottery.upperMass r L (e k) = ∑ j ∈ Finset.Iic k, L (e j) := by
  intro e
  simp only [e, Equiv.trans_apply, upperMass_rankEquiv]
  refine Finset.sum_nbij' (fun j => finCongr hm j) (fun j => finCongr hm.symm j)
    (fun j hj => ?_) (fun j hj => ?_) (fun j _ => by simp) (fun j _ => by simp)
    (fun j _ => by simp)
  · simp only [Finset.mem_Iic, Fin.le_def, finCongr_apply, Fin.val_cast] at hj ⊢
    exact hj
  · simp only [Finset.mem_Iic, Fin.le_def, finCongr_apply, Fin.val_cast] at hj ⊢
    exact hj

/-- **Stochastic dominance characterizes expected utility**: `p` weakly first-order stochastically
dominates `q` under `r` if and only if `p` achieves at least as high expected utility as `q` under
every strictly monotone utility function representing `r`. -/
theorem sdDominates_iff_forall_expectedUtility (r : Ranking A) (p q : Lottery A) :
    SDDominates r p q ↔
      ∀ u : A → ℝ, (∀ x y, r.Prefers x y → u y < u x) →
        q.expectedUtility u ≤ p.expectedUtility u := by
  have hne : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := p.sum_eq_one
    simp at this
  have hcard : 0 < Fintype.card A := Fintype.card_pos
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card A = m + 1 := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e : Fin (m + 1) ≃ A := (finCongr hm.symm).trans r.rankEquiv
  have he_pref : ∀ j k : Fin (m + 1), r.Prefers (e j) (e k) ↔ j < k := fun j k => by
    simp only [e, Equiv.trans_apply, r.rankEquiv_prefers_iff, Fin.lt_def, finCongr_apply,
      Fin.val_cast]
  have hupper := upperMass_finCongr_rankEquiv r hm
  constructor
  · intro hdom u hu
    have hdiff : p.expectedUtility u - q.expectedUtility u =
        ∑ j : Fin (m + 1), (p (e j) - q (e j)) * u (e j) := by
      unfold Lottery.expectedUtility
      rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => by ring
    have habel := Fin.sum_univ_smul_by_parts_prefix
      (fun j => p (e j) - q (e j)) (fun j => u (e j))
    simp only [smul_eq_mul] at habel
    rw [← sub_nonneg, hdiff, habel]
    have htot : ∑ j : Fin (m + 1), (p (e j) - q (e j)) = 0 := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp e, Equiv.sum_comp e, p.sum_eq_one, q.sum_eq_one,
        sub_self]
    rw [htot, zero_mul, zero_add]
    refine Finset.sum_nonneg fun k _ => mul_nonneg ?_ ?_
    · rw [Finset.sum_sub_distrib, ← hupper p k.castSucc, ← hupper q k.castSucc, sub_nonneg]
      exact hdom (e k.castSucc)
    · rw [sub_nonneg]
      exact le_of_lt (hu (e k.castSucc) (e k.succ) ((he_pref _ _).2 k.castSucc_lt_succ))
  · intro hutil a
    let k := e.symm a
    have ha : e k = a := Equiv.apply_symm_apply e a
    rw [← ha]
    by_contra hlt
    push Not at hlt
    set δ := Lottery.upperMass r q (e k) - Lottery.upperMass r p (e k)
    have hδ : 0 < δ := sub_pos.2 hlt
    set S := ∑ j : Fin (m + 1), |p (e j) - q (e j)| * (j.val : ℝ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
    let ε : ℝ := δ / (2 * (S + 1))
    have hε : 0 < ε := div_pos hδ (by linarith)
    let u : A → ℝ := fun x =>
      (if e.symm x ≤ k then (1 : ℝ) else 0) - ε * ((e.symm x).val : ℝ)
    have hu : ∀ x y, r.Prefers x y → u y < u x := by
      intro x y hxy
      have hlt' : e.symm x < e.symm y := by
        rw [← he_pref, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hxy
      have hval : ((e.symm x).val : ℝ) < ((e.symm y).val : ℝ) := by
        exact_mod_cast (Fin.lt_def.1 hlt')
      dsimp only [u]
      by_cases hx : e.symm x ≤ k <;> by_cases hy : e.symm y ≤ k
      · simp only [hx, hy, ite_true]; nlinarith
      · simp only [hx, hy, ite_true, ite_false]; nlinarith
      · exact absurd ((le_of_lt hlt').trans hy) hx
      · simp only [hx, hy, ite_false]; nlinarith
    have hge := hutil u hu
    have hcalc : p.expectedUtility u - q.expectedUtility u =
        -δ - ε * ∑ j : Fin (m + 1), (p (e j) - q (e j)) * (j.val : ℝ) := by
      unfold Lottery.expectedUtility
      rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp e]
      have hsplit : ∑ j : Fin (m + 1), (p (e j) * u (e j) - q (e j) * u (e j)) =
          (∑ j : Fin (m + 1), (p (e j) - q (e j)) * (if j ≤ k then (1 : ℝ) else 0)) -
          ε * ∑ j : Fin (m + 1), (p (e j) - q (e j)) * (j.val : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [u, Equiv.symm_apply_apply]
        ring
      rw [hsplit]
      congr 1
      have h1 : ∑ j : Fin (m + 1), (p (e j) - q (e j)) * (if j ≤ k then (1 : ℝ) else 0) =
          ∑ j ∈ Finset.Iic k, (p (e j) - q (e j)) := by
        rw [show Finset.Iic k = Finset.univ.filter (fun j : Fin (m + 1) => j ≤ k) from by
            ext j; simp,
          Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1, Finset.sum_sub_distrib, ← hupper p k, ← hupper q k]
      ring
    have habs : |∑ j : Fin (m + 1), (p (e j) - q (e j)) * (j.val : ℝ)| ≤ S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (a := (j.val : ℝ)) (Nat.cast_nonneg j.val)]
    have hneg : -ε * ∑ j : Fin (m + 1), (p (e j) - q (e j)) * (j.val : ℝ) ≤ ε * S := by
      have h1 := neg_le_abs (∑ j : Fin (m + 1), (p (e j) - q (e j)) * (j.val : ℝ))
      nlinarith
    have hεS : ε * S < δ := by
      have hdenom : 0 < 2 * (S + 1) := by linarith
      rw [show ε * S = δ * S / (2 * (S + 1)) by simp only [ε]; ring]
      rw [div_lt_iff₀ hdenom]
      nlinarith
    linarith

end ExpectedUtility

/-! ### Random social choice functions -/

/-- A **random social choice function**: maps every strict preference profile to a lottery over
alternatives. -/
abbrev RandomSocialChoiceFunction (V A : Type*) [Fintype A] := Profile V A → Lottery A

namespace RandomSocialChoiceFunction

variable [Fintype A] (φ : RandomSocialChoiceFunction V A)

/-- `φ` is **stochastically-dominant (SD) strategy-proof**: no voter can strictly improve their
lottery under first-order stochastic dominance by misreporting while others keep their rankings. -/
@[expose] def IsSDStrategyProof : Prop :=
  ∀ (P Q : Profile V A) (i : V), (∀ j, j ≠ i → P j = Q j) → SDDominates (P i) (φ P) (φ Q)

/-- `φ` is **unilateral**: its lottery depends only on a single voter's ranking ([Gibbard1977]). -/
@[expose] def IsUnilateral : Prop :=
  ∃ i : V, ∀ P Q : Profile V A, P i = Q i → φ P = φ Q

/-- `φ` is **duple**: there are at most two fixed alternatives that ever receive positive
probability ([Gibbard1977]). -/
@[expose] def IsDuple : Prop :=
  ∃ a b : A, ∀ (P : Profile V A) (x : A), x ≠ a → x ≠ b → φ P x = 0

/-- `φ` is a **finite probability mixture** (convex combination) of rules in `S`. -/
@[expose] def IsMixtureOf (S : Set (RandomSocialChoiceFunction V A)) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (ψ : Fin m → RandomSocialChoiceFunction V A),
    IsMixedStrategy w ∧ (∀ t, ψ t ∈ S) ∧ ∀ P a, φ P a = ∑ t, w t * ψ t P a

/-- Embed a deterministic social choice function as a point-mass random social choice function. -/
@[expose] def deterministic [DecidableEq A] (f : SocialChoiceFunction V A) :
    RandomSocialChoiceFunction V A :=
  fun P => Lottery.pure (f P)

/-- Finite convex combination (probability mixture) of random social choice functions. -/
@[expose] def convexComb {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : IsMixedStrategy w)
    (ψ : ι → RandomSocialChoiceFunction V A) : RandomSocialChoiceFunction V A :=
  fun P => Lottery.convexComb w hw fun t => ψ t P

variable {φ}

/-- SD-strategy-proofness phrased with `Function.update`. -/
theorem isSDStrategyProof_iff [DecidableEq V] :
    φ.IsSDStrategyProof ↔ ∀ (P : Profile V A) (i : V) (r : Ranking A),
      SDDominates (P i) (φ P) (φ (Function.update P i r)) := by
  refine ⟨fun h P i r => h P _ i fun j hj => (Function.update_of_ne hj r P).symm,
    fun h P Q i hPQ => ?_⟩
  have hQ : Q = Function.update P i (Q i) := funext fun j => by
    by_cases hj : j = i
    · subst hj; exact (Function.update_self j (Q j) P).symm
    · rw [Function.update_of_ne hj, hPQ j hj]
  rw [hQ]
  exact h P i (Q i)

/-- SD-strategy-proofness is equivalent to maximizing expected utility for every strictly monotone
utility representation of the voter's ranking. -/
theorem isSDStrategyProof_iff_forall_expectedUtility :
    φ.IsSDStrategyProof ↔
      ∀ (P Q : Profile V A) (i : V), (∀ j, j ≠ i → P j = Q j) →
        ∀ u : A → ℝ, (∀ x y, (P i).Prefers x y → u y < u x) →
          (φ Q).expectedUtility u ≤ (φ P).expectedUtility u :=
  forall₄_congr fun P _ i _ => sdDominates_iff_forall_expectedUtility (P i) _ _

/-- A deterministic social choice function is SD-strategy-proof iff it is strategy-proof. -/
theorem isSDStrategyProof_deterministic_iff [DecidableEq A] {f : SocialChoiceFunction V A} :
    (deterministic f).IsSDStrategyProof ↔ f.IsStrategyProof :=
  forall₄_congr fun P _ i _ => sdDominates_pure_iff (P i) (f P) _

/-- Any finite convex combination of SD-strategy-proof rules is SD-strategy-proof. -/
theorem isSDStrategyProof_convexComb {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : IsMixedStrategy w) {ψ : ι → RandomSocialChoiceFunction V A}
    (hψ : ∀ t, (ψ t).IsSDStrategyProof) :
    (convexComb w hw ψ).IsSDStrategyProof := by
  intro P Q i hPQ a
  classical
  simp only [Lottery.upperMass, convexComb, Lottery.convexComb_apply]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hψ t P Q i hPQ a) (hw.nonneg t)

private theorem isSDStrategyProof_constPure [DecidableEq A] (a : A) :
    IsSDStrategyProof (V := V) (fun _ => Lottery.pure a) :=
  fun _ _ _ _ => SDDominates.refl _ _

private theorem isDuple_constPure [DecidableEq A] (a : A) :
    IsDuple (V := V) (fun _ => Lottery.pure a) :=
  ⟨a, a, fun _ x hxa _ => by simp [hxa]⟩

/-! ### Localization and adjacent-swap characterization -/

/-- **Localization and non-perversity** ([Gibbard1977]): if `φ` is SD-strategy-proof and voter `i`
swaps adjacent alternatives `(a, b)` in `P i`, then probabilities outside `{a, b}` do not change
and probability mass moves only from `a` to `b`. -/
theorem IsSDStrategyProof.adjacentSwap [DecidableEq A] (hφ : φ.IsSDStrategyProof)
    {P Q : Profile V A} {i : V} {a b : A} (hPQ : ∀ j, j ≠ i → P j = Q j)
    (hadj : (P i).Adjacent a b) (hswap : Q i = (P i).relabel (Equiv.swap a b)) :
    (∀ x, x ≠ a → x ≠ b → φ P x = φ Q x) ∧ φ Q a ≤ φ P a ∧
      φ P a + φ P b = φ Q a + φ Q b := by
  classical
  set r := P i
  set r' := Q i
  have h1 : SDDominates r (φ P) (φ Q) := hφ P Q i hPQ
  have h2 : SDDominates r' (φ Q) (φ P) := hφ Q P i fun j hj => (hPQ j hj).symm
  have hab : a ≠ b := r.ne_of_prefers hadj.1
  have hupper_eq_of_ne_a : ∀ c, c ≠ a →
      Lottery.upperMass r (φ P) c = Lottery.upperMass r (φ Q) c := by
    intro c hca
    by_cases hcb : c = b
    · subst hcb
      have hsame : ∀ L : Lottery A, Lottery.upperMass r L c = Lottery.upperMass r' L a := by
        intro L
        unfold Lottery.upperMass
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, r', hswap,
          Ranking.adjacent_relabel_swap_prefers hadj]
        rcases eq_or_ne x a with rfl | hxa
        · simp [hadj.1]
        · rcases eq_or_ne x c with rfl | hxc
          · simp [hab.symm]
          · simp only [hxa, hxc, false_and, false_or, ite_false]
            exact ⟨fun h => r.prefers_of_not_prefers hxa.symm fun h' => hadj.2 x h' h,
              fun h => r.trans x a c h hadj.1⟩
      exact le_antisymm (by rw [hsame, hsame]; exact h2 a) (h1 c)
    · have hsame : ∀ L : Lottery A, Lottery.upperMass r L c = Lottery.upperMass r' L c := by
        intro L
        unfold Lottery.upperMass
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, r', hswap,
          Ranking.adjacent_relabel_swap_prefers hadj]
        simp [hca, hcb]
      exact le_antisymm (by rw [hsame, hsame]; exact h2 c) (h1 c)
  have hcard : 0 < Fintype.card A := Fintype.card_pos_iff.2 ⟨a⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card A = m + 1 := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let e : Fin (m + 1) ≃ A := (finCongr hm.symm).trans r.rankEquiv
  have hupper := upperMass_finCongr_rankEquiv r hm
  have hka_kb : (e.symm b).val = (e.symm a).val + 1 := by
    have := (r.adjacent_iff_rankNat).1 hadj
    change (finCongr hm (r.rankEquiv.symm b)).val = (finCongr hm (r.rankEquiv.symm a)).val + 1
    simpa only [finCongr_apply, Fin.val_cast, r.rankEquiv_symm_val] using this
  have hstep_eq (k : Fin (m + 1)) (hka : e k ≠ a) (hkb : e k ≠ b) : φ P (e k) = φ Q (e k) := by
    by_cases hk0 : k.val = 0
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      have heq := hupper_eq_of_ne_a (e 0) hka
      rw [hupper (φ P) 0, hupper (φ Q) 0, prefix_sum_zero, prefix_sum_zero] at heq
      exact heq
    · obtain ⟨j, hj⟩ : ∃ j : Fin m, k = j.succ :=
        ⟨⟨k.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      subst hj
      have hjne : e j.castSucc ≠ a := by
        intro hja
        have : (e.symm a).val = j.val := by
          rw [← hja, Equiv.symm_apply_apply]; rfl
        have : e.symm b = j.succ := Fin.ext (by simp; omega)
        exact hkb (by rw [← this, Equiv.apply_symm_apply])
      have h1' := hupper_eq_of_ne_a (e j.succ) hka
      have h2' := hupper_eq_of_ne_a (e j.castSucc) hjne
      rw [hupper (φ P) j.succ, hupper (φ Q) j.succ, prefix_sum_succ, prefix_sum_succ] at h1'
      rw [hupper (φ P) j.castSucc, hupper (φ Q) j.castSucc] at h2'
      linarith
  have hloc : ∀ x, x ≠ a → x ≠ b → φ P x = φ Q x := fun x hxa hxb => by
    simpa only [Equiv.apply_symm_apply] using
      hstep_eq (e.symm x) (by simpa using hxa) (by simpa using hxb)
  have hsum : φ P a + φ P b = φ Q a + φ Q b := by
    have htot : ∑ x : A, (φ P x - φ Q x) = 0 := by
      rw [Finset.sum_sub_distrib, (φ P).sum_eq_one, (φ Q).sum_eq_one, sub_self]
    have hsupp : ∑ x : A, (φ P x - φ Q x) = (φ P a - φ Q a) + (φ P b - φ Q b) :=
      Fintype.sum_eq_add a b hab fun x hx => by rw [hloc x hx.1 hx.2, sub_self]
    linarith
  have hle : φ Q a ≤ φ P a := by
    set ka := e.symm a
    have hka : e ka = a := Equiv.apply_symm_apply e a
    have hdom_a := h1 a
    rw [← hka, hupper (φ P) ka, hupper (φ Q) ka] at hdom_a
    by_cases hk0 : ka.val = 0
    · have hk : ka = 0 := Fin.ext hk0
      rw [hk, prefix_sum_zero, prefix_sum_zero, ← hk, hka] at hdom_a
      exact hdom_a
    · obtain ⟨j, hj⟩ : ∃ j : Fin m, ka = j.succ :=
        ⟨⟨ka.val - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have hjne : e j.castSucc ≠ a := by
        intro hja
        have heq : ka = j.castSucc := e.injective (hka.trans hja.symm)
        have hval := congrArg Fin.val (hj.symm.trans heq)
        simp at hval
      have hprev := hupper_eq_of_ne_a (e j.castSucc) hjne
      rw [hupper (φ P) j.castSucc, hupper (φ Q) j.castSucc] at hprev
      rw [hj, prefix_sum_succ, prefix_sum_succ, ← hj, hka] at hdom_a
      linarith
  exact ⟨hloc, hle, hsum⟩

/-- Adjacent-swap characterization of SD-strategy-proofness: a rule is SD-strategy-proof if and only
if every single-voter adjacent swap is localized to the swapped pair and non-perverse. -/
theorem isSDStrategyProof_iff_adjacentSwap [DecidableEq A] :
    φ.IsSDStrategyProof ↔
      ∀ (P Q : Profile V A) (i : V) (a b : A), (∀ j, j ≠ i → P j = Q j) →
        (P i).Adjacent a b → Q i = (P i).relabel (Equiv.swap a b) →
        (∀ x, x ≠ a → x ≠ b → φ P x = φ Q x) ∧ φ Q a ≤ φ P a := by
  classical
  refine ⟨fun hφ P Q i a b hPQ hadj hswap =>
    let ⟨h1, h2, _⟩ := hφ.adjacentSwap hPQ hadj hswap; ⟨h1, h2⟩, fun hloc => ?_⟩
  rw [isSDStrategyProof_iff]
  intro P i r'
  have hstep_dom : ∀ (r : Ranking A) (a b : A), r.Adjacent a b → (P i).Prefers b a →
      SDDominates (P i) (φ (Function.update P i (r.relabel (Equiv.swap a b))))
        (φ (Function.update P i r)) := by
    intro r a b hadj hba
    let r₁ := r.relabel (Equiv.swap a b)
    have hadj₁ : r₁.Adjacent b a := Ranking.adjacent_relabel_swap_symm hadj
    have hswap₁ : r = r₁.relabel (Equiv.swap b a) := by
      rw [Equiv.swap_comm, Ranking.relabel_swap_involutive]
    have ⟨hl, hle⟩ := hloc (Function.update P i r₁) (Function.update P i r) i b a
      (fun j hj => by simp only [Function.update_of_ne hj])
      (by simpa only [Function.update_self] using hadj₁)
      (by simpa only [Function.update_self] using hswap₁)
    have hab : b ≠ a := (P i).ne_of_prefers hba
    have hsum : φ (Function.update P i r₁) b + φ (Function.update P i r₁) a =
        φ (Function.update P i r) b + φ (Function.update P i r) a := by
      have htot : ∑ x : A, (φ (Function.update P i r₁) x - φ (Function.update P i r) x) = 0 := by
        rw [Finset.sum_sub_distrib, (φ _).sum_eq_one, (φ _).sum_eq_one, sub_self]
      have hsupp : ∑ x : A, (φ (Function.update P i r₁) x - φ (Function.update P i r) x) =
          (φ (Function.update P i r₁) b - φ (Function.update P i r) b) +
          (φ (Function.update P i r₁) a - φ (Function.update P i r) a) :=
        Fintype.sum_eq_add b a hab fun x hx => by rw [hl x hx.1 hx.2, sub_self]
      linarith
    intro c
    let inU : A → Prop := fun x => x = c ∨ (P i).Prefers x c
    have hupper (L : Lottery A) :
        Lottery.upperMass (P i) L c = ∑ x : A, if inU x then L x else 0 := by
      unfold Lottery.upperMass
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by by_cases h : inU x <;> simp [inU, h]
    rw [hupper, hupper, ← sub_nonneg, ← Finset.sum_sub_distrib]
    have hdiff : ∑ x : A, ((if inU x then φ (Function.update P i r₁) x else 0) -
          (if inU x then φ (Function.update P i r) x else 0)) =
        (if inU b then φ (Function.update P i r₁) b - φ (Function.update P i r) b else 0) +
        (if inU a then φ (Function.update P i r₁) a - φ (Function.update P i r) a else 0) := by
      have h1 : ∑ x : A, ((if inU x then φ (Function.update P i r₁) x else 0) -
            (if inU x then φ (Function.update P i r) x else 0)) =
          ∑ x : A, ((if x = b then if inU x then
            φ (Function.update P i r₁) x - φ (Function.update P i r) x else 0 else 0) +
            (if x = a then if inU x then
            φ (Function.update P i r₁) x - φ (Function.update P i r) x else 0 else 0)) :=
        Finset.sum_congr rfl fun x _ => by
          rcases eq_or_ne x b with rfl | hxb
          · by_cases h : inU x <;> simp [h, hab]
          · rcases eq_or_ne x a with rfl | hxa
            · by_cases h : inU x <;> simp [h, hab.symm]
            · by_cases h : inU x <;> simp [h, hxb, hxa, hl x hxb hxa]
      rw [h1, Finset.sum_add_distrib]
      simp
    rw [hdiff]
    have ha_imp_b : inU a → inU b := fun ha =>
      ha.elim (fun h => Or.inr (h ▸ hba)) fun hac => Or.inr ((P i).trans b a c hba hac)
    by_cases hbU : inU b <;> by_cases haU : inU a
    · simp only [hbU, haU, ite_true]; linarith
    · simp only [hbU, haU, ite_true, ite_false, add_zero]; linarith
    · exact absurd (ha_imp_b haU) hbU
    · simp only [hbU, haU, ite_false, add_zero]; linarith
  exact Ranking.induction_adjacent_swap
    (P := fun r => SDDominates (P i) (φ P) (φ (Function.update P i r))) (P i)
    (by rw [Function.update_eq_self]; exact SDDominates.refl _ _)
    (fun r a b hadj hba ih => ih.trans (hstep_dom r a b hadj hba)) r'

/-! ### Gibbard's 1977 decomposition proof -/

section GibbardDecomposition

variable [DecidableEq V] [DecidableEq A]

/-- Two-voter square lemma: if `i ≠ j` and `{a, b} ≠ {c, d}`, then voter `i`'s adjacent swap of
`(a, b)` commutes with voter `j`'s adjacent swap of `(c, d)`, leaving voter `i`'s transfer on
`{a, b}` unchanged. -/
private theorem swap_transfer_comm_voter (hφ : φ.IsSDStrategyProof) {P : Profile V A}
    {i j : V} (hij : i ≠ j) {a b c d : A}
    (hadj_i : (P i).Adjacent a b) (hadj_j : (P j).Adjacent c d)
    (hne_pair : ({a, b} : Set A) ≠ {c, d}) :
    let P_i := Function.update P i ((P i).relabel (Equiv.swap a b))
    let P_j := Function.update P j ((P j).relabel (Equiv.swap c d))
    let P_ij := Function.update P_i j ((P j).relabel (Equiv.swap c d))
    φ P a - φ P_i a = φ P_j a - φ P_ij a := by
  intro P_i P_j P_ij
  have hcomm : P_ij = Function.update P_j i ((P i).relabel (Equiv.swap a b)) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [P_ij, P_j, hij.symm]
    · by_cases hki : k = i
      · subst hki; simp [P_ij, P_i, P_j, hkj]
      · simp [P_ij, P_i, P_j, hkj, hki]
  have ⟨hloc_i1, _, _⟩ := hφ.adjacentSwap (P := P) (Q := P_i) (i := i) (a := a) (b := b)
    (fun k hk => (Function.update_of_ne hk _ P).symm) hadj_i (by simp [P_i])
  have ⟨hloc_i2, _, _⟩ := hφ.adjacentSwap (P := P_j) (Q := P_ij) (i := i) (a := a) (b := b)
    (fun k hk => by rw [hcomm, Function.update_of_ne hk])
    (by simpa [P_j, hij] using hadj_i)
    (by rw [hcomm, Function.update_self]; simp only [P_j, Function.update_of_ne hij])
  have ⟨hloc_j1, _, _⟩ := hφ.adjacentSwap (P := P) (Q := P_j) (i := j) (a := c) (b := d)
    (fun k hk => (Function.update_of_ne hk _ P).symm) hadj_j (by simp [P_j])
  have ⟨hloc_j2, _, _⟩ := hφ.adjacentSwap (P := P_i) (Q := P_ij) (i := j) (a := c) (b := d)
    (fun k hk => (Function.update_of_ne hk _ P_i).symm)
    (by simpa [P_i, hij.symm] using hadj_j)
    (by simp only [P_ij, P_i, Function.update_self, Function.update_of_ne hij.symm])
  let v : A → ℝ := fun x => φ P x - φ P_i x - φ P_j x + φ P_ij x
  have hv_ab : ∀ x, x ≠ a → x ≠ b → v x = 0 := fun x hxa hxb => by
    simp only [v, hloc_i1 x hxa hxb, hloc_i2 x hxa hxb]; ring
  have hv_cd : ∀ x, x ≠ c → x ≠ d → v x = 0 := fun x hxc hxd => by
    simp only [v, hloc_j1 x hxc hxd, hloc_j2 x hxc hxd]; ring
  have hv_sum : ∑ x : A, v x = 0 := by
    simp only [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, (φ _).sum_eq_one]; ring
  have hv_zero : ∀ x : A, v x = 0 := by
    have hab : a ≠ b := (P i).ne_of_prefers hadj_i.1
    have hcase : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d) := by
      by_contra h
      push Not at h
      apply hne_pair
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact Classical.byCases Or.inl fun hac => Or.inr (h.1 hac)
        · exact Classical.byCases Or.inl fun hbc => Or.inr (h.2 hbc)
      · rintro (rfl | rfl)
        · by_cases hac : a = x
          · exact Or.inl hac.symm
          · by_cases hbc : b = x
            · exact Or.inr hbc.symm
            · exact absurd ((h.1 hac).trans (h.2 hbc).symm) hab
        · by_cases had : a = x
          · exact Or.inl had.symm
          · by_cases hbd : b = x
            · exact Or.inr hbd.symm
            · exfalso
              have hac : a = c := by by_contra h'; exact had (h.1 h')
              have hbc : b = c := by by_contra h'; exact hbd (h.2 h')
              exact hab (hac.trans hbc.symm)
    have hsum_ab : ∑ x : A, v x = v a + v b :=
      Fintype.sum_eq_add a b hab fun x hx => hv_ab x hx.1 hx.2
    rcases hcase with ⟨hac, had⟩ | ⟨hbc, hbd⟩
    · have hva : v a = 0 := hv_cd a hac had
      have hvb : v b = 0 := by linarith
      intro x
      by_cases hxa : x = a
      · exact hxa ▸ hva
      · by_cases hxb : x = b
        · exact hxb ▸ hvb
        · exact hv_ab x hxa hxb
    · have hvb : v b = 0 := hv_cd b hbc hbd
      have hva : v a = 0 := by linarith
      intro x
      by_cases hxa : x = a
      · exact hxa ▸ hva
      · by_cases hxb : x = b
        · exact hxb ▸ hvb
        · exact hv_ab x hxa hxb
  have := hv_zero a
  simp only [v] at this
  linarith

/-- Same-voter disjoint-swaps square lemma: if `{a, b}` and `{c, d}` are disjoint adjacent pairs in
`P i`, swapping `(c, d)` does not change voter `i`'s transfer on `(a, b)`. -/
private theorem swap_transfer_comm_same (hφ : φ.IsSDStrategyProof) {P : Profile V A}
    {i : V} {a b c d : A}
    (hadj_ab : (P i).Adjacent a b) (hadj_cd : (P i).Adjacent c d)
    (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    let P_ab := Function.update P i ((P i).relabel (Equiv.swap a b))
    let P_cd := Function.update P i ((P i).relabel (Equiv.swap c d))
    let P_both := Function.update P i (((P i).relabel (Equiv.swap a b)).relabel (Equiv.swap c d))
    φ P a - φ P_ab a = φ P_cd a - φ P_both a := by
  intro P_ab P_cd P_both
  have hadj_cd_ab : ((P i).relabel (Equiv.swap a b)).Adjacent c d :=
    Ranking.adjacent_relabel_swap_of_disjoint hadj_cd hadj_ab
      ⟨hdisj.1.symm, hdisj.2.2.1.symm, hdisj.2.1.symm, hdisj.2.2.2.symm⟩
  have ⟨hloc_cd1, _, _⟩ := hφ.adjacentSwap (P := P) (Q := P_cd) (i := i) (a := c) (b := d)
    (fun k hk => (Function.update_of_ne hk _ P).symm) hadj_cd (by simp [P_cd])
  have ⟨hloc_cd2, _, _⟩ := hφ.adjacentSwap (P := P_ab) (Q := P_both) (i := i) (a := c) (b := d)
    (fun k hk => by simp [P_ab, P_both, hk]) (by simpa [P_ab] using hadj_cd_ab)
    (by simp [P_ab, P_both])
  have h1 : φ P a = φ P_cd a := hloc_cd1 a hdisj.1 hdisj.2.1
  have h2 : φ P_ab a = φ P_both a := hloc_cd2 a hdisj.1 hdisj.2.1
  linarith

/-- Voter `i`'s adjacent-swap transfer on `(a, b)` does not depend on voter `j ≠ i`'s ranking as
long as `j` preserves the relative order of `a` and `b`. -/
private theorem swap_transfer_congr_other (hφ : φ.IsSDStrategyProof) {P : Profile V A}
    {i j : V} (hij : i ≠ j) {a b : A} (hadj : (P i).Adjacent a b)
    {s : Ranking A} (hagree : (P j).Prefers a b ↔ s.Prefers a b) :
    φ P a - φ (Function.update P i ((P i).relabel (Equiv.swap a b))) a =
      φ (Function.update P j s) a -
        φ (Function.update (Function.update P j s) i ((P i).relabel (Equiv.swap a b))) a := by
  have hmain : ∀ r : Ranking A, (r.Prefers a b ↔ s.Prefers a b) →
      φ (Function.update P j r) a -
        φ (Function.update (Function.update P j r) i ((P i).relabel (Equiv.swap a b))) a =
      φ (Function.update P j s) a -
        φ (Function.update (Function.update P j s) i ((P i).relabel (Equiv.swap a b))) a := by
    refine Ranking.induction_adjacent_swap s (fun _ => rfl) fun r c d hadj_cd hinv ih hr => ?_
    have hne_pair : ({a, b} : Set A) ≠ {c, d} := by
      intro hEq
      have hcd_mem : c ∈ ({a, b} : Set A) ∧ d ∈ ({a, b} : Set A) := by
        rw [hEq]; exact ⟨Set.mem_insert c _, Set.mem_insert_of_mem c rfl⟩
      have hcd : c ≠ d := r.ne_of_prefers hadj_cd.1
      rcases hcd_mem with ⟨rfl | rfl, rfl | rfl⟩
      · exact hcd rfl
      · exact s.asymm hinv (hr.1 hadj_cd.1)
      · exact r.asymm hadj_cd.1 (hr.2 hinv)
      · exact hcd rfl
    have hnot_ab : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c) := by
      constructor <;> rintro ⟨rfl, rfl⟩
      · exact hne_pair rfl
      · exact hne_pair (Set.pair_comm a b)
    have hr' : (r.relabel (Equiv.swap c d)).Prefers a b ↔ s.Prefers a b := by
      rw [Ranking.adjacent_relabel_swap_prefers hadj_cd]
      simp only [hnot_ab.1, hnot_ab.2, ite_false]
      exact hr
    have hsq := swap_transfer_comm_voter hφ (P := Function.update P j r) hij
      (by simpa [hij] using hadj) (by simpa using hadj_cd) hne_pair
    simp only [Function.update_of_ne hij, Function.update_self, Function.update_idem] at hsq
    have hcomm : Function.update (Function.update (Function.update P j r) i
        ((P i).relabel (Equiv.swap a b))) j (r.relabel (Equiv.swap c d)) =
      Function.update (Function.update P j (r.relabel (Equiv.swap c d))) i
        ((P i).relabel (Equiv.swap a b)) := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · by_cases hki : k = i
        · subst hki; simp [hkj]
        · simp [hkj, hki]
    rw [hcomm] at hsq
    exact hsq.trans (ih hr')
  simpa only [Function.update_eq_self] using hmain (P j) hagree

/-- Voter `i`'s adjacent-swap transfer on `(a, b)` does not depend on `P i` beyond `(a, b)` being
adjacent and the set of alternatives strictly above `a`. -/
private theorem swap_transfer_congr_self (hφ : φ.IsSDStrategyProof) {P : Profile V A}
    {i : V} {a b : A} {s : Ranking A}
    (hadjP : (P i).Adjacent a b) (hadjs : s.Adjacent a b)
    (hU : ∀ x, (P i).Prefers x a ↔ s.Prefers x a) :
    φ P a - φ (Function.update P i ((P i).relabel (Equiv.swap a b))) a =
      φ (Function.update P i s) a -
        φ (Function.update P i (s.relabel (Equiv.swap a b))) a := by
  have hmain : ∀ r : Ranking A, r.Adjacent a b ∧ (∀ x, r.Prefers x a ↔ s.Prefers x a) →
      φ (Function.update P i r) a - φ (Function.update P i (r.relabel (Equiv.swap a b))) a =
      φ (Function.update P i s) a - φ (Function.update P i (s.relabel (Equiv.swap a b))) a := by
    refine Ranking.induction_adjacent_swap s (fun _ => rfl)
      fun r c d hadj_cd hinv ih ⟨hadjr, hUr⟩ => ?_
    have hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; subst h
        have hdb : d = b := by
          by_contra hdb
          rcases r.total d b hdb with h1 | h2
          · exact hadjr.2 d hadj_cd.1 h1
          · exact hadj_cd.2 b hadjr.1 h2
        subst hdb
        exact s.asymm hadjs.1 hinv
      · intro h; subst h
        exact s.asymm hinv ((hUr c).1 hadj_cd.1)
      · intro h; subst h
        have hda : d ≠ a := fun h' => r.asymm hadjr.1 (h' ▸ hadj_cd.1)
        have hna : ¬ r.Prefers d a := fun h' =>
          r.asymm (r.trans a b d hadjr.1 hadj_cd.1) h'
        have hnsa : ¬ s.Prefers d a := fun h' => hna ((hUr d).2 h')
        have hsad : s.Prefers a d := s.prefers_of_not_prefers hda hnsa
        exact hadjs.2 d hsad hinv
      · intro h; subst h
        have hca : c = a := by
          by_contra hca
          rcases r.total c a hca with h1 | h2
          · exact hadj_cd.2 a h1 hadjr.1
          · exact hadjr.2 c h2 hadj_cd.1
        subst hca
        exact s.asymm hadjs.1 hinv
    have hsq := swap_transfer_comm_same hφ (P := Function.update P i r) (i := i)
      (by simpa using hadjr) (by simpa using hadj_cd) hdisj
    simp only [Function.update_self, Function.update_idem] at hsq
    rw [Ranking.relabel_swap_comm_disjoint r hdisj] at hsq
    have hadjr' : (r.relabel (Equiv.swap c d)).Adjacent a b :=
      Ranking.adjacent_relabel_swap_of_disjoint hadjr hadj_cd hdisj
    have hUr' : ∀ x, (r.relabel (Equiv.swap c d)).Prefers x a ↔ s.Prefers x a := fun x => by
      rw [Ranking.adjacent_relabel_swap_prefers hadj_cd]
      have h1 : ¬ (x = c ∧ a = d) := fun h => hdisj.2.1 h.2
      have h2 : ¬ (x = d ∧ a = c) := fun h => hdisj.1 h.2
      simp only [h1, h2, ite_false]
      exact hUr x
    exact hsq.trans (ih ⟨hadjr', hUr'⟩)
  simpa only [Function.update_eq_self] using hmain (P i) ⟨hadjP, hU⟩

/-- Canonical ranking placing `U` at the top, followed immediately by `a` then `b`. -/
private def canonRank (r₀ : Ranking A) (a b : A) (U : Finset A) : Ranking A :=
  ((r₀.toTop b).toTop a).toTopSet (U : Set A)

omit [Fintype A] [DecidableEq A] in
private theorem canonRank_adjacent (r₀ : Ranking A) {a b : A} (hab : a ≠ b)
    {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U) :
    (canonRank r₀ a b U).Adjacent a b := by
  have haS : a ∉ (U : Set A) := haU
  have hbS : b ∉ (U : Set A) := hbU
  refine ⟨(Ranking.toTopSet_prefers_of_notMem _ haS).2
    ⟨hbS, (r₀.toTop b).isTop_toTop a b hab.symm⟩, fun c hac hcb => ?_⟩
  have ⟨hcS, hac'⟩ := (Ranking.toTopSet_prefers_of_notMem _ haS).1 hac
  have ⟨_, hcb'⟩ := (Ranking.toTopSet_prefers_of_notMem _ hcS).1 hcb
  have hca : c ≠ a := (((r₀.toTop b).toTop a).ne_of_prefers hac').symm
  have hcbne : c ≠ b := ((r₀.toTop b).toTop a).ne_of_prefers hcb'
  have hbc : ((r₀.toTop b).toTop a).Prefers b c :=
    ((r₀.toTop b).toTop_prefers_of_ne hab.symm hca).2 (r₀.isTop_toTop b c hcbne)
  exact ((r₀.toTop b).toTop a).asymm hbc hcb'

omit [Fintype A] [DecidableEq A] in
private theorem canonRank_prefers_left_iff (r₀ : Ranking A) {a b : A}
    {U : Finset A} (haU : a ∉ U) (x : A) :
    (canonRank r₀ a b U).Prefers x a ↔ x ∈ U := by
  have haS : a ∉ (U : Set A) := haU
  by_cases hxU : x ∈ U
  · exact iff_of_true (Ranking.toTopSet_prefers_of_mem_of_notMem _ hxU haS) hxU
  · rw [iff_false_intro hxU, iff_false]
    intro h
    have ⟨_, hxa⟩ := (Ranking.toTopSet_prefers_of_notMem _ hxU).1 h
    have hne : x ≠ a := ((r₀.toTop b).toTop a).ne_of_prefers hxa
    exact ((r₀.toTop b).toTop a).asymm ((r₀.toTop b).isTop_toTop a x hne) hxa

/-- Canonical profile with voter `i` holding `canonRank r₀ a b U`, voters `j ∈ S` preferring
`a ≻ b`, and voters `j ∉ S` preferring `b ≻ a`. -/
private def canonProf (r₀ : Ranking A) (i : V) (a b : A) (U : Finset A) (S : Finset V) :
    Profile V A :=
  fun j =>
    if j = i then canonRank r₀ a b U
    else if j ∈ S then (r₀.toTop b).toTop a
    else (r₀.toTop a).toTop b

/-- The canonical swap transfer `t_i(a, b; U, S)`. -/
private noncomputable def transfer (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (i : V) (a b : A) (U : Finset A) (S : Finset V) : ℝ :=
  let P := canonProf r₀ i a b U S
  φ P a - φ (Function.update P i ((P i).relabel (Equiv.swap a b))) a

private theorem transfer_nonneg (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) {a b : A} (hab : a ≠ b) {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U) (S : Finset V) :
    0 ≤ transfer φ r₀ i a b U S := by
  unfold transfer
  dsimp only
  have ⟨_, hle, _⟩ := hφ.adjacentSwap (P := canonProf r₀ i a b U S)
    (Q := Function.update (canonProf r₀ i a b U S) i
      ((canonProf r₀ i a b U S i).relabel (Equiv.swap a b)))
    (i := i) (a := a) (b := b) (fun j hj => (Function.update_of_ne hj _ _).symm)
    (by simpa [canonProf] using canonRank_adjacent r₀ hab haU hbU) (by simp)
  linarith

section FiniteVoters

variable [Fintype V]

/-- The finite set of voters preferring `a` to `b` in profile `P`. -/
private noncomputable def prefSet (P : Profile V A) (a b : A) : Finset V :=
  letI := Classical.decPred fun k => (P k).Prefers a b
  Finset.univ.filter fun k => (P k).Prefers a b

omit [Fintype A] [DecidableEq V] [DecidableEq A] in
private theorem mem_prefSet (P : Profile V A) {a b : A} {k : V} :
    k ∈ prefSet P a b ↔ (P k).Prefers a b := by
  classical
  unfold prefSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype A] [DecidableEq A] [Fintype V] in
private theorem ite_mem_insert_eq_update {α : Type*} (f g : V → α) (j : V) (s : Finset V) :
    (fun k => if k ∈ insert j s then f k else g k) =
      Function.update (fun k => if k ∈ s then f k else g k) j (f j) := funext fun k => by
  by_cases hkj : k = j
  · subst hkj; simp
  · simp [hkj]

/-- Every adjacent swap transfer of `φ` equals `transfer φ r₀ i a b U S` for `U = (P i).aboveSet a`
and `S = (prefSet P a b).erase i`. -/
private theorem swap_eq_transfer (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {P : Profile V A} {i : V} {a b : A} (hadj : (P i).Adjacent a b) :
    φ P a - φ (Function.update P i ((P i).relabel (Equiv.swap a b))) a =
      transfer φ r₀ i a b ((P i).aboveSet a) ((prefSet P a b).erase i) := by
  set U := (P i).aboveSet a
  set S := (prefSet P a b).erase i
  have hab : a ≠ b := (P i).ne_of_prefers hadj.1
  have haU : a ∉ U := fun h => (P i).irrefl a ((P i).mem_aboveSet.1 h)
  have hbU : b ∉ U := fun h => (P i).asymm hadj.1 ((P i).mem_aboveSet.1 h)
  have h1 : φ P a - φ (Function.update P i ((P i).relabel (Equiv.swap a b))) a =
      φ (Function.update P i (canonRank r₀ a b U)) a -
        φ (Function.update P i ((canonRank r₀ a b U).relabel (Equiv.swap a b))) a :=
    swap_transfer_congr_self hφ hadj (canonRank_adjacent r₀ hab haU hbU) fun x => by
      rw [canonRank_prefers_left_iff r₀ haU, Ranking.mem_aboveSet]
  rw [h1]
  let Q₀ := Function.update P i (canonRank r₀ a b U)
  let Qtarget := canonProf r₀ i a b U S
  have hstep : ∀ T : Finset V, i ∉ T →
      let R : Profile V A := fun k => if k ∈ T then Qtarget k else Q₀ k
      φ R a - φ (Function.update R i ((R i).relabel (Equiv.swap a b))) a =
        φ Q₀ a - φ (Function.update Q₀ i ((Q₀ i).relabel (Equiv.swap a b))) a := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert j s hj ih =>
      intro hiT
      dsimp only
      have hij : i ≠ j := fun h => hiT (h ▸ Finset.mem_insert_self i s)
      have his : i ∉ s := fun h => hiT (Finset.mem_insert_of_mem h)
      let Rs : Profile V A := fun k => if k ∈ s then Qtarget k else Q₀ k
      have hupd : (fun k => if k ∈ insert j s then Qtarget k else Q₀ k) =
          Function.update Rs j (Qtarget j) := ite_mem_insert_eq_update Qtarget Q₀ j s
      have hRsi : Rs i = canonRank r₀ a b U := by simp [Rs, his, Q₀]
      have hRsj : Rs j = P j := by simp [Rs, hj, Q₀, hij.symm]
      have hagree : (Rs j).Prefers a b ↔ (Qtarget j).Prefers a b := by
        rw [hRsj]
        simp only [Qtarget, canonProf, hij.symm, ite_false]
        by_cases hjS : j ∈ S
        · simp only [hjS, ite_true]
          have hjP : (P j).Prefers a b := (mem_prefSet P).1 (Finset.mem_erase.1 hjS).2
          exact iff_of_true hjP ((r₀.toTop b).isTop_toTop a b hab.symm)
        · simp only [hjS, ite_false]
          have hjP : ¬ (P j).Prefers a b := fun h =>
            hjS (Finset.mem_erase.2 ⟨hij.symm, (mem_prefSet P).2 h⟩)
          exact iff_of_false hjP (((r₀.toTop a).toTop b).asymm
            ((r₀.toTop a).isTop_toTop b a hab))
      have hcongr := swap_transfer_congr_other hφ (P := Rs) hij
        (hRsi ▸ canonRank_adjacent r₀ hab haU hbU) hagree
      have hRi_eq : (if i ∈ insert j s then Qtarget i else Q₀ i) = Rs i := by
        simp [Rs, hij, his]
      rw [hupd, hRi_eq, ← hcongr]
      exact ih his
  have hfinal := hstep (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ)
  have hReq : (fun k => if k ∈ Finset.univ.erase i then Qtarget k else Q₀ k) = Qtarget :=
    funext fun k => by
      by_cases hki : k = i
      · subst hki; simp [Q₀, Qtarget, canonProf]
      · simp [hki]
  dsimp only at hfinal
  rw [hReq] at hfinal
  have hQti : Qtarget i = canonRank r₀ a b U := by simp [Qtarget, canonProf]
  have hQ₀i : Q₀ i = canonRank r₀ a b U := by simp [Q₀]
  rw [hQti, hQ₀i, ite_self] at hfinal
  have hQ₀_upd : Function.update Q₀ i ((canonRank r₀ a b U).relabel (Equiv.swap a b)) =
      Function.update P i ((canonRank r₀ a b U).relabel (Equiv.swap a b)) :=
    Function.update_idem ..
  rw [hQ₀_upd] at hfinal
  unfold transfer
  dsimp only
  change φ Q₀ a - φ (Function.update P i ((canonRank r₀ a b U).relabel (Equiv.swap a b))) a =
    φ Qtarget a - φ (Function.update Qtarget i ((Qtarget i).relabel (Equiv.swap a b))) a
  rw [hQti]
  exact hfinal.symm

private theorem transfer_symm (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {i : V} {a b : A} (hab : a ≠ b) {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U)
    {S : Finset V} (hiS : i ∉ S) :
    transfer φ r₀ i b a U ((Finset.univ.erase i) \ S) = transfer φ r₀ i a b U S := by
  let P := canonProf r₀ i a b U S
  let Q := Function.update P i ((P i).relabel (Equiv.swap a b))
  have hadjP : (P i).Adjacent a b := by
    simpa [P, canonProf] using canonRank_adjacent r₀ hab haU hbU
  have hadjQ : (Q i).Adjacent b a := by
    simpa [Q] using Ranking.adjacent_relabel_swap_symm hadjP
  have hswapQ : Function.update Q i ((Q i).relabel (Equiv.swap b a)) = P := by
    funext k
    by_cases hki : k = i
    · subst hki
      simp only [Q, Function.update_self, Equiv.swap_comm, Ranking.relabel_swap_involutive]
    · simp [Q, hki]
  have ⟨_, _, hsum⟩ := hφ.adjacentSwap (P := P) (Q := Q) (i := i) (a := a) (b := b)
    (fun j hj => (Function.update_of_ne hj _ P).symm) hadjP (by simp [Q])
  have hQ_eq := swap_eq_transfer hφ r₀ hadjQ
  rw [hswapQ] at hQ_eq
  have hUeq : (Q i).aboveSet b = U := by
    ext x
    rw [Ranking.mem_aboveSet]
    simp only [Q, Function.update_self, Ranking.adjacent_relabel_swap_prefers hadjP]
    rcases eq_or_ne x a with rfl | hxa
    · simp [haU]
    · rcases eq_or_ne x b with rfl | hxb
      · simp [hxa, hbU, (P i).irrefl x]
      · simp only [hxa, hxb, false_and, ite_false]
        have hstep : (P i).Prefers x b ↔ (P i).Prefers x a :=
          ⟨fun hxb' => (P i).prefers_of_not_prefers hxa.symm fun hax => hadjP.2 x hax hxb',
            fun hxa' => (P i).trans x a b hxa' hadjP.1⟩
        rw [hstep]
        simpa [P, canonProf] using canonRank_prefers_left_iff r₀ haU x
  have hSeq : (prefSet Q b a).erase i = (Finset.univ.erase i) \ S := by
    ext j
    simp only [Finset.mem_erase, mem_prefSet, Finset.mem_sdiff, Finset.mem_univ, and_true]
    by_cases hji : j = i
    · simp [hji]
    · simp only [ne_eq, hji, not_false_eq_true, true_and, Q, Function.update_of_ne hji, P,
        canonProf, ite_false]
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true, not_true_eq_false, iff_false]
        exact ((r₀.toTop b).toTop a).asymm ((r₀.toTop b).isTop_toTop a b hab.symm)
      · simp only [hjS, ite_false, not_false_eq_true, iff_true]
        exact (r₀.toTop a).isTop_toTop b a hab
  rw [hUeq, hSeq] at hQ_eq
  linarith [show transfer φ r₀ i a b U S = φ P a - φ Q a from rfl]

omit [Fintype V] in
/-- **Hexagon (braid) equation** on three distinct alternatives `a, b, c`: comparing the two
3-swap paths from `a ≻ b ≻ c` to `c ≻ b ≻ a` separates the dependence on `U` from `S`. -/
private theorem transfer_insert_diff_eq [Finite V] (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {i : V} {a b c : A} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    {S₁ S₂ : Finset V} (hi₁ : i ∉ S₁) (hi₂ : i ∉ S₂) :
    transfer φ r₀ i a b U S₁ - transfer φ r₀ i a b (insert c U) S₁ =
      transfer φ r₀ i b c U S₂ - transfer φ r₀ i b c (insert a U) S₂ := by
  have := Fintype.ofFinite V
  let r_abc : Ranking A := (((r₀.toTop c).toTop b).toTop a).toTopSet (U : Set A)
  let r_j : V → Ranking A := fun j =>
    if j ∈ S₁ then
      if j ∈ S₂ then ((r₀.toTop c).toTop b).toTop a
      else ((r₀.toTop b).toTop c).toTop a
    else
      if j ∈ S₂ then ((r₀.toTop c).toTop a).toTop b
      else ((r₀.toTop a).toTop b).toTop c
  let P₀ : Profile V A := fun j => if j = i then r_abc else r_j j
  have hS₁ : (prefSet P₀ a b).erase i = S₁ := by
    ext j
    simp only [Finset.mem_erase, mem_prefSet]
    by_cases hji : j = i
    · subst hji; simp [hi₁]
    · simp only [ne_eq, hji, not_false_eq_true, true_and, P₀, ite_false, r_j]
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
      · simp only [h1, h2, ite_true, iff_true]
        exact ((r₀.toTop c).toTop b).isTop_toTop a b hab.symm
      · simp only [h1, h2, ite_true, ite_false, iff_true]
        exact ((r₀.toTop b).toTop c).isTop_toTop a b hab.symm
      · simp only [h1, h2, ite_false, ite_true, iff_false]
        exact ((r₀.toTop c).toTop a).toTop b |>.asymm (((r₀.toTop c).toTop a).isTop_toTop b a hab)
      · simp only [h1, h2, ite_false, iff_false]
        have hba : (((r₀.toTop a).toTop b).toTop c).Prefers b a :=
          (((r₀.toTop a).toTop b).toTop_prefers_of_ne hbc hac).2
            ((r₀.toTop a).isTop_toTop b a hab)
        exact (((r₀.toTop a).toTop b).toTop c).asymm hba
  have hS₂ : (prefSet P₀ b c).erase i = S₂ := by
    ext j
    simp only [Finset.mem_erase, mem_prefSet]
    by_cases hji : j = i
    · subst hji; simp [hi₂]
    · simp only [ne_eq, hji, not_false_eq_true, true_and, P₀, ite_false, r_j]
      by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂
      · simp only [h1, h2, ite_true, iff_true]
        exact (((r₀.toTop c).toTop b).toTop_prefers_of_ne hab.symm hac.symm).2
          ((r₀.toTop c).isTop_toTop b c hbc.symm)
      · simp only [h1, h2, ite_true, ite_false, iff_false]
        have hcb : (((r₀.toTop b).toTop c).toTop a).Prefers c b :=
          (((r₀.toTop b).toTop c).toTop_prefers_of_ne hac.symm hab.symm).2
            ((r₀.toTop b).isTop_toTop c b hbc)
        exact (((r₀.toTop b).toTop c).toTop a).asymm hcb
      · simp only [h1, h2, ite_false, ite_true, iff_true]
        exact ((r₀.toTop c).toTop a).isTop_toTop b c hbc.symm
      · simp only [h1, h2, ite_false, iff_false]
        exact (((r₀.toTop a).toTop b).toTop c).asymm (((r₀.toTop a).toTop b).isTop_toTop c b hbc)
  have htriple_adj (x y z : A) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hxU : x ∉ U) (hyU : y ∉ U) (hzU : z ∉ U) :
      let r := (((r₀.toTop z).toTop y).toTop x).toTopSet (U : Set A)
      r.Adjacent x y ∧ r.Adjacent y z ∧
        r.aboveSet x = U ∧ r.aboveSet y = insert x U ∧
        r.relabel (Equiv.swap x y) = (((r₀.toTop z).toTop x).toTop y).toTopSet (U : Set A) ∧
        r.relabel (Equiv.swap y z) = (((r₀.toTop y).toTop z).toTop x).toTopSet (U : Set A) := by
    intro r
    have htop1 : ∀ w, w ≠ x → (((r₀.toTop z).toTop y).toTop x).Prefers x w :=
      ((r₀.toTop z).toTop y).isTop_toTop x
    have htop2 : ∀ w, w ≠ x → w ≠ y → (((r₀.toTop z).toTop y).toTop x).Prefers y w :=
      fun w hwx hwy => (((r₀.toTop z).toTop y).toTop_prefers_of_ne hxy.symm hwx).2
        ((r₀.toTop z).isTop_toTop y w hwy)
    have htop3 : ∀ w, w ≠ x → w ≠ y → w ≠ z → (((r₀.toTop z).toTop y).toTop x).Prefers z w :=
      fun w hwx hwy hwz =>
        (((r₀.toTop z).toTop y).toTop_prefers_of_ne hxz.symm hwx).2
          (((r₀.toTop z).toTop_prefers_of_ne hyz.symm hwy).2 (r₀.isTop_toTop z w hwz))
    have hadj_xy : r.Adjacent x y := by
      refine ⟨(Ranking.toTopSet_prefers_of_notMem _ hxU).2 ⟨hyU, htop1 y hxy.symm⟩,
        fun w hxw hwy => ?_⟩
      have ⟨hwU, hxw'⟩ := (Ranking.toTopSet_prefers_of_notMem _ hxU).1 hxw
      have ⟨_, hwy'⟩ := (Ranking.toTopSet_prefers_of_notMem _ hwU).1 hwy
      have hwx : w ≠ x := ((((r₀.toTop z).toTop y).toTop x).ne_of_prefers hxw').symm
      have hwyne : w ≠ y := (((r₀.toTop z).toTop y).toTop x).ne_of_prefers hwy'
      exact (((r₀.toTop z).toTop y).toTop x).asymm (htop2 w hwx hwyne) hwy'
    have hadj_yz : r.Adjacent y z := by
      refine ⟨(Ranking.toTopSet_prefers_of_notMem _ hyU).2 ⟨hzU, htop2 z hxz.symm hyz.symm⟩,
        fun w hyw hwz => ?_⟩
      have ⟨hwU, hyw'⟩ := (Ranking.toTopSet_prefers_of_notMem _ hyU).1 hyw
      have ⟨_, hwz'⟩ := (Ranking.toTopSet_prefers_of_notMem _ hwU).1 hwz
      have hwx : w ≠ x := fun h =>
        (((r₀.toTop z).toTop y).toTop x).asymm (htop1 y hxy.symm) (h ▸ hyw')
      have hwy : w ≠ y := ((((r₀.toTop z).toTop y).toTop x).ne_of_prefers hyw').symm
      have hwzne : w ≠ z := (((r₀.toTop z).toTop y).toTop x).ne_of_prefers hwz'
      exact (((r₀.toTop z).toTop y).toTop x).asymm (htop3 w hwx hwy hwzne) hwz'
    have hUx : r.aboveSet x = U := by
      ext w
      rw [Ranking.mem_aboveSet]
      by_cases hwU : w ∈ U
      · exact iff_of_true (Ranking.toTopSet_prefers_of_mem_of_notMem _ hwU hxU) hwU
      · rw [iff_false_intro hwU, iff_false]
        intro h
        have ⟨_, hwx⟩ := (Ranking.toTopSet_prefers_of_notMem _ hwU).1 h
        have hne := (((r₀.toTop z).toTop y).toTop x).ne_of_prefers hwx
        exact (((r₀.toTop z).toTop y).toTop x).asymm (htop1 w hne) hwx
    have hUy : r.aboveSet y = insert x U := by
      ext w
      rw [Ranking.mem_aboveSet, Finset.mem_insert]
      rcases eq_or_ne w x with rfl | hwx
      · exact iff_of_true hadj_xy.1 (Or.inl rfl)
      · by_cases hwU : w ∈ U
        · exact iff_of_true (Ranking.toTopSet_prefers_of_mem_of_notMem _ hwU hyU) (Or.inr hwU)
        · simp only [hwx, hwU, or_self, iff_false]
          intro h
          have ⟨_, hwy⟩ := (Ranking.toTopSet_prefers_of_notMem _ hwU).1 h
          have hne := (((r₀.toTop z).toTop y).toTop x).ne_of_prefers hwy
          exact (((r₀.toTop z).toTop y).toTop x).asymm (htop2 w hwx hne) hwy
    have hsw_xy : r.relabel (Equiv.swap x y) =
        (((r₀.toTop z).toTop x).toTop y).toTopSet (U : Set A) := by
      rw [Ranking.relabel_swap_toTopSet _ _ hxU hyU, Ranking.relabel_swap_toTop_toTop _ hxy]
    have hsw_yz : r.relabel (Equiv.swap y z) =
        (((r₀.toTop y).toTop z).toTop x).toTopSet (U : Set A) := by
      rw [Ranking.relabel_swap_toTopSet _ _ hyU hzU,
        Ranking.relabel_swap_toTop_of_ne _ hxy hxz, Ranking.relabel_swap_toTop_toTop _ hyz]
    exact ⟨hadj_xy, hadj_yz, hUx, hUy, hsw_xy, hsw_yz⟩
  let r_bac := (((r₀.toTop c).toTop a).toTop b).toTopSet (U : Set A)
  let r_bca := (((r₀.toTop a).toTop c).toTop b).toTopSet (U : Set A)
  let r_cba := (((r₀.toTop a).toTop b).toTop c).toTopSet (U : Set A)
  let r_acb := (((r₀.toTop b).toTop c).toTop a).toTopSet (U : Set A)
  let r_cab := (((r₀.toTop b).toTop a).toTop c).toTopSet (U : Set A)
  have hT_abc := htriple_adj a b c hab hac hbc haU hbU hcU
  have hT_bac := htriple_adj b a c hab.symm hbc hac hbU haU hcU
  have hT_bca := htriple_adj b c a hbc hab.symm hac.symm hbU hcU haU
  have hT_acb := htriple_adj a c b hac hab hbc.symm haU hcU hbU
  have hT_cab := htriple_adj c a b hac.symm hbc.symm hab hcU haU hbU
  let Q (r : Ranking A) : Profile V A := Function.update P₀ i r
  have hQ_S₁ (r : Ranking A) : (prefSet (Q r) a b).erase i = S₁ := by
    rw [← hS₁]
    ext j
    simp only [Finset.mem_erase, mem_prefSet]
    by_cases hji : j = i <;> simp [Q, hji]
  have hQ_S₂ (r : Ranking A) : (prefSet (Q r) b c).erase i = S₂ := by
    rw [← hS₂]
    ext j
    simp only [Finset.mem_erase, mem_prefSet]
    by_cases hji : j = i <;> simp [Q, hji]
  have hstep_Q (r r' : Ranking A) (x y : A) (hadj : r.Adjacent x y)
      (hsw : r.relabel (Equiv.swap x y) = r') :
      φ (Q r) x - φ (Q r') x =
        transfer φ r₀ i x y (r.aboveSet x) ((prefSet (Q r) x y).erase i) := by
    have ht := swap_eq_transfer hφ r₀ (P := Q r) (i := i) (by simpa [Q] using hadj)
    simpa only [Q, Function.update_self, Function.update_idem, hsw] using ht
  have hstep_Qb (r r' : Ranking A) (hadj : r.Adjacent a b)
      (hsw : r.relabel (Equiv.swap a b) = r') :
      φ (Q r') b - φ (Q r) b = transfer φ r₀ i a b (r.aboveSet a) S₁ := by
    have ⟨_, _, hsum⟩ := hφ.adjacentSwap (P := Q r) (Q := Q r') (i := i) (a := a) (b := b)
      (fun j hj => by simp [Q, hj]) (by simpa [Q] using hadj)
      (by simp only [Q, Function.update_self]; exact hsw.symm)
    have ht := hstep_Q r r' a b hadj hsw
    rw [hQ_S₁ r] at ht
    linarith
  have hp1_1 : φ (Q r_bac) b - φ (Q r_abc) b = transfer φ r₀ i a b U S₁ := by
    rw [← hT_abc.2.2.1]
    exact hstep_Qb r_abc r_bac hT_abc.1 hT_abc.2.2.2.2.1
  have hp1_2 : φ (Q r_bac) b = φ (Q r_bca) b := by
    have ⟨hl, _, _⟩ := hφ.adjacentSwap (P := Q r_bac) (Q := Q r_bca) (i := i) (a := a) (b := c)
      (fun j hj => by simp [Q, hj]) (by simpa [Q] using hT_bac.2.1)
      (by simp only [Q, Function.update_self]; exact hT_bac.2.2.2.2.2.symm)
    exact hl b hab.symm hbc
  have hp1_3 : φ (Q r_bca) b - φ (Q r_cba) b = transfer φ r₀ i b c U S₂ := by
    have ht := hstep_Q r_bca r_cba b c hT_bca.1 hT_bca.2.2.2.2.1
    rwa [hT_bca.2.2.1, hQ_S₂ r_bca] at ht
  have hp2_1 : φ (Q r_abc) b - φ (Q r_acb) b = transfer φ r₀ i b c (insert a U) S₂ := by
    have ht := hstep_Q r_abc r_acb b c hT_abc.2.1 hT_abc.2.2.2.2.2
    rwa [hT_abc.2.2.2.1, hQ_S₂ r_abc] at ht
  have hp2_2 : φ (Q r_acb) b = φ (Q r_cab) b := by
    have ⟨hl, _, _⟩ := hφ.adjacentSwap (P := Q r_acb) (Q := Q r_cab) (i := i) (a := a) (b := c)
      (fun j hj => by simp [Q, hj]) (by simpa [Q] using hT_acb.1)
      (by simp only [Q, Function.update_self]; exact hT_acb.2.2.2.2.1.symm)
    exact hl b hab.symm hbc
  have hp2_3 : φ (Q r_cba) b - φ (Q r_cab) b = transfer φ r₀ i a b (insert c U) S₁ := by
    rw [← hT_cab.2.2.2.1]
    exact hstep_Qb r_cab r_cba hT_cab.2.1 hT_cab.2.2.2.2.2
  linarith

omit [Fintype V] in
/-- Additive separability of `transfer` in `U` and `S`: `t_i(a, b; U, S) - t_i(a, b; ∅, S)` is
independent of `S ⊆ V \ {i}`. -/
private theorem transfer_sub_empty_indep [Finite V] (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {i : V} {a b : A} (hab : a ≠ b) {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U)
    {S S' : Finset V} (hiS : i ∉ S) (hiS' : i ∉ S') :
    transfer φ r₀ i a b U S - transfer φ r₀ i a b ∅ S =
      transfer φ r₀ i a b U S' - transfer φ r₀ i a b ∅ S' := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    have has : a ∉ s := fun h => haU (Finset.mem_insert_of_mem h)
    have hbs : b ∉ s := fun h => hbU (Finset.mem_insert_of_mem h)
    have hac : a ≠ c := fun h => haU (h ▸ Finset.mem_insert_self c s)
    have hbc : b ≠ c := fun h => hbU (h ▸ Finset.mem_insert_self c s)
    have h1 := transfer_insert_diff_eq hφ r₀ hab hac hbc has hbs hc hiS (Finset.notMem_empty i)
    have h2 := transfer_insert_diff_eq hφ r₀ hab hac hbc has hbs hc hiS' (Finset.notMem_empty i)
    have hih := ih has hbs
    linarith

/-- The family of subsets of `V \ {i}`. -/
private def othersPowerset (i : V) : Finset (Finset V) :=
  (Finset.univ.erase i).powerset

private theorem othersPowerset_nonempty (i : V) : (othersPowerset i).Nonempty :=
  ⟨∅, Finset.mem_powerset.2 (Finset.empty_subset _)⟩

private theorem mem_othersPowerset {i : V} {S : Finset V} :
    S ∈ othersPowerset i ↔ i ∉ S := by
  simp [othersPowerset, Finset.subset_iff]

/-- The minimum over `S ⊆ V \ {i}` of `transfer φ r₀ i a b ∅ S`. -/
private noncomputable def minTransfer (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (i : V) (a b : A) : ℝ :=
  (othersPowerset i).inf' (othersPowerset_nonempty i) fun S => transfer φ r₀ i a b ∅ S

private theorem minTransfer_le (r₀ : Ranking A) (i : V) (a b : A) {S : Finset V} (hiS : i ∉ S) :
    minTransfer φ r₀ i a b ≤ transfer φ r₀ i a b ∅ S :=
  Finset.inf'_le _ (mem_othersPowerset.2 hiS)

private theorem exists_eq_minTransfer (r₀ : Ranking A) (i : V) (a b : A) :
    ∃ S : Finset V, i ∉ S ∧ transfer φ r₀ i a b ∅ S = minTransfer φ r₀ i a b := by
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_inf' (othersPowerset_nonempty i)
    fun S => transfer φ r₀ i a b ∅ S
  exact ⟨S, mem_othersPowerset.1 hS, hEq.symm⟩

private theorem minTransfer_symm (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) {a b : A} (hab : a ≠ b) :
    minTransfer φ r₀ i b a = minTransfer φ r₀ i a b := by
  have hle : ∀ x y : A, x ≠ y → minTransfer φ r₀ i y x ≤ minTransfer φ r₀ i x y := by
    intro x y hxy
    obtain ⟨S, hiS, hEq⟩ := exists_eq_minTransfer (φ := φ) r₀ i x y
    rw [← hEq, ← transfer_symm hφ r₀ hxy (Finset.notMem_empty x) (Finset.notMem_empty y) hiS]
    exact minTransfer_le r₀ i y x (by simp)
  exact le_antisymm (hle a b hab) (hle b a hab.symm)

/-- The canonical pairwise profile putting `{a, b}` at the top of every voter's ranking, with
`a ≻ b` for voters in `T` and `b ≻ a` for voters outside `T`. -/
private def pairProf (r₀ : Ranking A) (a b : A) (T : Finset V) : Profile V A :=
  fun k => if k ∈ T then (r₀.toTop b).toTop a else (r₀.toTop a).toTop b

omit [Fintype A] [DecidableEq A] in
private theorem pairProf_swap_compl (r₀ : Ranking A) (a b : A) (T : Finset V) :
    pairProf r₀ b a (Finset.univ \ T) = pairProf r₀ a b T := funext fun k => by
  by_cases hk : k ∈ T <;> simp [pairProf, hk]

omit [Fintype A] [DecidableEq A] [Fintype V] in
private theorem canonProf_empty_eq_pairProf (r₀ : Ranking A) (i : V) (a b : A)
    {T : Finset V} (hiT : i ∉ T) :
    canonProf r₀ i a b ∅ T = pairProf r₀ a b (insert i T) := funext fun k => by
  have hbase : canonRank r₀ a b ∅ = (r₀.toTop b).toTop a := by
    ext x y
    simp [canonRank, Ranking.toTopSet_prefers_iff]
  by_cases hki : k = i
  · subst hki; simp [canonProf, pairProf, hbase]
  · by_cases hkT : k ∈ T <;> simp [canonProf, pairProf, hki, hkT]

omit [Fintype V] in
private theorem pairProf_step_eq (r₀ : Ranking A) {i : V} {a b : A} (hab : a ≠ b)
    {T : Finset V} (hiT : i ∉ T) :
    φ (pairProf r₀ a b (insert i T)) a - φ (pairProf r₀ a b T) a =
      transfer φ r₀ i a b ∅ T := by
  have h1 := canonProf_empty_eq_pairProf r₀ i a b hiT
  have h2 : Function.update (canonProf r₀ i a b ∅ T) i
      ((canonProf r₀ i a b ∅ T i).relabel (Equiv.swap a b)) = pairProf r₀ a b T :=
    funext fun k => by
    rw [h1]
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, pairProf, Finset.mem_insert_self, ite_true, hiT, ite_false]
      exact Ranking.relabel_swap_toTop_toTop r₀ hab
    · simp only [Function.update_of_ne hki, pairProf, Finset.mem_insert, hki, false_or]
  unfold transfer
  dsimp only
  rw [h2, h1]

/-- The pairwise potential `g_{a, b}(T)` on subsets `T ⊆ V` of voters preferring `a` to `b`. -/
private noncomputable def pairMass (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (a b : A) (T : Finset V) : ℝ :=
  φ (pairProf r₀ a b T) a - φ (pairProf r₀ a b ∅) a - ∑ k ∈ T, minTransfer φ r₀ k a b

private theorem pairMass_empty (r₀ : Ranking A) (a b : A) :
    pairMass φ r₀ a b ∅ = 0 := by
  simp [pairMass]

private theorem pairMass_insert (r₀ : Ranking A) {i : V} {a b : A} (hab : a ≠ b)
    {T : Finset V} (hiT : i ∉ T) :
    pairMass φ r₀ a b (insert i T) - pairMass φ r₀ a b T =
      transfer φ r₀ i a b ∅ T - minTransfer φ r₀ i a b := by
  unfold pairMass
  rw [Finset.sum_insert hiT]
  linarith [pairProf_step_eq (φ := φ) r₀ hab hiT]

private theorem pairMass_insert_nonneg (r₀ : Ranking A) {i : V} {a b : A} (hab : a ≠ b)
    {T : Finset V} (hiT : i ∉ T) :
    0 ≤ pairMass φ r₀ a b (insert i T) - pairMass φ r₀ a b T := by
  rw [pairMass_insert r₀ hab hiT, sub_nonneg]
  exact minTransfer_le r₀ i a b hiT

private theorem pairMass_nonneg (r₀ : Ranking A) {a b : A} (hab : a ≠ b) (T : Finset V) :
    0 ≤ pairMass φ r₀ a b T := by
  induction T using Finset.induction_on with
  | empty => simp [pairMass]
  | insert i s hi ih =>
    have := pairMass_insert_nonneg (φ := φ) r₀ hab hi
    linarith

private theorem pairMass_add_compl (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {a b : A} (hab : a ≠ b) (T : Finset V) :
    pairMass φ r₀ a b T + pairMass φ r₀ b a (Finset.univ \ T) =
      pairMass φ r₀ a b Finset.univ := by
  have hsum_const : ∀ S : Finset V,
      φ (pairProf r₀ a b S) a + φ (pairProf r₀ a b S) b =
        φ (pairProf r₀ a b ∅) a + φ (pairProf r₀ a b ∅) b := by
    intro S
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      have h1 := canonProf_empty_eq_pairProf r₀ i a b hi
      have hadj : (pairProf r₀ a b (insert i s) i).Adjacent a b := by
        rw [← h1]
        simpa [canonProf] using
          canonRank_adjacent r₀ hab (Finset.notMem_empty a) (Finset.notMem_empty b)
      have hsw : pairProf r₀ a b s i =
          (pairProf r₀ a b (insert i s) i).relabel (Equiv.swap a b) := by
        simp only [pairProf, hi, ite_false, Finset.mem_insert_self, ite_true]
        exact (Ranking.relabel_swap_toTop_toTop r₀ hab).symm
      have ⟨_, _, hsum⟩ := hφ.adjacentSwap (P := pairProf r₀ a b (insert i s))
        (Q := pairProf r₀ a b s) (i := i) (a := a) (b := b)
        (fun j hj => by simp [pairProf, hj]) hadj hsw
      linarith
  have hcompl_eq : φ (pairProf r₀ b a (Finset.univ \ T)) b = φ (pairProf r₀ a b T) b := by
    rw [pairProf_swap_compl]
  have hba0 : φ (pairProf r₀ b a ∅) b = φ (pairProf r₀ a b Finset.univ) b := by
    have : (Finset.univ : Finset V) \ Finset.univ = ∅ := Finset.sdiff_self _
    rw [← this, pairProf_swap_compl]
  have hsum_m : ∑ k ∈ T, minTransfer φ r₀ k a b +
      ∑ k ∈ Finset.univ \ T, minTransfer φ r₀ k b a =
      ∑ k ∈ Finset.univ, minTransfer φ r₀ k a b := by
    have hsym : ∑ k ∈ Finset.univ \ T, minTransfer φ r₀ k b a =
        ∑ k ∈ Finset.univ \ T, minTransfer φ r₀ k a b :=
      Finset.sum_congr rfl fun k _ => minTransfer_symm hφ r₀ k hab
    rw [hsym, add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
  have hT := hsum_const T
  have hU := hsum_const Finset.univ
  unfold pairMass
  linarith

private theorem pairMass_univ_symm (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {a b : A} (hab : a ≠ b) :
    pairMass φ r₀ b a Finset.univ = pairMass φ r₀ a b Finset.univ := by
  have h := pairMass_add_compl hφ r₀ hab ∅
  simp only [pairMass_empty, zero_add, Finset.sdiff_empty] at h
  exact h

/-- The duple component of `φ` for an ordered pair `(a, b)` with `a ≠ b`. When its total weight
`M = pairMass φ r₀ a b univ` is `0`, falls back to the point-mass rule `pure a`. -/
private noncomputable def dupleComp (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (hφ : φ.IsSDStrategyProof) (a b : A) (hab : a ≠ b) : RandomSocialChoiceFunction V A :=
  fun P =>
    let M := pairMass φ r₀ a b Finset.univ
    if hM : M = 0 then Lottery.pure a
    else
      { prob := fun x =>
          if x = a then pairMass φ r₀ a b (prefSet P a b) / M
          else if x = b then pairMass φ r₀ b a (prefSet P b a) / M
          else 0
        nonneg := fun x => by
          have hMpos : 0 < M := lt_of_le_of_ne (pairMass_nonneg r₀ hab Finset.univ) (Ne.symm hM)
          split_ifs
          · exact div_nonneg (pairMass_nonneg r₀ hab _) hMpos.le
          · exact div_nonneg (pairMass_nonneg r₀ hab.symm _) hMpos.le
          · exact le_rfl
        sum_eq_one := by
          have hcompl : prefSet P b a = Finset.univ \ prefSet P a b := by
            ext k
            simp only [mem_prefSet, Finset.mem_sdiff, Finset.mem_univ, true_and]
            exact ((P k).not_prefers_iff hab).symm
          let f : A → ℝ := fun x =>
            if x = a then pairMass φ r₀ a b (prefSet P a b) / M
            else if x = b then pairMass φ r₀ b a (prefSet P b a) / M else 0
          change ∑ x : A, f x = 1
          rw [Fintype.sum_eq_add a b hab fun x hx => by simp [f, hx.1, hx.2]]
          simp only [f, ite_true, hab.symm, ite_false, hcompl, ← add_div,
            pairMass_add_compl hφ r₀ hab]
          exact div_self hM }

private theorem isDuple_dupleComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {a b : A} (hab : a ≠ b) :
    (dupleComp φ r₀ hφ a b hab).IsDuple := by
  refine ⟨a, b, fun P x hxa hxb => ?_⟩
  unfold dupleComp
  dsimp only
  split_ifs <;> simp [hxa, hxb]

private theorem isSDStrategyProof_dupleComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {a b : A} (hab : a ≠ b) :
    (dupleComp φ r₀ hφ a b hab).IsSDStrategyProof := by
  rw [isSDStrategyProof_iff_adjacentSwap]
  intro P Q i c d hPQ hadj hswap
  unfold dupleComp
  dsimp only
  split_ifs with hM
  · exact ⟨fun _ _ _ => rfl, le_rfl⟩
  · have hMpos : 0 < pairMass φ r₀ a b Finset.univ :=
      lt_of_le_of_ne (pairMass_nonneg r₀ hab Finset.univ) (Ne.symm hM)
    by_cases hcd : ({c, d} : Set A) = {a, b}
    · have hcd_ne : c ≠ d := (P i).ne_of_prefers hadj.1
      have hc_mem : c ∈ ({a, b} : Set A) := hcd ▸ Set.mem_insert c _
      have hd_mem : d ∈ ({a, b} : Set A) := hcd ▸ Set.mem_insert_of_mem c rfl
      have hloc : ∀ x, x ≠ c → x ≠ d →
          (if x = a then pairMass φ r₀ a b (prefSet P a b) / pairMass φ r₀ a b Finset.univ
            else if x = b then pairMass φ r₀ b a (prefSet P b a) / pairMass φ r₀ a b Finset.univ
            else 0) =
          (if x = a then pairMass φ r₀ a b (prefSet Q a b) / pairMass φ r₀ a b Finset.univ
            else if x = b then pairMass φ r₀ b a (prefSet Q b a) / pairMass φ r₀ a b Finset.univ
            else 0) := fun x hxc hxd => by
        have hxa : x ≠ a := fun h => by
          subst h
          exact (hcd.symm ▸ Set.mem_insert x _ : x ∈ ({c, d} : Set A)).elim hxc hxd
        have hxb : x ≠ b := fun h => by
          subst h
          exact (hcd.symm ▸ Set.mem_insert_of_mem a rfl : x ∈ ({c, d} : Set A)).elim hxc hxd
        simp [hxa, hxb]
      refine ⟨hloc, ?_⟩
      have hPQ_cd : prefSet P c d = insert i ((prefSet P c d).erase i) ∧
          prefSet Q c d = (prefSet P c d).erase i := by
        refine ⟨?_, ?_⟩
        · ext k
          simp only [mem_prefSet, Finset.mem_insert, Finset.mem_erase]
          by_cases hki : k = i
          · subst hki; exact iff_of_true hadj.1 (Or.inl rfl)
          · simp [hki]
        · ext k
          simp only [mem_prefSet, Finset.mem_erase]
          by_cases hki : k = i
          · subst hki
            simp only [ne_eq, not_true_eq_false, false_and, hswap,
              Ranking.adjacent_relabel_swap_prefers hadj, true_and, ite_true]
          · simp [hki, hPQ k hki]
      rcases hc_mem with rfl | rfl <;> rcases hd_mem with rfl | rfl
      · exact (hcd_ne rfl).elim
      · change (if c = c then _ else _) ≤ (if c = c then _ else _)
        simp only [ite_true]
        rw [hPQ_cd.1, hPQ_cd.2]
        have hle := pairMass_insert_nonneg (φ := φ) r₀ hab (T := (prefSet P c d).erase i)
          (Finset.notMem_erase i _)
        exact div_le_div_of_nonneg_right (by linarith) hMpos.le
      · change (if c = d then _ else if c = c then _ else _) ≤
            (if c = d then _ else if c = c then _ else _)
        simp only [hab.symm, ite_false, ite_true]
        rw [hPQ_cd.1, hPQ_cd.2]
        have hle := pairMass_insert_nonneg (φ := φ) r₀ hab.symm (T := (prefSet P c d).erase i)
          (Finset.notMem_erase i _)
        exact div_le_div_of_nonneg_right (by linarith) hMpos.le
      · exact (hcd_ne rfl).elim
    · have hnot_ab : ¬ (a = c ∧ b = d) ∧ ¬ (a = d ∧ b = c) := by
        constructor <;> rintro ⟨rfl, rfl⟩
        · exact hcd rfl
        · exact hcd (Set.pair_comm b a)
      have hfa : prefSet P a b = prefSet Q a b := by
        ext k
        simp only [mem_prefSet]
        by_cases hki : k = i
        · subst hki
          rw [hswap, Ranking.adjacent_relabel_swap_prefers hadj]
          simp [hnot_ab.1, hnot_ab.2]
        · rw [hPQ k hki]
      have hfb : prefSet P b a = prefSet Q b a := by
        ext k
        simp only [mem_prefSet]
        by_cases hki : k = i
        · subst hki
          rw [hswap, Ranking.adjacent_relabel_swap_prefers hadj]
          have h1 : ¬ (b = c ∧ a = d) := fun ⟨h1, h2⟩ => hnot_ab.2 ⟨h2, h1⟩
          have h2 : ¬ (b = d ∧ a = c) := fun ⟨h1, h2⟩ => hnot_ab.1 ⟨h2, h1⟩
          simp [h1, h2]
        · rw [hPQ k hki]
      refine ⟨fun x _ _ => ?_, ?_⟩
      · change (if x = a then _ else if x = b then _ else _) =
            (if x = a then _ else if x = b then _ else _)
        rw [hfa, hfb]
      · change (if c = a then _ else if c = b then _ else _) ≤
            (if c = a then _ else if c = b then _ else _)
        rw [hfa, hfb]

/-- The total unnormalized duple sum `D(P)(x) = ∑_{y ≠ x} g_{x, y}({k | x ≻_k y})`. -/
private noncomputable def dupleSum (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (P : Profile V A) (x : A) : ℝ :=
  ∑ y ∈ Finset.univ.erase x, pairMass φ r₀ x y (prefSet P x y)

private theorem pairMass_eq_zero_of_univ (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {a b : A} (hab : a ≠ b) (hM : pairMass φ r₀ a b Finset.univ = 0) (T : Finset V) :
    pairMass φ r₀ a b T = 0 := by
  have h := pairMass_add_compl hφ r₀ hab T
  have hnn1 := pairMass_nonneg (φ := φ) r₀ hab T
  have hnn2 := pairMass_nonneg (φ := φ) r₀ hab.symm (Finset.univ \ T)
  linarith

private theorem dupleSum_eq_sum_dupleComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (P : Profile V A) (x : A) :
    dupleSum φ r₀ P x =
      ∑ p : {p : A × A // p.fst ≠ p.snd},
        (pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2) *
          dupleComp φ r₀ hφ p.val.fst p.val.snd p.property P x := by
  have hterm (p : {p : A × A // p.fst ≠ p.snd}) :
      (pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2) *
        dupleComp φ r₀ hφ p.val.fst p.val.snd p.property P x =
      (if x = p.val.fst then pairMass φ r₀ p.val.fst p.val.snd (prefSet P p.val.fst p.val.snd) / 2
        else 0) +
      (if x = p.val.snd then pairMass φ r₀ p.val.snd p.val.fst (prefSet P p.val.snd p.val.fst) / 2
        else 0) := by
    unfold dupleComp
    dsimp only
    by_cases hM : pairMass φ r₀ p.val.fst p.val.snd Finset.univ = 0
    · simp only [hM, dite_true, zero_div, zero_mul]
      have h01 := pairMass_eq_zero_of_univ hφ r₀ p.property hM (prefSet P p.val.fst p.val.snd)
      have hM' : pairMass φ r₀ p.val.snd p.val.fst Finset.univ = 0 := by
        rw [pairMass_univ_symm hφ r₀ p.property, hM]
      have h02 := pairMass_eq_zero_of_univ hφ r₀ p.property.symm hM'
        (prefSet P p.val.snd p.val.fst)
      simp [h01, h02]
    · simp only [hM, dite_false]
      rcases eq_or_ne x p.val.fst with rfl | h1
      · simp only [ite_true, p.property, ite_false, add_zero]
        field_simp [hM]
      · rcases eq_or_ne x p.val.snd with rfl | h2
        · simp only [h1, ite_false, ite_true, zero_add]
          field_simp [hM]
        · simp [h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : ∑ p : {p : A × A // p.fst ≠ p.snd},
      (if x = p.val.fst then pairMass φ r₀ p.val.fst p.val.snd (prefSet P p.val.fst p.val.snd) / 2
      else 0) = dupleSum φ r₀ P x / 2 := by
    rw [dupleSum, Finset.sum_div, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun p => p.val.snd) ?_ ?_ ?_ ?_
    · intro p hp
      have hx : x = p.val.fst := (Finset.mem_filter.1 hp).2
      exact Finset.mem_erase.2 ⟨(hx ▸ p.property).symm, Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1' : x = p₁.val.fst := (Finset.mem_filter.1 hp₁).2
      have h2' : x = p₂.val.fst := (Finset.mem_filter.1 hp₂).2
      exact Subtype.ext (Prod.ext (h1'.symm.trans h2') heq)
    · intro y hy
      have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
      exact ⟨⟨(x, y), hyx.symm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      have hx : x = p.val.fst := (Finset.mem_filter.1 hp).2
      subst hx
      rfl
  have h2 : ∑ p : {p : A × A // p.fst ≠ p.snd},
      (if x = p.val.snd then pairMass φ r₀ p.val.snd p.val.fst (prefSet P p.val.snd p.val.fst) / 2
      else 0) = dupleSum φ r₀ P x / 2 := by
    let sw : {p : A × A // p.fst ≠ p.snd} ≃ {p : A × A // p.fst ≠ p.snd} :=
      { toFun := fun p => ⟨(p.val.snd, p.val.fst), p.property.symm⟩
        invFun := fun p => ⟨(p.val.snd, p.val.fst), p.property.symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    simpa only [sw, Equiv.coe_fn_mk] using (Equiv.sum_comp sw
      (fun p : {p : A × A // p.fst ≠ p.snd} =>
        if x = p.val.fst then pairMass φ r₀ p.val.fst p.val.snd (prefSet P p.val.fst p.val.snd) / 2
        else 0)).trans h1
  rw [h1, h2]
  ring

private theorem dupleSum_adjacentSwap (r₀ : Ranking A) {P Q : Profile V A} {i : V} {a b : A}
    (hPQ : ∀ j, j ≠ i → P j = Q j) (hadj : (P i).Adjacent a b)
    (hswap : Q i = (P i).relabel (Equiv.swap a b)) :
    (∀ x, x ≠ a → x ≠ b → dupleSum φ r₀ P x = dupleSum φ r₀ Q x) ∧
      dupleSum φ r₀ P a - dupleSum φ r₀ Q a =
        transfer φ r₀ i a b ∅ ((prefSet P a b).erase i) - minTransfer φ r₀ i a b := by
  have hab : a ≠ b := (P i).ne_of_prefers hadj.1
  have hterm_eq (x y : A) (hnot : ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a)) :
      prefSet P x y = prefSet Q x y := by
    ext k
    simp only [mem_prefSet]
    by_cases hki : k = i
    · subst hki
      rw [hswap, Ranking.adjacent_relabel_swap_prefers hadj]
      simp [hnot.1, hnot.2]
    · rw [hPQ k hki]
  refine ⟨fun x hxa hxb => Finset.sum_congr rfl fun y _ => by
      rw [hterm_eq x y ⟨fun h => hxa h.1, fun h => hxb h.1⟩], ?_⟩
  unfold dupleSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ y ∈ (Finset.univ.erase a).erase b, pairMass φ r₀ a y (prefSet P a y) =
      ∑ y ∈ (Finset.univ.erase a).erase b, pairMass φ r₀ a y (prefSet Q a y) :=
    Finset.sum_congr rfl fun y hy => by
      have hyb : y ≠ b := (Finset.mem_erase.1 hy).1
      rw [hterm_eq a y ⟨fun h => hyb h.2, fun h => hab h.1⟩]
  rw [hrest]
  set S := (prefSet P a b).erase i
  have hP_f : prefSet P a b = insert i S := by
    ext k
    simp only [mem_prefSet, Finset.mem_insert, S, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki; exact iff_of_true hadj.1 (Or.inl rfl)
    · simp [hki]
  have hQ_f : prefSet Q a b = S := by
    ext k
    simp only [mem_prefSet, S, Finset.mem_erase]
    by_cases hki : k = i
    · subst hki
      simp only [ne_eq, not_true_eq_false, false_and, hswap,
        Ranking.adjacent_relabel_swap_prefers hadj, true_and, ite_true]
    · simp [hki, hPQ k hki]
  rw [hP_f, hQ_f]
  linarith [pairMass_insert (φ := φ) r₀ hab (T := S) (Finset.notMem_erase i _)]

private theorem dupleSum_of_isBottom (r₀ : Ranking A) {P : Profile V A} {x : A}
    (hx : ∀ k, (P k).IsBottom x) : dupleSum φ r₀ P x = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  have hyx : y ≠ x := (Finset.mem_erase.1 hy).1
  have hempty : prefSet P x y = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    exact fun k hk => (P k).asymm (hx k y hyx) ((mem_prefSet P).1 hk)
  rw [hempty, pairMass_empty]

private theorem sum_dupleSum (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A) (P : Profile V A) :
    ∑ x : A, dupleSum φ r₀ P x =
      ∑ p : {p : A × A // p.fst ≠ p.snd}, pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2 := by
  simp_rw [dupleSum_eq_sum_dupleComp hφ r₀ P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.mul_sum, (dupleComp φ r₀ hφ p.val.fst p.val.snd p.property P).sum_eq_one, mul_one]

/-- The remainder `ρ(P)(x) = φ(P)(x) - D(P)(x)` after subtracting all pairwise duple parts. -/
private noncomputable def rem (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (P : Profile V A) (x : A) : ℝ :=
  φ P x - dupleSum φ r₀ P x

/-- The unilateral adjacent-swap transfer `α_i(a, b; U)` of `rem`, independent of other voters. -/
private noncomputable def unilatTransfer (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (i : V) (a b : A) (U : Finset A) : ℝ :=
  transfer φ r₀ i a b U ∅ - transfer φ r₀ i a b ∅ ∅ + minTransfer φ r₀ i a b

private theorem unilatTransfer_nonneg (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) {a b : A} (hab : a ≠ b) {U : Finset A} (haU : a ∉ U) (hbU : b ∉ U) :
    0 ≤ unilatTransfer φ r₀ i a b U := by
  obtain ⟨S₀, hiS₀, hEq⟩ := exists_eq_minTransfer (φ := φ) r₀ i a b
  have hsep := transfer_sub_empty_indep hφ r₀ hab haU hbU (Finset.notMem_empty i) hiS₀
  have hnn := transfer_nonneg hφ r₀ i hab haU hbU S₀
  unfold unilatTransfer
  linarith

private theorem rem_adjacentSwap (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    {P Q : Profile V A} {i : V} {a b : A} (hPQ : ∀ j, j ≠ i → P j = Q j)
    (hadj : (P i).Adjacent a b) (hswap : Q i = (P i).relabel (Equiv.swap a b)) :
    (∀ x, x ≠ a → x ≠ b → rem φ r₀ P x = rem φ r₀ Q x) ∧
      rem φ r₀ P a - rem φ r₀ Q a = unilatTransfer φ r₀ i a b ((P i).aboveSet a) ∧
      rem φ r₀ Q b - rem φ r₀ P b = unilatTransfer φ r₀ i a b ((P i).aboveSet a) := by
  have hab : a ≠ b := (P i).ne_of_prefers hadj.1
  have hQeq : Q = Function.update P i ((P i).relabel (Equiv.swap a b)) := funext fun j => by
    by_cases hji : j = i
    · subst hji; simp [hswap]
    · simp [hPQ j hji, hji]
  have ⟨hφ_loc, _, _⟩ := hφ.adjacentSwap hPQ hadj hswap
  have ⟨hD_loc, hD_diff⟩ := dupleSum_adjacentSwap (φ := φ) r₀ hPQ hadj hswap
  have hφ_diff := swap_eq_transfer hφ r₀ hadj
  rw [← hQeq] at hφ_diff
  set U := (P i).aboveSet a
  set S := (prefSet P a b).erase i
  have haU : a ∉ U := fun h => (P i).irrefl a ((P i).mem_aboveSet.1 h)
  have hbU : b ∉ U := fun h => (P i).asymm hadj.1 ((P i).mem_aboveSet.1 h)
  have hiS : i ∉ S := Finset.notMem_erase i _
  have hsep := transfer_sub_empty_indep hφ r₀ hab haU hbU hiS (Finset.notMem_empty i)
  have hrem_loc : ∀ x, x ≠ a → x ≠ b → rem φ r₀ P x = rem φ r₀ Q x := fun x hxa hxb => by
    simp only [rem, hφ_loc x hxa hxb, hD_loc x hxa hxb]
  have hrem_a : rem φ r₀ P a - rem φ r₀ Q a = unilatTransfer φ r₀ i a b U := by
    unfold rem unilatTransfer
    linarith
  have hsum_rem : ∑ x : A, rem φ r₀ P x = ∑ x : A, rem φ r₀ Q x := by
    simp only [rem, Finset.sum_sub_distrib, (φ _).sum_eq_one, sum_dupleSum hφ r₀]
  have hrem_ab : rem φ r₀ P a + rem φ r₀ P b = rem φ r₀ Q a + rem φ r₀ Q b := by
    have htot : ∑ x : A, (rem φ r₀ P x - rem φ r₀ Q x) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_rem, sub_self]
    rw [Fintype.sum_eq_add a b hab fun x hx => by rw [hrem_loc x hx.1 hx.2, sub_self]] at htot
    linarith
  exact ⟨hrem_loc, hrem_a, by linarith⟩

/-- Any single-voter change in `rem` does not depend on the other voters' rankings. -/
private theorem rem_single_diff_indep (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (P Q : Profile V A) (i : V) (r s : Ranking A) (x : A) :
    rem φ r₀ (Function.update P i r) x - rem φ r₀ (Function.update P i s) x =
      rem φ r₀ (Function.update Q i r) x - rem φ r₀ (Function.update Q i s) x := by
  refine Ranking.induction_adjacent_swap
    (P := fun r' => rem φ r₀ (Function.update P i r') x - rem φ r₀ (Function.update P i s) x =
      rem φ r₀ (Function.update Q i r') x - rem φ r₀ (Function.update Q i s) x)
    s (by simp only [sub_self]) (fun r' a b hadj _ ih => ?_) r
  have hP := rem_adjacentSwap hφ r₀ (P := Function.update P i r')
    (Q := Function.update P i (r'.relabel (Equiv.swap a b))) (i := i) (a := a) (b := b)
    (fun j hj => by simp [hj]) (by simpa using hadj) (by simp)
  have hQ := rem_adjacentSwap hφ r₀ (P := Function.update Q i r')
    (Q := Function.update Q i (r'.relabel (Equiv.swap a b))) (i := i) (a := a) (b := b)
    (fun j hj => by simp [hj]) (by simpa using hadj) (by simp)
  simp only [Function.update_self] at hP hQ
  have hstep : rem φ r₀ (Function.update P i r') x -
        rem φ r₀ (Function.update P i (r'.relabel (Equiv.swap a b))) x =
      rem φ r₀ (Function.update Q i r') x -
        rem φ r₀ (Function.update Q i (r'.relabel (Equiv.swap a b))) x := by
    by_cases hxa : x = a
    · subst hxa; rw [hP.2.1, hQ.2.1]
    · by_cases hxb : x = b
      · subst hxb; linarith [hP.2.2, hQ.2.2]
      · rw [hP.1 x hxa hxb, hQ.1 x hxa hxb, sub_self, sub_self]
  linarith

/-- Additive separability of `rem`: `rem(P)(x) = rem(P₀)(x) + ∑_i ũ_i(P i)(x)`. -/
private theorem rem_eq_sum_unilat (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (P : Profile V A) (x : A) :
    rem φ r₀ P x = rem φ r₀ (fun _ => r₀) x +
      ∑ i : V, (rem φ r₀ (Function.update (fun _ => r₀) i (P i)) x - rem φ r₀ (fun _ => r₀) x) := by
  let P₀ : Profile V A := fun _ => r₀
  have hS : ∀ S : Finset V,
      rem φ r₀ (fun k => if k ∈ S then P k else P₀ k) x =
        rem φ r₀ P₀ x + ∑ i ∈ S, (rem φ r₀ (Function.update P₀ i (P i)) x - rem φ r₀ P₀ x) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      let Rs : Profile V A := fun k => if k ∈ s then P k else P₀ k
      have hupd : (fun k => if k ∈ insert i s then P k else P₀ k) =
          Function.update Rs i (P i) := ite_mem_insert_eq_update P P₀ i s
      have hRs_eq : Function.update Rs i r₀ = Rs := funext fun k => by
        by_cases hki : k = i
        · subst hki; simp [Rs, hi, P₀]
        · simp [hki]
      have hP₀_eq : Function.update P₀ i r₀ = P₀ := funext fun k => by
        by_cases hki : k = i
        · subst hki; simp [P₀]
        · simp [hki]
      have hdiff := rem_single_diff_indep hφ r₀ Rs P₀ i (P i) r₀ x
      rw [hRs_eq, hP₀_eq] at hdiff
      rw [hupd, Finset.sum_insert hi]
      linarith
  simpa using hS Finset.univ

/-- Shifted unnormalized unilateral component `u_i(r)(x)`. -/
private noncomputable def unilatMass (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (i : V) (r : Ranking A) (x : A) : ℝ :=
  rem φ r₀ (Function.update (fun _ => r₀) i r) x -
    rem φ r₀ (Function.update (fun _ => r₀) i (r₀.toBottom x)) x

private theorem unilatMass_of_isBottom (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) {r : Ranking A} {x : A} (hx : r.IsBottom x) :
    unilatMass φ r₀ i r x = 0 := by
  unfold unilatMass
  suffices rem φ r₀ (Function.update (fun _ => r₀) i r) x =
      rem φ r₀ (Function.update (fun _ => r₀) i (r₀.toBottom x)) x by linarith
  have hmain : ∀ r' : Ranking A, r'.IsBottom x →
      rem φ r₀ (Function.update (fun _ => r₀) i r') x =
        rem φ r₀ (Function.update (fun _ => r₀) i (r₀.toBottom x)) x := by
    refine Ranking.induction_adjacent_swap (r₀.toBottom x) (fun _ => rfl)
      fun r' a b hadj hinv ih hbot => ?_
    have hxa : x ≠ a := fun h => by
      subst h
      exact r'.asymm (hbot b (r'.ne_of_prefers hadj.1).symm) hadj.1
    have hxb : x ≠ b := fun h => by
      subst h
      exact (r₀.toBottom x).asymm (r₀.isBottom_toBottom x a (r'.ne_of_prefers hadj.1)) hinv
    have hstep := rem_adjacentSwap hφ r₀ (P := Function.update (fun _ => r₀) i r')
      (Q := Function.update (fun _ => r₀) i (r'.relabel (Equiv.swap a b))) (i := i)
      (a := a) (b := b) (fun j hj => by simp [hj]) (by simpa using hadj) (by simp)
    have hbot' : (r'.relabel (Equiv.swap a b)).IsBottom x := fun y hy => by
      rw [Ranking.adjacent_relabel_swap_prefers hadj]
      have h1 : ¬ (y = a ∧ x = b) := fun h => hxb h.2
      have h2 : ¬ (y = b ∧ x = a) := fun h => hxa h.2
      simp only [h1, h2, ite_false]
      exact hbot y hy
    exact (hstep.1 x hxa hxb).trans (ih hbot')
  exact hmain r hx

private theorem unilatMass_nonneg (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) (r : Ranking A) (x : A) :
    0 ≤ unilatMass φ r₀ i r x := by
  have hbot : unilatMass φ r₀ i (r.toBottom x) x = 0 :=
    unilatMass_of_isBottom hφ r₀ i (r.isBottom_toBottom x)
  suffices unilatMass φ r₀ i (r.toBottom x) x ≤ unilatMass φ r₀ i r x by linarith
  have hmain : ∀ r' : Ranking A,
      (∀ y z, y ≠ x → z ≠ x → (r'.Prefers y z ↔ (r.toBottom x).Prefers y z)) →
      unilatMass φ r₀ i (r.toBottom x) x ≤ unilatMass φ r₀ i r' x := by
    refine Ranking.induction_adjacent_swap (r.toBottom x) (fun _ => le_rfl)
      fun r' a b hadj hinv ih hagree => ?_
    have hax : a = x := by
      by_contra hax
      rcases eq_or_ne b x with rfl | hbx
      · exact (r.toBottom b).asymm (r.isBottom_toBottom b a hax) hinv
      · exact (r.toBottom x).asymm ((hagree a b hax hbx).1 hadj.1) hinv
    rcases hax with rfl
    have hstep := rem_adjacentSwap hφ r₀ (P := Function.update (fun _ => r₀) i r')
      (Q := Function.update (fun _ => r₀) i (r'.relabel (Equiv.swap a b))) (i := i)
      (a := a) (b := b) (fun j hj => by simp [hj]) (by simpa using hadj) (by simp)
    simp only [Function.update_self] at hstep
    have hnn := unilatTransfer_nonneg hφ r₀ i (r'.ne_of_prefers hadj.1)
      (U := r'.aboveSet a) (fun h => r'.irrefl a (r'.mem_aboveSet.1 h))
      (fun h => r'.asymm hadj.1 (r'.mem_aboveSet.1 h))
    have hagree' : ∀ y z, y ≠ a → z ≠ a →
        ((r'.relabel (Equiv.swap a b)).Prefers y z ↔ (r.toBottom a).Prefers y z) := by
      intro y z hya hza
      rw [Ranking.adjacent_relabel_swap_prefers hadj]
      simp only [hya, hza, false_and, and_false, ite_false]
      exact hagree y z hya hza
    have hih := ih hagree'
    unfold unilatMass at hih ⊢
    linarith [hstep.2.1]
  exact hmain r fun y z hy hz => (r.toBottom_prefers_of_ne hy hz).symm

/-- Weight of voter `i`'s unilateral component. -/
private noncomputable def unilatWeight (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (i : V) : ℝ :=
  ∑ x : A, unilatMass φ r₀ i r₀ x

private theorem sum_unilatMass (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (i : V) (r : Ranking A) :
    ∑ x : A, unilatMass φ r₀ i r x = unilatWeight φ r₀ i := by
  have hsum_rem (s : Ranking A) :
      ∑ x : A, rem φ r₀ (Function.update (fun _ => r₀) i s) x =
        1 - ∑ p : {p : A × A // p.fst ≠ p.snd},
          pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2 := by
    simp only [rem, Finset.sum_sub_distrib, (φ _).sum_eq_one, sum_dupleSum hφ r₀]
  unfold unilatWeight unilatMass
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_rem r, hsum_rem r₀]

private theorem unilatWeight_nonneg (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A) (i : V) :
    0 ≤ unilatWeight φ r₀ i :=
  Finset.sum_nonneg fun x _ => unilatMass_nonneg hφ r₀ i r₀ x

/-- Voter `i`'s normalized unilateral SD-strategy-proof component (falling back to a constant
lottery when its weight is `0`). -/
private noncomputable def unilatComp (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (hφ : φ.IsSDStrategyProof) (a₀ : A) (i : V) : RandomSocialChoiceFunction V A :=
  fun P =>
    let W := unilatWeight φ r₀ i
    if hW : W = 0 then Lottery.pure a₀
    else
      { prob := fun x => unilatMass φ r₀ i (P i) x / W
        nonneg := fun x => div_nonneg (unilatMass_nonneg hφ r₀ i (P i) x)
          (unilatWeight_nonneg hφ r₀ i)
        sum_eq_one := by
          rw [← Finset.sum_div, sum_unilatMass hφ r₀ i (P i)]
          exact div_self hW }

private theorem isUnilateral_unilatComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (a₀ : A) (i : V) :
    (unilatComp φ r₀ hφ a₀ i).IsUnilateral := by
  refine ⟨i, fun P Q hPQ => ?_⟩
  unfold unilatComp
  dsimp only
  split_ifs
  · rfl
  · ext x; simp [hPQ]

private theorem isSDStrategyProof_unilatComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (a₀ : A) (i : V) :
    (unilatComp φ r₀ hφ a₀ i).IsSDStrategyProof := by
  rw [isSDStrategyProof_iff_adjacentSwap]
  intro P Q j a b hPQ hadj hswap
  unfold unilatComp
  dsimp only
  split_ifs with hW
  · exact ⟨fun _ _ _ => rfl, le_rfl⟩
  · have hWpos : 0 < unilatWeight φ r₀ i :=
      lt_of_le_of_ne (unilatWeight_nonneg hφ r₀ i) (Ne.symm hW)
    by_cases hji : j = i
    · subst hji
      have hstep := rem_adjacentSwap hφ r₀ (P := Function.update (fun _ => r₀) j (P j))
        (Q := Function.update (fun _ => r₀) j (Q j)) (i := j) (a := a) (b := b)
        (fun k hk => by simp [hk]) (by simpa using hadj) (by simpa using hswap)
      simp only [Function.update_self] at hstep
      have hnn := unilatTransfer_nonneg hφ r₀ j ((P j).ne_of_prefers hadj.1)
        (U := (P j).aboveSet a) (fun h => (P j).irrefl a ((P j).mem_aboveSet.1 h))
        (fun h => (P j).asymm hadj.1 ((P j).mem_aboveSet.1 h))
      refine ⟨fun x hxa hxb => ?_, ?_⟩
      · change unilatMass φ r₀ j (P j) x / _ = unilatMass φ r₀ j (Q j) x / _
        simp only [unilatMass, hstep.1 x hxa hxb]
      · change unilatMass φ r₀ j (Q j) a / _ ≤ unilatMass φ r₀ j (P j) a / _
        refine div_le_div_of_nonneg_right ?_ hWpos.le
        unfold unilatMass
        linarith [hstep.2.1]
    · have hPiQ : P i = Q i := hPQ i (Ne.symm hji)
      refine ⟨fun x _ _ => ?_, ?_⟩
      · change unilatMass φ r₀ i (P i) x / _ = unilatMass φ r₀ i (Q i) x / _
        rw [hPiQ]
      · change unilatMass φ r₀ i (Q i) a / _ ≤ unilatMass φ r₀ i (P i) a / _
        rw [hPiQ]

private theorem unilatWeight_mul_unilatComp (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (a₀ : A) (i : V) (P : Profile V A) (x : A) :
    unilatWeight φ r₀ i * unilatComp φ r₀ hφ a₀ i P x = unilatMass φ r₀ i (P i) x := by
  unfold unilatComp
  dsimp only
  split_ifs with hW
  · have hsum : ∑ y : A, unilatMass φ r₀ i (P i) y = 0 := by
      rw [sum_unilatMass hφ r₀ i (P i), hW]
    have h0 : unilatMass φ r₀ i (P i) x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => unilatMass_nonneg hφ r₀ i (P i) y).1
        hsum x (Finset.mem_univ x)
    rw [hW, zero_mul, h0]
  · exact mul_div_cancel₀ _ hW

/-- Constant residual weight on alternative `x`, obtained by evaluating `φ` at the unanimous-bottom
profile for `x`. -/
private noncomputable def constMass (φ : RandomSocialChoiceFunction V A) (r₀ : Ranking A)
    (x : A) : ℝ :=
  φ (fun _ => r₀.toBottom x) x

private theorem phi_eq_decomposition (hφ : φ.IsSDStrategyProof) (r₀ : Ranking A)
    (P : Profile V A) (x : A) :
    φ P x = constMass φ r₀ x + dupleSum φ r₀ P x + ∑ i : V, unilatMass φ r₀ i (P i) x := by
  have hraw (Q : Profile V A) :
      φ Q x = (rem φ r₀ (fun _ => r₀) x +
        ∑ i : V, (rem φ r₀ (Function.update (fun _ => r₀) i (r₀.toBottom x)) x -
          rem φ r₀ (fun _ => r₀) x)) +
        dupleSum φ r₀ Q x + ∑ i : V, unilatMass φ r₀ i (Q i) x := by
    have hsep := rem_eq_sum_unilat hφ r₀ Q x
    have hremQ : rem φ r₀ Q x = φ Q x - dupleSum φ r₀ Q x := rfl
    have hsum : ∑ i : V, (rem φ r₀ (Function.update (fun _ => r₀) i (Q i)) x -
          rem φ r₀ (fun _ => r₀) x) =
        ∑ i : V, (rem φ r₀ (Function.update (fun _ => r₀) i (r₀.toBottom x)) x -
          rem φ r₀ (fun _ => r₀) x) +
        ∑ i : V, unilatMass φ r₀ i (Q i) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold unilatMass; ring
    linarith
  have hbot := hraw (fun _ => r₀.toBottom x)
  rw [dupleSum_of_isBottom r₀ fun _ => r₀.isBottom_toBottom x,
    Finset.sum_eq_zero fun i _ => unilatMass_of_isBottom hφ r₀ i (r₀.isBottom_toBottom x)] at hbot
  have hP := hraw P
  unfold constMass
  linarith

end FiniteVoters

end GibbardDecomposition

/-- **Gibbard's 1977 theorem** ([Gibbard1977]): for a finite electorate and a finite set of
alternatives, every SD-strategy-proof random social choice function is a finite probability mixture
of SD-strategy-proof unilateral and duple random social choice functions. -/
theorem exists_mixture_unilateral_duple_of_isSDStrategyProof [Finite V]
    (hφ : φ.IsSDStrategyProof) :
    φ.IsMixtureOf {ψ | ψ.IsSDStrategyProof ∧ (ψ.IsUnilateral ∨ ψ.IsDuple)} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨r₀⟩ := Ranking.nonempty A
  have ha₀ : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := (φ (fun _ => r₀)).sum_eq_one
    simp at this
  obtain ⟨a₀⟩ := ha₀
  let Idx := A ⊕ V ⊕ {p : A × A // p.fst ≠ p.snd}
  let W : Idx → ℝ := fun z =>
    match z with
    | Sum.inl y => constMass φ r₀ y
    | Sum.inr (Sum.inl i) => unilatWeight φ r₀ i
    | Sum.inr (Sum.inr p) => pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2
  let Ψ : Idx → RandomSocialChoiceFunction V A := fun z =>
    match z with
    | Sum.inl y => fun _ => Lottery.pure y
    | Sum.inr (Sum.inl i) => unilatComp φ r₀ hφ a₀ i
    | Sum.inr (Sum.inr p) => dupleComp φ r₀ hφ p.val.fst p.val.snd p.property
  let e : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨Fintype.card Idx, fun t => W (e t), fun t => Ψ (e t), isMixedStrategy_iff.2 ⟨?_, ?_⟩,
    ?_, ?_⟩
  · intro t
    rcases h : e t with y | i | p
    · exact (φ _).nonneg y
    · exact unilatWeight_nonneg hφ r₀ i
    · exact div_nonneg (pairMass_nonneg r₀ p.property Finset.univ) (by norm_num)
  · rw [Equiv.sum_comp e W, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hP₀ : ∑ x : A, φ (fun _ => r₀) x = 1 := (φ (fun _ => r₀)).sum_eq_one
    have hdecomp : ∑ x : A, φ (fun _ => r₀) x =
        (∑ x : A, constMass φ r₀ x) +
        (∑ p : {p : A × A // p.fst ≠ p.snd}, pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2) +
        (∑ i : V, unilatWeight φ r₀ i) := by
      simp_rw [phi_eq_decomposition hφ r₀ (fun _ => r₀)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_dupleSum hφ r₀, Finset.sum_comm]
      rfl
    dsimp only [W]
    linarith
  · intro t
    rcases h : e t with y | i | p
    · simp only [Ψ, h]
      exact ⟨isSDStrategyProof_constPure y, Or.inr (isDuple_constPure y)⟩
    · simp only [Ψ, h]
      exact ⟨isSDStrategyProof_unilatComp hφ r₀ a₀ i,
        Or.inl (isUnilateral_unilatComp hφ r₀ a₀ i)⟩
    · simp only [Ψ, h]
      exact ⟨isSDStrategyProof_dupleComp hφ r₀ p.property,
        Or.inr (isDuple_dupleComp hφ r₀ p.property)⟩
  · intro P x
    rw [Equiv.sum_comp e (fun z => W z * Ψ z P x), Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [W, Ψ]
    have hc : ∑ y : A, constMass φ r₀ y * Lottery.pure y x = constMass φ r₀ x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [Ne.symm hyx]
      · intro hx; exact (hx (Finset.mem_univ x)).elim
    have hu : ∑ i : V, unilatWeight φ r₀ i * unilatComp φ r₀ hφ a₀ i P x =
        ∑ i : V, unilatMass φ r₀ i (P i) x :=
      Finset.sum_congr rfl fun i _ => unilatWeight_mul_unilatComp hφ r₀ a₀ i P x
    have hd : ∑ p : {p : A × A // p.fst ≠ p.snd},
        pairMass φ r₀ p.val.fst p.val.snd Finset.univ / 2 *
          dupleComp φ r₀ hφ p.val.fst p.val.snd p.property P x =
        dupleSum φ r₀ P x :=
      (dupleSum_eq_sum_dupleComp hφ r₀ P x).symm
    rw [hc, hu, hd, phi_eq_decomposition hφ r₀ P x]
    ring

/-- **Full characterization of SD-strategy-proofness** ([Gibbard1977]): for finite electorates and
finite alternatives, a random social choice function is SD-strategy-proof if and only if it is a
finite probability mixture of SD-strategy-proof unilateral and duple rules. -/
theorem isSDStrategyProof_iff_isMixture_unilateral_duple [Finite V] :
    φ.IsSDStrategyProof ↔
      φ.IsMixtureOf {ψ | ψ.IsSDStrategyProof ∧ (ψ.IsUnilateral ∨ ψ.IsDuple)} := by
  refine ⟨exists_mixture_unilateral_duple_of_isSDStrategyProof, ?_⟩
  rintro ⟨m, w, ψ, hw, hψ, hEq⟩
  have hφ_eq : φ = convexComb w hw ψ := funext fun P => Lottery.ext (funext (hEq P))
  rw [hφ_eq]
  exact isSDStrategyProof_convexComb hw fun t => (hψ t).1

end RandomSocialChoiceFunction

end Cslib.GameTheory.SocialChoice
