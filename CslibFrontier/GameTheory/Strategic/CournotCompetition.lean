/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cournot quantity competition and monopoly-to-oligopoly revenue bounds

Consider `n` firms indexed by a finite type `ι` producing a homogeneous good with negligible
production cost and inverse demand (demand-price) curve `p : ℝ → ℝ`. Each firm `i` chooses a
nonnegative production quantity `q i : {x : ℝ // 0 ≤ x}`, total market supply is
`cournotTotalProduction q = ∑ j, (q j : ℝ)`, and firm `i` earns income
`cournotRevenue p q i = (q i : ℝ) * p (∑ j, (q j : ℝ))` ([TardosVazirani2007], Exercise 1.7,
pp. 27–28). Note that [TardosVazirani2007], Exercise 1.7 refers to this quantity-competition model
as "The classical Bertrand game", whereas standard economics literature calls quantity competition
with payoffs `q_i p(∑_j q_j)` **Cournot competition**.

Embedding the game into `CostGame ι (fun _ => {x : ℝ // 0 ≤ x})` via negated revenue
(`cournotGame ι p`), we formalize both parts of [TardosVazirani2007], Exercise 1.7 (pp. 27–28):

1. **Part (a) — Linear demand and unbounded monopoly-to-oligopoly ratio** (`linearDemand`):
   For `p(d) = 1 - d`, a monopolist maximizes `d (1 - d)` at `d = 1 / 2` with income `1 / 4`
   (`linearDemand_monopoly_le`), whereas the `n`-firm game (`n ≥ 1`) has the unique pure Nash
   equilibrium `q_i = 1 / (n + 1)` (`isPureNash_cournotGame_linearDemand_iff`) with total revenue
   `n / (n + 1)²` (`cournotTotalRevenue_linearDemand_of_isPureNash`). Thus the ratio of monopoly
   income to competitive total income is `(n + 1)² / (4 n)`, which grows unboundedly in `n`
   (`exists_cournot_monopoly_ratio_gt`).
2. **Part (b) — Concave demand bound**:
   Whenever `p` is concave on `[0, ∞)` and differentiable on `(0, ∞)` (in particular, whenever `p`
   is continuous on `[0, ∞)` and twice differentiable on `(0, ∞)` with `p''(d) ≤ 0`; monotonicity
   of `p` is not required, strictly strengthening [TardosVazirani2007], Exercise 1.7(b)), every
   pure Nash equilibrium `q` of the `n`-firm game (`n ≥ 1`) satisfies the sharp revenue bound
   `d * p d ≤ ((n + 1)² / (4 n)) * cournotTotalRevenue p q` for every `d ≥ 0`
   (`monopolyRevenue_le_sharp_mul_cournotTotalRevenue`), attained with equality by `linearDemand`.
   Because `(n + 1)² / (4 n) ≤ n` for all `n ≥ 1`, this immediately implies
   `d * p d ≤ n * cournotTotalRevenue p q` (`monopolyRevenue_le_card_mul_cournotTotalRevenue`).

## Main definitions

* `Cslib.GameTheory.cournotGame`: the `n`-firm quantity-competition game as a `CostGame`.
* `Cslib.GameTheory.cournotTotalProduction`: aggregate market supply `∑ i, (q i : ℝ)`.
* `Cslib.GameTheory.cournotRevenue`: firm `i`'s income `(q i : ℝ) * p (∑ j, (q j : ℝ))`.
* `Cslib.GameTheory.cournotTotalRevenue`: aggregate market income
  `(∑ j, (q j : ℝ)) * p (∑ j, (q j : ℝ))`.
* `Cslib.GameTheory.linearDemand`: the canonical inverse demand curve `p(d) = 1 - d`.

## Main results

* `Cslib.GameTheory.isPureNash_cournotGame_linearDemand_iff`: exact equilibrium classification for
  `linearDemand`.
* `Cslib.GameTheory.cournotTotalRevenue_linearDemand_of_isPureNash`,
  `Cslib.GameTheory.exists_cournot_monopoly_ratio_gt`: [TardosVazirani2007], Exercise 1.7(a).
* `Cslib.GameTheory.cournotGame_foc_le`,
  `Cslib.GameTheory.cournotGame_foc_eq_of_pos`,
  `Cslib.GameTheory.cournotGame_sum_foc_eq_of_price_pos`: first-order equilibrium conditions.
* `Cslib.GameTheory.monopolyRevenue_le_sharp_mul_cournotTotalRevenue`,
  `Cslib.GameTheory.monopolyRevenue_le_card_mul_cournotTotalRevenue`: sharp `(n + 1)² / (4 n)` and
  `n`-factor monopoly-to-oligopoly revenue bounds ([TardosVazirani2007], Exercise 1.7(b)).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational Issues*, Chapter 1 of
  *Algorithmic Game Theory*][TardosVazirani2007], Exercise 1.7, pp. 27–28.
-/

public section

namespace Cslib.GameTheory

open Finset Filter Set

section Definitions

variable {ι : Type*} [Fintype ι]

/-- Aggregate market supply `∑ i, (q i : ℝ)` under production profile `q`. -/
@[expose] def cournotTotalProduction (q : ι → {x : ℝ // 0 ≤ x}) : ℝ :=
  ∑ j : ι, (q j : ℝ)

theorem cournotTotalProduction_nonneg (q : ι → {x : ℝ // 0 ≤ x}) :
    0 ≤ cournotTotalProduction q :=
  Finset.sum_nonneg fun j _ => (q j).property

private theorem exists_pos_of_cournotTotalProduction_pos {q : ι → {x : ℝ // 0 ≤ x}}
    (hQ : 0 < cournotTotalProduction q) : ∃ i : ι, 0 < (q i : ℝ) := by
  by_contra hall
  push Not at hall
  rw [cournotTotalProduction] at hQ
  linarith [Finset.sum_eq_zero (s := univ) fun j _ => le_antisymm (hall j) (q j).property]

/-- Income `q_i * p(∑_j q_j)` of firm `i` under demand-price curve `p`
([TardosVazirani2007], Exercise 1.7, pp. 27–28). -/
@[expose] def cournotRevenue (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) (i : ι) : ℝ :=
  (q i : ℝ) * p (cournotTotalProduction q)

/-- Total market income `(∑_j q_j) * p(∑_j q_j)` of all competing firms. -/
@[expose] def cournotTotalRevenue (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) : ℝ :=
  cournotTotalProduction q * p (cournotTotalProduction q)

theorem sum_cournotRevenue_eq (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) :
    ∑ i : ι, cournotRevenue p q i = cournotTotalRevenue p q := by
  simp only [cournotRevenue, cournotTotalRevenue, cournotTotalProduction, ← Finset.sum_mul]

/-- The `n`-firm Cournot quantity-competition game (referred to as "The classical Bertrand game"
in [TardosVazirani2007], Exercise 1.7, pp. 27–28), as a `CostGame` with negated revenues. -/
@[expose] def cournotGame (ι : Type*) [Fintype ι] (p : ℝ → ℝ) :
    CostGame ι (fun _ => {x : ℝ // 0 ≤ x}) where
  cost i q := -cournotRevenue p q i

theorem cournotGame_socialCost (p : ℝ → ℝ) (q : ι → {x : ℝ // 0 ≤ x}) :
    (cournotGame ι p).socialCost q = -cournotTotalRevenue p q := by
  simp only [CostGame.socialCost, cournotGame, Finset.sum_neg_distrib, sum_cournotRevenue_eq]

private theorem cournotTotalProduction_update [DecidableEq ι] (q : ι → {x : ℝ // 0 ≤ x}) (i : ι)
    (x : {x : ℝ // 0 ≤ x}) :
    cournotTotalProduction (Function.update q i x) =
      (cournotTotalProduction q - (q i : ℝ)) + (x : ℝ) := by
  rw [cournotTotalProduction, cournotTotalProduction,
    Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i)
      (fun _ (y : {x : ℝ // 0 ≤ x}) => (y : ℝ))]
  ring

theorem isPureNash_cournotGame_iff [DecidableEq ι] {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}} :
    (cournotGame ι p).IsPureNash q ↔
      ∀ i : ι, ∀ x : ℝ, 0 ≤ x →
        x * p ((cournotTotalProduction q - (q i : ℝ)) + x) ≤ cournotRevenue p q i :=
  ⟨fun h i x hx => by
      simpa only [cournotGame, cournotRevenue, Function.update_self,
        cournotTotalProduction_update, neg_le_neg_iff] using h i ⟨x, hx⟩,
    fun h i ⟨x, hx⟩ => by
      simpa only [cournotGame, cournotRevenue, Function.update_self,
        cournotTotalProduction_update, neg_le_neg_iff] using h i x hx⟩

end Definitions

section LinearDemand

/-- Canonical linear demand-price curve `p(d) = 1 - d` from the hint of
[TardosVazirani2007], Exercise 1.7(a) (p. 28). -/
@[expose] def linearDemand (d : ℝ) : ℝ := 1 - d

theorem linearDemand_monopoly_le (d : ℝ) : d * linearDemand d ≤ 1 / 4 := by
  unfold linearDemand
  nlinarith [sq_nonneg (d - 1 / 2)]

theorem linearDemand_monopoly_at_half : (1 / 2 : ℝ) * linearDemand (1 / 2) = 1 / 4 := by
  unfold linearDemand
  norm_num

/-- **Unique pure Nash equilibrium of linear-demand Cournot competition**: for `p(d) = 1 - d` and
finitely many firms `ι`, `q` is a pure Nash equilibrium iff every firm produces `1 / (|ι| + 1)`. -/
theorem isPureNash_cournotGame_linearDemand_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → {x : ℝ // 0 ≤ x}} :
    (cournotGame ι linearDemand).IsPureNash q ↔
      ∀ i : ι, (q i : ℝ) = 1 / ((Fintype.card ι : ℝ) + 1) := by
  rw [isPureNash_cournotGame_iff]
  constructor
  · intro h
    set Q := cournotTotalProduction q
    have hQ_lt : Q < 1 := by_contra fun hge => by
      obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos (by linarith : 0 < Q)
      rcases (not_lt.1 hge).eq_or_lt with hQ1 | hQ1
      · have hdev := h i ((q i : ℝ) / 2) (by linarith)
        simp only [cournotRevenue, linearDemand] at hdev
        nlinarith [sq_pos_of_pos hi]
      · have hdev := h i 0 le_rfl
        simp only [cournotRevenue, linearDemand] at hdev
        nlinarith
    have hqi (i : ι) : (q i : ℝ) = 1 - Q := by
      have hdev := h i ((1 - (Q - (q i : ℝ))) / 2) (by linarith [(q i).property])
      simp only [cournotRevenue, linearDemand] at hdev
      nlinarith [sq_nonneg ((q i : ℝ) - (1 - (Q - (q i : ℝ))) / 2)]
    have hsum : Q = (Fintype.card ι : ℝ) * (1 - Q) := by
      calc Q = ∑ i : ι, (q i : ℝ) := rfl
        _ = ∑ _i : ι, (1 - Q) := Finset.sum_congr rfl fun i _ => hqi i
        _ = (Fintype.card ι : ℝ) * (1 - Q) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    intro i
    rw [hqi i, eq_div_iff (by positivity : (Fintype.card ι : ℝ) + 1 ≠ 0)]
    linarith
  · intro h i x _
    have hQ : cournotTotalProduction q = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
      sum_ring [cournotTotalProduction, h]
    have h1 : (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) =
        1 - 1 / ((Fintype.card ι : ℝ) + 1) := by
      field_simp
      ring
    simp only [cournotRevenue, linearDemand, h i, hQ, h1]
    nlinarith [sq_nonneg (x - 1 / ((Fintype.card ι : ℝ) + 1))]

/-- Total competitive revenue at the unique equilibrium of `linearDemand` is `n / (n + 1)²`. -/
theorem cournotTotalRevenue_linearDemand_of_isPureNash {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι linearDemand).IsPureNash q) :
    cournotTotalRevenue linearDemand q =
      (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  have hQ : cournotTotalProduction q = (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1) := by
    sum_ring [cournotTotalProduction, isPureNash_cournotGame_linearDemand_iff.mp hq]
  rw [cournotTotalRevenue, hQ, linearDemand]
  field_simp
  ring

/-- **NRTV Exercise 1.7(a)** ([TardosVazirani2007], p. 28): for the linear demand-price curve
`p(d) = 1 - d`, the ratio between monopoly income (`1 / 4`) and the total equilibrium income of `n`
competing firms (`n / (n + 1)²`) can be made arbitrarily large. -/
theorem exists_cournot_monopoly_ratio_gt (M : ℝ) :
    ∃ n : ℕ, 0 < n ∧
      (∃ q : Fin n → {x : ℝ // 0 ≤ x}, (cournotGame (Fin n) linearDemand).IsPureNash q) ∧
      ∀ q : Fin n → {x : ℝ // 0 ≤ x}, (cournotGame (Fin n) linearDemand).IsPureNash q →
        0 < cournotTotalRevenue linearDemand q ∧
        M * cournotTotalRevenue linearDemand q < (1 / 2 : ℝ) * linearDemand (1 / 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * M)
  refine ⟨k + 1, Nat.succ_pos k,
    ⟨fun _ => ⟨1 / ((k + 1 : ℕ) + 1 : ℝ), by positivity⟩,
      isPureNash_cournotGame_linearDemand_iff.2 fun _ => by simp⟩,
    fun q hq => ?_⟩
  rw [cournotTotalRevenue_linearDemand_of_isPureNash hq, linearDemand_monopoly_at_half,
    Fintype.card_fin]
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  cast_nlinarith

end LinearDemand

section ConcaveDemandBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At any pure Nash equilibrium with positive total supply, the market price is nonnegative. -/
theorem cournotGame_price_nonneg_of_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) (hQ : 0 < cournotTotalProduction q) :
    0 ≤ p (cournotTotalProduction q) := by
  obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos hQ
  have hdev := (isPureNash_cournotGame_iff.mp hq) i 0 le_rfl
  rw [zero_mul, cournotRevenue] at hdev
  exact nonneg_of_mul_nonneg_right hdev hi

/-- Right-hand first-order condition at a pure Nash equilibrium: `p(Q) + q_i * p'(Q) ≤ 0`. -/
theorem cournotGame_foc_le {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) (i : ι) {p' : ℝ}
    (hp' : HasDerivWithinAt p p' (Set.Ici (cournotTotalProduction q))
      (cournotTotalProduction q)) :
    p (cournotTotalProduction q) + (q i : ℝ) * p' ≤ 0 := by
  set Q := cournotTotalProduction q
  have hp_comp : HasDerivWithinAt (fun t => p (Q + t)) (p' * 1) (Set.Ici 0) 0 :=
    (show HasDerivWithinAt p p' (Set.Ici Q) (Q + 0) by simpa only [add_zero] using hp').comp 0
      ((hasDerivAt_id (0 : ℝ)).const_add Q).hasDerivWithinAt
      fun t ht => by change Q ≤ Q + t; linarith [Set.mem_Ici.mp ht]
  have hφ := (((hasDerivAt_id' (0 : ℝ)).const_add (q i : ℝ)).hasDerivWithinAt).fun_mul hp_comp
  refine hasDerivWithinAt_nonpos_of_eventually_le
    (by simpa only [add_zero, one_mul, mul_one] using hφ) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa only [Q, cournotRevenue, add_zero,
    show (cournotTotalProduction q - (q i : ℝ)) + ((q i : ℝ) + t) = cournotTotalProduction q + t by
      ring]
    using (isPureNash_cournotGame_iff.mp hq) i ((q i : ℝ) + t) (add_nonneg (q i).property ht)

/-- Interior first-order equality at a pure Nash equilibrium: when `0 < q_i`,
`p(Q) + q_i * p'(Q) = 0`. -/
theorem cournotGame_foc_eq_of_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) {i : ι} (hi : 0 < (q i : ℝ)) {p' : ℝ}
    (hp' : HasDerivAt p p' (cournotTotalProduction q)) :
    p (cournotTotalProduction q) + (q i : ℝ) * p' = 0 := by
  set Q := cournotTotalProduction q
  set R := Q - (q i : ℝ)
  have hRQ : R + (q i : ℝ) = Q := sub_add_cancel _ _
  have hf : HasDerivAt (fun x => x * p (R + x))
      (1 * p (R + (q i : ℝ)) + (q i : ℝ) * (p' * 1)) (q i : ℝ) :=
    (hasDerivAt_id (q i : ℝ)).mul
      ((hRQ.symm ▸ hp').comp (q i : ℝ) ((hasDerivAt_id (q i : ℝ)).const_add R))
  refine IsLocalMax.hasDerivAt_eq_zero (f := fun x => x * p (R + x)) ?_
    (by simpa only [one_mul, mul_one, hRQ] using hf)
  filter_upwards [Ici_mem_nhds hi] with x hx
  simpa only [cournotRevenue, hRQ] using (isPureNash_cournotGame_iff.mp hq) i x hx

/-- At a pure Nash equilibrium with strictly positive market price `p(Q) > 0`, every firm produces
a strictly positive quantity and the summed first-order condition `n * p(Q) + Q * p'(Q) = 0` holds.
-/
theorem cournotGame_sum_foc_eq_of_price_pos {p : ℝ → ℝ} {q : ι → {x : ℝ // 0 ≤ x}}
    (hq : (cournotGame ι p).IsPureNash q) {p' : ℝ}
    (hp' : HasDerivAt p p' (cournotTotalProduction q))
    (hp_pos : 0 < p (cournotTotalProduction q)) :
    (∀ i : ι, 0 < (q i : ℝ)) ∧
    (Fintype.card ι : ℝ) * p (cournotTotalProduction q) + cournotTotalProduction q * p' = 0 := by
  have hall_pos (i : ι) : 0 < (q i : ℝ) :=
    (q i).property.lt_of_ne' fun h0 => by
      have := cournotGame_foc_le hq i hp'.hasDerivWithinAt
      rw [h0, zero_mul, add_zero] at this
      linarith
  refine ⟨hall_pos, ?_⟩
  have hsum := Finset.sum_eq_zero (s := univ) fun i _ =>
    cournotGame_foc_eq_of_pos hq (hall_pos i) hp'
  change (Fintype.card ι : ℝ) * p (cournotTotalProduction q) + (∑ i, (q i : ℝ)) * p' = 0
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_mul] using hsum

/-- **Sharp monopoly-to-oligopoly revenue bound for concave demand** (strictly strengthening
[TardosVazirani2007], Exercise 1.7(b), p. 28, without requiring monotonicity of `p`): for any
`n ≥ 1` firms and any demand-price curve `p` that is concave on `[0, ∞)` and differentiable on
`(0, ∞)`, every pure Nash equilibrium `q` satisfies
`d * p d ≤ ((n + 1)² / (4 n)) * cournotTotalRevenue p q` for all `d ≥ 0`. -/
theorem monopolyRevenue_le_sharp_mul_cournotTotalRevenue [Nonempty ι] {p : ℝ → ℝ}
    (hp_conc : ConcaveOn ℝ (Set.Ici 0) p) (hp_diff : DifferentiableOn ℝ p (Set.Ioi 0))
    {q : ι → {x : ℝ // 0 ≤ x}} (hq : (cournotGame ι p).IsPureNash q) {d : ℝ} (hd : 0 ≤ d) :
    d * p d ≤
      ((Fintype.card ι : ℝ) + 1) ^ 2 / (4 * (Fintype.card ι : ℝ)) * cournotTotalRevenue p q := by
  set Q := cournotTotalProduction q
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  rcases (cournotTotalProduction_nonneg q).eq_or_lt with hQ0 | hQpos
  · have i₀ : ι := Classical.arbitrary ι
    have hqi0 : (q i₀ : ℝ) = 0 := le_antisymm
      ((Finset.single_le_sum (f := fun j => (q j : ℝ)) (fun j _ => (q j).property)
        (Finset.mem_univ i₀)).trans_eq hQ0.symm) (q i₀).property
    simpa only [cournotRevenue, cournotTotalRevenue, ← hQ0, hqi0, sub_zero, zero_add, zero_mul,
      mul_zero] using (isPureNash_cournotGame_iff.mp hq) i₀ d hd
  · have hp_at : HasDerivAt p (deriv p Q) Q :=
      ((hp_diff Q hQpos).differentiableAt (Ioi_mem_nhds hQpos)).hasDerivAt
    have htan : p d ≤ p Q + deriv p Q * (d - Q) :=
      hp_conc.le_add_mul_of_hasDerivWithinAt hQpos.le hd hp_at.hasDerivWithinAt
    rcases (cournotGame_price_nonneg_of_pos hq hQpos).eq_or_lt with hpQ0 | hpQpos
    · obtain ⟨i, hi⟩ := exists_pos_of_cournotTotalProduction_pos hQpos
      have hfoc := cournotGame_foc_eq_of_pos hq hi hp_at
      rw [← hpQ0, zero_add] at hfoc
      have hp'0 : deriv p Q = 0 := (mul_eq_zero.mp hfoc).resolve_left hi.ne'
      rw [← hpQ0, hp'0, zero_mul, add_zero] at htan
      rw [cournotTotalRevenue, ← hpQ0, mul_zero, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hd htan
    · have hsum_foc := (cournotGame_sum_foc_eq_of_price_pos hq hp_at hpQpos).2
      refine (mul_le_mul_of_nonneg_left htan hd).trans ?_
      rw [cournotTotalRevenue, div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * n)]
      have hid : (n + 1) ^ 2 * (Q * p Q) * Q - (d * (p Q + deriv p Q * (d - Q))) * (4 * n) * Q =
          p Q * (2 * n * d - (n + 1) * Q) ^ 2 := by
        linear_combination -4 * n * d * (d - Q) * hsum_foc
      nlinarith [mul_nonneg hpQpos.le (sq_nonneg (2 * n * d - (n + 1) * Q))]

/-- **NRTV Exercise 1.7(b)** ([TardosVazirani2007], p. 28; strictly strengthened by dropping the
monotonicity hypothesis on `p`): if `p` is continuous on `[0, ∞)` and twice differentiable on
`(0, ∞)` with `p''(d) ≤ 0` (`deriv (deriv p) d ≤ 0`), then for every pure Nash equilibrium `q` of
the `n`-firm game (`n ≥ 1`), monopolistic income is at most `n` times the total income of the `n`
competing companies. -/
theorem monopolyRevenue_le_card_mul_cournotTotalRevenue [Nonempty ι] {p : ℝ → ℝ}
    (hp_cont : ContinuousOn p (Set.Ici 0)) (hp_diff : DifferentiableOn ℝ p (Set.Ioi 0))
    (hp'_diff : DifferentiableOn ℝ (deriv p) (Set.Ioi 0))
    (hp''_nonpos : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv p) x ≤ 0)
    {q : ι → {x : ℝ // 0 ≤ x}} (hq : (cournotGame ι p).IsPureNash q) {d : ℝ} (hd : 0 ≤ d) :
    d * p d ≤ (Fintype.card ι : ℝ) * cournotTotalRevenue p q := by
  have hp_conc : ConcaveOn ℝ (Set.Ici 0) p :=
    concaveOn_of_deriv2_nonpos (convex_Ici 0) hp_cont
      (by simpa only [interior_Ici] using hp_diff)
      (by simpa only [interior_Ici] using hp'_diff)
      (by simpa only [interior_Ici, Function.iterate_succ, Function.iterate_zero,
        Function.comp_apply, id_eq] using hp''_nonpos)
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hfactor : ((Fintype.card ι : ℝ) + 1) ^ 2 / (4 * (Fintype.card ι : ℝ)) ≤
      (Fintype.card ι : ℝ) := (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have hrev_nonneg : 0 ≤ cournotTotalRevenue p q :=
    (cournotTotalProduction_nonneg q).eq_or_lt.elim
      (fun h => by rw [cournotTotalRevenue, ← h, zero_mul])
      fun h => mul_nonneg h.le (cournotGame_price_nonneg_of_pos hq h)
  exact (monopolyRevenue_le_sharp_mul_cournotTotalRevenue hp_conc hp_diff hq hd).trans
    (mul_le_mul_of_nonneg_right hfactor hrev_nonneg)

end ConcaveDemandBound

end Cslib.GameTheory
