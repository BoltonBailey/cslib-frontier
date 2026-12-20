/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Sharp separation between joint and additive approximate-IC payments

The first coordinate has two valuable forward edges separated by a chain of zero-value edges.
The second coordinate has a valuable edge at every forward step. A joint payment can use the
relative positions in the two chains. An additive payment must satisfy a weighted collection
of incentive inequalities whose internal terms cancel.

For `k ≥ 1` and `c ≥ 0`, set the admitted incentive error to `k * c` and the baseline payment
to zero. The least uniform radius is `k * c / 2` for arbitrary joint payments and
`(2 * k - 1) * c / 2` for additive payments. Both component allocation rules admit exact
incentive-compatible payments. Taking `c = 1` and increasing `k` shows that the ratio can
approach two, so every constant strictly below two fails uniformly.

The matrices below are values of a fixed allocation: the report is the outcome, and the row
indexed by the true type gives that type's value for each outcome. Their diagonal values are
zero. Thus the displayed inequalities are the usual quasi-linear approximate incentive
constraints, and payments range over all functions on the indicated finite domains.

These constructions and their uniform-repair separation proof are original to this development;
no claim of priority over the mechanism-design literature is made.

## Main definitions

* `ApproximateSeparation.firstValue`: the two-reward coordinate.
* `ApproximateSeparation.secondValue`: the repeated-reward coordinate.

## Main results

* `ApproximateSeparation.exists_exact_component_payments`: both components are exactly
  implementable.
* `ApproximateSeparation.exists_joint_payment_iff`: exact optimum among all joint payments.
* `ApproximateSeparation.exists_additive_payment_iff`: exact optimum among all additive payments.
* `ApproximateSeparation.exists_separation_above`: every factor below two is exceeded.
-/

public section

namespace Cslib.GameTheory.Mechanism.ApproximateSeparation

open scoped BigOperators

/-- A chain with a reward `H` at its first and last edge, zero at all intermediate forward
edges and on the diagonal, and `-(k + 1) * H` on every remaining edge. Types and outcomes
are both `Fin (k + 2)`; the allocation returns the reported outcome. -/
@[expose] def firstValue (k : ℕ) (H : ℝ) (t r : Fin (k + 2)) : ℝ :=
  if r.val = t.val + 1 ∧ (t.val = 0 ∨ t.val = k) then H
  else if r.val = t.val ∨ r.val = t.val + 1 then 0
  else -((k : ℝ) + 1) * H

/-- A chain with reward `H` on every forward edge, zero on the diagonal, and
`-(k + 1) * H` on every remaining edge. Types and outcomes are both `Fin (k + 1)`;
the allocation returns the reported outcome. -/
@[expose] def secondValue (k : ℕ) (H : ℝ) (t r : Fin (k + 1)) : ℝ :=
  if r.val = t.val + 1 then H
  else if r.val = t.val then 0
  else -((k : ℝ) + 1) * H

private def highRegion (k : ℕ) (t : Fin (k + 2) × Fin (k + 1)) : Prop :=
  (0 < t.1.val ∧ t.1.val ≤ t.2.val) ∨ (t.1.val = k + 1 ∧ 0 < t.2.val)

private instance (k : ℕ) (t : Fin (k + 2) × Fin (k + 1)) :
    Decidable (highRegion k t) := inferInstanceAs (Decidable
      ((0 < t.1.val ∧ t.1.val ≤ t.2.val) ∨ (t.1.val = k + 1 ∧ 0 < t.2.val)))

private noncomputable def jointPayment (k : ℕ) (H : ℝ)
    (t : Fin (k + 2) × Fin (k + 1)) : ℝ :=
  if highRegion k t then H / 2 else -(H / 2)

private theorem jointPayment_spec (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∀ t, |jointPayment k H t| ≤ H / 2) ∧
    ∀ t r, firstValue k H t.1 r.1 + secondValue k H t.2 r.2 -
      jointPayment k H r ≤ -jointPayment k H t + H := by
  refine ⟨fun t => ?_, fun t r => ?_⟩
  · simp only [jointPayment]
    split_ifs <;> simp [abs_of_nonneg (by positivity : 0 ≤ H / 2)]
  · have hKH : 0 ≤ (k : ℝ) * H := by positivity
    have := t.1.isLt
    have := t.2.isLt
    have := r.1.isLt
    have := r.2.isLt
    by_cases ht : highRegion k t <;> by_cases hr : highRegion k r <;>
      simp only [jointPayment, ht, hr, ↓reduceIte, firstValue, secondValue] <;>
      simp only [highRegion] at ht hr <;>
      split_ifs <;> first | omega | nlinarith

/-- Every component in the family admits exact incentive-compatible payments. For positive
`k`, the first component's prefix payments are `0, H, …, H, 2H`; at `k = 0` they are
`0, H`. The second component's payments are `j * H`. -/
theorem exists_exact_component_payments (k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    (∃ p : Fin (k + 2) → ℝ, ∀ t r, firstValue k H t r ≤ p r - p t) ∧
    ∃ p : Fin (k + 1) → ℝ, ∀ t r, secondValue k H t r ≤ p r - p t := by
  refine ⟨⟨fun i => if i.val = 0 then 0 else if i.val = k + 1 ∧ 0 < k then 2 * H else H, ?_⟩,
    ⟨fun i => (i.val : ℝ) * H, ?_⟩⟩
  · intro t r
    have := t.isLt
    have := r.isLt
    simp only [firstValue]
    split_ifs <;> first | omega | cast_nlinarith [hH]
  · intro t r
    simp only [secondValue]
    split_ifs <;> cast_nlinarith [Nat.le_of_lt_succ t.isLt, hH]

/-- The least uniform payment radius for an arbitrary joint payment is exactly `H / 2`.
The competitor may depend on both coordinates in any way. -/
theorem exists_joint_payment_iff (k : ℕ) (hk : 1 ≤ k) {H δ : ℝ} (hH : 0 ≤ H) :
    (∃ q : Fin (k + 2) × Fin (k + 1) → ℝ,
      (∀ t r, firstValue k H t.1 r.1 + secondValue k H t.2 r.2 - q r ≤ -q t + H) ∧
      ∀ t, |q t| ≤ δ) ↔ H / 2 ≤ δ := by
  refine ⟨fun ⟨q, hic, hb⟩ => ?_, fun hδ => ?_⟩
  · have h := hic (0, 0) (⟨1, by omega⟩, ⟨1, by omega⟩)
    have ht := (abs_le.mp (hb (0, 0))).1
    have hr := (abs_le.mp (hb (⟨1, by omega⟩, ⟨1, by omega⟩))).2
    simp only [firstValue, secondValue, Fin.val_zero, zero_add, true_and, true_or, ↓reduceIte] at h
    linarith
  · obtain ⟨hb, hic⟩ := jointPayment_spec k hH
    exact ⟨jointPayment k H, hic, fun t => (hb t).trans hδ⟩

private def firstPayment (k : ℕ) (c : ℝ) (i : Fin (k + 2)) : ℝ :=
  if i.val = 0 then 0
  else if i.val = k + 1 then ((k : ℝ) - 1) * c
  else ((k : ℝ) - (i.val : ℝ)) * c

private theorem firstPayment_bounds (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (i : Fin (k + 2)) :
    0 ≤ firstPayment k c i ∧ firstPayment k c i ≤ ((k : ℝ) - 1) * c := by
  simp only [firstPayment]
  split_ifs
  · exact ⟨le_rfl, by cast_nlinarith [hk, hc]⟩
  · exact ⟨by cast_nlinarith [hk, hc], le_rfl⟩
  · have hi : 1 ≤ i.val ∧ i.val ≤ k := by omega
    exact ⟨by cast_nlinarith [hi.2, hc], by cast_nlinarith [hi.1, hc]⟩

private theorem firstPayment_incentive (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (t r : Fin (k + 2)) :
    firstValue k ((k : ℝ) * c) t r ≤ firstPayment k c r - firstPayment k c t + c := by
  have ht := firstPayment_bounds k hk hc t
  have hr := firstPayment_bounds k hk hc r
  have := t.isLt
  have := r.isLt
  by_cases hstep : r.val = t.val + 1
  · simp only [firstValue, firstPayment, hstep, true_and, or_true, Nat.add_one_ne_zero, ↓reduceIte]
    split_ifs <;> first | omega | cast_nlinarith [hc]
  · simp only [firstValue, hstep, false_and, or_false, ↓reduceIte]
    split_ifs with heq
    · rw [Fin.ext heq]
      linarith
    · have : 0 ≤ (k : ℝ) * ((k : ℝ) * c) := by positivity
      nlinarith

private theorem secondPayment_incentive (k : ℕ) (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (t r : Fin (k + 1)) :
    secondValue k ((k : ℝ) * c) t r ≤
      (r.val : ℝ) * c - (t.val : ℝ) * c + ((k : ℝ) - 1) * c := by
  simp only [secondValue]
  split_ifs <;>
    cast_nlinarith [hk, hc, Nat.le_of_lt_succ t.isLt, show 0 ≤ (k : ℝ) * c by positivity]

-- Sum k copies of (0, 0) → (1, 1), then all (i, j) → (i + 1, j + 1)
-- with 1 ≤ i ≤ k and 1 ≤ j < k. Additivity cancels the internal payment terms.
private theorem additive_lower_bound (n : ℕ) (H δ : ℝ)
    (a : Fin (n + 3) → ℝ) (b : Fin (n + 2) → ℝ)
    (hic : ∀ t r : Fin (n + 3) × Fin (n + 2),
      firstValue (n + 1) H t.1 r.1 + secondValue (n + 1) H t.2 r.2 - (a r.1 + b r.2) ≤
        -(a t.1 + b t.2) + H)
    (hb : ∀ t : Fin (n + 3) × Fin (n + 2), |a t.1 + b t.2| ≤ δ) :
    (2 * ((n + 1 : ℕ) : ℝ) - 1) * H ≤ 2 * ((n + 1 : ℕ) : ℝ) * δ := by
  have hedge (i : Fin (n + 2)) (j : Fin (n + 1)) :
      (if i.val = 0 ∨ i.val = n + 1 then H else 0) ≤
        (a i.succ - a i.castSucc) + (b j.succ - b j.castSucc) := by
    have h := hic (i.castSucc, j.castSucc) (i.succ, j.succ)
    simp only [firstValue, secondValue, Fin.val_succ, Fin.val_castSucc,
      true_and, or_true, ↓reduceIte] at h
    linarith
  have htel {m : ℕ} (f : Fin (m + 1) → ℝ) :
      ∑ i : Fin m, (f i.succ - f i.castSucc) = f (Fin.last m) - f 0 := by
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ f, Fin.sum_univ_castSucc f]
  have hreward :
      (∑ i : Fin (n + 1), (if i.val + 1 = 0 ∨ i.val + 1 = n + 1 then H else 0)) = H := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ =>
      ite_eq_right (show ¬(i.val + 1 = 0 ∨ i.val + 1 = n + 1) by omega)]
    simp
  have hsum : (n : ℝ) * H ≤
      (n : ℝ) * (a (Fin.last (n + 2)) - a (0 : Fin (n + 2)).succ) +
      ((n : ℝ) + 1) * (b (Fin.last (n + 1)) - b (0 : Fin (n + 1)).succ) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin n) _ =>
      Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (n + 1)) _ => hedge i.succ j.succ
    simp only [Fin.val_succ, Finset.sum_add_distrib, hreward, ← Fin.succ_castSucc,
      htel (fun i : Fin (n + 2) => a i.succ), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      htel (fun j : Fin (n + 1) => b j.succ), Fin.succ_last, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hfirst := hedge 0 0
  simp only [Fin.val_zero, true_or, ↓reduceIte, Fin.castSucc_zero] at hfirst
  have hupper₁ := (abs_le.mp (hb ((0 : Fin (n + 2)).succ, Fin.last (n + 1)))).2
  have hupper₂ := (abs_le.mp (hb (Fin.last (n + 2), Fin.last (n + 1)))).2
  have hlower := (abs_le.mp (hb (0, 0))).1
  dsimp only at hupper₁ hupper₂ hlower
  have hfirst' := mul_le_mul_of_nonneg_left hfirst (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  have hupper₂' := mul_le_mul_of_nonneg_left hupper₂ (Nat.cast_nonneg n)
  have hlower' := mul_le_mul_of_nonneg_left hlower (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
  simp only [Nat.cast_succ]
  nlinarith only [hfirst', hsum, hupper₁, hupper₂', hlower']

/-- With error `k * c`, the least uniform radius among all additive payments is exactly
`(2 * k - 1) * c / 2`. Constants may be distributed between the two component payments
arbitrarily. The lower bound does not assume any particular component error allocation. -/
theorem exists_additive_payment_iff (k : ℕ) (hk : 1 ≤ k) {c δ : ℝ} (hc : 0 ≤ c) :
    (∃ (a : Fin (k + 2) → ℝ) (b : Fin (k + 1) → ℝ),
      (∀ t r : Fin (k + 2) × Fin (k + 1),
        firstValue k ((k : ℝ) * c) t.1 r.1 +
          secondValue k ((k : ℝ) * c) t.2 r.2 - (a r.1 + b r.2) ≤
            -(a t.1 + b t.2) + (k : ℝ) * c) ∧
      ∀ t : Fin (k + 2) × Fin (k + 1), |a t.1 + b t.2| ≤ δ) ↔
        (2 * (k : ℝ) - 1) * c / 2 ≤ δ := by
  refine ⟨fun ⟨a, b, hic, hb⟩ => ?_, fun hδ => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have h := additive_lower_bound n (((n + 1 : ℕ) : ℝ) * c) δ a b hic hb
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    nlinarith
  · refine ⟨firstPayment k c, fun j => (j.val : ℝ) * c - (2 * (k : ℝ) - 1) * c / 2, ?_, ?_⟩
    · intro t r
      linarith [firstPayment_incentive k hk hc t.1 r.1, secondPayment_incentive k hk hc t.2 r.2]
    · intro t
      have ha := firstPayment_bounds k hk hc t.1
      exact (abs_le.mpr ⟨by cast_nlinarith [Nat.le_of_lt_succ t.2.isLt],
        by cast_nlinarith [Nat.le_of_lt_succ t.2.isLt]⟩).trans hδ

/-- No constant below two bounds the additive-payment repair radius by the joint-payment
radius uniformly, even for finite type spaces and exactly implementable component allocations.
The witnesses use `c = 1`, positive error `k`, and `k ≥ 2`. -/
theorem exists_separation_above {C : ℝ} (hC : C < 2) :
    ∃ k : ℕ, 2 ≤ k ∧
      (∃ q : Fin (k + 2) × Fin (k + 1) → ℝ,
        (∀ t r, firstValue k (k : ℝ) t.1 r.1 +
          secondValue k (k : ℝ) t.2 r.2 - q r ≤ -q t + (k : ℝ)) ∧
        ∀ t, |q t| ≤ (k : ℝ) / 2) ∧
      ∀ (a : Fin (k + 2) → ℝ) (b : Fin (k + 1) → ℝ) (δ : ℝ),
        (∀ t r : Fin (k + 2) × Fin (k + 1),
          firstValue k (k : ℝ) t.1 r.1 + secondValue k (k : ℝ) t.2 r.2 -
            (a r.1 + b r.2) ≤ -(a t.1 + b t.2) + (k : ℝ)) →
        (∀ t : Fin (k + 2) × Fin (k + 1), |a t.1 + b t.2| ≤ δ) →
        C * ((k : ℝ) / 2) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 - C))
  have hn' : 1 < (n : ℝ) * (2 - C) := (div_lt_iff₀ (sub_pos.mpr hC)).mp hn
  refine ⟨n + 2, by omega, (exists_joint_payment_iff (n + 2) (by omega) (by positivity)).2 le_rfl,
    fun a b δ hic hb => ?_⟩
  have hδ : (2 * ((n + 2 : ℕ) : ℝ) - 1) / 2 ≤ δ := by
    simpa only [mul_one] using
      (exists_additive_payment_iff (n + 2) (by omega) (c := 1) (δ := δ) zero_le_one).1
        ⟨a, b, by simpa only [mul_one] using hic, hb⟩
  cast_nlinarith

end Cslib.GameTheory.Mechanism.ApproximateSeparation
