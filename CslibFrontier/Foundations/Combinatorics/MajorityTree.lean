/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ternary majority trees and counting amplification

A *majority tree* (`Cslib.majTree`) of depth `L` combines `3 ^ L` outcomes by repeated majorities
of three, `maj3 a b c = if a = b then a else c`, which is right whenever two of its arguments are.
If a single outcome errs on at most a `ρ` fraction of a finite sample space, the tree errs on at
most a `(3 * ρ) ^ (2 ^ L) / 3` fraction of the `3 ^ L`-tuples (`Cslib.card_majTree_ne_le`). For
`3 * ρ ≤ 1 / 2` this is below `2 ^ (-2 ^ L)`, so by a union bound one fixed choice of the `3 ^ L`
outcomes is right on every element of a set of at most `2 ^ (2 ^ L)` targets
(`Cslib.exists_forall_majTree_eq`). Majority trees replace a Chernoff bound by a counting argument
and need only equality tests to evaluate [Arora and Barak, Chapter 19][AroraBarak09].

The same bounds hold over weighted outcomes, where a tuple carries the product of the weights of
its entries (`Cslib.sum_majTree_ne_le`, `Cslib.exists_forall_majTree_eq_of_sum`); unit weights
give the counting forms. One level maps the missed weight `B` to at most `3 B² T - 2 B³`
(`Cslib.sum_majTree_succ_ne_le`), the weight on which two of three independent subtrees miss.
Over a probability vector this also amplifies a small advantage: if every input is missed with
probability at most `1/2 - ε`, inner trees of depth `m₁ + 1` with `(11/8)^m₁ ε ≥ 1/4` push the
error below `1/6`, and an outer tree corrects a whole set (`Cslib.exists_forall_majTree_majTree_eq`,
Valiant's amplification [Valiant1984Majority] in the form of [ChukhinKulikovMihajlinSmal2026],
Lemma 3.7).

## Main definitions

* `Cslib.maj3`, `Cslib.majTree`: majorities of three and majority trees.
* `Cslib.tripleEquiv`: the splitting of `3 ^ (L + 1)` indices into three blocks of `3 ^ L`.

## Main results

* `Cslib.card_majTree_ne_le`, `Cslib.sum_majTree_ne_le`: amplification by majority trees.
* `Cslib.sum_majTree_succ_ne_le`: one level of a majority tree over weighted outcomes.
* `Cslib.exists_forall_majTree_eq`, `Cslib.exists_forall_majTree_eq_of_sum`: one choice of
  outcomes is right across a whole set.
* `Cslib.exists_forall_majTree_majTree_eq`: Valiant's amplification from advantage `ε`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09], Chapter 19
* [L. G. Valiant, *Short monotone formulae for the majority function*][Valiant1984Majority]
* [ChukhinKulikovMihajlinSmal2026], Lemma 3.7
-/

@[expose] public section

namespace Cslib

open Finset

variable {α : Type*} [DecidableEq α]

/-- The majority of three, right whenever two of its arguments are: `a` if `a = b`, else `c`. -/
def maj3 (a b c : α) : α := if a = b then a else c

/-- If `maj3 a b c` misses `y`, then two of `a`, `b`, `c` miss `y`. -/
theorem two_ne_of_maj3_ne {a b c y : α} (h : maj3 a b c ≠ y) :
    (a ≠ y ∧ b ≠ y) ∨ (a ≠ y ∧ c ≠ y) ∨ (b ≠ y ∧ c ≠ y) := by
  unfold maj3 at h
  split_ifs at h with hab
  · exact Or.inl ⟨h, hab ▸ h⟩
  · exact if ha : a = y then Or.inr (Or.inr ⟨ha ▸ Ne.symm hab, h⟩) else Or.inr (Or.inl ⟨ha, h⟩)

/-- The splitting of `3 ^ (L + 1)` leaves into three blocks of `3 ^ L`. -/
def tripleEquiv (L : ℕ) : Fin 3 × Fin (3 ^ L) ≃ Fin (3 ^ (L + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' 3 L).symm)

/-- **A majority tree** of depth `L` over `3 ^ L` values: the majority of three of the trees over
the three blocks. -/
def majTree : (L : ℕ) → (Fin (3 ^ L) → α) → α
  | 0, f => f ⟨0, by simp⟩
  | L + 1, f => maj3 (majTree L fun k => f (tripleEquiv L (0, k)))
      (majTree L fun k => f (tripleEquiv L (1, k))) (majTree L fun k => f (tripleEquiv L (2, k)))

/-! ### Majority trees over weighted outcomes

Each outcome `ω` carries a weight `w ω ≥ 0`, and a tuple `V` of outcomes the product weight
`∏ i, w (V i)`: for a probability vector `w` these are independent draws, and for `w = 1` the
weights count tuples. -/

section Weighted

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- Summing a product of one function of each of three coordinates over all triples. -/
private theorem sum_fin_three_mul {β : Type*} [Fintype β] (f g h : β → ℝ) :
    ∑ U : Fin 3 → β, f (U 0) * g (U 1) * h (U 2) = (∑ b, f b) * (∑ b, g b) * ∑ b, h b := by
  simpa [Fin.prod_univ_three] using (Fintype.prod_sum (fun j : Fin 3 => ![f, g, h] j)).symm

/-- A majority tree of depth `0` is its single leaf. -/
private theorem sum_majTree_zero_ne (w : Ω → ℝ) (val : Ω → α) (y : α) :
    ∑ V : Fin (3 ^ 0) → Ω with majTree 0 (val ∘ V) ≠ y, ∏ i, w (V i) =
      ∑ ω with val ω ≠ y, w ω := by
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Ω) _ _ fun V => ?_
  rw [show (∏ i : Fin (3 ^ 0), w (V i)) = w (V ⟨0, Nat.one_pos⟩) from Fin.prod_univ_one _]
  rfl

/-- **One level of a majority tree** over weighted outcomes. If the subtrees of depth `L` miss `y`
on tuples of total weight `B`, out of the total weight `T = (∑ ω, w ω) ^ (3 ^ L)`, then the tree
of depth `L + 1` misses `y` on weight at most `3 B² T - 2 B³`, the weight on which at least two of
its three independent subtrees miss. For `T = 1` this is the error `q ↦ q² (3 - 2q)` of a
three-input majority of independent votes. -/
theorem sum_majTree_succ_ne_le (hw : ∀ ω, 0 ≤ w ω) (val : Ω → α) (y : α) (L : ℕ) :
    ∑ V : Fin (3 ^ (L + 1)) → Ω with majTree (L + 1) (val ∘ V) ≠ y, ∏ i, w (V i) ≤
      3 * (∑ V : Fin (3 ^ L) → Ω with majTree L (val ∘ V) ≠ y, ∏ i, w (V i)) ^ 2 *
          (∑ ω, w ω) ^ 3 ^ L -
        2 * (∑ V : Fin (3 ^ L) → Ω with majTree L (val ∘ V) ≠ y, ∏ i, w (V i)) ^ 3 := by
  classical
  set P : (Fin (3 ^ L) → Ω) → ℝ := fun U => ∏ k, w (U k)
  set Q : (Fin (3 ^ L) → Ω) → ℝ := fun U => if majTree L (val ∘ U) ≠ y then P U else 0
  let e : (Fin (3 ^ (L + 1)) → Ω) ≃ (Fin 3 → Fin (3 ^ L) → Ω) :=
    (Equiv.arrowCongr (tripleEquiv L).symm (Equiv.refl Ω)).trans (Equiv.curry _ _ _)
  have hprod (V) : ∏ i, w (V i) = P (e V 0) * P (e V 1) * P (e V 2) := by
    rw [← Fin.prod_univ_three (fun j => P (e V j)),
      ← Fintype.prod_prod_type' (fun j k => w (e V j k))]
    exact (Fintype.prod_equiv (tripleEquiv L) _ _ fun _ => rfl).symm
  calc ∑ V : Fin (3 ^ (L + 1)) → Ω with majTree (L + 1) (val ∘ V) ≠ y, ∏ i, w (V i)
      = ∑ U : Fin 3 → Fin (3 ^ L) → Ω,
          if maj3 (majTree L (val ∘ U 0)) (majTree L (val ∘ U 1)) (majTree L (val ∘ U 2)) ≠ y
          then P (U 0) * P (U 1) * P (U 2) else 0 := by
        rw [sum_filter, ← e.sum_comp]
        exact sum_congr rfl fun V _ => if_congr Iff.rfl (hprod V) rfl
    _ ≤ ∑ U : Fin 3 → Fin (3 ^ L) → Ω,
          (Q (U 0) * Q (U 1) * P (U 2) + Q (U 0) * P (U 1) * Q (U 2) +
            P (U 0) * Q (U 1) * Q (U 2) - 2 * (Q (U 0) * Q (U 1) * Q (U 2))) := by
        refine sum_le_sum fun U _ => ?_
        have hP (j) : 0 ≤ P (U j) := prod_nonneg fun _ _ => hw _
        have : 0 ≤ P (U 0) * P (U 1) * P (U 2) := mul_nonneg (mul_nonneg (hP 0) (hP 1)) (hP 2)
        dsimp only [Q, maj3]
        split_ifs <;> grind
    _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
          sum_fin_three_mul, sum_fin_three_mul, sum_fin_three_mul, sum_fin_three_mul]
        simp only [P, Q, ← sum_filter, ← Fintype.sum_pow]
        ring

/-- **Amplification by majority trees** over weighted outcomes. If the outcomes `ω` with
`val ω ≠ y` have at most a `ρ` fraction of the total weight, then the tuples of `3 ^ L` outcomes
that make the majority tree miss `y` have at most a `(3 * ρ) ^ (2 ^ L) / 3` fraction. -/
theorem sum_majTree_ne_le (hw : ∀ ω, 0 ≤ w ω) (val : Ω → α) (y : α) {ρ : ℝ}
    (hρ : ∑ ω with val ω ≠ y, w ω ≤ ρ * ∑ ω, w ω) (L : ℕ) :
    ∑ V : Fin (3 ^ L) → Ω with majTree L (val ∘ V) ≠ y, ∏ i, w (V i) ≤
      (3 * ρ) ^ (2 ^ L) / 3 * (∑ ω, w ω) ^ (3 ^ L) := by
  induction L with
  | zero =>
    rw [sum_majTree_zero_ne]
    simpa using hρ
  | succ L ih =>
    have hB0 : 0 ≤ ∑ V : Fin (3 ^ L) → Ω with majTree L (val ∘ V) ≠ y, ∏ i, w (V i) :=
      sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _
    have hT0 : 0 ≤ (∑ ω, w ω) ^ 3 ^ L := pow_nonneg (sum_nonneg fun _ _ => hw _) _
    calc _ ≤ _ := sum_majTree_succ_ne_le hw val y L
      _ ≤ 3 * ((3 * ρ) ^ (2 ^ L) / 3 * (∑ ω, w ω) ^ 3 ^ L) ^ 2 * (∑ ω, w ω) ^ 3 ^ L :=
          (sub_le_self _ (by positivity)).trans (by gcongr)
      _ = _ := by
          rw [pow_succ 2 L, pow_mul, pow_succ 3 L, pow_mul]
          ring

/-- **Amplification by majority trees.** If at most a `ρ` fraction of the outcomes `ω` have
`val ω ≠ y`, then at most a `(3 * ρ) ^ (2 ^ L) / 3` fraction of the tuples of `3 ^ L` outcomes
make the majority tree miss `y`. This is `sum_majTree_ne_le` with unit weights. -/
theorem card_majTree_ne_le {Ω : Type*} [Fintype Ω] (val : Ω → α) (y : α)
    {ρ : ℝ} (hρ : (#{ω | val ω ≠ y} : ℝ) ≤ ρ * Fintype.card Ω) (L : ℕ) :
    (#{V : Fin (3 ^ L) → Ω | majTree L (val ∘ V) ≠ y} : ℝ) ≤
      (3 * ρ) ^ (2 ^ L) / 3 * Fintype.card Ω ^ (3 ^ L) := by
  simpa using sum_majTree_ne_le (w := fun _ : Ω => (1 : ℝ)) (fun _ => zero_le_one) val y
    (by simpa using hρ) L

/-- **One choice of outcomes corrects a whole set**, over weighted outcomes. Let `val x`, for each
`x` in a set `S` of at most `2 ^ (2 ^ L)` inputs, miss `target x` on at most a `ρ` fraction of the
total weight, with `3 * ρ ≤ 1 / 2`. Then some tuple of `3 ^ L` outcomes makes the majority tree
right at every `x ∈ S`. -/
theorem exists_forall_majTree_eq_of_sum {X : Type*} (hw : ∀ ω, 0 ≤ w ω) (hpos : 0 < ∑ ω, w ω)
    (S : Finset X) (val : X → Ω → α) (target : X → α) {ρ : ℝ}
    (hρ : ∀ x ∈ S, ∑ ω with val x ω ≠ target x, w ω ≤ ρ * ∑ ω, w ω)
    (h3 : 3 * ρ ≤ 1 / 2) {L : ℕ} (hS : #S ≤ 2 ^ (2 ^ L)) :
    ∃ V : Fin (3 ^ L) → Ω, ∀ x ∈ S, majTree L (val x ∘ V) = target x := by
  classical
  by_contra! hcon
  obtain ⟨ω₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨x₀, hx₀, -⟩ := hcon fun _ => ω₀
  have hρ0 : 0 ≤ ρ :=
    nonneg_of_mul_nonneg_left ((sum_nonneg fun _ _ => hw _).trans (hρ x₀ hx₀)) hpos
  set T := (∑ ω, w ω) ^ (3 ^ L)
  have hT : 0 < T := pow_pos hpos (3 ^ L)
  refine lt_irrefl T ?_
  calc T = ∑ V : Fin (3 ^ L) → Ω, ∏ i, w (V i) := Fintype.sum_pow w _
    _ ≤ ∑ V : Fin (3 ^ L) → Ω, ∑ x ∈ S,
          if majTree L (val x ∘ V) ≠ target x then ∏ i, w (V i) else 0 :=
        sum_le_sum fun V _ => (hcon V).elim fun x ⟨hx, hne⟩ => by
          simpa only [hne, ne_eq, not_false_eq_true, ↓reduceIte] using
            single_le_sum
              (f := fun x => if majTree L (val x ∘ V) ≠ target x then ∏ i, w (V i) else 0)
              (fun _ _ => by split_ifs <;> [exact prod_nonneg fun _ _ => hw _; exact le_rfl]) hx
    _ = ∑ x ∈ S, ∑ V : Fin (3 ^ L) → Ω with majTree L (val x ∘ V) ≠ target x, ∏ i, w (V i) := by
        rw [sum_comm]
        simp only [sum_filter]
    _ ≤ ∑ _x ∈ S, (3 * ρ) ^ (2 ^ L) / 3 * T :=
        sum_le_sum fun x hx => sum_majTree_ne_le hw (val x) (target x) (hρ x hx) L
    _ = (#S : ℝ) * (3 * ρ) ^ (2 ^ L) / 3 * T := by
        rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_assoc']
    _ ≤ (2 : ℝ) ^ (2 ^ L) * (1 / 2) ^ (2 ^ L) / 3 * T := by
        gcongr
        exact_mod_cast hS
    _ < T := by
        rw [← mul_pow, mul_one_div_cancel two_ne_zero, one_pow]
        linarith

/-- **One choice of randomness corrects a whole set.** Let a randomized procedure `val x`, for
each `x` in a set `S` of at most `2 ^ (2 ^ L)` inputs, miss `target x` on at most a `ρ` fraction of
its outcomes, with `3 * ρ ≤ 1 / 2`. Then some tuple of `3 ^ L` outcomes makes the majority tree
right at every `x ∈ S`. This is `exists_forall_majTree_eq_of_sum` with unit weights. -/
theorem exists_forall_majTree_eq {X Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (S : Finset X) (val : X → Ω → α) (target : X → α) {ρ : ℝ}
    (hρ : ∀ x ∈ S, (#{ω | val x ω ≠ target x} : ℝ) ≤ ρ * Fintype.card Ω)
    (h3 : 3 * ρ ≤ 1 / 2) {L : ℕ} (hS : #S ≤ 2 ^ (2 ^ L)) :
    ∃ V : Fin (3 ^ L) → Ω, ∀ x ∈ S, majTree L (val x ∘ V) = target x :=
  exists_forall_majTree_eq_of_sum (w := fun _ : Ω => (1 : ℝ)) (fun _ => zero_le_one)
    (by simpa using Fintype.card_pos) S val target (fun x hx => by simpa using hρ x hx) h3 hS

/-! ### Amplification from a small advantage -/

/-- The three-input majority error `q ↦ q² (3 - 2q)` is monotone on `[0, 1]`. -/
private theorem majErr_mono {e a : ℝ} (he : 0 ≤ e) (hea : e ≤ a) (ha : a ≤ 1) :
    3 * e ^ 2 - 2 * e ^ 3 ≤ 3 * a ^ 2 - 2 * a ^ 3 := by
  have : 0 ≤ 2 * a * (1 - a) + 2 * e * (1 - e) + a * (1 - e) + e * (1 - a) := by nlinarith
  nlinarith

/-- Along the levels of a majority tree over a probability vector `w`, the advantage over `1/2`
grows by `11/8` per level until it reaches `1/4`. -/
private theorem sum_majTree_ne_le_half_sub (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (val : Ω → α) (y : α) {ε : ℝ} (hε : 0 ≤ ε) (h : ∑ ω with val ω ≠ y, w ω ≤ 1 / 2 - ε)
    (L : ℕ) : ∑ V : Fin (3 ^ L) → Ω with majTree L (val ∘ V) ≠ y, ∏ i, w (V i) ≤
      1 / 2 - min (1 / 4) ((11 / 8) ^ L * ε) := by
  induction L with
  | zero =>
    rw [sum_majTree_zero_ne, pow_zero, one_mul]
    linarith [min_le_right (1 / 4 : ℝ) ε]
  | succ L ih =>
    set c := min (1 / 4) ((11 / 8) ^ L * ε)
    have hc0 : 0 ≤ c := le_min (by norm_num) (by positivity)
    have hc1 : c ≤ 1 / 4 := min_le_left _ _
    have hstep := by simpa only [hw1, one_pow, mul_one] using sum_majTree_succ_ne_le hw val y L
    have hmono := majErr_mono (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _) ih (by linarith)
    have hmin : min (1 / 4) ((11 / 8) ^ (L + 1) * ε) ≤ 11 / 8 * c :=
      (mul_min_of_nonneg (1 / 4) ((11 / 8) ^ L * ε) (by norm_num : (0 : ℝ) ≤ 11 / 8)).symm ▸
        min_le_min (by norm_num) (le_of_eq (by rw [pow_succ', mul_assoc]))
    have hsq : 2 * c ^ 2 ≤ 1 / 8 := by nlinarith
    nlinarith

/-- **Valiant's amplification** [Valiant1984Majority] over a probability vector `w`, in the form
of [ChukhinKulikovMihajlinSmal2026], Lemma 3.7 (printed p. 8; PDF p. 9). Let `val x` miss
`target x` on weight at most `1/2 - ε`, for each `x` in a set `S` of at most `2 ^ (2 ^ m₂)` inputs.
If `(11/8) ^ m₁ * ε ≥ 1/4`, some majority tree of depth `m₂` over majority trees of depth `m₁ + 1`
is right at every `x ∈ S`: the inner trees raise the advantage to `1/4` and then push the error
below `1/6`, and the outer tree is `exists_forall_majTree_eq_of_sum`. -/
theorem exists_forall_majTree_majTree_eq {X : Type*} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (S : Finset X) (val : X → Ω → α) (target : X → α) {ε : ℝ}
    (h : ∀ x ∈ S, ∑ ω with val x ω ≠ target x, w ω ≤ 1 / 2 - ε)
    {m₁ m₂ : ℕ} (hm₁ : 1 / 4 ≤ (11 / 8) ^ m₁ * ε) (hS : #S ≤ 2 ^ (2 ^ m₂)) :
    ∃ V : Fin (3 ^ m₂) → Fin (3 ^ (m₁ + 1)) → Ω,
      ∀ x ∈ S, majTree m₂ (fun i => majTree (m₁ + 1) (val x ∘ V i)) = target x := by
  have hε : 0 ≤ ε :=
    nonneg_of_mul_nonneg_right (by linarith : (0 : ℝ) ≤ (11 / 8) ^ m₁ * ε) (by positivity)
  have hw1' : ∑ U : Fin (3 ^ (m₁ + 1)) → Ω, ∏ i, w (U i) = 1 := by
    rw [← Fintype.sum_pow, hw1, one_pow]
  refine exists_forall_majTree_eq_of_sum (fun _ => prod_nonneg fun _ _ => hw _)
    (hw1'.symm ▸ zero_lt_one) S (fun x U => majTree (m₁ + 1) (val x ∘ U)) target (ρ := 5 / 32)
    (fun x hx => ?_) (by norm_num) hS
  rw [hw1', mul_one]
  have hm := (min_eq_left hm₁) ▸ sum_majTree_ne_le_half_sub hw hw1 (val x) (target x) hε (h x hx) m₁
  have hstep := by
    simpa only [hw1, one_pow, mul_one] using sum_majTree_succ_ne_le hw (val x) (target x) m₁
  exact (hstep.trans (majErr_mono (a := 1 / 4) (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hw _)
    (hm.trans (by norm_num)) (by norm_num))).trans (by norm_num)

end Weighted

end Cslib
