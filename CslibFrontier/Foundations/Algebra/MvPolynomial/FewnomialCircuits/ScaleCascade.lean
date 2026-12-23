/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Card

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuits.GaleCircuits
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scale Cascade for Sharp `n + 1` Gale Logarithmic Master Functions

This module constructs, for every `k : ℕ`, an integer-weighted 1D Gale logarithmic master function
`c + ∑ j : Fin (k + 1), w j * log (b j + s)` with `w 0 = 1`, `w 1 = -2` (when `k ≥ 1`), and
`k + 2` strictly increasing non-negative sample points at which its sign strictly alternates.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.ScaleCascade`: inductive bundle of integer weights `w`, strictly
  increasing shifts `b`, constant offset `c`, and `k + 2` strictly alternating sign-change nodes
  `t`.
* `Cslib.ForMathlib.MvPolynomial.scaleCascade`: inductive construction of `ScaleCascade k` for all
  `k : ℕ`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.scaleCascade_zeros_eq`: every `sc : ScaleCascade n` has
  **exactly `n + 1`** zeros in its positivity chamber, and every zero is simple (its derivative is
  nonzero).

## Implementation notes

Each inductive step (`scaleCascadeSucc`) appends one far-out pole `bNew` with weight `±(|W| + 1)`
and absorbs `wNew * log bNew` into `c'`, so the perturbation `wNew * log (1 + s / bNew)` stays
smaller than half the minimum absolute value at all existing nodes (`scaleCascadeSucc_same_sign`)
while dominating asymptotically at a sufficiently large new node `tNew`
(`scaleCascadeSucc_asymptotic_approx`).

Simplicity of all `n + 1` zeros follows directly from `galeLogMaster_deriv_ne_zero_of_ncard_eq`
in `GaleCircuits`.

## References

* F. Bihan, *J. London Math. Soc.* 75(1):116-132, 2007 (arXiv:math/0509219, Theorem A p. 2 and
  Theorem 3.7 p. 17).
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open Finset
open scoped BigOperators

/-- Inductive data for a 1D integer-weighted Gale logarithmic master function
`Φ(s) = c + ∑ j, w j * log (b j + s)` exhibiting `k + 1` strict sign changes on `[0, ∞)`. -/
structure ScaleCascade (k : ℕ) where
  /-- Integer weights on the `k + 1` affine logarithmic terms. -/
  w : Fin (k + 1) → ℤ
  /-- Strictly increasing positive shifts `1 = b 0 < b 1 < ⋯ < b k`. -/
  b : Fin (k + 1) → ℝ
  /-- Constant offset of the master function. -/
  c : ℝ
  /-- Strictly increasing non-negative sample points `0 ≤ t 0 < ⋯ < t (k + 1)`. -/
  t : Fin (k + 2) → ℝ
  /-- Normalization of the leading weight. -/
  hw0 : w 0 = 1
  /-- Normalization of the second weight for `k ≥ 1`, used by the monomial lifting map. -/
  hw1 : ∀ hk : 1 ≤ k, w ⟨1, Nat.lt_succ_of_le hk⟩ = -2
  /-- Normalization of the smallest shift. -/
  hb0 : b 0 = 1
  /-- Shifts are strictly increasing. -/
  hb_mono : StrictMono b
  /-- First sample point is non-negative. -/
  ht0 : 0 ≤ t 0
  /-- Sample points are strictly increasing. -/
  ht_mono : StrictMono t
  /-- Consecutive sample points have opposite strict signs under the master function. -/
  hsign : ∀ ν : Fin (k + 1),
    (c + ∑ j : Fin (k + 1), (w j : ℝ) * Real.log (b j + t ν.castSucc)) *
      (c + ∑ j : Fin (k + 1), (w j : ℝ) * Real.log (b j + t ν.succ)) < 0

/-- Evaluation of the 1D Gale logarithmic master function attached to a scale cascade. -/
private noncomputable def ScaleCascade.eval {k : ℕ} (sc : ScaleCascade k) (s : ℝ) : ℝ :=
  sc.c + ∑ j : Fin (k + 1), (sc.w j : ℝ) * Real.log (sc.b j + s)

/-- Positivity-chamber zero set of a scale cascade's logarithmic master function. -/
noncomputable abbrev ScaleCascade.zeroSet {k : ℕ} (sc : ScaleCascade k) : Set ℝ :=
  {s : ℝ | (∀ j : Fin (k + 1), 0 < sc.b j + s) ∧
    sc.c + ∑ j : Fin (k + 1), (sc.w j : ℝ) * Real.log (sc.b j + s) = 0}

/-! ### Basic properties and sign helpers -/

section Helpers

private lemma mul_pos_of_abs_sub_lt_abs {x y : ℝ} (h : |x - y| < |y|) : 0 < x * y := by
  rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hy] at h
    have hy_pos : 0 < y := lt_of_le_of_lt (abs_nonneg _) h
    have hx_pos : 0 < x := by linarith [(abs_lt.mp h).1]
    exact mul_pos hx_pos hy_pos
  · rw [abs_of_neg hy] at h
    have hx_neg : x < 0 := by linarith [(abs_lt.mp h).2]
    exact mul_pos_of_neg_of_neg hx_neg hy

private lemma mul_neg_of_same_sign {x₁ y₁ x₂ y₂ : ℝ}
    (h₁ : 0 < x₁ * y₁) (h₂ : 0 < x₂ * y₂) (hy : y₁ * y₂ < 0) :
    x₁ * x₂ < 0 := by
  have hprod : 0 < (x₁ * x₂) * (y₁ * y₂) := by
    calc
      0 < (x₁ * y₁) * (x₂ * y₂) := mul_pos h₁ h₂
      _ = (x₁ * x₂) * (y₁ * y₂) := by ring
  by_contra hge
  have hle : (x₁ * x₂) * (y₁ * y₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hge) (le_of_lt hy)
  linarith

private lemma ScaleCascade.eval_t_ne_zero {k : ℕ} (sc : ScaleCascade k) (m : Fin (k + 2)) :
    sc.eval (sc.t m) ≠ 0 := by
  rcases Fin.eq_zero_or_eq_succ m with rfl | ⟨ν, rfl⟩
  · intro h0
    have hs := sc.hsign 0
    change sc.eval (sc.t (0 : Fin (k + 1)).castSucc) * sc.eval (sc.t (0 : Fin (k + 1)).succ) < 0
      at hs
    have hcast : (0 : Fin (k + 1)).castSucc = 0 := rfl
    rw [hcast, h0, zero_mul] at hs
    exact lt_irrefl 0 hs
  · intro h0
    have hs := sc.hsign ν
    change sc.eval (sc.t ν.castSucc) * sc.eval (sc.t ν.succ) < 0 at hs
    rw [h0, mul_zero] at hs
    exact lt_irrefl 0 hs

private lemma ScaleCascade.b_ge_one {k : ℕ} (sc : ScaleCascade k) (j : Fin (k + 1)) :
    1 ≤ sc.b j := by
  rw [← sc.hb0]
  exact sc.hb_mono.monotone (Fin.zero_le j)

private lemma ScaleCascade.t_nonneg {k : ℕ} (sc : ScaleCascade k) (m : Fin (k + 2)) :
    0 ≤ sc.t m :=
  le_trans sc.ht0 (sc.ht_mono.monotone (Fin.zero_le m))

/-- At a sufficiently large shift `bNew`, adding `(wNew : ℝ) * log (1 + s / bNew)` preserves the
sign of `sc.eval` at every existing sample point `sc.t m`. -/
private lemma scaleCascadeSucc_same_sign {k : ℕ} (sc : ScaleCascade k)
    (wNew : ℤ) (hwNew_ne : wNew ≠ 0) (bNew : ℝ)
    (hbNew_pos : 0 < bNew)
    (hbNew_bound :
      2 * |(wNew : ℝ)| * (sc.t (Fin.last (k + 1)) + 1) /
        (Finset.univ.inf' Finset.univ_nonempty fun m : Fin (k + 2) => |sc.eval (sc.t m)|) < bNew)
    (m : Fin (k + 2)) :
    0 < (sc.eval (sc.t m) + (wNew : ℝ) * Real.log (1 + sc.t m / bNew)) * sc.eval (sc.t m) := by
  let tLast := sc.t (Fin.last (k + 1))
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin (k + 2) => |sc.eval (sc.t i)|
  have hη_pos : 0 < η :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => abs_pos.mpr (sc.eval_t_ne_zero i)
  have hwNew_abs_pos : 0 < |(wNew : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hwNew_ne)
  apply mul_pos_of_abs_sub_lt_abs
  have hdiff :
      sc.eval (sc.t m) + (wNew : ℝ) * Real.log (1 + sc.t m / bNew) - sc.eval (sc.t m) =
        (wNew : ℝ) * Real.log (1 + sc.t m / bNew) := by
    ring
  rw [hdiff, abs_mul]
  have htm_nonneg : 0 ≤ sc.t m := sc.t_nonneg m
  have hquot_nonneg : 0 ≤ sc.t m / bNew := div_nonneg htm_nonneg hbNew_pos.le
  have hlog_nonneg : 0 ≤ Real.log (1 + sc.t m / bNew) := Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + sc.t m / bNew) ≤ (tLast + 1) / bNew := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + sc.t m / bNew)
    have h2 : sc.t m / bNew ≤ (tLast + 1) / bNew :=
      div_le_div_of_nonneg_right (by linarith [sc.ht_mono.monotone (Fin.le_last m)]) hbNew_pos.le
    linarith
  rw [abs_of_nonneg hlog_nonneg]
  have hmul_lt : |(wNew : ℝ)| * ((tLast + 1) / bNew) < η / 2 := by
    have h1 : 2 * |(wNew : ℝ)| * (tLast + 1) < bNew * η := (div_lt_iff₀ hη_pos).mp hbNew_bound
    have h2 : |(wNew : ℝ)| * (tLast + 1) < (η / 2) * bNew := by linarith
    have h3 : |(wNew : ℝ)| * (tLast + 1) / bNew < η / 2 := (div_lt_iff₀ hbNew_pos).mpr h2
    rw [← mul_div_assoc]
    exact h3
  have hη_le : η ≤ |sc.eval (sc.t m)| := Finset.inf'_le _ (Finset.mem_univ m)
  have hprod_le :
      |(wNew : ℝ)| * Real.log (1 + sc.t m / bNew) ≤ |(wNew : ℝ)| * ((tLast + 1) / bNew) :=
    mul_le_mul_of_nonneg_left hlog_le hwNew_abs_pos.le
  linarith

/-- For `tNew ≥ bNew` and `b' j ∈ [1, bNew]`, the logarithmic master function agrees with
`(∑ j, w' j) * log tNew` within the uniform error bound
`Merr = |c'| + (∑ j, |w' j| * log 2) + 1`. -/
private lemma scaleCascadeSucc_asymptotic_approx {m : ℕ}
    (w' : Fin m → ℤ) (b' : Fin m → ℝ) (c' bNew tNew : ℝ)
    (htNew_pos : 0 < tNew) (hbNew_le : bNew ≤ tNew)
    (hb'_bounds : ∀ j : Fin m, 1 ≤ b' j ∧ b' j ≤ bNew) :
    |(c' + ∑ j : Fin m, (w' j : ℝ) * Real.log (b' j + tNew)) -
      ((∑ j : Fin m, w' j : ℤ) : ℝ) * Real.log tNew| <
      |c'| + (∑ j : Fin m, |(w' j : ℝ)| * Real.log 2) + 1 := by
  have hdecomp :
      (c' + ∑ j : Fin m, (w' j : ℝ) * Real.log (b' j + tNew)) -
        ((∑ j : Fin m, w' j : ℤ) : ℝ) * Real.log tNew =
        c' + ∑ j : Fin m, (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew) := by
    sum_ring [Int.cast_sum]
  rw [hdecomp]
  have hterm_le : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      |(w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew)| ≤
        |(w' j : ℝ)| * Real.log 2 := by
    intro j _
    rcases hb'_bounds j with ⟨hb1, hble⟩
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hlo : Real.log tNew ≤ Real.log (b' j + tNew) :=
      Real.log_le_log htNew_pos (by linarith)
    have hhi : Real.log (b' j + tNew) ≤ Real.log 2 + Real.log tNew := by
      rw [← Real.log_mul (by norm_num) htNew_pos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hsum_abs :
      |∑ j : Fin m, (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew)| ≤
        ∑ j : Fin m, |(w' j : ℝ)| * Real.log 2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
  have htri := abs_add_le c'
    (∑ j : Fin m, (w' j : ℝ) * (Real.log (b' j + tNew) - Real.log tNew))
  linarith

end Helpers

/-! ### Inductive construction of `ScaleCascade k` -/

section Construction

private noncomputable def scaleCascadeZero : ScaleCascade 0 where
  w := fun _ => 1
  b := fun _ => 1
  c := -Real.log 2
  t := fun i => if i.val = 0 then 0 else 2
  hw0 := rfl
  hw1 := fun hk => absurd hk (by omega)
  hb0 := rfl
  hb_mono := fun i j hij => absurd hij (by omega)
  ht0 := by norm_num
  ht_mono := by
    intro i j hij
    have hi : i.val = 0 := by omega
    have hj : j.val ≠ 0 := by omega
    simp only [hi, hj, ↓reduceIte]
    norm_num
  hsign := by
    intro ν
    have hν : ν = 0 := Fin.ext (by omega)
    subst hν
    have hsum1 :
        (∑ j : Fin (0 + 1), ((1 : ℤ) : ℝ) *
          Real.log ((1 : ℝ) + if (0 : Fin (0 + 1)).castSucc.val = 0 then 0 else 2)) = 0 := by
      rw [Fin.sum_univ_one]
      simp
    have hsum2 :
        (∑ j : Fin (0 + 1), ((1 : ℤ) : ℝ) *
          Real.log ((1 : ℝ) + if (0 : Fin (0 + 1)).succ.val = 0 then 0 else 2)) =
          Real.log (1 + 2) := by
      rw [Fin.sum_univ_one]
      simp
    rw [hsum1, hsum2, add_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog23 : Real.log 2 < Real.log (1 + 2) := Real.log_lt_log (by norm_num) (by norm_num)
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

private noncomputable def scaleCascadeSuccWNew {k : ℕ} (sc : ScaleCascade k) : ℤ :=
  let W : ℤ := ∑ j : Fin (k + 1), sc.w j
  if 0 < sc.eval (sc.t (Fin.last (k + 1))) then -(|W| + 1) else |W| + 1

private noncomputable def scaleCascadeSuccBNew {k : ℕ} (sc : ScaleCascade k) : ℝ :=
  let wNew := scaleCascadeSuccWNew sc
  let tLast := sc.t (Fin.last (k + 1))
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty fun m : Fin (k + 2) => |sc.eval (sc.t m)|
  max (sc.b (Fin.last k) + 1) (2 * |(wNew : ℝ)| * (tLast + 1) / η + 1)

private noncomputable def scaleCascadeSuccW {k : ℕ} (sc : ScaleCascade k) : Fin (k + 2) → ℤ :=
  fun j => if hj : j.val < k + 1 then sc.w ⟨j.val, hj⟩ else scaleCascadeSuccWNew sc

private noncomputable def scaleCascadeSuccB {k : ℕ} (sc : ScaleCascade k) : Fin (k + 2) → ℝ :=
  fun j => if hj : j.val < k + 1 then sc.b ⟨j.val, hj⟩ else scaleCascadeSuccBNew sc

private noncomputable def scaleCascadeSuccC {k : ℕ} (sc : ScaleCascade k) : ℝ :=
  sc.c - (scaleCascadeSuccWNew sc : ℝ) * Real.log (scaleCascadeSuccBNew sc)

private noncomputable def scaleCascadeSuccTNew {k : ℕ} (sc : ScaleCascade k) : ℝ :=
  let Merr : ℝ := |scaleCascadeSuccC sc| +
    (∑ j : Fin (k + 2), |(scaleCascadeSuccW sc j : ℝ)| * Real.log 2) + 1
  max (sc.t (Fin.last (k + 1)) + 1) (max (scaleCascadeSuccBNew sc) (Real.exp Merr))

private noncomputable def scaleCascadeSuccT {k : ℕ} (sc : ScaleCascade k) : Fin (k + 3) → ℝ :=
  fun m => if hm : m.val < k + 2 then sc.t ⟨m.val, hm⟩ else scaleCascadeSuccTNew sc

private theorem scaleCascadeSucc_hw1 (k : ℕ) (sc : ScaleCascade k) :
    scaleCascadeSuccW sc ⟨1, Nat.lt_succ_of_le (Nat.succ_le_succ (Nat.zero_le k))⟩ = -2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hnot : ¬ (⟨1, Nat.one_lt_two⟩ : Fin 2).val < 0 + 1 := by decide
    simp only [scaleCascadeSuccW, hnot, ↓reduceDIte, scaleCascadeSuccWNew, ScaleCascade.eval]
    have hW1 : (∑ j : Fin 1, sc.w j) = 1 := by rw [Fin.sum_univ_one, sc.hw0]
    have hlt_Φ :
        sc.c + (∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t 0)) <
          sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1)) := by
      simp only [Fin.sum_univ_one, sc.hw0, Int.cast_one, one_mul, sc.hb0]
      have ht01 : sc.t 0 < sc.t (Fin.last 1) := sc.ht_mono (by decide)
      have hpos0 : 0 < 1 + sc.t 0 := by linarith [sc.ht0]
      linarith [Real.log_lt_log hpos0 (by linarith : 1 + sc.t 0 < 1 + sc.t (Fin.last 1))]
    have hs0 : (sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t 0)) *
        (sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1))) < 0 :=
      sc.hsign 0
    have hpos_last :
        0 < sc.c + ∑ j : Fin 1, (sc.w j : ℝ) * Real.log (sc.b j + sc.t (Fin.last 1)) := by
      by_contra hle
      nlinarith
    simp only [hpos_last, ↓reduceIte, hW1]
    norm_num
  · have hlt1 : (⟨1, by omega⟩ : Fin (k + 2)).val < k + 1 := Nat.lt_succ_of_le hk_pos
    simp only [scaleCascadeSuccW, hlt1, ↓reduceDIte]
    exact sc.hw1 hk_pos

private theorem scaleCascadeSucc_hsign (k : ℕ) (sc : ScaleCascade k) (ν : Fin (k + 2)) :
    (scaleCascadeSuccC sc + ∑ j : Fin (k + 2),
        (scaleCascadeSuccW sc j : ℝ) *
          Real.log (scaleCascadeSuccB sc j + scaleCascadeSuccT sc ν.castSucc)) *
      (scaleCascadeSuccC sc + ∑ j : Fin (k + 2),
        (scaleCascadeSuccW sc j : ℝ) *
          Real.log (scaleCascadeSuccB sc j + scaleCascadeSuccT sc ν.succ)) < 0 := by
  let wNew := scaleCascadeSuccWNew sc
  let bNew := scaleCascadeSuccBNew sc
  let tNew := scaleCascadeSuccTNew sc
  let Φ' : ℝ → ℝ := fun s =>
    scaleCascadeSuccC sc + ∑ j : Fin (k + 2),
      (scaleCascadeSuccW sc j : ℝ) * Real.log (scaleCascadeSuccB sc j + s)
  have hwNew_ne : wNew ≠ 0 := by
    dsimp only [wNew, scaleCascadeSuccWNew]
    split_ifs <;> linarith [abs_nonneg (∑ j : Fin (k + 1), sc.w j)]
  have hbNew_gt_last : sc.b (Fin.last k) < bNew := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hbNew_pos : 0 < bNew := by linarith [sc.b_ge_one (Fin.last k)]
  have hbNew_bound : 2 * |(wNew : ℝ)| * (sc.t (Fin.last (k + 1)) + 1) /
      (Finset.univ.inf' Finset.univ_nonempty fun m : Fin (k + 2) => |sc.eval (sc.t m)|) < bNew :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- Phase 1: existing sign changes persist under the `bNew` perturbation.
  have hΦ'_eq : ∀ s : ℝ, 0 ≤ s → Φ' s = sc.eval s + (wNew : ℝ) * Real.log (1 + s / bNew) :=
    fun s hs => by
      dsimp only [Φ', ScaleCascade.eval, scaleCascadeSuccC]
      rw [Fin.sum_univ_castSucc]
      simp only [scaleCascadeSuccW, scaleCascadeSuccB, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, wNew, bNew]
      have hlog_sub : (wNew : ℝ) * Real.log (bNew + s) - (wNew : ℝ) * Real.log bNew =
          (wNew : ℝ) * Real.log (1 + s / bNew) := by
        rw [← mul_sub, ← Real.log_div (by linarith) hbNew_pos.ne', add_div, div_self hbNew_pos.ne']
      linarith
  have hsame_sign : ∀ m : Fin (k + 2), 0 < Φ' (sc.t m) * sc.eval (sc.t m) := fun m => by
    rw [hΦ'_eq (sc.t m) (sc.t_nonneg m)]
    exact scaleCascadeSucc_same_sign sc wNew hwNew_ne bNew hbNew_pos hbNew_bound m
  -- Phase 2: dominant weight `W' = W + wNew` flips the sign at `tNew`.
  let W' : ℤ := ∑ j : Fin (k + 2), scaleCascadeSuccW sc j
  have hW'_eq : W' = (∑ j : Fin (k + 1), sc.w j) + wNew := by
    dsimp only [W']
    rw [Fin.sum_univ_castSucc]
    simp only [scaleCascadeSuccW, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last,
      lt_self_iff_false, wNew]
  let Merr : ℝ := |scaleCascadeSuccC sc| +
    (∑ j : Fin (k + 2), |(scaleCascadeSuccW sc j : ℝ)| * Real.log 2) + 1
  have hMerr_pos : 0 < Merr := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin (k + 2), |(scaleCascadeSuccW sc j : ℝ)| * Real.log 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.log_pos (by norm_num)).le
    linarith [abs_nonneg (scaleCascadeSuccC sc)]
  have htNew_ge_bNew : bNew ≤ tNew := le_trans (le_max_left _ _) (le_max_right _ _)
  have hlog_tNew_ge : Merr ≤ Real.log tNew :=
    (Real.log_exp Merr).symm ▸ Real.log_le_log (Real.exp_pos Merr)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hb'_bounds : ∀ j : Fin (k + 2), 1 ≤ scaleCascadeSuccB sc j ∧ scaleCascadeSuccB sc j ≤ bNew :=
    fun j => by
      dsimp only [scaleCascadeSuccB]
      split_ifs with hj
      · exact ⟨sc.b_ge_one ⟨j.val, hj⟩,
          le_trans (sc.hb_mono.monotone (Fin.le_last ⟨j.val, hj⟩)) hbNew_gt_last.le⟩
      · exact ⟨by linarith [sc.b_ge_one (Fin.last k), hbNew_gt_last], le_refl bNew⟩
  have hΦ'_approx : |Φ' tNew - (W' : ℝ) * Real.log tNew| < Merr :=
    scaleCascadeSucc_asymptotic_approx (scaleCascadeSuccW sc) (scaleCascadeSuccB sc)
      (scaleCascadeSuccC sc) bNew tNew (lt_of_lt_of_le hbNew_pos htNew_ge_bNew) htNew_ge_bNew
      hb'_bounds
  have hlast_opp : Φ' (sc.t (Fin.last (k + 1))) * Φ' tNew < 0 := by
    have hsame_last := hsame_sign (Fin.last (k + 1))
    by_cases hpos : 0 < sc.eval (sc.t (Fin.last (k + 1)))
    · have hW'_le : (W' : ℝ) ≤ -1 := by
        exact_mod_cast (show W' ≤ -1 by
          rw [hW'_eq]
          simp only [wNew, scaleCascadeSuccWNew, hpos, ↓reduceIte]
          linarith [le_abs_self (∑ j : Fin (k + 1), sc.w j)])
      exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith [(abs_lt.mp hΦ'_approx).2])
    · have hneg : sc.eval (sc.t (Fin.last (k + 1))) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) (sc.eval_t_ne_zero (Fin.last (k + 1)))
      have hW'_ge : (1 : ℝ) ≤ (W' : ℝ) := by
        exact_mod_cast (show 1 ≤ W' by
          rw [hW'_eq]
          simp only [wNew, scaleCascadeSuccWNew, hpos, ↓reduceIte]
          linarith [neg_abs_le (∑ j : Fin (k + 1), sc.w j)])
      exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith [(abs_lt.mp hΦ'_approx).1])
  -- Phase 3: dispatch old vs new sign-change intervals.
  change Φ' (scaleCascadeSuccT sc ν.castSucc) * Φ' (scaleCascadeSuccT sc ν.succ) < 0
  by_cases hν : ν.val < k + 1
  · have ht1 : scaleCascadeSuccT sc ν.castSucc = sc.t (⟨ν.val, hν⟩ : Fin (k + 1)).castSucc := by
      simp only [scaleCascadeSuccT,
        show ν.castSucc.val < k + 2 from Nat.lt_trans hν (Nat.lt_succ_self _), ↓reduceDIte]
      rfl
    have ht2 : scaleCascadeSuccT sc ν.succ = sc.t (⟨ν.val, hν⟩ : Fin (k + 1)).succ := by
      simp only [scaleCascadeSuccT, show ν.succ.val < k + 2 from Nat.succ_lt_succ hν, ↓reduceDIte]
      rfl
    rw [ht1, ht2]
    exact mul_neg_of_same_sign (hsame_sign (⟨ν.val, hν⟩ : Fin (k + 1)).castSucc)
      (hsame_sign (⟨ν.val, hν⟩ : Fin (k + 1)).succ) (sc.hsign ⟨ν.val, hν⟩)
  · have hν_eq : ν = Fin.last (k + 1) := by
      ext
      simp only [Fin.val_last]
      omega
    subst hν_eq
    have ht1 : scaleCascadeSuccT sc (Fin.last (k + 1)).castSucc = sc.t (Fin.last (k + 1)) := by
      simp only [scaleCascadeSuccT, Fin.val_castSucc, Fin.val_last, Nat.lt_succ_self, ↓reduceDIte]
      rfl
    have ht2 : scaleCascadeSuccT sc (Fin.last (k + 1)).succ = tNew := by
      simp [scaleCascadeSuccT, tNew]
    rw [ht1, ht2]
    exact hlast_opp

private noncomputable def scaleCascadeSucc (k : ℕ) (sc : ScaleCascade k) :
    ScaleCascade (k + 1) where
  w := scaleCascadeSuccW sc
  b := scaleCascadeSuccB sc
  c := scaleCascadeSuccC sc
  t := scaleCascadeSuccT sc
  hw0 := by
    have h0 : (0 : Fin (k + 2)).val < k + 1 := Nat.zero_lt_succ k
    simp only [scaleCascadeSuccW, h0, ↓reduceDIte]
    exact sc.hw0
  hw1 := fun _ => scaleCascadeSucc_hw1 k sc
  hb0 := by
    have h0 : (0 : Fin (k + 2)).val < k + 1 := Nat.zero_lt_succ k
    simp only [scaleCascadeSuccB, h0, ↓reduceDIte]
    exact sc.hb0
  hb_mono := fun j₁ j₂ hj => by
    have hbNew_gt_last : sc.b (Fin.last k) < scaleCascadeSuccBNew sc :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    dsimp only [scaleCascadeSuccB]
    split_ifs with h₁ h₂
    · exact sc.hb_mono hj
    · exact lt_of_le_of_lt (sc.hb_mono.monotone (Fin.le_last ⟨j₁.val, h₁⟩)) hbNew_gt_last
    · omega
    · omega
  ht0 := by
    have h0 : (0 : Fin (k + 3)).val < k + 2 := Nat.zero_lt_succ (k + 1)
    simp only [scaleCascadeSuccT, h0, ↓reduceDIte]
    exact sc.ht0
  ht_mono := fun m₁ m₂ hm => by
    have htNew_gt_last : sc.t (Fin.last (k + 1)) < scaleCascadeSuccTNew sc :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    dsimp only [scaleCascadeSuccT]
    split_ifs with h₁ h₂
    · exact sc.ht_mono hm
    · exact lt_of_le_of_lt (sc.ht_mono.monotone (Fin.le_last ⟨m₁.val, h₁⟩)) htNew_gt_last
    · omega
    · omega
  hsign := scaleCascadeSucc_hsign k sc

/-- Inductive scale cascade of order `k`, yielding `k + 1` alternating sign changes on `[0, ∞)`. -/
noncomputable def scaleCascade : ∀ k : ℕ, ScaleCascade k
  | 0 => scaleCascadeZero
  | k + 1 => scaleCascadeSucc k (scaleCascade k)

end Construction

/-! ### Exact zero count and simplicity of all zeros -/

private lemma hasDerivAt_galeLogMaster_unit {n : ℕ} (b w : Fin (n + 1) → ℝ) (c t : ℝ)
    (ht : ∀ j : Fin (n + 1), 0 < b j + t) :
    HasDerivAt (fun s => c + ∑ j : Fin (n + 1), w j * Real.log (b j + s))
      (∑ j : Fin (n + 1), w j / (b j + t)) t := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
      HasDerivAt (fun s => w j * Real.log (b j + s)) (w j / (b j + t)) t := by
    intro j _
    have hlin : HasDerivAt (fun s => b j + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (b j)
    have hlog := hlin.log (ne_of_gt (ht j))
    convert hlog.const_mul (w j) using 1
    ring
  simpa using (HasDerivAt.fun_sum hterm).const_add c

/-- Every `sc : ScaleCascade n` has **exactly `n + 1`** zeros in its positivity chamber, and every
zero is simple (nonzero derivative). -/
lemma scaleCascade_zeros_eq {n : ℕ} (sc : ScaleCascade n) :
    sc.zeroSet.Finite ∧ sc.zeroSet.ncard = n + 1 ∧
      ∀ s ∈ sc.zeroSet, ∑ j : Fin (n + 1), (sc.w j : ℝ) / (sc.b j + s) ≠ 0 := by
  let a : Fin (n + 1) → ℝ := fun _ => 1
  let wR : Fin (n + 1) → ℝ := fun j => (sc.w j : ℝ)
  let Φ : ℝ → ℝ := fun s => sc.c + ∑ j : Fin (n + 1), wR j * Real.log (sc.b j + s)
  let dΦ : ℝ → ℝ := fun s => ∑ j : Fin (n + 1), wR j / (sc.b j + s)
  have hpos_of_nonneg : ∀ {s : ℝ}, 0 ≤ s → ∀ j : Fin (n + 1), 0 < sc.b j + s := fun hs j => by
    linarith [sc.b_ge_one j]
  have hderiv_nonneg : ∀ {s : ℝ}, 0 ≤ s → HasDerivAt Φ (dΦ s) s := fun hs =>
    hasDerivAt_galeLogMaster_unit sc.b wR sc.c _ (hpos_of_nonneg hs)
  have hZΦ_eq : sc.zeroSet = galeLogMasterZeros a sc.b wR sc.c := by
    ext s
    simp only [ScaleCascade.zeroSet, galeLogMasterZeros, a, wR, one_mul]
  -- Phase 1: MVT on `[t 0, t 1]` proves non-stationarity, giving the upper bound `≤ n + 1`.
  have hstat : ∃ t₀ : ℝ, (∀ j, 0 < sc.b j + a j * t₀) ∧
      ∑ j : Fin (n + 1), wR j * a j / (sc.b j + a j * t₀) ≠ 0 := by
    let u := sc.t (0 : Fin (n + 1)).castSucc
    let v := sc.t (0 : Fin (n + 1)).succ
    have huv : u < v := sc.ht_mono Fin.castSucc_lt_succ
    have hu0 : 0 ≤ u := sc.t_nonneg _
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_hasDerivAt_eq_slope Φ dΦ huv
      (fun s hs => (hderiv_nonneg (le_trans hu0 hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => hderiv_nonneg (le_trans hu0 hs.1.le))
    refine ⟨t₀, fun j => by
      simpa only [a, one_mul] using hpos_of_nonneg (le_trans hu0 ht₀_mem.1.le) j, ?_⟩
    simp only [a, mul_one, one_mul]
    change dΦ t₀ ≠ 0
    rw [ht₀_eq]
    have hsign0 : Φ u * Φ v < 0 := by simpa only [Φ, wR] using sc.hsign 0
    have hne_val : Φ v - Φ u ≠ 0 := fun hsub0 => by
      have heq : Φ v = Φ u := sub_eq_zero.mp hsub0
      rw [heq] at hsign0
      linarith [mul_self_nonneg (Φ u)]
    exact div_ne_zero hne_val (sub_ne_zero.mpr huv.ne')
  have hMaster := ncard_zeros_galeLogMaster_le a sc.b wR sc.c hstat
  rw [← hZΦ_eq] at hMaster
  rcases hMaster with ⟨hZΦ_fin, hZΦ_le⟩
  -- Phase 2: IVT on each sign-change interval `(t ν, t (ν + 1))` produces `n + 1` distinct zeros.
  have hex_root : ∀ ν : Fin (n + 1),
      ∃ s ∈ Set.Ioo (sc.t ν.castSucc) (sc.t ν.succ), s ∈ sc.zeroSet := by
    intro ν
    let u := sc.t ν.castSucc
    let v := sc.t ν.succ
    have huv : u < v := sc.ht_mono Fin.castSucc_lt_succ
    have hu0 : 0 ≤ u := sc.t_nonneg _
    have hcont : ContinuousOn Φ (Set.Icc u v) :=
      fun s hs => (hderiv_nonneg (le_trans hu0 hs.1)).continuousAt.continuousWithinAt
    have hsignν : Φ u * Φ v < 0 := by simpa only [Φ, wR] using sc.hsign ν
    have hex_icc : ∃ s ∈ Set.Icc u v, Φ s = 0 := by
      rcases lt_trichotomy (Φ u) 0 with hu_neg | hu_zero | hu_pos
      · have hv_pos : 0 < Φ v := by nlinarith
        exact intermediate_value_Icc huv.le hcont ⟨hu_neg.le, hv_pos.le⟩
      · rw [hu_zero, zero_mul] at hsignν
        exact absurd hsignν (lt_irrefl 0)
      · have hv_neg : Φ v < 0 := by nlinarith
        exact intermediate_value_Icc' huv.le hcont ⟨hv_neg.le, hu_pos.le⟩
    obtain ⟨s, hs_icc, hs_zero⟩ := hex_icc
    have hs_ne_u : s ≠ u := fun hsu => by
      rw [← hsu, hs_zero, zero_mul] at hsignν
      exact lt_irrefl 0 hsignν
    have hs_ne_v : s ≠ v := fun hsv => by
      rw [← hsv, hs_zero, mul_zero] at hsignν
      exact lt_irrefl 0 hsignν
    exact ⟨s, ⟨lt_of_le_of_ne hs_icc.1 hs_ne_u.symm, lt_of_le_of_ne hs_icc.2 hs_ne_v⟩,
      hpos_of_nonneg (le_trans hu0 hs_icc.1), hs_zero⟩
  let ζ : Fin (n + 1) → ℝ := fun ν => Classical.choose (hex_root ν)
  have hζ_spec : ∀ ν : Fin (n + 1),
      ζ ν ∈ Set.Ioo (sc.t ν.castSucc) (sc.t ν.succ) ∧ ζ ν ∈ sc.zeroSet :=
    fun ν => Classical.choose_spec (hex_root ν)
  have hζ_mono : StrictMono ζ := fun ν₁ ν₂ hlt =>
    lt_of_lt_of_le (hζ_spec ν₁).1.2
      (le_trans (sc.ht_mono.monotone (hlt : ν₁.succ ≤ ν₂.castSucc)) (le_of_lt (hζ_spec ν₂).1.1))
  let Fζ : Finset ℝ := Finset.univ.map ⟨ζ, hζ_mono.injective⟩
  have hFζ_sub : (↑Fζ : Set ℝ) ⊆ sc.zeroSet := by
    intro s hs
    obtain ⟨ν, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hs)
    exact (hζ_spec ν).2
  have hncard_ge : n + 1 ≤ sc.zeroSet.ncard := by
    have hcard : (↑Fζ : Set ℝ).ncard = n + 1 := by
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_fin]
    exact hcard ▸ Set.ncard_le_ncard hFζ_sub hZΦ_fin
  have hZΦ_ncard : sc.zeroSet.ncard = n + 1 := le_antisymm hZΦ_le hncard_ge
  -- Phase 3: simplicity at every zero follows from attaining the sharp `n + 1` bound.
  refine ⟨hZΦ_fin, hZΦ_ncard, fun s hs => ?_⟩
  have hsimp := galeLogMaster_deriv_ne_zero_of_ncard_eq a sc.b wR sc.c hstat
    (hZΦ_eq ▸ hZΦ_ncard) (hZΦ_eq ▸ hs)
  simpa only [a, wR, mul_one, one_mul] using hsimp

end Cslib.ForMathlib.MvPolynomial

end
