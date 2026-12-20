/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Degree
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow

/-!
# Query complexity versus real polynomial degree separation

This file formalizes the Kushilevitz (1994) / Nisan–Wigderson (1995) superlinear separation
between deterministic decision tree complexity `DecisionTree.complexity` and real polynomial
degree `QueryComplexity.degree` ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)).

## Construction

The base function `kushilevitz6 : BitString 6 → Bool` is the `{0, 1}`-valued degree-`3` Boolean
function induced by the 6-vertex, 15-edge, 10-face triangulation of the real projective plane
`ℝℙ²` (the hemi-icosahedron):

`p₆(x) = ∑ᵢ xᵢ - ∑ᵢ<ⱼ xᵢ xⱼ + ∑_{T ∈ F} ∏ᵢ∈T xᵢ`.

On all `64` Boolean inputs `x ∈ {0, 1}⁶`, `p₆(x) ∈ {0, 1}`, with `kushilevitz6 (0⁶) = false` and
`kushilevitz6 (eⱼ) = true` for every `j : Fin 6`, while fixing `x₃ = x₄ = x₅ = false` restricts
`kushilevitz6` to `x₀ ∨ x₁ ∨ x₂`, giving `degree kushilevitz6 = 3` (`degree_kushilevitz6`).

Iterating `kushilevitz6` `t` times on `6 ^ t` variables yields `kushilevitzIter t` with:

* **Full sensitivity at `0`:** `kushilevitzIter t (0) = false` and flipping any single bit yields
  `true` (`kushilevitzIter_false`, `kushilevitzIter_update_true`), so
  `DecisionTree.complexity (kushilevitzIter t) = 6 ^ t` (`complexity_kushilevitzIter`).
* **Exact real degree `3 ^ t`:** composition preserves the degree factor `3` per iteration, while
  restricting to `{0, 1, 2}^t` yields `threshold (3 ^ t) 1` (`OR_{3 ^ t}`), whose degree is `3 ^ t`
  by `QueryComplexity.degree_threshold_one_right`, giving exact equality
  `degree (kushilevitzIter t) = 3 ^ t` (`degree_kushilevitzIter`).
* **Exact `log₃ 6 ≈ 1.6309` power separation:**
  `(DecisionTree.complexity (kushilevitzIter t) : ℝ) = (degree (kushilevitzIter t) : ℝ) ^ log₃ 6`
  (`complexity_eq_degree_rpow_kushilevitzIter`).

## Main definitions

* `Cslib.QueryComplexity.kushilevitz6`: Kushilevitz's 6-variable hemi-icosahedron Boolean
  function.
* `Cslib.QueryComplexity.kushilevitzIter`: `t`-fold iterated composition of `kushilevitz6` on
  `6 ^ t` variables.

## Main results

* `Cslib.QueryComplexity.kushilevitz6_false`, `Cslib.QueryComplexity.kushilevitz6_update_true`:
  full sensitivity of `kushilevitz6` at `0⁶`.
* `Cslib.QueryComplexity.degree_kushilevitz6`: `kushilevitz6` has exact real degree `3`.
* `Cslib.QueryComplexity.kushilevitzIter_false`,
  `Cslib.QueryComplexity.kushilevitzIter_update_true`: full sensitivity of `kushilevitzIter t`
  at `0`.
* `Cslib.QueryComplexity.complexity_kushilevitzIter`: `D(kushilevitzIter t) = 6 ^ t`.
* `Cslib.QueryComplexity.degree_kushilevitzIter`: exact real degree `3 ^ t`.
* `Cslib.QueryComplexity.complexity_eq_degree_rpow_kushilevitzIter`: exact `log₃ 6`
  separation `D(f) = (deg f) ^ (log₃ 6)`.

## References

* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
* [E. Kushilevitz, N. Nisan, *Communication Complexity*][KushilevitzNisan1997]
* [H. Buhrman, R. de Wolf, *Complexity measures and decision tree complexity:
  a survey*][BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)
-/

public section

namespace Cslib.QueryComplexity

open Cslib.BitString Cslib.DecisionTree Finset

/-! ### Kushilevitz's 6-variable hemi-icosahedron function -/

/-- The degree-`3` polynomial `p₆` of the 6-vertex, 15-edge, 10-triangle triangulation of `ℝℙ²`,
over any ring `R`. -/
@[expose] def kushilevitz6Poly {R : Type*} [Ring R] (b : Fin 6 → R) : R :=
  (b 0 + b 1 + b 2 + b 3 + b 4 + b 5)
    - (b 0 * b 1 + b 0 * b 2 + b 0 * b 3 + b 0 * b 4 + b 0 * b 5
      + b 1 * b 2 + b 1 * b 3 + b 1 * b 4 + b 1 * b 5
      + b 2 * b 3 + b 2 * b 4 + b 2 * b 5 + b 3 * b 4 + b 3 * b 5 + b 4 * b 5)
    + (b 0 * b 1 * b 2 + b 0 * b 2 * b 3 + b 0 * b 3 * b 4 + b 0 * b 4 * b 5 + b 0 * b 5 * b 1
      + b 1 * b 2 * b 4 + b 2 * b 3 * b 5 + b 3 * b 4 * b 1 + b 4 * b 5 * b 2 + b 5 * b 1 * b 3)

/-- Kushilevitz's 6-variable Boolean function ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)): `true` iff the degree-`3` hemi-icosahedron
polynomial of the 6-vertex, 15-edge, 10-triangle triangulation of `ℝℙ²` evaluates to `1`. -/
@[expose] def kushilevitz6 (x : BitString 6) : Bool :=
  decide (kushilevitz6Poly (R := ℤ) (fun j => (x j).toNat) = 1)

/-- Exact degree-`3` real multilinear polynomial formula for `kushilevitz6`. -/
private theorem bitVal_kushilevitz6 (x : BitString 6) :
    bitVal ℝ (kushilevitz6 x) = kushilevitz6Poly (R := ℝ) (fun j => bitVal ℝ (x j)) := by
  have hb (b : Bool) : bitVal ℝ b = ((b.toNat : ℤ) : ℝ) := by cases b <;> simp
  have hv : (fun j : Fin 6 => ((x j).toNat : ℤ)) =
      ![((x 0).toNat : ℤ), (x 1).toNat, (x 2).toNat, (x 3).toNat, (x 4).toNat, (x 5).toNat] :=
    funext fun j => by fin_cases j <;> rfl
  rw [kushilevitz6, hb, hv, ← (by decide : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    let v : Fin 6 → ℤ := ![b0.toNat, b1.toNat, b2.toNat, b3.toNat, b4.toNat, b5.toNat]
    kushilevitz6Poly v = ((decide (kushilevitz6Poly v = 1)).toNat : ℤ))]
  simp only [kushilevitz6Poly, ← hv, hb, Int.cast_add, Int.cast_sub, Int.cast_mul]

/-- `kushilevitz6` evaluates to `false` on the all-`false` string. -/
@[simp] theorem kushilevitz6_false : kushilevitz6 (fun _ => false) = false := by
  decide

/-- Flipping any single bit of `0⁶` turns `kushilevitz6` to `true`. -/
theorem kushilevitz6_update_true (j : Fin 6) :
    kushilevitz6 (Function.update (fun _ => false) j true) = true := by
  fin_cases j <;> decide

/-- Fixing `x₃ = x₄ = x₅ = false` restricts `kushilevitz6` to `x₀ ∨ x₁ ∨ x₂`. -/
private theorem kushilevitz6_restrict_three {x : BitString 6}
    (h3 : x 3 = false) (h4 : x 4 = false) (h5 : x 5 = false) :
    kushilevitz6 x = (x 0 || x 1 || x 2) := by
  simp only [kushilevitz6, kushilevitz6Poly, h3, h4, h5]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

/-- `kushilevitz6` has real polynomial degree at most `3`. -/
private theorem kushilevitz6_mem_lowDegree :
    (fun x : BitString 6 => bitVal ℝ (kushilevitz6 x)) ∈ lowDegree ℝ (Fin 6) 3 := by
  have hm (j : Fin 6) := bitVal_mem_lowDegree (R := ℝ) j
  have h1 (j : Fin 6) := lowDegree_mono (by omega : 1 ≤ 3) (hm j)
  have h2 (i j : Fin 6) := lowDegree_mono (by omega : 1 + 1 ≤ 3) (mul_mem_lowDegree (hm i) (hm j))
  have h3 (i j k : Fin 6) := mul_mem_lowDegree (mul_mem_lowDegree (hm i) (hm j)) (hm k)
  rw [funext bitVal_kushilevitz6]
  change kushilevitz6Poly (R := BitString 6 → ℝ) (fun j x => bitVal ℝ (x j)) ∈ _
  rw [kushilevitz6Poly]
  refine add_mem (sub_mem ?_ ?_) ?_ <;>
    repeat' first | refine add_mem ?_ ?_ | exact h1 _ | exact h2 _ _ | exact h3 _ _ _

/-! ### Iterated composition `kushilevitzIter t` on `6 ^ t` variables -/

/-- The `t`-fold iterated composition of `kushilevitz6` on `6 ^ t` variables
([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)). -/
def kushilevitzIter : (t : ℕ) → BitString (6 ^ t) → Bool
  | 0, x => x ⟨0, Nat.one_pos⟩
  | t + 1, x =>
    kushilevitz6 fun j : Fin 6 =>
      kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j))

/-- Base case: `kushilevitzIter 0` reads its single bit. -/
@[simp] theorem kushilevitzIter_zero (x : BitString (6 ^ 0)) :
    kushilevitzIter 0 x = x ⟨0, Nat.one_pos⟩ := by
  rfl

/-- Recursive unfolding of `kushilevitzIter (t + 1)`. -/
@[simp] theorem kushilevitzIter_succ (t : ℕ) (x : BitString (6 ^ (t + 1))) :
    kushilevitzIter (t + 1) x =
      kushilevitz6 fun j : Fin 6 =>
        kushilevitzIter t fun i : Fin (6 ^ t) => x (finProdFinEquiv (i, j)) := by
  rfl

/-- `kushilevitzIter t` evaluates to `false` on the all-`false` string. -/
@[simp] theorem kushilevitzIter_false (t : ℕ) :
    kushilevitzIter t (fun _ => false) = false := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Flipping any single bit of the all-`false` input turns `kushilevitzIter t` to `true`. -/
theorem kushilevitzIter_update_true (t : ℕ) (k : Fin (6 ^ t)) :
    kushilevitzIter t (Function.update (fun _ => false) k true) = true := by
  induction t with
  | zero =>
    obtain rfl : k = ⟨0, Nat.one_pos⟩ := Fin.ext (by omega)
    simp
  | succ t ih =>
    obtain ⟨⟨(i₀ : Fin (6 ^ t)), j₀⟩, rfl⟩ :=
      (finProdFinEquiv (m := 6 ^ t) (n := 6)).surjective k
    have hupd (i : Fin (6 ^ t)) (j : Fin 6) :
        Function.update (fun _ : Fin (6 ^ (t + 1)) => false)
          (finProdFinEquiv (i₀, j₀)) true (finProdFinEquiv (i, j)) = decide (i = i₀ ∧ j = j₀) := by
      change Function.update (fun _ : Fin (6 ^ t * 6) => false) _ _ _ = _
      simp [Function.update_apply, finProdFinEquiv.injective.eq_iff]
    refine (congrArg kushilevitz6 (funext fun j => ?_)).trans (kushilevitz6_update_true j₀)
    simp only [hupd]
    by_cases hj : j = j₀
    · subst hj
      rw [Function.update_self, ← ih i₀]
      exact congrArg (kushilevitzIter t) (funext fun i => by simp [Function.update_apply])
    · simp [hj]

/-- **Full evasiveness**: `DecisionTree.complexity (kushilevitzIter t) = 6 ^ t`. -/
theorem complexity_kushilevitzIter (t : ℕ) :
    DecisionTree.complexity (kushilevitzIter t) = 6 ^ t := by
  simpa only [Fintype.card_fin] using
    complexity_eq_card_of_forall_update_ne (f := kushilevitzIter t) (x := fun _ => false)
      fun k => by simp [kushilevitzIter_update_true]

/-- `kushilevitzIter t`, read as `0`/`1` in `ℝ`, has real polynomial degree at most `3 ^ t`. -/
private theorem kushilevitzIter_mem_lowDegree (t : ℕ) :
    (fun x : BitString (6 ^ t) => bitVal ℝ (kushilevitzIter t x)) ∈
      lowDegree ℝ (Fin (6 ^ t)) (3 ^ t) := by
  induction t with
  | zero => exact bitVal_mem_lowDegree (⟨0, Nat.one_pos⟩ : Fin (6 ^ 0))
  | succ t ih =>
    rw [pow_succ' 3 t]
    exact comp_mem_lowDegree_mul
      (fun j => comp_mem_lowDegree (fun i => bitVal_mem_lowDegree _) ih)
      kushilevitz6_mem_lowDegree

/-! ### Exact real degree `3 ^ t` via `OR_{3 ^ t}` restriction -/

/-- Extend `y : BitString (3 ^ t)` to `BitString (6 ^ t)` by setting coordinates outside the
`{0, 1, 2}^t` subcube to `false`. -/
private def extendThree : (t : ℕ) → BitString (3 ^ t) → BitString (6 ^ t)
  | 0, y => fun _ => y ⟨0, Nat.one_pos⟩
  | t + 1, y => fun k =>
    let p := finProdFinEquiv.symm k
    if h : p.2.val < 3 then
      extendThree t (fun i => y (finProdFinEquiv (i, (⟨p.2.val, h⟩ : Fin 3)))) p.1
    else false

private theorem extendThree_bitVal_mem_lowDegree (t : ℕ) (k : Fin (6 ^ t)) :
    (fun y : BitString (3 ^ t) => bitVal ℝ (extendThree t y k)) ∈
      lowDegree ℝ (Fin (3 ^ t)) 1 := by
  induction t with
  | zero => exact bitVal_mem_lowDegree (⟨0, Nat.one_pos⟩ : Fin (3 ^ 0))
  | succ t ih =>
    dsimp only [extendThree]
    split_ifs with h
    · exact comp_mem_lowDegree (fun i => bitVal_mem_lowDegree _) (ih _)
    · exact const_mem_lowDegree 1 _

private theorem kushilevitzIter_extendThree (t : ℕ) (y : BitString (3 ^ t)) :
    kushilevitzIter t (extendThree t y) = threshold (3 ^ t) 1 y := by
  rw [threshold_one_right]
  induction t with
  | zero =>
    rw [kushilevitzIter_zero, extendThree, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨i, hi⟩ => (Fin.ext (by omega) : i = ⟨0, Nat.one_pos⟩) ▸ hi⟩
  | succ t ih =>
    have hhi (j : Fin 6) (hj : ¬ j.val < 3) :
        kushilevitzIter t (fun i => extendThree (t + 1) y (finProdFinEquiv (i, j))) = false := by
      simp [extendThree, hj]
    have hlo (j : Fin 6) (hj : j.val < 3) :
        kushilevitzIter t (fun i : Fin (6 ^ t) => extendThree (t + 1) y (finProdFinEquiv (i, j))) =
          decide (∃ i : Fin (3 ^ t), y (finProdFinEquiv (i, ⟨j.val, hj⟩)) = true) := by
      simpa only [extendThree, Equiv.symm_apply_apply, hj, ↓reduceDIte] using
        ih fun i => y (finProdFinEquiv (i, ⟨j.val, hj⟩))
    rw [kushilevitzIter_succ,
      kushilevitz6_restrict_three (hhi 3 (by decide)) (hhi 4 (by decide)) (hhi 5 (by decide)),
      hlo 0 (by decide), hlo 1 (by decide), hlo 2 (by decide), Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨by rintro ((⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩) <;> exact ⟨_, hi⟩, fun ⟨k, hk⟩ => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective (k : Fin (3 ^ t * 3))
    fin_cases j <;>
      first | exact Or.inl (Or.inl ⟨i, hk⟩) | exact Or.inl (Or.inr ⟨i, hk⟩) | exact Or.inr ⟨i, hk⟩

/-- **Exact real degree**: `degree (kushilevitzIter t) = 3 ^ t`. -/
theorem degree_kushilevitzIter (t : ℕ) :
    degree (kushilevitzIter t) = 3 ^ t := by
  refine le_antisymm (degree_le_iff_mem_lowDegree.2 (kushilevitzIter_mem_lowDegree t)) ?_
  have hcomp := comp_mem_lowDegree (extendThree_bitVal_mem_lowDegree t)
    ((degree_le_iff_mem_lowDegree (f := kushilevitzIter t)).1 le_rfl)
  simpa only [kushilevitzIter_extendThree, degree_threshold_one_right] using
    degree_le_iff_mem_lowDegree.2 hcomp

/-- `kushilevitz6` has exact real polynomial degree `3`. -/
theorem degree_kushilevitz6 : degree kushilevitz6 = 3 := by
  refine le_antisymm (degree_le_iff_mem_lowDegree.2 kushilevitz6_mem_lowDegree) ?_
  have hcomp := comp_mem_lowDegree
    (φ := fun (x : BitString (6 ^ 1)) (j : Fin 6) => x (finProdFinEquiv (⟨0, Nat.one_pos⟩, j)))
    (fun j => bitVal_mem_lowDegree _) ((degree_le_iff_mem_lowDegree (f := kushilevitz6)).1 le_rfl)
  simpa only [degree_kushilevitzIter, pow_one] using
    (degree_le_iff_mem_lowDegree (f := kushilevitzIter 1)).2 hcomp

/-- **Nisan–Wigderson / Kushilevitz exact `log₃ 6 ≈ 1.6309` query-vs-degree separation**:
for every `t : ℕ`, `DecisionTree.complexity (kushilevitzIter t) = (degree (kushilevitzIter t)) ^
log₃ 6` ([NisanWigderson1995]; [KushilevitzNisan1997];
[BuhrmanDeWolf2002], Section 4.3, Example 3 (p. 11)). -/
theorem complexity_eq_degree_rpow_kushilevitzIter (t : ℕ) :
    (DecisionTree.complexity (kushilevitzIter t) : ℝ) =
      (degree (kushilevitzIter t) : ℝ) ^ Real.logb 3 6 := by
  rw [complexity_kushilevitzIter, degree_kushilevitzIter]
  push_cast
  exact (Real.pow_rpow_logb (by norm_num) (by norm_num) (by norm_num) t).symm

end Cslib.QueryComplexity
