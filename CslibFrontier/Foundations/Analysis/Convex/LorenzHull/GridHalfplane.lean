/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Cramer
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Vertex
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp

/-!
# Grid Half-Plane Small-Integer Representation

Affine half-planes (`AffineHalfplane`), finite unions of half-plane intersections
(`RegionHalfplaneRep`), and the small-integer grid half-plane representation building block
motivated by Steinberger and Zhang ([SteinbergerZhang2026], Section 5, Lemma 4, p. 5): every real
affine half-plane on `{0, …, m}²` is realized identically by integers `A, B, C` of magnitude at
most `6 * m ^ 2`.

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.AffineHalfplane`, `AffineHalfplane.mem`: planar affine
  half-plane `{t | 0 ≤ a * t.1 + b * t.2 + c}`.
* `Cslib.Analysis.Convex.LorenzHull.RegionHalfplaneRep`, `RegionHalfplaneRep.mem`: finite union of
  half-plane intersections.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_smallInt_halfplane_on_grid`: exact integer half-plane
  representation on `{0, …, m}²` with `|A|, |B|, |C| ≤ 6 * m ^ 2` (Section 5, Lemma 4, p. 5).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

namespace Cslib.Analysis.Convex.LorenzHull

open Matrix Module

/-- An affine half-plane `{(x, y) | a * x + b * y + c ≥ 0}` in `ℝ²`. -/
structure AffineHalfplane where
  /-- Coefficient of the first coordinate. -/
  a : ℝ
  /-- Coefficient of the second coordinate. -/
  b : ℝ
  /-- Constant offset. -/
  c : ℝ

/-- Membership predicate `0 ≤ h.a * t.1 + h.b * t.2 + h.c` for an affine half-plane. -/
@[expose] def AffineHalfplane.mem (h : AffineHalfplane) (t : ℝ × ℝ) : Prop :=
  0 ≤ h.a * t.1 + h.b * t.2 + h.c

/-- A finite union of convex regions each cut out by a finite list of affine half-planes. -/
structure RegionHalfplaneRep where
  /-- List of regions, each specified by a list of defining affine half-plane inequalities. -/
  regions : List (List AffineHalfplane)

/-- Membership in a `RegionHalfplaneRep`: `t` lies in at least one region, satisfying all of
that region's affine half-plane inequalities. -/
@[expose] def RegionHalfplaneRep.mem (R : RegionHalfplaneRep) (t : ℝ × ℝ) : Prop :=
  ∃ hs ∈ R.regions, ∀ h ∈ hs, h.mem t

private theorem exists_smallInt_sep_of_real_sep {m : ℕ} (hm : 1 ≤ m)
    (sgn : Fin (m + 1) × Fin (m + 1) → ℤ) (hsgn : ∀ p, |sgn p| = 1) (x₀ : Fin 3 → ℝ)
    (hx₀ : ∀ p : Fin (m + 1) × Fin (m + 1),
      1 ≤ (sgn p : ℝ) * ((p.1 : ℝ) * x₀ 0 + (p.2 : ℝ) * x₀ 1 + x₀ 2)) :
    ∃ A B C : ℤ,
      |A| ≤ 6 * (m : ℤ) ^ 2 ∧ |B| ≤ 6 * (m : ℤ) ^ 2 ∧ |C| ≤ 6 * (m : ℤ) ^ 2 ∧
      ∀ p : Fin (m + 1) × Fin (m + 1),
        1 ≤ sgn p * (A * (p.1 : ℤ) + B * (p.2 : ℤ) + C) := by
  classical
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  let rowZ : Fin (m + 1) × Fin (m + 1) → Fin 3 → ℤ :=
    fun p j => sgn p * ![(p.1 : ℤ), (p.2 : ℤ), 1] j
  let A_mat : Matrix (Fin (m + 1) × Fin (m + 1)) (Fin 3) ℝ := Matrix.of fun p j => -(rowZ p j : ℝ)
  have hA_eval : ∀ (v : Fin 3 → ℝ) (p : Fin (m + 1) × Fin (m + 1)),
      (A_mat *ᵥ v) p = -(sgn p : ℝ) * ((p.1 : ℝ) * v 0 + (p.2 : ℝ) * v 1 + v 2) := fun v p => by
    simp [A_mat, rowZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hker : ∀ v : Fin 3 → ℝ, A_mat *ᵥ v = 0 → v = 0 := fun v hv => by
    have hpt : ∀ p : Fin (m + 1) × Fin (m + 1), (p.1 : ℝ) * v 0 + (p.2 : ℝ) * v 1 + v 2 = 0 :=
      fun p => (mul_eq_zero.mp (by simpa [hA_eval] using congrFun hv p)).resolve_left
        (neg_ne_zero.mpr (Int.cast_ne_zero.mpr (abs_ne_zero.mp (hsgn p ▸ one_ne_zero))))
    have e0 := hpt (⟨0, by omega⟩, ⟨0, by omega⟩)
    have e1 := hpt (⟨1, by omega⟩, ⟨0, by omega⟩)
    have e2 := hpt (⟨0, by omega⟩, ⟨1, by omega⟩)
    exact funext fun | 0 => by simp at e0 e1 ⊢; linarith
                     | 1 => by simp at e0 e2 ⊢; linarith | 2 => by simpa using e0
  obtain ⟨x, hxV⟩ :=
    Cslib.ForMathlib.Matrix.exists_isVertex_of_mulVec_eq_zero (b := fun _ => (-1 : ℝ))
      hker (fun p => by rw [hA_eval]; linarith [hx₀ p])
  obtain ⟨σ, hσ_tight, hσ_li⟩ := Cslib.ForMathlib.Matrix.exists_basis_tightRows hxV
  let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun k j => rowZ (σ k) j
  have hM_eq : M.map (Int.castRingHom ℝ) *ᵥ x = fun _ => (Int.castRingHom ℝ) 1 := funext fun k => by
    have ht := Matrix.mem_tightRows.mp (hσ_tight k)
    simp only [A_mat, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Int.coe_castRingHom, Int.cast_one, Fin.sum_univ_three] at ht ⊢; linarith
  have hdet_ne : M.det ≠ 0 := fun h0 =>
    ((Matrix.isUnit_iff_isUnit_det (M.map (Int.castRingHom ℝ))).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp
        ((by ext k j; simp [M, A_mat] : M.map (Int.castRingHom ℝ) = -(fun k => A_mat (σ k))) ▸
          hσ_li.neg))).ne_zero
      (((Int.castRingHom ℝ).map_det M).symm.trans (by rw [h0, map_zero]))
  let w : Fin 3 → ℤ := M.cramer (fun _ => 1)
  have hw : ∀ j, (w j : ℝ) = (M.det : ℝ) * x j := fun j => by
    simpa [Int.coe_castRingHom] using
      congrFun (Matrix.map_cramer_eq_det_smul (Int.castRingHom ℝ) hM_eq) j
  have hw_bd : ∀ j : Fin 3, |w j| ≤ 6 * (m : ℤ) ^ 2 := fun j => by
    set B := M.updateCol j (fun _ => 1)
    have hB : ∀ k, |B k 0| ≤ m ∧ |B k 1| ≤ m ∧ |B k 2| ≤ 1 := fun k => by
      fin_cases j <;> simp [B, M, rowZ, abs_mul, hsgn, hm1,
        (by exact_mod_cast Nat.le_of_lt_succ (σ k).1.isLt : ((σ k).1 : ℤ) ≤ m),
        (by exact_mod_cast Nat.le_of_lt_succ (σ k).2.isLt : ((σ k).2 : ℤ) ≤ m)]
    rw [show w j = B.det from Matrix.cramer_apply M (fun _ => 1) j, Matrix.det_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ ((m : ℤ) ^ 2) fun τ _ => by
        have hprod : |∏ i, B (τ i) i| ≤ (m : ℤ) ^ 2 := by
          rw [Fin.prod_univ_three, abs_mul, abs_mul]
          nlinarith [(hB (τ 2)).2.2, abs_nonneg (B (τ 2) 2),
            mul_le_mul (hB (τ 0)).1 (hB (τ 1)).2.1 (abs_nonneg _) (by positivity)]
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;>
          simpa [h] using hprod).trans_eq
            (by simp [show Fintype.card (Equiv.Perm (Fin 3)) = 6 by decide]))
  let s : ℤ := M.det.sign
  have hs1 : |s| = 1 := by
    rcases lt_or_gt_of_ne hdet_ne with h | h <;>
      simp [s, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h]
  have hs_pos : (0 : ℝ) < (s : ℝ) * (M.det : ℝ) := by
    exact_mod_cast (by simpa [s, Int.sign_mul_self] using abs_pos.mpr hdet_ne : (0 : ℤ) < s * M.det)
  refine ⟨s * w 0, s * w 1, s * w 2, by simpa [abs_mul, hs1] using hw_bd 0,
    by simpa [abs_mul, hs1] using hw_bd 1, by simpa [abs_mul, hs1] using hw_bd 2,
    fun p => (zero_add (1 : ℤ)) ▸ Int.add_one_le_of_lt ?_⟩
  rw [← Int.cast_lt (R := ℝ), Int.cast_zero]
  rw [show ((sgn p * (s * w 0 * (p.1 : ℤ) + s * w 1 * (p.2 : ℤ) + s * w 2) : ℤ) : ℝ) =
      ((s : ℝ) * (M.det : ℝ)) * ((sgn p : ℝ) * ((p.1 : ℝ) * x 0 + (p.2 : ℝ) * x 1 + x 2)) by
    simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, hw 0, hw 1, hw 2]; ring]
  nlinarith [hA_eval x p ▸ hxV.mulVec_le p]

/-- Grid half-plane small-integer representation ([SteinbergerZhang2026], Section 5, Lemma 4,
p. 5): for every `m ≥ 1` and every real affine half-plane, there exist integers `A, B, C` with
`|A|, |B|, |C| ≤ 6 * m ^ 2` inducing the exact same classification on `{0, …, m}²`. -/
theorem exists_smallInt_halfplane_on_grid {m : ℕ} (hm : 1 ≤ m) (a b c : ℝ) :
    ∃ A B C : ℤ,
      |A| ≤ 6 * (m : ℤ) ^ 2 ∧ |B| ≤ 6 * (m : ℤ) ^ 2 ∧ |C| ≤ 6 * (m : ℤ) ^ 2 ∧
      ∀ k ℓ : Fin (m + 1),
        (0 ≤ a * (k : ℝ) + b * (ℓ : ℝ) + c ↔ 0 ≤ A * (k : ℤ) + B * (ℓ : ℤ) + C) := by
  classical
  have h6m2 : (1 : ℤ) ≤ 6 * (m : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hm : (1 : ℤ) ≤ m)]
  let eval : Fin (m + 1) × Fin (m + 1) → ℝ := fun p => a * (p.1 : ℝ) + b * (p.2 : ℝ) + c
  by_cases hall_pos : ∀ p, 0 ≤ eval p
  · exact ⟨0, 0, 1, by positivity, by positivity, by simpa using h6m2,
      fun k ℓ => by simpa [eval] using hall_pos (k, ℓ)⟩
  by_cases hall_neg : ∀ p, eval p < 0
  · exact ⟨0, 0, -1, by positivity, by positivity, by simpa using h6m2,
      fun k ℓ => ⟨fun h => absurd h (not_le_of_gt (hall_neg (k, ℓ))), fun h => by omega⟩⟩
  obtain ⟨p0, hp0⟩ := not_forall.mp hall_pos
  obtain ⟨pmax, hpmax_mem, hpmax⟩ := (Finset.univ.filter fun p => eval p < 0).exists_max_image eval
    ⟨p0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hp0⟩⟩
  set μ : ℝ := eval pmax
  have hμ : μ < 0 := (Finset.mem_filter.mp hpmax_mem).2
  let sgn : Fin (m + 1) × Fin (m + 1) → ℤ := fun p => if 0 ≤ eval p then 1 else -1
  let x₀ : Fin 3 → ℝ := ![(2 / (-μ)) * a, (2 / (-μ)) * b, (2 / (-μ)) * (c - μ / 2)]
  obtain ⟨A, B, C, hA, hB, hC, hsep⟩ := exists_smallInt_sep_of_real_sep hm sgn
    (fun p => by dsimp only [sgn]; split_ifs <;> norm_num) x₀ fun p => by
      have hmul : (2 / (-μ)) * (-μ / 2) = 1 := by field_simp [hμ.ne]
      have hpos : 0 < 2 / (-μ) := div_pos (by norm_num) (by linarith)
      rw [show (p.1 : ℝ) * x₀ 0 + (p.2 : ℝ) * x₀ 1 + x₀ 2 = (2 / (-μ)) * (eval p - μ / 2) by
        simp only [x₀, eval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring]
      by_cases hp : 0 ≤ eval p
      · simp only [sgn, hp, ↓reduceIte, Int.cast_one]; nlinarith
      · have hp_le := hpmax p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hp⟩)
        simp only [sgn, hp, ↓reduceIte, Int.cast_neg, Int.cast_one]; nlinarith
  refine ⟨A, B, C, hA, hB, hC, fun k ℓ => ?_⟩
  have hsp := hsep (k, ℓ)
  by_cases hge : 0 ≤ eval (k, ℓ)
  · simp only [sgn, hge, ↓reduceIte, one_mul] at hsp
    exact ⟨fun _ => by omega, fun _ => hge⟩
  · simp only [sgn, hge, ↓reduceIte, neg_mul, one_mul] at hsp
    exact ⟨fun h => absurd h hge, fun h => by omega⟩

private example :
    ∃ A B C : ℤ,
      |A| ≤ 96 ∧ |B| ≤ 96 ∧ |C| ≤ 96 ∧
      (∀ k ℓ : Fin 5,
        0 ≤ (3 / 7 : ℝ) * (k.val : ℝ) + (-5 / 11 : ℝ) * (ℓ.val : ℝ) + (2 / 13 : ℝ) ↔
          0 ≤ A * (k.val : ℤ) + B * (ℓ.val : ℤ) + C) ∧
      0 ≤ A * 4 + B * 0 + C ∧ A * 0 + B * 4 + C < 0 := by
  obtain ⟨A, B, C, hA, hB, hC, hiff⟩ :=
    exists_smallInt_halfplane_on_grid (by omega : 1 ≤ 4) (3 / 7 : ℝ) (-5 / 11 : ℝ) (2 / 13 : ℝ)
  have hpos : 0 ≤ A * 4 + B * 0 + C := by
    simpa only [Nat.cast_ofNat, Nat.cast_zero] using
      (hiff ⟨4, by omega⟩ ⟨0, by omega⟩).mp (by norm_num)
  have hneg : A * 0 + B * 4 + C < 0 := by
    by_contra hge
    have hge' : 0 ≤ A * ((0 : ℕ) : ℤ) + B * ((4 : ℕ) : ℤ) + C := by
      simpa only [Nat.cast_zero, Nat.cast_ofNat] using not_lt.mp hge
    have hbad := (hiff ⟨0, by omega⟩ ⟨4, by omega⟩).mpr hge'
    norm_num at hbad
  exact ⟨A, B, C, by omega, by omega, by omega, hiff, hpos, hneg⟩

end Cslib.Analysis.Convex.LorenzHull
