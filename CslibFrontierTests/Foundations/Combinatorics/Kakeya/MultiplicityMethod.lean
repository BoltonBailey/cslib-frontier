/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod
public import Mathlib.Algebra.Field.ZMod
import CslibFrontier.Foundations.Combinatorics.FiniteField.MultiplicityKakeyaMerger

/-!
# Tests for Finite-Field Kakeya Sets and the Method of Multiplicities

Strict-`module` client tests exercising `Cslib.Combinatorics.Kakeya`:

1. Characteristic-`p` multivariate Hasse derivatives on Frobenius powers (`ZMod 3`), Leibniz rule
   `mvHasseDeriv_mul`, composition rule `mvHasseDeriv_mvHasseDeriv`, and Taylor-shift identity
   `coeff_shift_eq_eval_mvHasseDeriv`.
2. Exact tightness of Extended Schwartz–Zippel (`sum_vanishingMult_piFinset_le`) on
   `P = X 0 * X 1 * (X 0 - X 1)` over `ZMod 3` (`sum = 9 = 3 * 3`).
3. Explicit 7-point Besicovitch Kakeya set in `Fin 2 → ZMod 3` witnessing `IsKakeyaSet`,
   `card_kakeya_mul_choose_ge`, and `card_kakeya_ge_dkss`.
4. Concrete `DirectedLineFamily (ZMod 5) 3` witness verifying `card_hairbrush_ge_wolff`.
5. Concrete Lagrange curve merger witnesses for `eval_lagrangeCurveMerger_node`,
   `card_curveKakeya_ge_dkss` (proper target `K ⊊ Finset.univ` with non-constant curves over
   `ZMod 5`), and exact tightness of `card_badSeeds_affineCurveMerger_le` over `ZMod 2`.
6. Curve-merger high-min-entropy threshold boundary (`1 ≤ curveMergerError P k` for
   `k ≤ (n - 1) * log₂ |F|`).
7. Concrete `CurveTubeParams` / `CurveTubeIncidenceBound` witness over `ZMod 5` (`Z ≠ Finset.univ`)
   contrasted with the degenerate `dropOrder = 0` `Z = Finset.univ` collapse.
-/

public section

namespace CslibFrontierTests.KakeyaMultiplicityMethod

open Cslib.Combinatorics.Kakeya Finset
open scoped BigOperators

/-! ### 1. Characteristic-`p` Hasse derivatives -/

/-- Over `ZMod 3`, `X 0 ^ 3` has vanishing first and second Hasse derivatives and unit third Hasse
derivative, demonstrating characteristic-free behavior where `pderiv` collapses. -/
theorem frobenius_hasseDeriv_zmod3 :
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
      (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 ∧
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 2)
      (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) = 0 ∧
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 3)
      (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) = 1 := by
  have hX3 : (MvPolynomial.X 0 ^ 3 : MvPolynomial (Fin 2) (ZMod 3)) =
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 3) (1 : ZMod 3) := by
    rw [MvPolynomial.X_pow_eq_monomial]
  rw [hX3]
  refine ⟨?_, ?_, ?_⟩
  · rw [mvHasseDeriv_monomial, Finsupp.support_single (hb := by decide), Finset.prod_singleton,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
    have hc : ((Nat.choose 3 1 : ℕ) : ZMod 3) = 0 := by decide
    rw [hc, zero_mul, MvPolynomial.monomial_zero]
  · rw [mvHasseDeriv_monomial, Finsupp.support_single (hb := by decide), Finset.prod_singleton,
      Finsupp.single_eq_same, Finsupp.single_eq_same]
    have hc : ((Nat.choose 3 2 : ℕ) : ZMod 3) = 0 := by decide
    rw [hc, zero_mul, MvPolynomial.monomial_zero]
  · rw [mvHasseDeriv_monomial, Finsupp.support_single (hb := by decide), Finset.prod_singleton,
      Finsupp.single_eq_same, Nat.choose_self, Nat.cast_one, mul_one,
      tsub_self, MvPolynomial.monomial_zero', map_one]

/-- Concrete Leibniz and composition check on `(ZMod 3)[X₀, X₁]`: `D^(1,0)(D^(1,0)(X₀²)) = 2` and
`D^(1,0)(X₀ · X₁) = X₁`. -/
example :
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
      (mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
        (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 3))) = 2 ∧
    mvHasseDeriv (Finsupp.single (0 : Fin 2) 1)
      (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) = MvPolynomial.X 1 := by
  have h11 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 =
      Finsupp.single (0 : Fin 2) 2 := by
    rw [← Finsupp.single_add]
  refine ⟨?_, ?_⟩
  · rw [mvHasseDeriv_mvHasseDeriv, h11, MvPolynomial.X_pow_eq_monomial, mvHasseDeriv_monomial,
      Finsupp.support_single (hb := by decide), Finset.prod_singleton, Finset.prod_singleton,
      Finsupp.single_eq_same, Finsupp.single_eq_same, Nat.choose_self, Nat.cast_one, mul_one,
      tsub_self, MvPolynomial.monomial_zero', map_one, MvPolynomial.smul_eq_C_mul, mul_one]
    have h2 : ((Nat.choose (1 + 1) 1 : ℕ) : ZMod 3) = 2 := by decide
    rw [h2, map_ofNat]
  · rw [show (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 3)) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one],
      mvHasseDeriv_monomial, Finsupp.support_single (hb := by decide), Finset.prod_singleton,
      add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
      ite_eq_right (by decide : (0 : Fin 2) ≠ 1), add_zero, Nat.choose_self,
      Nat.cast_one, mul_one, add_tsub_cancel_left]
    rfl

/-! ### 2. Exact tightness witness for Extended Schwartz–Zippel on `(ZMod 3)^2` -/

private noncomputable def threeLinePoly : MvPolynomial (Fin 2) (ZMod 3) :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * (MvPolynomial.X 0 - MvPolynomial.X 1)

private theorem threeLinePoly_eq_sub :
    threeLinePoly =
      MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) (1 : ZMod 3) -
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) (1 : ZMod 3) := by
  unfold threeLinePoly
  have h1 : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 *
      (MvPolynomial.X 0 - MvPolynomial.X 1) =
      (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 -
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 3)) := by
    ring
  rw [h1, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
    MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    mul_one]

private theorem threeLinePoly_ne_zero : threeLinePoly ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 2]) h0
  simp only [threeLinePoly, map_mul, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_zero] at hev
  exact absurd hev (by decide)

private theorem threeLinePoly_totalDegree : threeLinePoly.totalDegree = 3 := by
  refine le_antisymm ?_ ?_
  · rw [threeLinePoly_eq_sub]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        decide)
    · exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
        decide)
  · have hmem : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ∈ threeLinePoly.support := by
      rw [MvPolynomial.mem_support_iff, threeLinePoly_eq_sub, AddMonoidAlgebra.coeff_sub,
        sub_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
        ite_eq_left rfl]
      have hne : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠
          Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 := by
        intro h
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
        rw [add_apply, add_apply, Finsupp.single_eq_same, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        omega
      rw [ite_eq_right hne.symm, sub_zero]
      decide
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hle
    exact hle

private theorem threeLinePoly_vanishingMult_origin :
    vanishingMult threeLinePoly (fun _ => 0) = 3 := by
  refine le_antisymm
    ((vanishingMult_le_totalDegree _ _).trans_eq threeLinePoly_totalDegree) ?_
  rw [le_vanishingMult_iff threeLinePoly_ne_zero]
  intro α hα
  rw [← coeff_shift_eq_eval_mvHasseDeriv]
  have hsh : MvPolynomial.shift (fun _ : Fin 2 => (0 : ZMod 3)) threeLinePoly = threeLinePoly := by
    simp only [MvPolynomial.shift, map_zero, add_zero]
    have h := MvPolynomial.aeval_X_eq_map (R := ZMod 3) (A := ZMod 3) threeLinePoly
    simpa only [Algebra.algebraMap_self, MvPolynomial.map_id] using h
  rw [hsh, threeLinePoly_eq_sub, AddMonoidAlgebra.coeff_sub, sub_apply,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hne1 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠ α := by
    intro h
    rw [← h, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hα
    omega
  have hne2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠ α := by
    intro h
    rw [← h, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hα
    omega
  rw [ite_eq_right hne1.symm, ite_eq_right hne2.symm, sub_self]

/-- Exact tightness of `sum_vanishingMult_piFinset_le`:
`∑ a ∈ (ZMod 3)^2, vanishingMult threeLinePoly a = 9 = 3 * 3 ^ (2 - 1)`. -/
example :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin 2 => (Finset.univ : Finset (ZMod 3))),
        vanishingMult threeLinePoly a =
      threeLinePoly.totalDegree * (Finset.univ : Finset (ZMod 3)).card ^ (2 - 1) := by
  have hub := sum_vanishingMult_piFinset_le (by omega : 1 ≤ 2) threeLinePoly_ne_zero
    (Finset.univ : Finset (ZMod 3))
  refine le_antisymm hub ?_
  rw [threeLinePoly_totalDegree, Finset.card_univ, ZMod.card]
  have hge1 : ∀ a : Fin 2 → ZMod 3, a 0 * a 1 * (a 0 - a 1) = 0 →
      1 ≤ vanishingMult threeLinePoly a := by
    intro a ha
    rw [le_vanishingMult_iff threeLinePoly_ne_zero]
    intro α hα
    have hα0 : α = 0 := by
      ext i
      by_contra hne
      have hi_pos : 0 < α i := Nat.pos_of_ne_zero (by simpa only [zero_apply] using hne)
      have hle := Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr (by omega))
      change α i ≤ α.sum (fun _ k => k) at hle
      omega
    rw [hα0, mvHasseDeriv_zero_order]
    simpa only [threeLinePoly, map_mul, map_sub, MvPolynomial.eval_X] using ha
  let S : Finset (Fin 2 → ZMod 3) :=
    {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![2, 0], ![1, 1], ![2, 2]}
  have hS_sub : S ⊆ Fintype.piFinset (fun _ : Fin 2 => (Finset.univ : Finset (ZMod 3))) :=
    fun a _ => Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _
  have hsum_ge : 9 ≤ ∑ a ∈ S, vanishingMult threeLinePoly a := by
    have h00 : (![0, 0] : Fin 2 → ZMod 3) = fun _ => 0 := by
      funext i
      fin_cases i <;> rfl
    have h1 : 3 ≤ vanishingMult threeLinePoly ![0, 0] := by
      rw [h00, threeLinePoly_vanishingMult_origin]
    have h2 : 1 ≤ vanishingMult threeLinePoly ![0, 1] := hge1 _ (by decide)
    have h3 : 1 ≤ vanishingMult threeLinePoly ![0, 2] := hge1 _ (by decide)
    have h4 : 1 ≤ vanishingMult threeLinePoly ![1, 0] := hge1 _ (by decide)
    have h5 : 1 ≤ vanishingMult threeLinePoly ![2, 0] := hge1 _ (by decide)
    have h6 : 1 ≤ vanishingMult threeLinePoly ![1, 1] := hge1 _ (by decide)
    have h7 : 1 ≤ vanishingMult threeLinePoly ![2, 2] := hge1 _ (by decide)
    have hmem1 : (![0, 0] : Fin 2 → ZMod 3) ∉
        ({![0, 1], ![0, 2], ![1, 0], ![2, 0], ![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by
      decide
    have hmem2 : (![0, 1] : Fin 2 → ZMod 3) ∉
        ({![0, 2], ![1, 0], ![2, 0], ![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
    have hmem3 : (![0, 2] : Fin 2 → ZMod 3) ∉
        ({![1, 0], ![2, 0], ![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
    have hmem4 : (![1, 0] : Fin 2 → ZMod 3) ∉
        ({![2, 0], ![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
    have hmem5 : (![2, 0] : Fin 2 → ZMod 3) ∉
        ({![1, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
    have hmem6 : (![1, 1] : Fin 2 → ZMod 3) ∉ ({![2, 2]} : Finset (Fin 2 → ZMod 3)) := by decide
    change 9 ≤ ∑ a ∈ insert ![0, 0] (insert ![0, 1] (insert ![0, 2] (insert ![1, 0]
      (insert ![2, 0] (insert ![1, 1] {![2, 2]}))))), vanishingMult threeLinePoly a
    rw [Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_insert hmem3,
      Finset.sum_insert hmem4, Finset.sum_insert hmem5, Finset.sum_insert hmem6,
      Finset.sum_singleton]
    omega
  exact hsum_ge.trans (Finset.sum_le_sum_of_subset hS_sub)

/-! ### 3. Explicit 7-point Besicovitch Kakeya set in `(ZMod 3)^2` -/

private def kakeyaF3 : Finset (Fin 2 → ZMod 3) :=
  {![0, 0], ![1, 0], ![2, 0], ![0, 1], ![0, 2], ![1, 1], ![2, 1]}

private theorem kakeyaF3_isKakeyaSet : IsKakeyaSet kakeyaF3 := by
  intro v _
  by_cases hv0 : v 0 = 0
  · refine ⟨![0, 0], fun t => ?_⟩
    have hpt : (![0, 0] : Fin 2 → ZMod 3) + t • v = ![0, t * v 1] := by
      funext i
      fin_cases i
      · simp [hv0]
      · simp
    rw [hpt]
    have hvert : ∀ y : ZMod 3, (![0, y] : Fin 2 → ZMod 3) ∈ kakeyaF3 := by decide
    exact hvert (t * v 1)
  · set m : ZMod 3 := v 1 * (v 0)⁻¹
    refine ⟨![0, -(m ^ 2)], fun t => ?_⟩
    have hpt : (![0, -(m ^ 2)] : Fin 2 → ZMod 3) + t • v =
        ![t * v 0, m * (t * v 0) - m ^ 2] := by
      funext i
      fin_cases i
      · simp
      · have hmul : m * (t * v 0) = t * v 1 := by
          dsimp [m]
          calc
            v 1 * (v 0)⁻¹ * (t * v 0) = t * v 1 * ((v 0)⁻¹ * v 0) := by ring
            _ = t * v 1 * 1 := by rw [inv_mul_cancel₀ hv0]
            _ = t * v 1 := mul_one _
        change -(m ^ 2) + t * v 1 = m * (t * v 0) - m ^ 2
        rw [hmul]
        ring
    rw [hpt]
    have hpar : ∀ a b : ZMod 3, (![b, a * b - a ^ 2] : Fin 2 → ZMod 3) ∈ kakeyaF3 := by decide
    exact hpar m (t * v 0)

/-- The 7-point Besicovitch Kakeya set satisfies `card_kakeya_mul_choose_ge` (`6 ≤ 7` at
`m = ℓ = 1`) and `card_kakeya_ge_dkss` (`(9 / 5) ^ 2 ≤ 7`). -/
example :
    kakeyaF3.card = 7 ∧
    Nat.choose 4 2 ≤ kakeyaF3.card * Nat.choose 2 2 ∧
    ((Fintype.card (ZMod 3) : ℝ) ^ 2 / (2 * Fintype.card (ZMod 3) - 1)) ^ 2 ≤ kakeyaF3.card := by
  refine ⟨by decide, ?_, card_kakeya_ge_dkss (by omega) kakeyaF3_isKakeyaSet⟩
  have h := card_kakeya_mul_choose_ge (n := 2) (m := 1) (ℓ := 1)
    (by omega) (by omega) (by omega) kakeyaF3_isKakeyaSet
  rw [ZMod.card] at h
  exact h

/-! ### 4. Concrete Wolff hairbrush witness in `(ZMod 5)^3` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def basisLinesF5 : DirectedLineFamily (ZMod 5) 3 where
  base := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  anchor := fun _ => 0
  nonzero := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  distinctDirs := by
    intro u hu v hv hne c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact hne rfl
    · simpa using congrFun hc 0
    · simpa using congrFun hc 0
    · simpa using congrFun hc 1
    · exact hne rfl
    · simpa using congrFun hc 1
    · simpa using congrFun hc 2
    · simpa using congrFun hc 2
    · exact hne rfl

private def basisLinesSetF5 : Finset (Fin 3 → ZMod 5) :=
  basisLinesF5.base.biUnion fun v => Finset.univ.image fun t : ZMod 5 => t • v

/-- Concrete Wolff hairbrush witness on the three coordinate axes in `(ZMod 5)^3`. -/
example :
    (Fintype.card (ZMod 5) : ℝ) +
      (Fintype.card (ZMod 5) : ℝ) * (Fintype.card (ZMod 5) - 1) / 2 *
        ((Fintype.card (ZMod 5) : ℝ) * basisLinesF5.base.card / basisLinesSetF5.card - 1) ≤
      basisLinesSetF5.card := by
  refine card_hairbrush_ge_wolff basisLinesF5 ?_ (by decide)
  intro v hv t
  simp only [basisLinesF5, zero_add]
  exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩⟩

/-! ### 5. Lagrange curve merger, Curve-Kakeya, and tight affine bad-seed witness -/

private def nodesF2 : Fin 2 ↪ ZMod 2 where
  toFun := ![0, 1]
  inj' := by decide

/-- Exact tightness of `card_badSeeds_affineCurveMerger_le` over `ZMod 2` using
`eval_lagrangeCurveMerger_node`: `r = 2`, `k = 1`, `v 0 = ![1, 0]` has bad seed `y = 1`,
achieving `1 = (2 - 1) * (2 ^ 1 - 1)`. -/
example :
    letI := Classical.propDecidable
    #{y : ZMod 2 | ¬ LinearIndependent (ZMod 2) (fun _ : Fin 1 =>
        lagrangeCurveMerger (n := 1) nodesF2 (fun i _ => (![1, 0] : Fin 2 → ZMod 2) i) y 0)} =
      (2 - 1) * (2 ^ 1 - 1) := by
  have hind : LinearIndependent (ZMod 2) (fun _ : Fin 1 => (1 : ZMod 2)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one, smul_eq_mul, mul_one] at hg
    rw [Fin.eq_zero i]
    exact hg
  have hub := card_badSeeds_affineCurveMerger_le (K := ZMod 2) nodesF2 (0 : Fin 2)
    (fun _ => (![1, 0] : Fin 2 → ZMod 2)) hind
  rw [ZMod.card] at hub
  refine le_antisymm hub ?_
  have heval1 : lagrangeCurveMerger (n := 1) nodesF2
      (fun i _ => (![1, 0] : Fin 2 → ZMod 2) i) 1 0 = 0 := by
    have h := congrFun (eval_lagrangeCurveMerger_node (n := 1) nodesF2
      (fun i _ => (![1, 0] : Fin 2 → ZMod 2) i) 1) 0
    simpa only [nodesF2, Function.Embedding.coeFn_mk, Matrix.cons_val_one,
      Matrix.cons_val_zero] using h
  have hbad1 : ¬ LinearIndependent (ZMod 2) (fun _ : Fin 1 =>
      lagrangeCurveMerger (n := 1) nodesF2 (fun i _ => (![1, 0] : Fin 2 → ZMod 2) i) 1 0) :=
    fun hli => hli.ne_zero (0 : Fin 1) heval1
  refine Finset.card_pos.mpr ⟨1, ?_⟩
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hbad1

private def nodesF5 : Fin 2 ↪ ZMod 5 where
  toFun := ![0, 1]
  inj' := by decide

private def properKakeyaF5 : Finset (Fin 2 → ZMod 5) :=
  Finset.univ.filter (fun p : Fin 2 → ZMod 5 => p 0 ≠ 0)

/-- Non-vacuous instantiation of `card_curveKakeya_ge_dkss` over `ZMod 5` (`n = 2`, `r = 2`,
`δ = 4 / 5`) with proper target `K ⊊ Finset.univ` (`K.card = 20`, `0 ∈ U \ K`) and non-constant
curves `x = ![u, u + ![1, 0]]`. -/
example :
    let U : Finset (Fin 2 → ZMod 5) := Finset.univ
    let K : Finset (Fin 2 → ZMod 5) := properKakeyaF5
    let γ : ℝ := (U.card : ℝ) / (Fintype.card (ZMod 5) : ℝ) ^ 2
    K.card = 20 ∧
    K ≠ Finset.univ ∧
    (0 : Fin 2 → ZMod 5) ∈ U ∧
    (0 : Fin 2 → ZMod 5) ∉ K ∧
    (γ * (4 / 5 : ℝ) * (Fintype.card (ZMod 5) : ℝ) ^ 2 /
      ((4 / 5 : ℝ) * Fintype.card (ZMod 5) + (γ * Fintype.card (ZMod 5) - 1) * (2 - 1))) ^ 2 ≤
      K.card := by
  dsimp only
  have h0_notMem : (0 : Fin 2 → ZMod 5) ∉ properKakeyaF5 := by simp [properKakeyaF5]
  refine ⟨by decide, fun h => h0_notMem (h.symm ▸ Finset.mem_univ _), Finset.mem_univ _,
    h0_notMem, ?_⟩
  refine card_curveKakeya_ge_dkss (n := 2) (r := 2) (by omega) (by omega) nodesF5 0
    (δ := 4 / 5) (by norm_num) (by rw [ZMod.card]; norm_num)
    (by simp only [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num) ?_
  intro u _
  refine ⟨![u, u + ![1, 0]], rfl, ?_⟩
  have hcurve0 : ∀ y : ZMod 5,
      lagrangeCurveMerger nodesF5 ![u, u + ![1, 0]] y 0 = u 0 + y := by
    intro y
    have herase0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have herase1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    simp only [lagrangeCurveMerger, lagrangeCurvePoly, Lagrange.interpolate_apply, Fin.sum_univ_two,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.add_apply, Lagrange.basis, Lagrange.basisDivisor, herase0, herase1,
      Finset.prod_singleton, nodesF5, Function.Embedding.coeFn_mk, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub, sub_zero, inv_neg, inv_one]
    ring
  have hfilter :
      Finset.univ.filter (fun y : ZMod 5 =>
        lagrangeCurveMerger nodesF5 ![u, u + ![1, 0]] y ∈ properKakeyaF5) =
        (Finset.univ : Finset (ZMod 5)).erase (-u 0) := by
    ext y
    simp only [properKakeyaF5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, hcurve0]
    exact ⟨fun hne heq => hne (by rw [heq, add_neg_cancel]),
      fun hne heq => hne (eq_neg_of_add_eq_zero_right heq)⟩
  have hcard : #{y : ZMod 5 | lagrangeCurveMerger nodesF5 ![u, u + ![1, 0]] y ∈ properKakeyaF5} =
      4 := by
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, ZMod.card]
  norm_num

/-! ### 6. Curve-merger boundary threshold witness (#12425) -/

/-- For every `n ≥ 1`, every parameter choice satisfying the `isSource_curveMerger` hypotheses,
and every `k ≤ (n - 1) * log₂ |F|`, `curveMergerError P k ≥ 1`, witnessing that the bound is
vacuous outside the high-min-entropy / somewhere-random regime `k > (n - 1) * log₂ |F|`. -/
example {F : Type*} [Field F] [Fintype F] {n Λ : ℕ} (hn : 1 ≤ n)
    (P : Cslib.Combinatorics.FiniteField.CurveTubeParams F n Λ)
    (hrm : P.dropOrder ≤ P.mult) {K_out : ℕ} (hK_pos : 1 ≤ K_out)
    (hK : K_out * Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n)
    {k : ℝ} (hk : k ≤ ((n - 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card F)) :
    (1 : ℝ) ≤ (Cslib.Combinatorics.FiniteField.curveMergerError P k : ℝ) := by
  have hchoose_lt : Nat.choose (P.mult + n - 1) n < Nat.choose (P.polyDeg + n) n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hK_pos) hK
  have hmult_le_deg : P.mult ≤ P.polyDeg := by
    by_contra hlt
    have hle : P.polyDeg + n ≤ P.mult + n - 1 := by omega
    exact not_lt_of_ge (Nat.choose_le_choose n hle) hchoose_lt
  have hdrop_le_deg : (P.dropOrder : ℝ) ≤ (P.polyDeg : ℝ) := by
    exact_mod_cast hrm.trans hmult_le_deg
  have hcard_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hdrop_pos : (0 : ℝ) < (P.dropOrder : ℝ) := by exact_mod_cast P.dropOrder_pos
  have hpow_card : (Fintype.card F : ℝ) ^ n = (Fintype.card F : ℝ) ^ (n - 1) * Fintype.card F := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hratio_ge : (Fintype.card F : ℝ) ^ (n - 1) ≤
      ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) := by
    push_cast
    rw [hpow_card, ← mul_assoc, mul_div_mul_right _ _ hcard_pos.ne', le_div_iff₀ hdrop_pos]
    have hpow_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hpow_le : (2 : ℝ) ^ k ≤ (Fintype.card F : ℝ) ^ (n - 1) := by
    have hlog_pow : ((n - 1 : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) =
        Real.logb 2 ((Fintype.card F : ℝ) ^ (n - 1)) := by
      rw [Real.logb_pow]
    calc (2 : ℝ) ^ k
        ≤ (2 : ℝ) ^ (Real.logb 2 ((Fintype.card F : ℝ) ^ (n - 1))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (hlog_pow ▸ hk)
      _ = (Fintype.card F : ℝ) ^ (n - 1) :=
          Real.rpow_logb two_pos (by norm_num) (by positivity)
  have htwo_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hfirst_ge : (1 : ℝ) ≤
      ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) *
        (2 : ℝ) ^ (-k) := by
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv, one_le_div htwo_pos]
    exact hpow_le.trans hratio_ge
  have hsecond_nonneg : (0 : ℝ) ≤ ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ) := by positivity
  change (1 : ℝ) ≤
    ((P.polyDeg * Fintype.card F ^ n : ℕ) : ℝ) / ((P.dropOrder * Fintype.card F : ℕ) : ℝ) *
      (2 : ℝ) ^ (-k) +
    ((P.polyDeg * (Λ - 1) : ℕ) : ℝ) /
      (((P.mult - P.dropOrder + 1) * Fintype.card F : ℕ) : ℝ)
  linarith

/-! ### 7. Concrete `CurveTubeParams` witness and `dropOrder = 0` vacuity boundary -/

private def paramsF5 : Cslib.Combinatorics.FiniteField.CurveTubeParams (ZMod 5) 2 2 where
  nodes := nodesF5
  mult := 2
  dropOrder := 2
  polyDeg := 3
  dropOrder_pos := by decide

private def targetF5 : Finset (Fin 2 → ZMod 5) :=
  {![0, 0], ![1, 0], ![0, 1]}

/-- Concrete non-vacuous `CurveTubeParams` / `CurveTubeIncidenceBound` witness over `(ZMod 5) ^ 2`
(`mult = 2`, `dropOrder = 2`, `polyDeg = 3`, `#targetF5 = 3`, with `3 * C(3, 2) = 9 < 10 = C(5, 2)`)
guaranteeing a proper exceptional set `Z ≠ Finset.univ` (`#Z < 25`) and curve-tube intersection at
most `3`, contrasted with the unguarded `dropOrder = 0` degeneracy where `Z = Finset.univ`
trivially satisfies `#Z * 0 * |F| ≤ polyDeg * |F| ^ n` and vacuous curve control. -/
example :
    Cslib.Combinatorics.FiniteField.CurveTubeIncidenceBound paramsF5 ∧
    (∃ Z : Finset (Fin 2 → ZMod 5),
      #Z * paramsF5.dropOrder * Fintype.card (ZMod 5) ≤
        paramsF5.polyDeg * Fintype.card (ZMod 5) ^ 2 ∧
      #Z < 25 ∧
      Z ≠ Finset.univ ∧
      ∀ (x : Fin 2 → Fin 2 → ZMod 5) (i₀ : Fin 2), x i₀ ∉ Z →
        #{t : ZMod 5 | lagrangeCurveMerger paramsF5.nodes x t ∈ targetF5} ≤ 3) ∧
    (#(Finset.univ : Finset (Fin 2 → ZMod 5)) * 0 * Fintype.card (ZMod 5) ≤
        paramsF5.polyDeg * Fintype.card (ZMod 5) ^ 2 ∧
      (∀ (x : Fin 2 → Fin 2 → ZMod 5) (i₀ : Fin 2),
        x i₀ ∉ (Finset.univ : Finset (Fin 2 → ZMod 5)) →
        #{t : ZMod 5 | lagrangeCurveMerger nodesF5 x t ∈ Finset.univ} ≤ 0) ∧
      #{t : ZMod 5 | lagrangeCurveMerger (n := 2) nodesF5 (fun _ => 0) t ∈ Finset.univ} = 5) := by
  have hinc : Cslib.Combinatorics.FiniteField.CurveTubeIncidenceBound paramsF5 :=
    Cslib.Combinatorics.FiniteField.curveTubeIncidenceBound_of_le paramsF5 (by decide)
  have htarget_card : #targetF5 ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (by simp))))
  have hchoose : #targetF5 * Nat.choose (paramsF5.mult + 2 - 1) 2 <
      Nat.choose (paramsF5.polyDeg + 2) 2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ htarget_card) (by decide)
  obtain ⟨Z, hZ_card, hZ_curve⟩ := hinc targetF5 hchoose
  have hdeg : paramsF5.polyDeg < paramsF5.dropOrder * Fintype.card (ZMod 5) :=
    lt_of_lt_of_le (lt_of_lt_of_eq (by decide : paramsF5.polyDeg < 5) (ZMod.card 5).symm)
      (Nat.le_mul_of_pos_left _ paramsF5.dropOrder_pos)
  obtain ⟨hZ_lt, hZ_ne⟩ := paramsF5.card_lt_of_incidence_bound hdeg hZ_card
  rw [ZMod.card] at hZ_lt
  refine ⟨hinc, ⟨Z, hZ_card, by omega, hZ_ne, fun x i₀ hx => ?_⟩, ?_, ?_, ?_⟩
  · have h := hZ_curve x i₀ hx
    dsimp only [paramsF5] at h ⊢
    omega
  · simp
  · intro x i₀ hx
    exact False.elim (hx (Finset.mem_univ _))
  · simp [ZMod.card]

end CslibFrontierTests.KakeyaMultiplicityMethod
