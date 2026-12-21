/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Parity
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Hasse
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.QuadraticTwist
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.HasseCharTwoOrdinary
import Mathlib.Tactic.NormNum.Prime
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
import Mathlib.FieldTheory.Finite.GaloisField
import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.VariableChange

/-!
# Elliptic curve tests (Edwards, Montgomery, Hasse bound, and variable change)

Consolidated tests for Edwards curves, Montgomery curves, Hasse point-count bounds, and
Weierstrass variable changes.
-/

set_option linter.privateModule false

/-! ## Edwards curves and their unified addition law: checked instances -/
namespace CslibFrontierTests.Foundations.AlgebraicGeometry.EdwardsCurve

open Cslib.ForMathlib (EdwardsCurve)

section TestZMod7

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def testE7 : EdwardsCurve (ZMod 7) where
  d := 3
  d_ne_zero := by decide
  d_ne_one := by decide

example (P Q : testE7.Point) :
    1 + testE7.d * P.x * Q.x * P.y * Q.y ≠ 0 ∧
      1 - testE7.d * P.x * Q.x * P.y * Q.y ≠ 0 :=
  testE7.denom_ne_zero (by decide) P Q

example (P : testE7.Point) : testE7.add (by decide) testE7.zero P = P :=
  testE7.zero_add (by decide) P

example (P : testE7.Point) : testE7.add (by decide) P testE7.zero = P :=
  testE7.add_zero (by decide) P

example (P Q : testE7.Point) : testE7.add (by decide) P Q = testE7.add (by decide) Q P :=
  testE7.add_comm (by decide) P Q

example (P : testE7.Point) : testE7.add (by decide) (testE7.neg P) P = testE7.zero :=
  testE7.neg_add_cancel (by decide) P

example :
    testE7.add (by decide) testE7.order4Point testE7.order4Point = ⟨0, -1, by decide⟩ := by
  ext <;> simp

example : testE7.neg testE7.order4Point = ⟨-1, 0, by decide⟩ := by
  ext <;> simp

private def testE7' : EdwardsCurve (ZMod 7) where
  d := 5
  d_ne_zero := by decide
  d_ne_one := by decide

private def testP7' : testE7'.Point := ⟨3, 2, by decide⟩

example : testE7'.add (by decide) testP7' testP7' = ⟨2, 3, by decide⟩ := by
  ext
  · rw [EdwardsCurve.add_x]
    simp only [testP7', testE7']
    rw [div_eq_iff (by decide)]
    decide
  · rw [EdwardsCurve.add_y]
    simp only [testP7', testE7']
    rw [div_eq_iff (by decide)]
    decide

example :
    testE7'.Equation ((3 * 2 + 3 * 2) / (1 + testE7'.d * 3 * 3 * 2 * 2))
      ((2 * 2 - 3 * 3) / (1 - testE7'.d * 3 * 3 * 2 * 2)) :=
  testE7'.equation_add (by decide) (by decide) (by decide) (by decide)

end TestZMod7

section CharTwo

-- In characteristic two, `¬ IsSquare E.d` restricts `E.Point` to `E.zero` and `E.order4Point`,
-- and `E.order4Point` has order two.
example {F : Type*} [Field F] (h2 : (2 : F) = 0) (E : EdwardsCurve F) (hd : ¬IsSquare E.d)
    (P : E.Point) :
    (P = E.zero ∨ P = E.order4Point) ∧
      E.order4Point ≠ E.zero ∧ E.add hd E.order4Point E.order4Point = E.zero := by
  have hm1 : (-1 : F) = 1 := neg_eq_iff_add_eq_zero.mpr (by rw [one_add_one_eq_two, h2])
  have hxy : P.x * P.y = 0 := E.mul_xy_eq_zero_of_two_eq_zero h2 hd P
  refine ⟨?_, ?_, ?_⟩
  · have hP := P.eq
    simp only [EdwardsCurve.Equation] at hP
    rcases mul_eq_zero.mp hxy with hx | hy
    · left
      have hy1 : P.y ^ 2 = 1 := by simpa [hx] using hP
      rcases sq_eq_one_iff.mp hy1 with hy' | hy' <;> ext <;> simp [hx, hy', hm1]
    · right
      have hx1 : P.x ^ 2 = 1 := by simpa [hy] using hP
      rcases sq_eq_one_iff.mp hx1 with hx' | hx' <;> ext <;> simp [hx', hy, hm1]
  · intro h
    exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrArg EdwardsCurve.Point.x h)
  · ext <;> simp [hm1]

end CharTwo

section SquareDFailure

private local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

-- Square `d = 4` in `ZMod 11` gives zero addition denominators on curve points.
private def badE11 : EdwardsCurve (ZMod 11) where
  d := 4
  d_ne_zero := by decide
  d_ne_one := by decide

private def badP11 : badE11.Point := ⟨2, 3, by decide⟩
private def badQ11 : badE11.Point := ⟨8, 2, by decide⟩

example : IsSquare badE11.d ∧
    1 - badE11.d * badP11.x * badP11.x * badP11.y * badP11.y = 0 ∧
    1 + badE11.d * badP11.x * badQ11.x * badP11.y * badQ11.y = 0 :=
  ⟨⟨2, by decide⟩, by decide, by decide⟩

end SquareDFailure

end CslibFrontierTests.Foundations.AlgebraicGeometry.EdwardsCurve

/-! ## Point counts, Hasse's bound, and quadratic twists for small elliptic curves over `ZMod p`, -/
namespace CslibFrontierTests.EllipticCurveHasse

open WeierstrassCurve Cslib.ForMathlib.WeierstrassCurve

local instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
local instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-- The curve `y² = x³ + 3x + 3` over `ZMod 7`. -/
abbrev E7 : WeierstrassCurve (ZMod 7) := ofCubic 0 3 3

theorem Δ_E7 : E7.Δ ≠ 0 := by decide

local instance : E7.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E7⟩

/-- The curve `y² + y = x³` over `ZMod 2`. -/
abbrev E2 : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 0, 0⟩

theorem Δ_E2 : E2.Δ ≠ 0 := by decide

local instance : E2.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E2⟩

theorem ringChar_zmod_seven : ringChar (ZMod 7) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

/-- `E7` has 6 points: the point at infinity, `(1, 0)`, `(3, ±2)` and `(4, ±3)`. -/
theorem natCard_E7 : Nat.card E7.toAffine.Point = 6 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E7.toAffine Δ_E7,
    Nat.card_eq_fintype_card]
  decide

/-- `E2` has 3 points: the point at infinity, `(0, 0)` and `(0, 1)`. -/
theorem natCard_E2 : Nat.card E2.toAffine.Point = 3 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E2.toAffine Δ_E2,
    Nat.card_eq_fintype_card]
  decide

-- The point count of `E7` forces the character sum of `x³ + 3x + 3` over `ZMod 7` to be `-2`.
example : cubicCharSum (E7.b₂ / 4) (E7.b₄ / 2) (E7.b₆ / 4) = -2 := by
  have h := natCard_point_eq ringChar_zmod_seven E7
  rw [natCard_E7, ZMod.card] at h
  omega

-- Manin's bound on that character sum, with the discriminant hypothesis checked by `decide`.
example : cubicCharSum (0 : ZMod 7) 3 3 ^ 2 ≤ 4 * 7 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using
    cubicCharSum_sq_le ringChar_zmod_seven (α := (0 : ZMod 7)) (β := 3) (γ := 3) (by decide)

-- Hasse's bound for `E7` in integer form: `(6 - 8)² ≤ 28`.
example : ((Nat.card E7.toAffine.Point : ℤ) - (7 + 1)) ^ 2 ≤ 4 * 7 := by
  simpa only [ZMod.card, Nat.cast_ofNat] using hasse_bound E7

-- The real form for `E7`: `|6 - 8| ≤ 2 √7`.
example : |(6 : ℝ) - (7 + 1)| ≤ 2 * Real.sqrt 7 := by
  have h := abs_natCard_point_sub_le E7
  rw [natCard_E7, ZMod.card] at h
  exact_mod_cast h

-- `hasse_bound_zmod` for `E7`, and for `E2` in characteristic two.
example : (7 : ℝ) + 1 - 2 * Real.sqrt 7 ≤ Nat.card E7.toAffine.Point ∧
    (Nat.card E7.toAffine.Point : ℝ) ≤ 7 + 1 + 2 * Real.sqrt 7 := by
  exact_mod_cast hasse_bound_zmod E7

example : (2 : ℝ) + 1 - 2 * Real.sqrt 2 ≤ Nat.card E2.toAffine.Point ∧
    (Nat.card E2.toAffine.Point : ℝ) ≤ 2 + 1 + 2 * Real.sqrt 2 := by
  exact_mod_cast hasse_bound_zmod E2

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The curve `y² = x³ + 3x` over `ZMod 5`. -/
abbrev E5 : WeierstrassCurve (ZMod 5) := ofCubic 0 3 0

/-- The curve `y² = x³ + 2x` over `ZMod 5`. -/
abbrev E5' : WeierstrassCurve (ZMod 5) := ofCubic 0 2 0

theorem Δ_E5 : E5.Δ ≠ 0 := by decide

theorem Δ_E5' : E5'.Δ ≠ 0 := by decide

local instance : E5.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E5⟩

local instance : E5'.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E5'⟩

/-- `E5` has 10 points, the most that Hasse's bound allows over `ZMod 5`. -/
theorem natCard_E5 : Nat.card E5.toAffine.Point = 10 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E5.toAffine Δ_E5,
    Nat.card_eq_fintype_card]
  decide

/-- `E5'` has 2 points, the fewest that Hasse's bound allows over `ZMod 5`. -/
theorem natCard_E5' : Nat.card E5'.toAffine.Point = 2 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E5'.toAffine Δ_E5',
    Nat.card_eq_fintype_card]
  decide

-- Over `ZMod 5`, Hasse's bound gives `2 ≤ #E ≤ 10` for every elliptic curve, and `E5'` and `E5`
-- show that both ends are attained.
example (W : WeierstrassCurve (ZMod 5)) [W.IsElliptic] :
    2 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 10 := by
  have h := hasse_bound W
  simp only [ZMod.card, Nat.cast_ofNat] at h
  constructor
  · have : (2 : ℤ) ≤ Nat.card W.toAffine.Point := by nlinarith
    exact_mod_cast this
  · have : (Nat.card W.toAffine.Point : ℤ) ≤ 10 := by nlinarith
    exact_mod_cast this

example : (2 : ℤ) = Nat.card E5'.toAffine.Point ∧ (Nat.card E5.toAffine.Point : ℤ) = 10 := by
  rw [natCard_E5', natCard_E5]
  norm_num

/-! ### Characteristic two -/

/-- The curve `y² + y = x³ + x` over `ZMod 2` (`j = 0`). -/
abbrev E2s : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 0⟩

/-- The curve `y² + y = x³ + x + 1` over `ZMod 2` (`j = 0`). -/
abbrev E2s' : WeierstrassCurve (ZMod 2) := ⟨0, 0, 1, 1, 1⟩

theorem Δ_E2s : E2s.Δ ≠ 0 := by decide

theorem Δ_E2s' : E2s'.Δ ≠ 0 := by decide

local instance : E2s.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E2s⟩

local instance : E2s'.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E2s'⟩

/-- `E2s` has 5 points, the most that Hasse's bound allows over `ZMod 2`. -/
theorem natCard_E2s : Nat.card E2s.toAffine.Point = 5 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E2s.toAffine Δ_E2s,
    Nat.card_eq_fintype_card]
  decide

/-- `E2s'` has only the point at infinity, the fewest that Hasse's bound allows over `ZMod 2`. -/
theorem natCard_E2s' : Nat.card E2s'.toAffine.Point = 1 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E2s'.toAffine
      Δ_E2s',
    Nat.card_eq_fintype_card]
  decide

-- Over `ZMod 2`, Hasse's bound gives `1 ≤ #E ≤ 5` for every elliptic curve, and `E2s'` and `E2s`
-- show that both ends are attained.
example (W : WeierstrassCurve (ZMod 2)) [W.IsElliptic] :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5 := by
  have h := hasse_bound W
  simp only [ZMod.card, Nat.cast_ofNat] at h
  constructor
  · have : (1 : ℤ) ≤ Nat.card W.toAffine.Point := by nlinarith
    exact_mod_cast this
  · have : (Nat.card W.toAffine.Point : ℤ) ≤ 5 := by nlinarith
    exact_mod_cast this

open Manin.CharTwo.Ordinary in
-- The ordinary branch of Hasse's bound, on `Y² + X Y = X³ + X² + 1` over `ZMod 2`.
example : ((Nat.card (curve (1 : ZMod 2) 1).toAffine.Point : ℤ) - 3) ^ 2 ≤ 8 := by
  have : (curve (1 : ZMod 2) 1).IsCharTwoJNeZeroNF := ⟨rfl, rfl, rfl⟩
  have : (curve (1 : ZMod 2) 1).IsElliptic := ⟨isUnit_iff_ne_zero.2 (by decide)⟩
  simpa [ZMod.card] using hasse_bound_of_isCharTwoJNeZeroNF (curve (1 : ZMod 2) 1)

/-! ### Boneh–Shoup §15.2, Equation (15.4) (p. 618): `y² = x³ + 1` over `ZMod 11` -/

/-- The curve `y² = x³ + 1` over `ZMod 11` from Equation (15.4) of [BonehShoup2023]. -/
abbrev E11 : WeierstrassCurve (ZMod 11) := ofCubic 0 0 1

theorem Δ_E11 : E11.Δ ≠ 0 := by decide

local instance : E11.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E11⟩

/-- The 11 affine points of `y² = x³ + 1` over `ZMod 11` listed in Equation (15.4) of
[BonehShoup2023]: `(-1, 0), (0, ±1), (2, ±3), (5, ±4), (7, ±5), (9, ±2)`. -/
theorem affinePoints_E11 :
    (Finset.univ.filter fun xy : ZMod 11 × ZMod 11 ↦ E11.toAffine.Equation xy.1 xy.2) =
      {(-1, 0), (0, 1), (0, -1), (2, 3), (2, -3), (5, 4), (5, -4), (7, 5), (7, -5),
        (9, 2), (9, -2)} := by
  decide

/-- Equation (15.4) of [BonehShoup2023]: `y² = x³ + 1` over `ZMod 11` has 12 points. -/
theorem natCard_E11 : Nat.card E11.toAffine.Point = 12 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation E11.toAffine Δ_E11,
    Nat.card_eq_fintype_card]
  decide

-- The point count of `E11` is `11 + 1 - t` with `t = 0`, so the cubic character sum is `0`.
example : cubicCharSum E11.a₂ E11.a₄ E11.a₆ = 0 := by
  have h := natCard_point_eq_of_isCharNeTwoNF E11
  rw [natCard_E11, ZMod.card] at h
  omega

/-! ### Boneh–Shoup §15.3.2 (p. 623): quadratic twists over `ZMod 11`, `ZMod 7`, `ZMod 5`,
`ZMod 3` -/

theorem not_isSquare_two_zmod_eleven : ¬ IsSquare (2 : ZMod 11) := by decide

/-- Over `ZMod 11`, twisting `E11` by the non-residue `2` gives a curve with `2 * 11 + 2 - 12 = 12`
points (`t = 0`, so `p + 1 + t = 12`). -/
theorem natCard_quadraticTwist_E11 :
    Nat.card (quadraticTwist E11 2).toAffine.Point = 12 := by
  have h := natCard_point_add_quadraticTwist_zmod E11 not_isSquare_two_zmod_eleven
  rw [natCard_E11] at h
  omega

-- Explicit action of `quadraticTwistEquationEquiv` and `quadraticTwistPointEquiv` across the
-- module boundary on `(1, 1)` for `2 y² = x³ + 1` over `ZMod 11` (`(c x, c² y) = (2, 4)`),
-- and the resulting cardinality identities.
example :
    (quadraticTwistEquationEquiv E11 (c := 2) (by decide) ⟨(1, 1), by decide⟩ :
      ZMod 11 × ZMod 11) = (2, 4) := by
  simp only [quadraticTwistEquationEquiv_apply]
  decide

example :
    ((quadraticTwistEquationEquiv E11 (c := 2) (by decide)).symm ⟨(2, 4), by decide⟩ :
      ZMod 11 × ZMod 11) = (1, 1) := by
  simp only [quadraticTwistEquationEquiv_symm_apply]
  ext
  · exact inv_mul_cancel₀ (by decide)
  · rw [show (4 : ZMod 11) = 2 ^ 2 by decide]
    exact inv_mul_cancel₀ (by decide)

example : quadraticTwistPointEquiv E11 (c := 2) (by decide) 0 = 0 ∧
    (quadraticTwistPointEquiv E11 (c := 2) (by decide)).symm 0 = 0 :=
  ⟨quadraticTwistPointEquiv_zero E11 _, quadraticTwistPointEquiv_symm_zero E11 _⟩

example :
    quadraticTwistPointEquiv E11 (c := 2) (by decide) (.some (2 : ZMod 11) 4 (by decide)) =
      WithZero.coe ((quadraticTwistEquationEquiv E11 (by decide)).symm ⟨(2, 4), by decide⟩) :=
  quadraticTwistPointEquiv_some E11 (by decide) _

example :
    (quadraticTwistPointEquiv E11 (c := 2) (by decide)).symm
      (WithZero.coe ⟨((1 : ZMod 11), 1), by decide⟩) =
      .some (2 * 1) (2 ^ 2 * 1) (by decide) :=
  quadraticTwistPointEquiv_symm_coe E11 (by decide) (by decide) (by decide)

example :
    Nat.card (quadraticTwist E11 2).toAffine.Point =
      1 + Nat.card {xy : ZMod 11 × ZMod 11 // 2 * xy.2 ^ 2 = xy.1 ^ 3 + 0 * xy.1 + 1} :=
  natCard_point_quadraticTwist_eq_one_add_of_isShortNF E11 (by decide)

-- Basic algebraic identities on `quadraticTwist` and its discriminant.
example : quadraticTwist E11 1 = E11 ∧
    quadraticTwist (quadraticTwist E11 2) 3 = quadraticTwist E11 6 ∧
    (quadraticTwist E11 2).Δ = 2 ^ 6 * E11.Δ :=
  ⟨quadraticTwist_one E11, quadraticTwist_quadraticTwist E11 2 3, quadraticTwist_Δ E11 2⟩

-- Direct count of the book's twisted equation `3 y² = x³ + 3 x + 3` over `ZMod 7` (`9` affine
-- solutions, hence `1 + 9 = 10` points).
example : Fintype.card {xy : ZMod 7 × ZMod 7 // 3 * xy.2 ^ 2 = xy.1 ^ 3 + 3 * xy.1 + 3} = 9 := by
  decide

theorem not_isSquare_three_zmod_seven : ¬ IsSquare (3 : ZMod 7) := by decide

/-- Over `ZMod 7`, `E7` has `6 = 7 + 1 - 2` points (`t = 2`), so its twist by the non-residue `3`
has `7 + 1 + 2 = 10` points. -/
theorem natCard_quadraticTwist_E7 :
    Nat.card (quadraticTwist E7 3).toAffine.Point = 10 := by
  have h : (Nat.card (quadraticTwist E7 3).toAffine.Point : ℤ) = Fintype.card (ZMod 7) + 1 + 2 :=
    natCard_point_quadraticTwist_eq_of_eq_sub E7 not_isSquare_three_zmod_seven
      (by rw [natCard_E7, ZMod.card]; rfl)
  rw [ZMod.card, Nat.cast_ofNat] at h
  exact_mod_cast h

/-- Over `ZMod 5`, `E5'` is the quadratic twist of `E5` by the non-residue `2`, and
`10 + 2 = 12`. -/
theorem quadraticTwist_E5_eq_E5' : quadraticTwist E5 2 = E5' := by
  ext <;> decide

example : Nat.card E5.toAffine.Point + Nat.card E5'.toAffine.Point = 2 * 5 + 2 := by
  rw [← quadraticTwist_E5_eq_E5']
  exact natCard_point_add_quadraticTwist_zmod E5 (by decide)

-- Characteristic 3 with `a₂ ≠ 0` (in `IsCharNeTwoNF`, not in `IsShortNF`): `y² = x³ + x² + 2`
-- over `ZMod 3`, twisted by the non-residue `2`.
abbrev E3 : WeierstrassCurve (ZMod 3) := ofCubic 1 0 2

theorem Δ_E3 : E3.Δ ≠ 0 := by decide

local instance : E3.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_E3⟩

example : E3.a₂ ≠ 0 := by decide

example :
    Nat.card E3.toAffine.Point + Nat.card (quadraticTwist E3 2).toAffine.Point = 2 * 3 + 2 :=
  natCard_point_add_quadraticTwist_zmod E3 (by decide)

/-! ### Counterexamples showing each hypothesis is needed -/

-- 1. `hc : ¬ IsSquare c` is needed: for the nonzero square `c = 4` in `ZMod 7`, the character sum
-- is unchanged (`cubicCharSum_mul_of_isSquare`) and the twist of `E7` also has 6 points
-- (`natCard_point_quadraticTwist_of_isSquare`), so the sum is `12 ≠ 16`.
example :
    cubicCharSum ((4 : ZMod 7) * 0) (4 ^ 2 * 3) (4 ^ 3 * 3) = cubicCharSum (0 : ZMod 7) 3 3 :=
  cubicCharSum_mul_of_isSquare 0 3 3 (by decide) (by decide)

example : Nat.card (quadraticTwist E7 4).toAffine.Point = 6 := by
  rw [natCard_point_quadraticTwist_of_isSquare E7 (by decide) (by decide), natCard_E7]

example :
    Nat.card E7.toAffine.Point + Nat.card (quadraticTwist E7 4).toAffine.Point ≠ 2 * 7 + 2 := by
  rw [natCard_point_quadraticTwist_of_isSquare E7 (by decide) (by decide), natCard_E7]
  decide

-- 2. `hc : c ≠ 0` is needed for `isElliptic_quadraticTwist` and
-- `natCard_point_quadraticTwist_eq_one_add`: at `c = 0`, `quadraticTwist E7 0` is the singular
-- curve `y² = x³` (`Δ = 0`) with 7 nonsingular points (including `O`), whereas
-- `1 + #{0 · y² = x³ + 3x + 3}` is `8`.
example : ¬ (quadraticTwist E7 0).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  decide

example :
    Nat.card (quadraticTwist E7 0).toAffine.Point ≠
      1 + Nat.card {xy : ZMod 7 × ZMod 7 // 0 * xy.2 ^ 2 = xy.1 ^ 3 + E7.a₄ * xy.1 + E7.a₆} := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_nonsingular
      (quadraticTwist E7 0).toAffine,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

-- 3. `[W.IsElliptic]` is needed for `natCard_point_add_quadraticTwist` (though not for
-- `natCard_equation_add_quadraticTwist`): the cuspidal cubic `y² = x³` over `ZMod 7` and its
-- twist by `3` have `7 + 7 = 14` affine solutions, but only `7 + 7 = 14 ≠ 16` nonsingular points.
abbrev W7_sing : WeierstrassCurve (ZMod 7) := ofCubic 0 0 0

example :
    Nat.card {xy : ZMod 7 × ZMod 7 // W7_sing.toAffine.Equation xy.1 xy.2} +
      Nat.card {xy : ZMod 7 × ZMod 7 // (quadraticTwist W7_sing 3).toAffine.Equation xy.1 xy.2} =
      2 * 7 :=
  natCard_equation_add_quadraticTwist W7_sing not_isSquare_three_zmod_seven

example :
    Nat.card W7_sing.toAffine.Point + Nat.card (quadraticTwist W7_sing 3).toAffine.Point ≠
      2 * 7 + 2 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_nonsingular
      W7_sing.toAffine,
    Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_nonsingular
      (quadraticTwist W7_sing 3).toAffine,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

-- 4. `[W.IsCharNeTwoNF]` is needed: the elliptic curve `y² + 2y = x³ + 3x + 2` over `ZMod 7`
-- (`a₃ = 2 ≠ 0`) has 6 points, and `quadraticTwist` (which ignores `a₁` and `a₃`) also gives a
-- 6-point curve, so the sum is `12 ≠ 16`.
abbrev W7_a₃ : WeierstrassCurve (ZMod 7) := ⟨0, 0, 2, 3, 2⟩

theorem Δ_W7_a₃ : W7_a₃.Δ ≠ 0 := by decide

local instance : W7_a₃.IsElliptic := ⟨isUnit_iff_ne_zero.2 Δ_W7_a₃⟩

example :
    Nat.card W7_a₃.toAffine.Point + Nat.card (quadraticTwist W7_a₃ 3).toAffine.Point ≠
      2 * 7 + 2 := by
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_nonsingular W7_a₃.toAffine,
    Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_nonsingular
      (quadraticTwist W7_a₃ 3).toAffine,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

-- 5. Characteristic 2: over `ZMod 2` every element is a square (`¬ IsSquare c` is false) and
-- no `IsCharNeTwoNF` curve is elliptic, which is why `ringChar F ≠ 2` is not needed as an extra
-- hypothesis on `natCard_point_eq_of_isCharNeTwoNF` or `natCard_point_add_quadraticTwist`.
example (c : ZMod 2) : IsSquare c :=
  FiniteField.isSquare_of_char_two (by rw [ZMod.ringChar_zmod_n]) c

example (W : WeierstrassCurve (ZMod 2)) [W.IsCharNeTwoNF] : ¬ W.IsElliptic :=
  fun _ ↦ ringChar_ne_two_of_isCharNeTwoNF W (ZMod.ringChar_zmod_n 2)

end CslibFrontierTests.EllipticCurveHasse

/-! ## Montgomery curve tests -/
namespace CslibFrontierTests.Montgomery

open WeierstrassCurve Cslib.ForMathlib.WeierstrassCurve Cslib.ForMathlib
open Cslib.ForMathlib.MontgomeryCurve

section ZMod7

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private local instance : Invertible (2 : ZMod 7) := ⟨4, by decide, by decide⟩
private local instance : Invertible (3 : ZMod 7) := ⟨5, by decide, by decide⟩

private lemma ringChar_zmod_seven : ringChar (ZMod 7) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  decide

private def testM7 : MontgomeryCurve (ZMod 7) where
  A := 3
  B := 1
  nondegenerate := by decide

-- `toWeierstrass` coincides with a quadratic twist of `Y² = X³ + A X² + X`.
example : testM7.toWeierstrass = quadraticTwist (ofCubic testM7.A 1 0) testM7.B⁻¹ :=
  testM7.toWeierstrass_eq_quadraticTwist

-- `toWeierstrassEquiv` maps `.zero` to `0` and affine points to `(u / B, v / B)`.
example : testM7.toWeierstrassEquiv (by decide) .zero = 0 :=
  testM7.toWeierstrassEquiv_zero (by decide)

example :
    let h21 : testM7.Equation 2 1 := by decide
    testM7.toWeierstrassEquiv (by decide) (.some 2 1 h21) =
      .some (2 / testM7.B) (1 / testM7.B)
        (testM7.toWeierstrass_nonsingular_div (by decide) h21) := by
  intro h21
  exact testM7.toWeierstrassEquiv_some (by decide) h21

-- `toShortWeierstrass` puts `testM7` in short normal form and agrees with `toShortNF`.
example : testM7.toShortWeierstrass.IsShortNF :=
  testM7.isShortNF_toShortWeierstrass (by decide)

example : testM7.toShortWeierstrass = testM7.toWeierstrass.toShortNF • testM7.toWeierstrass :=
  testM7.toShortWeierstrass_eq_toShortNF

example : Nonempty (testM7.Point ≃ testM7.toShortWeierstrass.toAffine.Point) := by
  refine ⟨(testM7.toWeierstrassEquiv (by decide)).trans ?_⟩
  rw [testM7.toShortWeierstrass_eq_toShortNF]
  exact (variableChangePointEquiv _ testM7.toWeierstrass).symm.toEquiv

example : 4 ∣ Nat.card testM7.Point :=
  testM7.four_dvd_natCard_point ringChar_zmod_seven

example : 4 ∣ Nat.card testM7.toWeierstrass.toAffine.Point :=
  testM7.four_dvd_natCard_toWeierstrass_point ringChar_zmod_seven

-- An odd-order Weierstrass curve (`y² = x³ + 2`, order 9 over `ZMod 7`) cannot come from a
-- Montgomery curve via a point bijection or admissible change of variables.
private def oddW7 : WeierstrassCurve (ZMod 7) :=
  ⟨0, 0, 0, 0, 2⟩

private lemma oddW7_card : Nat.card oddW7.toAffine.Point = 9 := by
  have hΔ : oddW7.Δ ≠ 0 := by decide
  rw [Cslib.ForMathlib.WeierstrassCurve.Affine.natCard_point_eq_one_add_equation oddW7.toAffine hΔ,
    Nat.card_congr (Equiv.subtypeEquivRight fun xy : ZMod 7 × ZMod 7 ↦
      _root_.WeierstrassCurve.Affine.equation_iff (W := oddW7.toAffine) xy.1 xy.2),
    Nat.card_eq_fintype_card]
  decide

example (M : MontgomeryCurve (ZMod 7)) : IsEmpty (M.Point ≃ oddW7.toAffine.Point) := by
  refine ⟨fun e ↦ ?_⟩
  have h4 := M.four_dvd_natCard_point ringChar_zmod_seven
  rw [Nat.card_congr e, oddW7_card] at h4
  exact absurd h4 (by decide)

example (M : MontgomeryCurve (ZMod 7)) (C : VariableChange (ZMod 7)) :
    C • M.toWeierstrass ≠ oddW7 :=
  M.not_variableChange_of_odd ringChar_zmod_seven (by rw [oddW7_card]; decide) C

end ZMod7

section CharThree

private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

-- Characteristic 3: `equation_iff_toShortWeierstrass` holds without `3 ≠ 0`, while
-- `toShortWeierstrass.IsShortNF` fails when `A ≠ 0` (witnessed over `GF(9)`, since `ZMod 3`
-- forces `A = 0`).
example {F : Type*} [Field F] [CharP F 3] (M : MontgomeryCurve F) (hA : M.A ≠ 0) :
    ¬ M.toShortWeierstrass.IsShortNF :=
  M.not_isShortNF_toShortWeierstrass (CharP.cast_eq_zero F 3) hA

example (M : MontgomeryCurve (ZMod 3)) : M.A = 0 := by
  have h := M.discr_ne_zero
  rcases (by decide : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2) M.A with hA | hA | hA
  · exact hA
  · exact absurd (by rw [hA]; decide) h
  · exact absurd (by rw [hA]; decide) h

private abbrev GF9 := GaloisField 3 2

example : ∃ M : MontgomeryCurve GF9, ¬ M.toShortWeierstrass.IsShortNF := by
  classical
  let _ : Fintype GF9 := Fintype.ofFinite GF9
  have hne : ({0, 1, -1} : Finset GF9) ≠ Finset.univ := by
    intro h
    have hle : (Finset.univ : Finset GF9).card ≤ 3 := by
      rw [← h]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    rw [Finset.card_univ, Fintype.card_eq_nat_card, GaloisField.card 3 2 (by norm_num)] at hle
    omega
  obtain ⟨A, -, hAn⟩ := Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hne)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hAn
  rcases hAn with ⟨hA0, hA1, hAm1⟩
  have hdiscr : A ^ 2 - 4 ≠ 0 := by
    have h4 : (4 : GF9) = 1 := by
      have : (3 : GF9) = 0 := CharP.cast_eq_zero GF9 3
      linear_combination this
    rw [h4, show A ^ 2 - 1 = (A - 1) * (A + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hA1) (fun h ↦ hAm1 (eq_neg_of_add_eq_zero_left h))
  let M : MontgomeryCurve GF9 := ⟨A, 1, mul_ne_zero one_ne_zero hdiscr⟩
  exact ⟨M, M.not_isShortNF_toShortWeierstrass (CharP.cast_eq_zero GF9 3) hA0⟩

example (M : MontgomeryCurve GF9) (x y : GF9) :
    M.Equation (M.B * x - M.A / 3) (M.B * y) ↔ M.toShortWeierstrass.toAffine.Equation x y :=
  M.equation_iff_toShortWeierstrass x y

end CharThree

section CharTwo

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

-- Characteristic 2 breaks Montgomery non-singularity and 4-divisibility: over `ZMod 2` the
-- equation of `badM2` is `v = u`, so its points are infinity, `(0, 0)` and `(1, 1)`, and
-- `natCard_point_eq_one_add` counts three.
private def badM2 : MontgomeryCurve (ZMod 2) where
  A := 1
  B := 1
  nondegenerate := by decide

example : badM2.toWeierstrass.Δ = 0 ∧ Nat.card badM2.Point = 3 := by
  refine ⟨?_, ?_⟩
  · rw [badM2.toWeierstrass_Δ, show (16 : ZMod 2) = 0 by decide, zero_mul, zero_div]
  · rw [badM2.natCard_point_eq_one_add, Nat.card_eq_fintype_card]
    decide

end CharTwo

end CslibFrontierTests.Montgomery

/-! ## Variable change tests on affine Weierstrass points -/
namespace CslibFrontierTests.VariableChange

open WeierstrassCurve Cslib.ForMathlib.WeierstrassCurve

theorem generic_variableChange_map_add {F : Type*} [Field F] [DecidableEq F]
    (C : VariableChange F) (W : WeierstrassCurve F) {x₁ y₁ x₂ y₂ x₃ y₃ : F}
    (h₁ : (C • W).toAffine.Nonsingular x₁ y₁) (h₂ : (C • W).toAffine.Nonsingular x₂ y₂)
    (h₃' : W.toAffine.Nonsingular x₃ y₃)
    (hadd : (.some _ _ ((variableChange_nonsingular_iff C W x₁ y₁).mp h₁) : W.toAffine.Point) +
        .some _ _ ((variableChange_nonsingular_iff C W x₂ y₂).mp h₂) =
      .some x₃ y₃ h₃') :
    variableChangePointEquiv C W ((.some x₁ y₁ h₁ : (C • W).toAffine.Point) + .some x₂ y₂ h₂) =
      .some x₃ y₃ h₃' := by
  rw [map_add, variableChangePointEquiv_some, variableChangePointEquiv_some, hadd]

section ZMod7

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private abbrev baseCurve : WeierstrassCurve (ZMod 7) := ⟨0, 0, 0, 3, 3⟩

private abbrev testChange : VariableChange (ZMod 7) :=
  ⟨⟨3, 5, by decide, by decide⟩, 1, 2, 4⟩

private abbrev transformedCurve : WeierstrassCurve (ZMod 7) := testChange • baseCurve

-- Positive and negative `variableChange_equation_iff` checks.
example : transformedCurve.toAffine.Equation 0 4 := by decide

example :
    baseCurve.toAffine.Equation (testChange.u ^ 2 * 0 + testChange.r)
      (testChange.u ^ 3 * 4 + testChange.u ^ 2 * testChange.s * 0 + testChange.t) :=
  (variableChange_equation_iff testChange baseCurve 0 4).mp (by decide)

example : ¬transformedCurve.toAffine.Equation 0 0 := by decide

example :
    ¬baseCurve.toAffine.Equation (testChange.u ^ 2 * 0 + testChange.r)
        (testChange.u ^ 3 * 0 + testChange.u ^ 2 * testChange.s * 0 + testChange.t) := by
  rw [← variableChange_equation_iff testChange baseCurve 0 0]
  decide

private lemma hP1 : transformedCurve.toAffine.Nonsingular 0 4 := by decide
private lemma hP2 : transformedCurve.toAffine.Nonsingular 1 6 := by decide
private lemma hP3 : transformedCurve.toAffine.Nonsingular 5 6 := by decide
private lemma hP4 : transformedCurve.toAffine.Nonsingular 1 3 := by decide

private lemma hQ1 : baseCurve.toAffine.Nonsingular 1 0 := by decide
private lemma hQ2 : baseCurve.toAffine.Nonsingular 3 2 := by decide
private lemma hQ3 : baseCurve.toAffine.Nonsingular 4 4 := by decide
private lemma hQ4 : baseCurve.toAffine.Nonsingular 3 5 := by decide

private lemma map_some_eq {x y x' y' : ZMod 7}
    (hp : transformedCurve.toAffine.Nonsingular x y)
    (hq : baseCurve.toAffine.Nonsingular x' y')
    (hx : (testChange.u : ZMod 7) ^ 2 * x + testChange.r = x')
    (hy : (testChange.u : ZMod 7) ^ 3 * y + testChange.u ^ 2 * testChange.s * x +
      testChange.t = y') :
    variableChangePointEquiv testChange baseCurve (.some x y hp) = .some x' y' hq := by
  rw [variableChangePointEquiv_some, Affine.Point.some.injEq]
  exact ⟨hx, hy⟩

private lemma map_P1 : variableChangePointEquiv testChange baseCurve (.some 0 4 hP1) =
    .some 1 0 hQ1 :=
  map_some_eq hP1 hQ1 (by decide) (by decide)

private lemma map_P2 : variableChangePointEquiv testChange baseCurve (.some 1 6 hP2) =
    .some 3 2 hQ2 :=
  map_some_eq hP2 hQ2 (by decide) (by decide)

private lemma map_P3 : variableChangePointEquiv testChange baseCurve (.some 5 6 hP3) =
    .some 4 4 hQ3 :=
  map_some_eq hP3 hQ3 (by decide) (by decide)

private lemma map_P4 : variableChangePointEquiv testChange baseCurve (.some 1 3 hP4) =
    .some 3 5 hQ4 :=
  map_some_eq hP4 hQ4 (by decide) (by decide)

example : variableChangePointEquiv testChange baseCurve 0 = 0 :=
  map_zero _

example :
    (variableChangePointEquiv testChange baseCurve).symm (.some 4 4 hQ3) = .some 5 6 hP3 :=
  (variableChangePointEquiv testChange baseCurve).symm_apply_eq.mpr map_P3.symm

-- Opposite-Y addition (`P₁ + P₁ = 0`).
example :
    variableChangePointEquiv testChange baseCurve
        ((.some 0 4 hP1 : transformedCurve.toAffine.Point) + .some 0 4 hP1) = 0 := by
  rw [map_add, map_P1, Affine.Point.add_of_Y_eq rfl (by decide)]

private lemma baseCurve_add_12 :
    (.some 1 0 hQ1 : baseCurve.toAffine.Point) + .some 3 2 hQ2 = .some 4 4 hQ3 := by
  rw [Affine.Point.add_some (by decide)]
  have hs : baseCurve.toAffine.slope 1 3 0 2 = 1 := by
    rw [Affine.slope_of_X_ne (by decide), div_eq_iff (by decide)]
    decide
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hs]
  constructor <;> decide

private lemma baseCurve_double_2 :
    (.some 3 2 hQ2 : baseCurve.toAffine.Point) + .some 3 2 hQ2 = .some 3 5 hQ4 := by
  rw [Affine.Point.add_some (by decide)]
  have hs : baseCurve.toAffine.slope 3 3 2 2 = 4 := by
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl (by decide),
      Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, div_eq_iff (by decide)]
    decide
  simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hs]
  constructor <;> decide

-- Tangent doubling (`P₂ + P₂ = P₄` transferred across `variableChangePointEquiv`).
example :
    variableChangePointEquiv testChange baseCurve
        ((.some 1 6 hP2 : transformedCurve.toAffine.Point) + .some 1 6 hP2) =
      variableChangePointEquiv testChange baseCurve (.some 1 3 hP4) := by
  rw [map_add, map_P2, map_P4, baseCurve_double_2]

-- Distinct-X addition (`P₁ + P₂ = P₃` via `Injective` of `variableChangePointEquiv`).
example :
    (.some 0 4 hP1 : transformedCurve.toAffine.Point) + .some 1 6 hP2 = .some 5 6 hP3 := by
  apply (variableChangePointEquiv testChange baseCurve).injective
  rw [map_add, map_P1, map_P2, map_P3, baseCurve_add_12]

end ZMod7

section NodalZMod5

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private abbrev nodalCurve : WeierstrassCurve (ZMod 5) := ⟨0, 1, 0, 0, 0⟩

private abbrev nodalChange : VariableChange (ZMod 5) :=
  ⟨⟨2, 3, by decide, by decide⟩, 3, 1, 4⟩

-- Singular node `(3, 3) ↦ (0, 0)`: satisfies `Equation` but fails `Nonsingular` on both curves.
example :
    nodalCurve.toAffine.Equation (nodalChange.u ^ 2 * 3 + nodalChange.r)
      (nodalChange.u ^ 3 * 3 + nodalChange.u ^ 2 * nodalChange.s * 3 + nodalChange.t) :=
  (variableChange_equation_iff nodalChange nodalCurve 3 3).mp (by decide)

example :
    ¬nodalCurve.toAffine.Nonsingular (nodalChange.u ^ 2 * 3 + nodalChange.r)
        (nodalChange.u ^ 3 * 3 + nodalChange.u ^ 2 * nodalChange.s * 3 + nodalChange.t) := by
  rw [← variableChange_nonsingular_iff]
  decide

-- Nonsingular point `(0, 4) ↦ (3, 1)` on the same nodal cubic.
example :
    nodalCurve.toAffine.Nonsingular (nodalChange.u ^ 2 * 0 + nodalChange.r)
      (nodalChange.u ^ 3 * 4 + nodalChange.u ^ 2 * nodalChange.s * 0 + nodalChange.t) :=
  (variableChange_nonsingular_iff nodalChange nodalCurve 0 4).mp (by decide)

end NodalZMod5

end CslibFrontierTests.VariableChange
