/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Algebraic Circle Group `C(F)` for Circle STARKs

This module formalizes the affine unit circle `C(F) = {(x, y) ∈ F² : x² + y² = 1}` over a
commutative ring or field `F` together with its abelian group law, involution `J(x, y) = (x, -y)`,
squaring homomorphism `π(x, y) = (2x² - 1, 2xy)`, `x`-coordinate doubling map `π_x(x) = 2x² - 1`,
stereographic bijection `Option F ≃ CirclePoint F`, exact order `|C(F)| = |F| + 1`, and cyclicity
whenever `-1` is not a square in `F` (in particular over `ZMod p` for every prime `p ≡ 3 (mod 4)`,
including Mersenne-31 `p = 2^31 - 1`), following [HabockLevitPapini2024] (locator not verified).

## Main definitions

* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint`: affine points `(x, y)` on `x² + y² = 1`
  equipped with `CommGroup`, `DecidableEq`, `Finite`, and `Fintype` instances.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.negOne`: the unique order-`2` point `(-1, 0)`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.J`: the circle involution `(x, y) ↦ (x, -y)`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.pi`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.piHom`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.piX`: the squaring homomorphism
  `(x, y) ↦ (2x² - 1, 2xy)` and its `x`-coordinate projection `x ↦ 2x² - 1`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.stereo`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.stereoEquiv`: stereographic parametrization
  `Option F ≃ CirclePoint F` when `-1` is a non-square in `F`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.toQuadraticAlgebraHom`: injective group
  homomorphism into the quadratic extension `QuadraticAlgebra F (-1) 0`.

## Main results

* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.x_eq_iff`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.pi_eq_iff`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.piX_eq_iff`: exact `2`-to-`1` fiber
  characterizations for `x`-projection, `π`, and `π_x`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.pow_two_pow_pred_eq_negOne`: every element of
  order `2 ^ n` (`1 ≤ n`) raises to `negOne` at power `2 ^ (n - 1)`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.card_circlePoint`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.isCyclic_circlePoint`: exact cardinality
  `|C(F)| = |F| + 1` and cyclicity of `C(F)` whenever `-1` is not a square in `F`.
* `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.card_circlePoint_zmod`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.isCyclic_circlePoint_zmod`,
  `Cslib.Crypto.Protocols.CircleSTARK.CirclePoint.exists_generator_circlePoint_zmod`: prime-field
  instantiations for every prime `p ≡ 3 (mod 4)`.

## References

* [U. Haböck, D. Levit, S. Papini, *Circle STARKs*][HabockLevitPapini2024] (IACR Cryptology
  ePrint Archive, Paper 2024/278, locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.CircleSTARK

/-! ### Section 1: Circle Curve Points and Abelian Group Law -/

/-- A point `(x, y)` on the affine unit circle `x² + y² = 1` over a commutative ring `F`
([HabockLevitPapini2024], locator not verified). -/
@[ext]
structure CirclePoint (F : Type*) [CommRing F] where
  /-- The `x`-coordinate on the unit circle. -/
  x : F
  /-- The `y`-coordinate on the unit circle. -/
  y : F
  /-- The defining circle equation `x² + y² = 1`. -/
  on_circle : x ^ 2 + y ^ 2 = 1

namespace CirclePoint

section CommRing

variable {F : Type*} [CommRing F]

/-- Equivalence between `CirclePoint F` and the subtype `{p : F × F // p.1 ^ 2 + p.2 ^ 2 = 1}`. -/
def equivSubtype : CirclePoint F ≃ {p : F × F // p.1 ^ 2 + p.2 ^ 2 = 1} where
  toFun P := ⟨(P.x, P.y), P.on_circle⟩
  invFun p := ⟨p.val.1, p.val.2, p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq F] : DecidableEq (CirclePoint F) :=
  equivSubtype.decidableEq

instance [Finite F] : Finite (CirclePoint F) :=
  Finite.of_equiv _ equivSubtype.symm

instance [Fintype F] [DecidableEq F] : Fintype (CirclePoint F) :=
  Fintype.ofEquiv _ equivSubtype.symm

/-- Identity point `(1, 0)` on the unit circle. -/
instance : One (CirclePoint F) where
  one := ⟨1, 0, by ring⟩

/-- Circle group multiplication `(x₁, y₁) ⊕ (x₂, y₂) = (x₁x₂ - y₁y₂, x₁y₂ + y₁x₂)`. -/
instance : Mul (CirclePoint F) where
  mul P Q :=
    ⟨P.x * Q.x - P.y * Q.y, P.x * Q.y + P.y * Q.x, by
      calc (P.x * Q.x - P.y * Q.y) ^ 2 + (P.x * Q.y + P.y * Q.x) ^ 2
          = (P.x ^ 2 + P.y ^ 2) * (Q.x ^ 2 + Q.y ^ 2) := by ring
        _ = 1 := by rw [P.on_circle, Q.on_circle, one_mul]⟩

/-- Circle group inverse `(x, y)⁻¹ = (x, -y)`. -/
instance : Inv (CirclePoint F) where
  inv P := ⟨P.x, -P.y, by simpa only [neg_sq] using P.on_circle⟩

@[simp, scoped grind =]
theorem one_x : (1 : CirclePoint F).x = 1 := rfl

@[simp, scoped grind =]
theorem one_y : (1 : CirclePoint F).y = 0 := rfl

@[simp, scoped grind =]
theorem mul_x (P Q : CirclePoint F) : (P * Q).x = P.x * Q.x - P.y * Q.y := rfl

@[simp, scoped grind =]
theorem mul_y (P Q : CirclePoint F) : (P * Q).y = P.x * Q.y + P.y * Q.x := rfl

@[simp, scoped grind =]
theorem inv_x (P : CirclePoint F) : P⁻¹.x = P.x := rfl

@[simp, scoped grind =]
theorem inv_y (P : CirclePoint F) : P⁻¹.y = -P.y := rfl

instance : CommGroup (CirclePoint F) where
  mul_assoc P Q R := by ext <;> simp only [mul_x, mul_y] <;> ring
  one_mul P := by ext <;> simp only [mul_x, mul_y, one_x, one_y] <;> ring
  mul_one P := by ext <;> simp only [mul_x, mul_y, one_x, one_y] <;> ring
  mul_comm P Q := by ext <;> simp only [mul_x, mul_y] <;> ring
  inv_mul_cancel P := by
    ext
    · simp only [mul_x, inv_x, inv_y, one_x]
      linear_combination P.on_circle
    · simp only [mul_y, inv_x, inv_y, one_y]
      ring

/-- The antipodal order-`2` point `(-1, 0)` on the unit circle. -/
def negOne : CirclePoint F :=
  ⟨-1, 0, by ring⟩

@[simp, scoped grind =]
theorem negOne_x : (negOne : CirclePoint F).x = -1 := rfl

@[simp, scoped grind =]
theorem negOne_y : (negOne : CirclePoint F).y = 0 := rfl

@[scoped grind =]
theorem negOne_mul_x (P : CirclePoint F) : (negOne * P).x = -P.x := by
  simp only [mul_x, negOne_x, negOne_y]; ring

@[scoped grind =]
theorem negOne_mul_y (P : CirclePoint F) : (negOne * P).y = -P.y := by
  simp only [mul_y, negOne_x, negOne_y]; ring

@[simp, scoped grind =]
theorem negOne_mul_negOne : (negOne : CirclePoint F) * negOne = 1 := by
  ext <;> simp

@[simp, scoped grind =]
theorem negOne_sq : (negOne : CirclePoint F) ^ 2 = 1 := by
  rw [sq, negOne_mul_negOne]

@[simp, scoped grind =]
theorem negOne_inv : (negOne : CirclePoint F)⁻¹ = negOne := by
  ext <;> simp

/-- Over a commutative ring with `2 ≠ 0`, `(-1, 0) ≠ (1, 0)`. -/
theorem negOne_ne_one (h2 : (2 : F) ≠ 0) : (negOne : CirclePoint F) ≠ 1 := by
  intro h
  have hx : (-1 : F) = 1 := congrArg CirclePoint.x h
  apply h2
  linear_combination -hx

/-- Over a commutative ring with `2 ≠ 0`, `negOne` has exact order `2`. -/
theorem orderOf_negOne (h2 : (2 : F) ≠ 0) : orderOf (negOne : CirclePoint F) = 2 :=
  orderOf_eq_prime negOne_sq (negOne_ne_one h2)

/-- The circle involution `J(x, y) = (x, -y)`, coinciding with group inversion `P⁻¹`. -/
def J (P : CirclePoint F) : CirclePoint F :=
  P⁻¹

/-- `J P` coincides with group inversion `P⁻¹`. -/
theorem J_eq_inv (P : CirclePoint F) : J P = P⁻¹ := rfl

@[simp, scoped grind =]
theorem J_x (P : CirclePoint F) : (J P).x = P.x := rfl

@[simp, scoped grind =]
theorem J_y (P : CirclePoint F) : (J P).y = -P.y := rfl

@[simp, scoped grind =]
theorem J_J (P : CirclePoint F) : J (J P) = P := inv_inv P

@[simp, scoped grind =]
theorem J_one : J (1 : CirclePoint F) = 1 := inv_one

@[simp, scoped grind =]
theorem J_negOne : J (negOne : CirclePoint F) = negOne := negOne_inv

@[simp, scoped grind =]
theorem J_mul (P Q : CirclePoint F) : J (P * Q) = J P * J Q := by
  simp only [J_eq_inv, mul_inv]

/-- The `x`-coordinate doubling map `π_x(x) = 2x² - 1`. -/
def piX (x : F) : F :=
  2 * x ^ 2 - 1

@[simp, scoped grind =]
theorem piX_neg (x : F) : piX (-x) = piX x := by
  simp only [piX, neg_sq]

@[simp, scoped grind =]
theorem piX_one : piX (1 : F) = 1 := by
  simp only [piX]; ring

@[scoped grind =]
theorem piX_neg_one : piX (-1 : F) = 1 := by
  simp only [piX]; ring

@[simp, scoped grind =]
theorem piX_zero : piX (0 : F) = -1 := by
  simp only [piX]; ring

/-- The circle squaring map `π(P) = P² = (2x² - 1, 2xy)`. -/
def pi (P : CirclePoint F) : CirclePoint F :=
  P ^ 2

/-- The circle squaring map bundled as a group homomorphism `C(F) →* C(F)`. -/
def piHom : CirclePoint F →* CirclePoint F where
  toFun := pi
  map_one' := one_pow 2
  map_mul' P Q := mul_pow P Q 2

@[simp, scoped grind =]
theorem piHom_apply (P : CirclePoint F) : piHom P = pi P := rfl

/-- `pi P` coincides with group squaring `P ^ 2`. -/
theorem pi_eq_sq (P : CirclePoint F) : pi P = P ^ 2 := rfl

@[simp, scoped grind =]
theorem pi_x (P : CirclePoint F) : (pi P).x = piX P.x := by
  rw [pi, sq, mul_x, piX]
  linear_combination -P.on_circle

@[simp, scoped grind =]
theorem pi_y (P : CirclePoint F) : (pi P).y = 2 * P.x * P.y := by
  rw [pi, sq, mul_y]
  ring

@[simp, scoped grind =]
theorem pi_one : pi (1 : CirclePoint F) = 1 := one_pow 2

@[simp, scoped grind =]
theorem pi_negOne : pi (negOne : CirclePoint F) = 1 := negOne_sq

@[simp, scoped grind =]
theorem pi_mul (P Q : CirclePoint F) : pi (P * Q) = pi P * pi Q := mul_pow P Q 2

@[simp, scoped grind =]
theorem pi_J (P : CirclePoint F) : pi (J P) = J (pi P) := by
  simp only [pi_eq_sq, J_eq_inv, inv_pow]

@[scoped grind =]
theorem pi_negOne_mul (P : CirclePoint F) : pi (negOne * P) = pi P := by
  rw [pi_mul, pi_negOne, one_mul]

/-- Iterating `π` `k` times computes the `2 ^ k`-th power in `CirclePoint F`. -/
@[simp, scoped grind =]
theorem pi_iterate_eq_pow (k : ℕ) (P : CirclePoint F) : pi^[k] P = P ^ (2 ^ k) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, pi, ← pow_mul, ← pow_succ']

/-- The `x`-coordinate of `P ^ (2 ^ k)` equals the `k`-fold iterate `piX^[k] P.x`. -/
@[simp, scoped grind =]
theorem pow_two_pow_x (k : ℕ) (P : CirclePoint F) : (P ^ (2 ^ k)).x = piX^[k] P.x := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_mul, ← pi_eq_sq, ih, Function.iterate_succ_apply, pi_x]

/-- Canonical embedding `CirclePoint F →* QuadraticAlgebra F (-1) 0` sending `(x, y)` to
`x + y · i`. -/
def toQuadraticAlgebraHom : CirclePoint F →* QuadraticAlgebra F (-1) 0 where
  toFun P := ⟨P.x, P.y⟩
  map_one' := rfl
  map_mul' P Q := by
    ext
    · simp; ring
    · simp

/-- The embedding `toQuadraticAlgebraHom` is injective. -/
theorem toQuadraticAlgebraHom_injective :
    Function.Injective (toQuadraticAlgebraHom (F := F)) := fun P Q h => by
  ext
  · exact congrArg QuadraticAlgebra.re h
  · exact congrArg QuadraticAlgebra.im h

end CommRing

/-! ### Section 2: Fiber Characterizations over Integral Domains -/

section Domain

variable {F : Type*} [CommRing F] [IsDomain F]

/-- Over an integral domain with `2 ≠ 0`, a point is fixed by `J` iff its `y`-coordinate is `0`. -/
theorem J_eq_self_iff (h2 : (2 : F) ≠ 0) (P : CirclePoint F) : J P = P ↔ P.y = 0 := by
  constructor
  · intro h
    have hy : -P.y = P.y := congrArg CirclePoint.y h
    have hmul : (2 : F) * P.y = 0 := by linear_combination -hy
    exact (mul_eq_zero.mp hmul).resolve_left h2
  · intro hy
    ext
    · rfl
    · simp [hy]

/-- On `C(F)` over an integral domain, `P.y = 0` iff `P = 1` or `P = negOne`. -/
theorem y_eq_zero_iff (P : CirclePoint F) : P.y = 0 ↔ P = 1 ∨ P = negOne := by
  constructor
  · intro hy
    have hx : (P.x - 1) * (P.x + 1) = 0 := by
      linear_combination P.on_circle - hy * P.y
    rcases mul_eq_zero.mp hx with h1 | h2
    · left; ext <;> [exact sub_eq_zero.mp h1; exact hy]
    · right; ext <;> [exact eq_neg_of_add_eq_zero_left h2; exact hy]
  · rintro (rfl | rfl) <;> rfl

/-- Over an integral domain, `P.x = 1` forces `P = 1`. -/
theorem x_eq_one_iff (P : CirclePoint F) : P.x = 1 ↔ P = 1 := by
  refine ⟨fun hx => ?_, fun h => h ▸ rfl⟩
  have hy : P.y ^ 2 = 0 := by linear_combination P.on_circle - (P.x + 1) * hx
  ext
  · exact hx
  · exact sq_eq_zero_iff.mp hy

/-- Over an integral domain, `P.x = -1` forces `P = negOne`. -/
theorem x_eq_neg_one_iff (P : CirclePoint F) : P.x = -1 ↔ P = negOne := by
  refine ⟨fun hx => ?_, fun h => h ▸ rfl⟩
  have hy : P.y ^ 2 = 0 := by linear_combination P.on_circle - (P.x - 1) * hx
  ext
  · exact hx
  · exact sq_eq_zero_iff.mp hy

/-- **Exact `2`-to-`1` fiber of `x`-projection:** two points share the same `x`-coordinate iff they
are equal or `J`-conjugates. -/
theorem x_eq_iff (P Q : CirclePoint F) : P.x = Q.x ↔ Q = P ∨ Q = J P := by
  constructor
  · intro hx
    have hy : (Q.y - P.y) * (Q.y + P.y) = 0 := by
      linear_combination Q.on_circle - P.on_circle + (P.x + Q.x) * hx
    rcases mul_eq_zero.mp hy with h1 | h2
    · left; ext <;> [exact hx.symm; exact sub_eq_zero.mp h1]
    · right; ext <;> [exact hx.symm; exact eq_neg_of_add_eq_zero_left h2]
  · rintro (rfl | rfl) <;> rfl

/-- **Exact `2`-to-`1` fiber of `π_x`:** over an integral domain with `2 ≠ 0`, `π_x(x₁) = π_x(x₂)`
iff `x₁ = x₂` or `x₁ = -x₂`. -/
theorem piX_eq_iff (h2 : (2 : F) ≠ 0) (x₁ x₂ : F) : piX x₁ = piX x₂ ↔ x₁ = x₂ ∨ x₁ = -x₂ := by
  constructor
  · intro h
    have hmul : (2 : F) * ((x₁ - x₂) * (x₁ + x₂)) = 0 := by
      simp only [piX] at h
      linear_combination h
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h2) with h1 | h2'
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2')
  · rintro (rfl | rfl)
    · rfl
    · exact piX_neg x₂

/-- Over an integral domain with `2 ≠ 0`, `pi P = 1` iff `P = 1` or `P = negOne`. -/
theorem pi_eq_one_iff (h2 : (2 : F) ≠ 0) (P : CirclePoint F) :
    pi P = 1 ↔ P = 1 ∨ P = negOne := by
  constructor
  · intro h
    have h' : (pi P).x = (1 : CirclePoint F).x := congrArg CirclePoint.x h
    rw [pi_x, piX, one_x] at h'
    have hx : (2 : F) * (P.x ^ 2 - 1) = 0 := by linear_combination h'
    have hx1 : P.x ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left h2)
    have hy : P.y ^ 2 = 0 := by linear_combination P.on_circle - hx1
    exact (y_eq_zero_iff P).mp (sq_eq_zero_iff.mp hy)
  · rintro (rfl | rfl) <;> simp

/-- **Exact `2`-to-`1` fiber of `π`:** `π(P) = π(Q)` iff `Q = P` or `Q = negOne * P`. -/
theorem pi_eq_iff (h2 : (2 : F) ≠ 0) (P Q : CirclePoint F) :
    pi P = pi Q ↔ Q = P ∨ Q = negOne * P := by
  have hiff : pi P = pi Q ↔ pi (Q * P⁻¹) = 1 := by
    rw [pi_mul, pi_eq_sq, pi_eq_sq, pi_eq_sq, inv_pow, mul_inv_eq_one, eq_comm]
  rw [hiff, pi_eq_one_iff h2]
  constructor
  · rintro (h | h)
    · exact Or.inl (mul_inv_eq_one.mp h)
    · exact Or.inr (eq_mul_of_mul_inv_eq h)
  · rintro (h | h)
    · rw [h]; exact Or.inl (mul_inv_cancel P)
    · rw [h]; exact Or.inr (by simp [mul_assoc])

/-- Over an integral domain with `2 ≠ 0`, `pi P = negOne` iff `P.x = 0`. -/
theorem pi_eq_negOne_iff (h2 : (2 : F) ≠ 0) (P : CirclePoint F) :
    pi P = negOne ↔ P.x = 0 := by
  constructor
  · intro h
    have h' : (pi P).x = (negOne : CirclePoint F).x := congrArg CirclePoint.x h
    rw [pi_x, piX, negOne_x] at h'
    have hx : (2 : F) * P.x ^ 2 = 0 := by linear_combination h'
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left h2)
  · intro hx
    ext
    · simp [piX, hx]
    · simp [hx]

/-- Any element `g : CirclePoint F` of exact order `2 ^ n` (`1 ≤ n`) satisfies
`g ^ (2 ^ (n - 1)) = negOne`. -/
theorem pow_two_pow_pred_eq_negOne (h2 : (2 : F) ≠ 0) {g : CirclePoint F} {n : ℕ}
    (hn : 1 ≤ n) (hg : orderOf g = 2 ^ n) :
    g ^ (2 ^ (n - 1)) = negOne := by
  have hsq : pi (g ^ (2 ^ (n - 1))) = 1 := by
    rw [pi_eq_sq, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hn, ← hg, pow_orderOf_eq_one]
  rcases (pi_eq_one_iff h2 _).mp hsq with h1 | hneg
  · exfalso
    have hdvd : 2 ^ n ∣ 2 ^ (n - 1) := hg ▸ orderOf_dvd_of_pow_eq_one h1
    have hle : 2 ^ n ≤ 2 ^ (n - 1) := Nat.le_of_dvd (Nat.two_pow_pos _) hdvd
    have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  · exact hneg

end Domain

/-! ### Section 3: Stereographic Parametrization, Cardinality, and Cyclicity -/

section NonSquareField

variable {F : Type*} [Field F]

/-- If `-1` has no square root in a field `F`, then `2 ≠ 0` in `F`. -/
theorem two_ne_zero_of_no_sq_neg_one (hns : ∀ r : F, r ^ 2 ≠ -1) : (2 : F) ≠ 0 := by
  intro h2
  apply hns 1
  linear_combination h2

/-- If `-1` has no square root in `F`, then `1 + t² ≠ 0` for every `t : F`. -/
theorem one_add_sq_ne_zero (hns : ∀ r : F, r ^ 2 ≠ -1) (t : F) : 1 + t ^ 2 ≠ 0 := by
  intro h
  exact hns t (eq_neg_of_add_eq_zero_right h)

/-- Stereographic parametrization `t ↦ ((1 - t²) / (1 + t²), 2t / (1 + t²))` of `C(F) \ {(-1, 0)}`
when `-1` is not a square in `F`. -/
def stereo (hns : ∀ r : F, r ^ 2 ≠ -1) (t : F) : CirclePoint F :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2), by
    have hden := one_add_sq_ne_zero hns t
    field_simp
    ring⟩

/-- Inverse stereographic projection `CirclePoint F → Option F`, sending `(-1, 0) ↦ none` and
`(x, y) ↦ some (y / (1 + x))`. -/
noncomputable def stereoInv (P : CirclePoint F) : Option F :=
  open Classical in
  if P = negOne then none else some (P.y / (1 + P.x))

/-- `stereoInv` sends `(-1, 0)` to `none`. -/
@[simp]
theorem stereoInv_negOne : stereoInv (negOne : CirclePoint F) = none := by
  classical simp [stereoInv]

/-- `stereoInv` is a left inverse to `stereo`. -/
@[simp]
theorem stereoInv_stereo (hns : ∀ r : F, r ^ 2 ≠ -1) (t : F) :
    stereoInv (stereo hns t) = some t := by
  classical
  have hden := one_add_sq_ne_zero hns t
  have h2 := two_ne_zero_of_no_sq_neg_one hns
  have hne : stereo hns t ≠ negOne := by
    intro h
    have hx : (1 - t ^ 2) / (1 + t ^ 2) = -1 := congrArg CirclePoint.x h
    exact h2 (by linear_combination (div_eq_iff hden).mp hx)
  dsimp only [stereoInv]
  rw [ite_eq_right hne]
  congr 1
  dsimp only [stereo]
  have hsum : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp
    ring
  rw [hsum]
  field_simp

/-- Stereographic projection recovers every point `P ∈ C(F)` from `stereoInv P`. -/
theorem stereo_stereoInv (hns : ∀ r : F, r ^ 2 ≠ -1) (P : CirclePoint F) :
    (match stereoInv P with | none => negOne | some t => stereo hns t) = P := by
  classical
  by_cases hP : P = negOne
  · simp [hP]
  · dsimp only [stereoInv]
    rw [ite_eq_right hP]
    have hxne : 1 + P.x ≠ 0 :=
      fun h => hP ((x_eq_neg_one_iff P).mp (eq_neg_of_add_eq_zero_right h))
    have h2 := two_ne_zero_of_no_sq_neg_one hns
    have hdenom : 1 + (P.y / (1 + P.x)) ^ 2 = 2 / (1 + P.x) := by
      field_simp
      linear_combination P.on_circle
    ext
    · dsimp only [stereo]
      rw [hdenom]
      field_simp
      linear_combination -P.on_circle
    · dsimp only [stereo]
      rw [hdenom]
      field_simp

/-- **Stereographic bijection `Option F ≃ CirclePoint F`:** maps `none ↦ (-1, 0)` and
`some t ↦ stereo hns t`. -/
noncomputable def stereoEquiv (hns : ∀ r : F, r ^ 2 ≠ -1) : Option F ≃ CirclePoint F where
  toFun
    | none => negOne
    | some t => stereo hns t
  invFun := stereoInv
  left_inv
    | none => stereoInv_negOne
    | some t => stereoInv_stereo hns t
  right_inv := stereo_stereoInv hns

/-- **Exact cardinality of `C(F)`:** whenever `-1` is not a square in a finite field `F`,
`|C(F)| = |F| + 1` ([HabockLevitPapini2024], locator not verified). -/
theorem card_circlePoint [Fintype F] [DecidableEq F] (hns : ∀ r : F, r ^ 2 ≠ -1) :
    Fintype.card (CirclePoint F) = Fintype.card F + 1 := by
  rw [← Fintype.card_congr (stereoEquiv hns), Fintype.card_option]

/-- **Cyclicity of `C(F)`:** whenever `-1` is not a square in a finite field `F`, `CirclePoint F`
embeds into the field `QuadraticAlgebra F (-1) 0` and is therefore cyclic
([HabockLevitPapini2024], locator not verified). -/
theorem isCyclic_circlePoint [Finite F] (hns : ∀ r : F, r ^ 2 ≠ -1) :
    IsCyclic (CirclePoint F) := by
  have : Fact (∀ r : F, r ^ 2 ≠ (-1 : F) + 0 * r) := ⟨fun r => by simpa using hns r⟩
  exact isCyclic_of_injective_ringHom toQuadraticAlgebraHom toQuadraticAlgebraHom_injective

end NonSquareField

/-! ### Section 4: Prime Fields with `p ≡ 3 (mod 4)` -/

section ZModPrime

/-- Over `ZMod p` for a prime `p ≡ 3 (mod 4)`, `-1` has no square root. -/
theorem no_sq_eq_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (r : ZMod p) :
    r ^ 2 ≠ -1 := by
  intro h
  have hsq : IsSquare (-1 : ZMod p) := ⟨r, by rw [← sq, h]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp

/-- Over `ZMod p` for a prime `p ≡ 3 (mod 4)`, `(2 : ZMod p) ≠ 0`. -/
theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) : (2 : ZMod p) ≠ 0 :=
  two_ne_zero_of_no_sq_neg_one (no_sq_eq_neg_one_zmod hp)

/-- **Exact order of `C(𝔽_p)`:** for every prime `p ≡ 3 (mod 4)`, `|C(ZMod p)| = p + 1`
([HabockLevitPapini2024], locator not verified). -/
theorem card_circlePoint_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Fintype.card (CirclePoint (ZMod p)) = p + 1 := by
  rw [card_circlePoint (no_sq_eq_neg_one_zmod hp), ZMod.card]

/-- **Cyclicity of `C(𝔽_p)`:** for every prime `p ≡ 3 (mod 4)`, `CirclePoint (ZMod p)` is cyclic. -/
theorem isCyclic_circlePoint_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    IsCyclic (CirclePoint (ZMod p)) :=
  isCyclic_circlePoint (no_sq_eq_neg_one_zmod hp)

/-- Every prime field `ZMod p` with `p ≡ 3 (mod 4)` has a circle group generator of exact order
`p + 1`. -/
theorem exists_generator_circlePoint_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    ∃ g : CirclePoint (ZMod p), orderOf g = p + 1 := by
  have : IsCyclic (CirclePoint (ZMod p)) := isCyclic_circlePoint_zmod hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := CirclePoint (ZMod p))
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, card_circlePoint_zmod hp]

end ZModPrime

end CirclePoint

end Cslib.Crypto.Protocols.CircleSTARK
