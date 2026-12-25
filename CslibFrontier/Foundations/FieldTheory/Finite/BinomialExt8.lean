/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.BinomialExt
public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Octic Binomial Field Extensions

Explicit flat 8-coordinate model `BinomialExt8 F W` of an octic binomial extension
`F[u] / (u ^ 8 - W)`, together with a tower-based irreducibility criterion for `X ^ 8 - C w`:

1. **Flat octic extension (`BinomialExt8`)**: universe-polymorphic 8-coordinate representation
   `F[u] / (u ^ 8 - W)` equipped with even/odd splitting `equivEvenOdd`, ring isomorphism
   `towerRingEquiv` into Mathlib's `QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0`,
   computable `Fintype`, exact cardinality `|F| ^ 8`, diamond-free componentwise `SMul`,
   `CommRing`, `Algebra F`, `CharZero`, characteristic lift `CharP`, `AlgEquiv` to
   `AdjoinRoot (X ^ 8 - C W)` (with evaluation equations), `IsPrimitiveRoot` lifting, and `Field`
   with explicit branchless 3-step quadratic-tower inversion (`0⁻¹ = 0`) reusing
   `BinomialExt4.invFn`.
2. **Octic binomial irreducibility (`irreducible_X_pow_eight_sub_C`)**: shows that `X ^ 8 - C w` is
   irreducible over any field `F` whenever `w` is not a square and `-1` is a square in `F` (e.g.,
   prime fields with `p ≡ 1 (mod 4)`), combining `irreducible_X_pow_four_sub_C`,
   `BinomialExt4.gen_not_isSquare`, and Mathlib's `Field` instance on `QuadraticAlgebra`.

## Main definitions

* `Cslib.BinomialExt8`, `Cslib.BinomialExt8.towerRingEquiv`, `Cslib.BinomialExt8.adjoinRootEquiv`,
  `Cslib.BinomialExt8.invFn`: explicit degree-8 binomial extension `F[u] / (u ^ 8 - W)`, ring
  isomorphism to `QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0`, `F`-algebra equivalence
  to `AdjoinRoot (X ^ 8 - C W)`, and explicit 3-step quadratic-tower inverse.

## Main results

* `Cslib.BinomialExt8.card`, `Cslib.BinomialExt8.towerNorm_ne_zero`: exact cardinality and
  non-vanishing 3-step tower norm.
* `Cslib.irreducible_X_pow_eight_sub_C`: irreducibility of `X ^ 8 - C w` when `¬ IsSquare w` and
  `IsSquare (-1)`.

## References

* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* Polygon Zero, *Plonky3* (`BinomialExtensionField`; locator not verified).
-/

@[expose] public section

namespace Cslib

universe u

open Polynomial

/-! ### 1. Explicit Octic Binomial Extension `BinomialExt8 F W` -/

/-- Explicit octic binomial extension `F[u] / (u ^ 8 - W)` with coordinates
`c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 + c6 * u ^ 6 + c7 * u ^ 7`. -/
@[ext] structure BinomialExt8 (F : Type u) (W : F) where
  /-- Degree-0 coordinate. -/
  c0 : F
  /-- Degree-1 coordinate. -/
  c1 : F
  /-- Degree-2 coordinate. -/
  c2 : F
  /-- Degree-3 coordinate. -/
  c3 : F
  /-- Degree-4 coordinate. -/
  c4 : F
  /-- Degree-5 coordinate. -/
  c5 : F
  /-- Degree-6 coordinate. -/
  c6 : F
  /-- Degree-7 coordinate. -/
  c7 : F
  deriving DecidableEq, Repr

namespace BinomialExt8

/-- Equivalence between `BinomialExt8 F W` and `BinomialExt4 F W × BinomialExt4 F W`
splitting even and odd coordinates (`(c0, c2, c4, c6)` and `(c1, c3, c5, c7)`). -/
def equivEvenOdd (F : Type u) (W : F) :
    BinomialExt8 F W ≃ BinomialExt4 F W × BinomialExt4 F W where
  toFun x := (⟨x.c0, x.c2, x.c4, x.c6⟩, ⟨x.c1, x.c3, x.c5, x.c7⟩)
  invFun
    | (e, o) => ⟨e.c0, o.c0, e.c1, o.c1, e.c2, o.c2, e.c3, o.c3⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F : Type u} {W : F} [Fintype F] : Fintype (BinomialExt8 F W) :=
  Fintype.ofEquiv (BinomialExt4 F W × BinomialExt4 F W) (equivEvenOdd F W).symm

/-- Exact cardinality `|BinomialExt8 F W| = |F| ^ 8`. -/
theorem card {F : Type u} {W : F} [Fintype F] :
    Fintype.card (BinomialExt8 F W) = Fintype.card F ^ 8 := by
  rw [Fintype.card_congr (equivEvenOdd F W), Fintype.card_prod, BinomialExt4.card]
  ring

private def toTower (F : Type u) [CommRing F] (W : F) :
    BinomialExt8 F W ≃
      QuadraticAlgebra (BinomialExt4 F W) (BinomialExt4.gen (F := F) (W := W)) 0 where
  toFun x := ⟨⟨x.c0, x.c2, x.c4, x.c6⟩, ⟨x.c1, x.c3, x.c5, x.c7⟩⟩
  invFun t := ⟨t.re.c0, t.im.c0, t.re.c1, t.im.c1, t.re.c2, t.im.c2, t.re.c3, t.im.c3⟩
  left_inv _ := rfl
  right_inv _ := rfl

section SMul

variable {F : Type u} {W : F} {S : Type*} [SMul S F]

instance instSMul : SMul S (BinomialExt8 F W) :=
  ⟨fun s a =>
    ⟨s • a.c0, s • a.c1, s • a.c2, s • a.c3, s • a.c4, s • a.c5, s • a.c6, s • a.c7⟩⟩

/-- Degree-0 coordinate of `s • a`. -/
@[simp] theorem smul_c0 (s : S) (a : BinomialExt8 F W) : (s • a).c0 = s • a.c0 := rfl
/-- Degree-1 coordinate of `s • a`. -/
@[simp] theorem smul_c1 (s : S) (a : BinomialExt8 F W) : (s • a).c1 = s • a.c1 := rfl
/-- Degree-2 coordinate of `s • a`. -/
@[simp] theorem smul_c2 (s : S) (a : BinomialExt8 F W) : (s • a).c2 = s • a.c2 := rfl
/-- Degree-3 coordinate of `s • a`. -/
@[simp] theorem smul_c3 (s : S) (a : BinomialExt8 F W) : (s • a).c3 = s • a.c3 := rfl
/-- Degree-4 coordinate of `s • a`. -/
@[simp] theorem smul_c4 (s : S) (a : BinomialExt8 F W) : (s • a).c4 = s • a.c4 := rfl
/-- Degree-5 coordinate of `s • a`. -/
@[simp] theorem smul_c5 (s : S) (a : BinomialExt8 F W) : (s • a).c5 = s • a.c5 := rfl
/-- Degree-6 coordinate of `s • a`. -/
@[simp] theorem smul_c6 (s : S) (a : BinomialExt8 F W) : (s • a).c6 = s • a.c6 := rfl
/-- Degree-7 coordinate of `s • a`. -/
@[simp] theorem smul_c7 (s : S) (a : BinomialExt8 F W) : (s • a).c7 = s • a.c7 := rfl

end SMul

section CommRing

variable {F : Type u} [CommRing F] {W : F}

instance : Zero (BinomialExt8 F W) := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One (BinomialExt8 F W) := ⟨⟨1, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add (BinomialExt8 F W) :=
  ⟨fun a b =>
    ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
     a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩⟩
instance : Neg (BinomialExt8 F W) :=
  ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩⟩
instance : Sub (BinomialExt8 F W) :=
  ⟨fun a b =>
    ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
     a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩⟩
instance : Mul (BinomialExt8 F W) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 + W * (a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 +
        a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1),
     a.c0 * b.c1 + a.c1 * b.c0 + W * (a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 +
        a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2),
     a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + W * (a.c3 * b.c7 + a.c4 * b.c6 +
        a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3),
     a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + W * (a.c4 * b.c7 +
        a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4),
     a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 +
        W * (a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5),
     a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0 +
        W * (a.c6 * b.c7 + a.c7 * b.c6),
     a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1 +
        a.c6 * b.c0 + W * (a.c7 * b.c7),
     a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2 +
        a.c6 * b.c1 + a.c7 * b.c0⟩⟩
instance : NatCast (BinomialExt8 F W) := ⟨fun n => ⟨(n : F), 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : IntCast (BinomialExt8 F W) := ⟨fun z => ⟨(z : F), 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Degree-0 coordinate of `0`. -/
@[simp] theorem zero_c0 : (0 : BinomialExt8 F W).c0 = 0 := rfl
/-- Degree-1 coordinate of `0`. -/
@[simp] theorem zero_c1 : (0 : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `0`. -/
@[simp] theorem zero_c2 : (0 : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `0`. -/
@[simp] theorem zero_c3 : (0 : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `0`. -/
@[simp] theorem zero_c4 : (0 : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `0`. -/
@[simp] theorem zero_c5 : (0 : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `0`. -/
@[simp] theorem zero_c6 : (0 : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `0`. -/
@[simp] theorem zero_c7 : (0 : BinomialExt8 F W).c7 = 0 := rfl
/-- Degree-0 coordinate of `1`. -/
@[simp] theorem one_c0 : (1 : BinomialExt8 F W).c0 = 1 := rfl
/-- Degree-1 coordinate of `1`. -/
@[simp] theorem one_c1 : (1 : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `1`. -/
@[simp] theorem one_c2 : (1 : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `1`. -/
@[simp] theorem one_c3 : (1 : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `1`. -/
@[simp] theorem one_c4 : (1 : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `1`. -/
@[simp] theorem one_c5 : (1 : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `1`. -/
@[simp] theorem one_c6 : (1 : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `1`. -/
@[simp] theorem one_c7 : (1 : BinomialExt8 F W).c7 = 0 := rfl
/-- Degree-0 coordinate of `a + b`. -/
@[simp] theorem add_c0 (a b : BinomialExt8 F W) : (a + b).c0 = a.c0 + b.c0 := rfl
/-- Degree-1 coordinate of `a + b`. -/
@[simp] theorem add_c1 (a b : BinomialExt8 F W) : (a + b).c1 = a.c1 + b.c1 := rfl
/-- Degree-2 coordinate of `a + b`. -/
@[simp] theorem add_c2 (a b : BinomialExt8 F W) : (a + b).c2 = a.c2 + b.c2 := rfl
/-- Degree-3 coordinate of `a + b`. -/
@[simp] theorem add_c3 (a b : BinomialExt8 F W) : (a + b).c3 = a.c3 + b.c3 := rfl
/-- Degree-4 coordinate of `a + b`. -/
@[simp] theorem add_c4 (a b : BinomialExt8 F W) : (a + b).c4 = a.c4 + b.c4 := rfl
/-- Degree-5 coordinate of `a + b`. -/
@[simp] theorem add_c5 (a b : BinomialExt8 F W) : (a + b).c5 = a.c5 + b.c5 := rfl
/-- Degree-6 coordinate of `a + b`. -/
@[simp] theorem add_c6 (a b : BinomialExt8 F W) : (a + b).c6 = a.c6 + b.c6 := rfl
/-- Degree-7 coordinate of `a + b`. -/
@[simp] theorem add_c7 (a b : BinomialExt8 F W) : (a + b).c7 = a.c7 + b.c7 := rfl
/-- Degree-0 coordinate of `-a`. -/
@[simp] theorem neg_c0 (a : BinomialExt8 F W) : (-a).c0 = -a.c0 := rfl
/-- Degree-1 coordinate of `-a`. -/
@[simp] theorem neg_c1 (a : BinomialExt8 F W) : (-a).c1 = -a.c1 := rfl
/-- Degree-2 coordinate of `-a`. -/
@[simp] theorem neg_c2 (a : BinomialExt8 F W) : (-a).c2 = -a.c2 := rfl
/-- Degree-3 coordinate of `-a`. -/
@[simp] theorem neg_c3 (a : BinomialExt8 F W) : (-a).c3 = -a.c3 := rfl
/-- Degree-4 coordinate of `-a`. -/
@[simp] theorem neg_c4 (a : BinomialExt8 F W) : (-a).c4 = -a.c4 := rfl
/-- Degree-5 coordinate of `-a`. -/
@[simp] theorem neg_c5 (a : BinomialExt8 F W) : (-a).c5 = -a.c5 := rfl
/-- Degree-6 coordinate of `-a`. -/
@[simp] theorem neg_c6 (a : BinomialExt8 F W) : (-a).c6 = -a.c6 := rfl
/-- Degree-7 coordinate of `-a`. -/
@[simp] theorem neg_c7 (a : BinomialExt8 F W) : (-a).c7 = -a.c7 := rfl
/-- Degree-0 coordinate of `a - b`. -/
@[simp] theorem sub_c0 (a b : BinomialExt8 F W) : (a - b).c0 = a.c0 - b.c0 := rfl
/-- Degree-1 coordinate of `a - b`. -/
@[simp] theorem sub_c1 (a b : BinomialExt8 F W) : (a - b).c1 = a.c1 - b.c1 := rfl
/-- Degree-2 coordinate of `a - b`. -/
@[simp] theorem sub_c2 (a b : BinomialExt8 F W) : (a - b).c2 = a.c2 - b.c2 := rfl
/-- Degree-3 coordinate of `a - b`. -/
@[simp] theorem sub_c3 (a b : BinomialExt8 F W) : (a - b).c3 = a.c3 - b.c3 := rfl
/-- Degree-4 coordinate of `a - b`. -/
@[simp] theorem sub_c4 (a b : BinomialExt8 F W) : (a - b).c4 = a.c4 - b.c4 := rfl
/-- Degree-5 coordinate of `a - b`. -/
@[simp] theorem sub_c5 (a b : BinomialExt8 F W) : (a - b).c5 = a.c5 - b.c5 := rfl
/-- Degree-6 coordinate of `a - b`. -/
@[simp] theorem sub_c6 (a b : BinomialExt8 F W) : (a - b).c6 = a.c6 - b.c6 := rfl
/-- Degree-7 coordinate of `a - b`. -/
@[simp] theorem sub_c7 (a b : BinomialExt8 F W) : (a - b).c7 = a.c7 - b.c7 := rfl
/-- Degree-0 coordinate of `a * b`. -/
@[simp] theorem mul_c0 (a b : BinomialExt8 F W) :
    (a * b).c0 = a.c0 * b.c0 + W * (a.c1 * b.c7 + a.c2 * b.c6 + a.c3 * b.c5 + a.c4 * b.c4 +
      a.c5 * b.c3 + a.c6 * b.c2 + a.c7 * b.c1) := rfl
/-- Degree-1 coordinate of `a * b`. -/
@[simp] theorem mul_c1 (a b : BinomialExt8 F W) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + W * (a.c2 * b.c7 + a.c3 * b.c6 + a.c4 * b.c5 +
      a.c5 * b.c4 + a.c6 * b.c3 + a.c7 * b.c2) := rfl
/-- Degree-2 coordinate of `a * b`. -/
@[simp] theorem mul_c2 (a b : BinomialExt8 F W) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 + W * (a.c3 * b.c7 + a.c4 * b.c6 +
      a.c5 * b.c5 + a.c6 * b.c4 + a.c7 * b.c3) := rfl
/-- Degree-3 coordinate of `a * b`. -/
@[simp] theorem mul_c3 (a b : BinomialExt8 F W) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 + W * (a.c4 * b.c7 +
      a.c5 * b.c6 + a.c6 * b.c5 + a.c7 * b.c4) := rfl
/-- Degree-4 coordinate of `a * b`. -/
@[simp] theorem mul_c4 (a b : BinomialExt8 F W) :
    (a * b).c4 = a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 +
      W * (a.c5 * b.c7 + a.c6 * b.c6 + a.c7 * b.c5) := rfl
/-- Degree-5 coordinate of `a * b`. -/
@[simp] theorem mul_c5 (a b : BinomialExt8 F W) :
    (a * b).c5 = a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 +
      a.c5 * b.c0 + W * (a.c6 * b.c7 + a.c7 * b.c6) := rfl
/-- Degree-6 coordinate of `a * b`. -/
@[simp] theorem mul_c6 (a b : BinomialExt8 F W) :
    (a * b).c6 = a.c0 * b.c6 + a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 +
      a.c5 * b.c1 + a.c6 * b.c0 + W * (a.c7 * b.c7) := rfl
/-- Degree-7 coordinate of `a * b`. -/
@[simp] theorem mul_c7 (a b : BinomialExt8 F W) :
    (a * b).c7 = a.c0 * b.c7 + a.c1 * b.c6 + a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 +
      a.c5 * b.c2 + a.c6 * b.c1 + a.c7 * b.c0 := rfl
/-- Degree-0 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c0 (n : ℕ) : (n : BinomialExt8 F W).c0 = (n : F) := rfl
/-- Degree-1 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c1 (n : ℕ) : (n : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c2 (n : ℕ) : (n : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c3 (n : ℕ) : (n : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c4 (n : ℕ) : (n : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c5 (n : ℕ) : (n : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c6 (n : ℕ) : (n : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `(n : BinomialExt8 F W)`. -/
@[simp] theorem natCast_c7 (n : ℕ) : (n : BinomialExt8 F W).c7 = 0 := rfl
/-- Degree-0 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c0 (z : ℤ) : (z : BinomialExt8 F W).c0 = (z : F) := rfl
/-- Degree-1 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c1 (z : ℤ) : (z : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c2 (z : ℤ) : (z : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c3 (z : ℤ) : (z : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c4 (z : ℤ) : (z : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c5 (z : ℤ) : (z : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c6 (z : ℤ) : (z : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `(z : BinomialExt8 F W)`. -/
@[simp] theorem intCast_c7 (z : ℤ) : (z : BinomialExt8 F W).c7 = 0 := rfl

private theorem toTower_zero : toTower F W 0 = 0 := rfl

private theorem toTower_one : toTower F W 1 = 1 :=
  QuadraticAlgebra.ext
    (show 1 = _ by rw [QuadraticAlgebra.re_one])
    (show 0 = _ by rw [QuadraticAlgebra.im_one])

private theorem toTower_add (a b : BinomialExt8 F W) :
    toTower F W (a + b) = toTower F W a + toTower F W b :=
  QuadraticAlgebra.ext
    (show (toTower F W a).re + (toTower F W b).re = _ by rw [QuadraticAlgebra.re_add])
    (show (toTower F W a).im + (toTower F W b).im = _ by rw [QuadraticAlgebra.im_add])

private theorem toTower_neg (a : BinomialExt8 F W) :
    toTower F W (-a) = -(toTower F W a) :=
  QuadraticAlgebra.ext
    (show -(toTower F W a).re = _ by rw [QuadraticAlgebra.re_neg])
    (show -(toTower F W a).im = _ by rw [QuadraticAlgebra.im_neg])

private theorem toTower_sub (a b : BinomialExt8 F W) :
    toTower F W (a - b) = toTower F W a - toTower F W b :=
  QuadraticAlgebra.ext
    (show (toTower F W a).re - (toTower F W b).re = _ by rw [QuadraticAlgebra.re_sub])
    (show (toTower F W a).im - (toTower F W b).im = _ by rw [QuadraticAlgebra.im_sub])

private theorem toTower_natCast (n : ℕ) :
    toTower F W (n : BinomialExt8 F W) =
      (n : QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0) :=
  QuadraticAlgebra.ext
    (show (n : BinomialExt4 F W) = _ by rw [QuadraticAlgebra.re_natCast])
    (show (0 : BinomialExt4 F W) = _ by rw [QuadraticAlgebra.im_natCast])

private theorem toTower_intCast (z : ℤ) :
    toTower F W (z : BinomialExt8 F W) =
      (z : QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0) :=
  QuadraticAlgebra.ext
    (show (z : BinomialExt4 F W) = _ by rw [QuadraticAlgebra.re_intCast])
    (show (0 : BinomialExt4 F W) = _ by rw [QuadraticAlgebra.im_intCast])

private theorem toTower_mul (a b : BinomialExt8 F W) :
    toTower F W (a * b) = toTower F W a * toTower F W b := by
  have hrea : (toTower F W a).re = ⟨a.c0, a.c2, a.c4, a.c6⟩ := rfl
  have hima : (toTower F W a).im = ⟨a.c1, a.c3, a.c5, a.c7⟩ := rfl
  have hreb : (toTower F W b).re = ⟨b.c0, b.c2, b.c4, b.c6⟩ := rfl
  have himb : (toTower F W b).im = ⟨b.c1, b.c3, b.c5, b.c7⟩ := rfl
  refine QuadraticAlgebra.ext ?_ ?_
  · have hre : (toTower F W a * toTower F W b).re =
        (⟨a.c0, a.c2, a.c4, a.c6⟩ : BinomialExt4 F W) * ⟨b.c0, b.c2, b.c4, b.c6⟩ +
          BinomialExt4.gen * ((⟨a.c1, a.c3, a.c5, a.c7⟩ : BinomialExt4 F W) *
            ⟨b.c1, b.c3, b.c5, b.c7⟩) := by
      rw [QuadraticAlgebra.re_mul, hrea, hima, hreb, himb]
      ring
    change (⟨(a * b).c0, (a * b).c2, (a * b).c4, (a * b).c6⟩ : BinomialExt4 F W) = _
    rw [hre]
    ext <;> simp only [mul_c0, mul_c2, mul_c4, mul_c6,
      BinomialExt4.add_c0, BinomialExt4.add_c1, BinomialExt4.add_c2, BinomialExt4.add_c3,
      BinomialExt4.mul_c0, BinomialExt4.mul_c1, BinomialExt4.mul_c2, BinomialExt4.mul_c3,
      BinomialExt4.gen] <;> ring
  · have him : (toTower F W a * toTower F W b).im =
        (⟨a.c0, a.c2, a.c4, a.c6⟩ : BinomialExt4 F W) * ⟨b.c1, b.c3, b.c5, b.c7⟩ +
          (⟨a.c1, a.c3, a.c5, a.c7⟩ : BinomialExt4 F W) * ⟨b.c0, b.c2, b.c4, b.c6⟩ := by
      rw [QuadraticAlgebra.im_mul, hrea, hima, hreb, himb]
      ring
    change (⟨(a * b).c1, (a * b).c3, (a * b).c5, (a * b).c7⟩ : BinomialExt4 F W) = _
    rw [him]
    ext <;> simp only [mul_c1, mul_c3, mul_c5, mul_c7,
      BinomialExt4.add_c0, BinomialExt4.add_c1, BinomialExt4.add_c2, BinomialExt4.add_c3,
      BinomialExt4.mul_c0, BinomialExt4.mul_c1, BinomialExt4.mul_c2, BinomialExt4.mul_c3] <;> ring

instance instCommRing : CommRing (BinomialExt8 F W) where
  add_assoc a b c := by exact (toTower F W).injective (by simp only [toTower_add, add_assoc])
  zero_add a := by
    exact (toTower F W).injective (by simp only [toTower_add, toTower_zero, zero_add])
  add_zero a := by
    exact (toTower F W).injective (by simp only [toTower_add, toTower_zero, add_zero])
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext <;> exact AddMonoid.nsmul_succ _ _
  add_comm a b := by exact (toTower F W).injective (by simp only [toTower_add, add_comm])
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by
    exact (toTower F W).injective
      (by simp only [toTower_add, toTower_neg, toTower_zero, neg_add_cancel])
  sub_eq_add_neg a b := by
    exact (toTower F W).injective
      (by simp only [toTower_sub, toTower_add, toTower_neg, sub_eq_add_neg])
  mul_assoc a b c := by exact (toTower F W).injective (by simp only [toTower_mul, mul_assoc])
  one_mul a := by exact (toTower F W).injective (by simp only [toTower_mul, toTower_one, one_mul])
  mul_one a := by exact (toTower F W).injective (by simp only [toTower_mul, toTower_one, mul_one])
  zero_mul a := by
    exact (toTower F W).injective (by simp only [toTower_mul, toTower_zero, zero_mul])
  mul_zero a := by
    exact (toTower F W).injective (by simp only [toTower_mul, toTower_zero, mul_zero])
  left_distrib a b c := by
    exact (toTower F W).injective (by simp only [toTower_mul, toTower_add, left_distrib])
  right_distrib a b c := by
    exact (toTower F W).injective (by simp only [toTower_mul, toTower_add, right_distrib])
  mul_comm a b := by exact (toTower F W).injective (by simp only [toTower_mul, mul_comm])
  natCast_zero := by
    exact (toTower F W).injective (by simp only [toTower_natCast, toTower_zero, Nat.cast_zero])
  natCast_succ n := by
    exact (toTower F W).injective
      (by simp only [toTower_natCast, toTower_add, toTower_one, Nat.cast_succ])
  intCast_ofNat n := by
    exact (toTower F W).injective
      (by simp only [toTower_intCast, toTower_natCast, Int.cast_natCast])
  intCast_negSucc n := by
    exact (toTower F W).injective
      (by simp only [toTower_intCast, toTower_neg, toTower_natCast, Int.cast_negSucc])

/-- Ring isomorphism between `BinomialExt8 F W` and the quadratic-over-quartic tower
`QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0`. -/
def towerRingEquiv :
    BinomialExt8 F W ≃+*
      QuadraticAlgebra (BinomialExt4 F W) (BinomialExt4.gen (F := F) (W := W)) 0 where
  toFun x := ⟨⟨x.c0, x.c2, x.c4, x.c6⟩, ⟨x.c1, x.c3, x.c5, x.c7⟩⟩
  invFun t := ⟨t.re.c0, t.im.c0, t.re.c1, t.im.c1, t.re.c2, t.im.c2, t.re.c3, t.im.c3⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by exact toTower_mul a b
  map_add' a b := by exact toTower_add a b

instance instAlgebra : Algebra F (BinomialExt8 F W) where
  algebraMap :=
    { toFun := fun a => ⟨a, 0, 0, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
          mul_zero, zero_mul, add_zero]
      map_zero' := rfl
      map_add' := fun a b => by
        ext <;> simp only [add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
          add_zero] }
  commutes' _ x := mul_comm _ x
  smul_def' s x := by
    ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
      smul_eq_mul, mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, mul_zero, add_zero]

/-- Simplification of `algebraMap F (BinomialExt8 F W)`. -/
@[simp] theorem algebraMap_apply (a : F) :
    algebraMap F (BinomialExt8 F W) a = ⟨a, 0, 0, 0, 0, 0, 0, 0⟩ := rfl

/-- `algebraMap F (BinomialExt8 F W)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap F (BinomialExt8 F W)) :=
  fun _ _ h => congrArg BinomialExt8.c0 h

/-- `BinomialExt8 F W` inherits the characteristic of `F`. -/
instance instCharP {p : ℕ} [CharP F p] : CharP (BinomialExt8 F W) p :=
  ⟨fun n =>
    ⟨fun h => (CharP.cast_eq_zero_iff F p n).mp (congrArg BinomialExt8.c0 h),
     fun h => BinomialExt8.ext ((CharP.cast_eq_zero_iff F p n).mpr h)
       rfl rfl rfl rfl rfl rfl rfl⟩⟩

instance [CharZero F] : CharZero (BinomialExt8 F W) where
  cast_injective _ _ h := Nat.cast_injective (congrArg BinomialExt8.c0 h)

/-- Generator `u = ⟨0, 1, 0, 0, 0, 0, 0, 0⟩` of `BinomialExt8 F W`. -/
def gen : BinomialExt8 F W := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

private theorem gen_sq_tower :
    toTower F W (gen (F := F) (W := W) ^ 2) = ⟨BinomialExt4.gen, 0⟩ := by
  rw [sq, toTower_mul]
  have hre : (toTower F W (gen (F := F) (W := W))).re = 0 := rfl
  have him : (toTower F W (gen (F := F) (W := W))).im = 1 := rfl
  refine QuadraticAlgebra.ext ?_ ?_
  · exact show (toTower F W gen * toTower F W gen).re = BinomialExt4.gen by
      rw [QuadraticAlgebra.re_mul, hre, him]
      ring
  · exact show (toTower F W gen * toTower F W gen).im = 0 by
      rw [QuadraticAlgebra.im_mul, hre, him]
      ring

/-- Defining relation `gen ^ 8 = algebraMap F _ W`. -/
theorem gen_pow_eight : (gen (F := F) (W := W)) ^ 8 = algebraMap F (BinomialExt8 F W) W := by
  apply (toTower F W).injective
  have h8 : (gen (F := F) (W := W)) ^ 8 = (gen ^ 2) ^ 4 := by ring
  change towerRingEquiv ((gen (F := F) (W := W)) ^ 8) = _
  rw [h8, map_pow]
  change (toTower F W (gen ^ 2)) ^ 4 = ⟨algebraMap F (BinomialExt4 F W) W, 0⟩
  have hC (r : BinomialExt4 F W) :
      algebraMap (BinomialExt4 F W)
        (QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0) r = ⟨r, 0⟩ :=
    QuadraticAlgebra.ext
      (show _ = r by rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.re_C])
      (show _ = 0 by rw [QuadraticAlgebra.algebraMap_eq, QuadraticAlgebra.im_C])
  rw [gen_sq_tower, ← hC BinomialExt4.gen, ← map_pow, BinomialExt4.gen_pow_four, hC]

end CommRing

end BinomialExt8

end Cslib

end

public section

namespace Cslib.BinomialExt8

universe u

open Polynomial

section AdjoinRootEquiv

variable {F : Type u} [CommRing F] {W : F}

private theorem gen_pow_coords :
    (gen (F := F) (W := W)) ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ ∧
    (gen (F := F) (W := W)) ^ 3 = ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ ∧
    (gen (F := F) (W := W)) ^ 4 = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ ∧
    (gen (F := F) (W := W)) ^ 5 = ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ ∧
    (gen (F := F) (W := W)) ^ 6 = ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ ∧
    (gen (F := F) (W := W)) ^ 7 = ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ := by
  have hg2 : (gen (F := F) (W := W)) ^ 2 = ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ :=
    (toTower F W).injective gen_sq_tower
  have step {k : ℕ} {a0 a1 a2 a3 a4 a5 a6 : F}
      (hk : (gen (F := F) (W := W)) ^ k = ⟨a0, a1, a2, a3, a4, a5, a6, 0⟩) :
      (gen (F := F) (W := W)) ^ (k + 1) = ⟨0, a0, a1, a2, a3, a4, a5, a6⟩ := by
    rw [pow_succ, hk]
    ext <;> simp only [gen, mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7] <;> ring
  exact ⟨hg2, step hg2, step (step hg2), step (step (step hg2)),
    step (step (step (step hg2))), step (step (step (step (step hg2))))⟩

private theorem adjoinRoot_root_pow_eight :
    (AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X])) ^ 8 =
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) W := by
  have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 8 - Polynomial.C W : F[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
  exact sub_eq_zero.mp h0

private noncomputable def toAdjoinRoot (x : BinomialExt8 F W) :
    AdjoinRoot (Polynomial.X ^ 8 - Polynomial.C W : F[X]) :=
  let p : F[X] := Polynomial.X ^ 8 - Polynomial.C W
  let r := AdjoinRoot.root p
  AdjoinRoot.of p x.c0 + AdjoinRoot.of p x.c1 * r +
    AdjoinRoot.of p x.c2 * r ^ 2 + AdjoinRoot.of p x.c3 * r ^ 3 +
    AdjoinRoot.of p x.c4 * r ^ 4 + AdjoinRoot.of p x.c5 * r ^ 5 +
    AdjoinRoot.of p x.c6 * r ^ 6 + AdjoinRoot.of p x.c7 * r ^ 7

private theorem toAdjoinRoot_mul (a b : BinomialExt8 F W) :
    toAdjoinRoot (a * b) = toAdjoinRoot a * toAdjoinRoot b := by
  let p : F[X] := Polynomial.X ^ 8 - Polynomial.C W
  let r := AdjoinRoot.root p
  simp only [toAdjoinRoot, mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    map_add, map_mul]
  linear_combination
    -(AdjoinRoot.of p a.c1 * AdjoinRoot.of p b.c7 + AdjoinRoot.of p a.c2 * AdjoinRoot.of p b.c6 +
      AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c5 + AdjoinRoot.of p a.c4 * AdjoinRoot.of p b.c4 +
      AdjoinRoot.of p a.c5 * AdjoinRoot.of p b.c3 + AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c2 +
      AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c1 +
      (AdjoinRoot.of p a.c2 * AdjoinRoot.of p b.c7 + AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c6 +
       AdjoinRoot.of p a.c4 * AdjoinRoot.of p b.c5 + AdjoinRoot.of p a.c5 * AdjoinRoot.of p b.c4 +
       AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c3 +
       AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c2) * r +
      (AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c7 + AdjoinRoot.of p a.c4 * AdjoinRoot.of p b.c6 +
       AdjoinRoot.of p a.c5 * AdjoinRoot.of p b.c5 + AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c4 +
       AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c3) * r ^ 2 +
      (AdjoinRoot.of p a.c4 * AdjoinRoot.of p b.c7 + AdjoinRoot.of p a.c5 * AdjoinRoot.of p b.c6 +
       AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c5 +
       AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c4) * r ^ 3 +
      (AdjoinRoot.of p a.c5 * AdjoinRoot.of p b.c7 + AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c6 +
       AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c5) * r ^ 4 +
      (AdjoinRoot.of p a.c6 * AdjoinRoot.of p b.c7 +
       AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c6) * r ^ 5 +
      AdjoinRoot.of p a.c7 * AdjoinRoot.of p b.c7 * r ^ 6) *
    (adjoinRoot_root_pow_eight (F := F) (W := W))

private theorem adjoinRootEquiv_left_inv :
    let p : F[X] := Polynomial.X ^ 8 - Polynomial.C W
    let invHom : AdjoinRoot p →ₐ[F] BinomialExt8 F W :=
      AdjoinRoot.liftAlgHom p (Algebra.ofId F (BinomialExt8 F W)) gen (by
        simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, gen_pow_eight]
        exact sub_self _)
    ∀ x : BinomialExt8 F W, invHom (toAdjoinRoot x) = x := by
  intro p invHom x
  obtain ⟨hg2, hg3, hg4, hg5, hg6, hg7⟩ := gen_pow_coords (F := F) (W := W)
  have hstep : invHom (toAdjoinRoot x) =
      algebraMap F (BinomialExt8 F W) x.c0 +
        algebraMap F (BinomialExt8 F W) x.c1 * gen +
        algebraMap F (BinomialExt8 F W) x.c2 * ⟨0, 0, 1, 0, 0, 0, 0, 0⟩ +
        algebraMap F (BinomialExt8 F W) x.c3 * ⟨0, 0, 0, 1, 0, 0, 0, 0⟩ +
        algebraMap F (BinomialExt8 F W) x.c4 * ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ +
        algebraMap F (BinomialExt8 F W) x.c5 * ⟨0, 0, 0, 0, 0, 1, 0, 0⟩ +
        algebraMap F (BinomialExt8 F W) x.c6 * ⟨0, 0, 0, 0, 0, 0, 1, 0⟩ +
        algebraMap F (BinomialExt8 F W) x.c7 * ⟨0, 0, 0, 0, 0, 0, 0, 1⟩ := by
    simp only [toAdjoinRoot, map_add, map_mul, map_pow, invHom, p,
      AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply,
      hg2, hg3, hg4, hg5, hg6, hg7]
  rw [hstep]
  ext <;> simp only [gen, add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
    mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7, algebraMap_apply] <;> ring

/-- `F`-algebra equivalence `BinomialExt8 F W ≃ₐ[F] AdjoinRoot (X ^ 8 - C W)`. -/
noncomputable def adjoinRootEquiv :
    BinomialExt8 F W ≃ₐ[F] AdjoinRoot (Polynomial.X ^ 8 - Polynomial.C W : F[X]) :=
  let p : F[X] := Polynomial.X ^ 8 - Polynomial.C W
  let invHom : AdjoinRoot p →ₐ[F] BinomialExt8 F W :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId F (BinomialExt8 F W)) gen (by
      simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, gen_pow_eight]
      exact sub_self _)
  AlgEquiv.ofAlgHom
    { toFun := toAdjoinRoot
      map_one' := by
        simp only [toAdjoinRoot, one_c0, one_c1, one_c2, one_c3, one_c4, one_c5, one_c6, one_c7,
          map_one, map_zero, zero_mul, add_zero]
      map_mul' := toAdjoinRoot_mul
      map_zero' := by
        simp only [toAdjoinRoot, zero_c0, zero_c1, zero_c2, zero_c3, zero_c4, zero_c5, zero_c6,
          zero_c7, map_zero, zero_mul, add_zero]
      map_add' := fun a b => by
        simp only [toAdjoinRoot, add_c0, add_c1, add_c2, add_c3, add_c4, add_c5, add_c6, add_c7,
          map_add]
        ring
      commutes' := fun c => by
        simp only [toAdjoinRoot, algebraMap_apply, map_zero, zero_mul, add_zero]
        rfl }
    invHom
    (AdjoinRoot.algHom_ext <| by
      change toAdjoinRoot (invHom (AdjoinRoot.root p)) = AdjoinRoot.root p
      rw [AdjoinRoot.liftAlgHom_root]
      simp only [toAdjoinRoot, gen, map_zero, map_one, zero_add, one_mul, zero_mul, add_zero]
      rfl)
    (AlgHom.ext adjoinRootEquiv_left_inv)

/-- Coordinate formula for `adjoinRootEquiv`. -/
theorem adjoinRootEquiv_apply (x : BinomialExt8 F W) :
    adjoinRootEquiv x =
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c0 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c1 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c2 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 2 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c3 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 3 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c4 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 4 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c5 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 5 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c6 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 6 +
      AdjoinRoot.of (Polynomial.X ^ 8 - Polynomial.C W : F[X]) x.c7 *
        AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) ^ 7 := by
  unfold adjoinRootEquiv
  rfl

/-- `adjoinRootEquiv` sends the canonical generator `gen` to `AdjoinRoot.root`. -/
@[simp] theorem adjoinRootEquiv_gen :
    adjoinRootEquiv (gen (F := F) (W := W)) =
      AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X]) := by
  simp only [adjoinRootEquiv_apply, gen, map_zero, map_one, zero_add, one_mul, zero_mul, add_zero]

/-- The inverse of `adjoinRootEquiv` sends `AdjoinRoot.root` to `gen`. -/
@[simp] theorem adjoinRootEquiv_symm_root :
    adjoinRootEquiv.symm (AdjoinRoot.root (Polynomial.X ^ 8 - Polynomial.C W : F[X])) =
      gen (F := F) (W := W) :=
  adjoinRootEquiv.symm_apply_eq.mpr adjoinRootEquiv_gen.symm

/-- Lift any primitive `n`-th root of unity from `F` into `BinomialExt8 F W`. -/
theorem isPrimitiveRoot_ofBase {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) :
    IsPrimitiveRoot (algebraMap F (BinomialExt8 F W) ω) n :=
  hω.map_of_injective algebraMap_injective

end AdjoinRootEquiv

end Cslib.BinomialExt8

end

@[expose] public section

namespace Cslib

universe u

open Polynomial

namespace BinomialExt8

section FieldInst

variable {F : Type u} [Field F] {W : F}

instance : NNRatCast (BinomialExt8 F W) where nnratCast q := ⟨(q : F), 0, 0, 0, 0, 0, 0, 0⟩
instance : RatCast (BinomialExt8 F W) where ratCast q := ⟨(q : F), 0, 0, 0, 0, 0, 0, 0⟩

/-- Degree-0 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c0 (q : NNRat) : (q : BinomialExt8 F W).c0 = (q : F) := rfl
/-- Degree-1 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c1 (q : NNRat) : (q : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c2 (q : NNRat) : (q : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c3 (q : NNRat) : (q : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c4 (q : NNRat) : (q : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c5 (q : NNRat) : (q : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c6 (q : NNRat) : (q : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `(q : BinomialExt8 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c7 (q : NNRat) : (q : BinomialExt8 F W).c7 = 0 := rfl
/-- Degree-0 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c0 (q : ℚ) : (q : BinomialExt8 F W).c0 = (q : F) := rfl
/-- Degree-1 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c1 (q : ℚ) : (q : BinomialExt8 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c2 (q : ℚ) : (q : BinomialExt8 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c3 (q : ℚ) : (q : BinomialExt8 F W).c3 = 0 := rfl
/-- Degree-4 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c4 (q : ℚ) : (q : BinomialExt8 F W).c4 = 0 := rfl
/-- Degree-5 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c5 (q : ℚ) : (q : BinomialExt8 F W).c5 = 0 := rfl
/-- Degree-6 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c6 (q : ℚ) : (q : BinomialExt8 F W).c6 = 0 := rfl
/-- Degree-7 coordinate of `(q : BinomialExt8 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c7 (q : ℚ) : (q : BinomialExt8 F W).c7 = 0 := rfl

/-- Explicit branchless 3-step quadratic-tower inverse on `BinomialExt8 F W` (sending `0` to `0`).
Reduces `a` to the quartic subfield `BinomialExt4 F W` via even/odd conjugation and delegates the
remaining two quadratic-tower steps (ending in a single inversion in `F`) to
`BinomialExt4.invFn`. -/
def invFn (a : BinomialExt8 F W) : BinomialExt8 F W :=
  let e : BinomialExt4 F W := ⟨a.c0, a.c2, a.c4, a.c6⟩
  let o : BinomialExt4 F W := ⟨a.c1, a.c3, a.c5, a.c7⟩
  let mInv := BinomialExt4.invFn (e * e - BinomialExt4.gen * (o * o))
  (equivEvenOdd F W).symm (e * mInv, (-o) * mInv)

private theorem invFn_mk0 (x : F) :
    invFn (⟨x, 0, 0, 0, 0, 0, 0, 0⟩ : BinomialExt8 F W) = ⟨x⁻¹, 0, 0, 0, 0, 0, 0, 0⟩ := by
  have hm : (⟨x, 0, 0, 0⟩ : BinomialExt4 F W) * ⟨x, 0, 0, 0⟩ -
      BinomialExt4.gen * ((⟨0, 0, 0, 0⟩ : BinomialExt4 F W) * ⟨0, 0, 0, 0⟩) =
      ⟨x * x, 0, 0, 0⟩ := by
    ext <;> simp only [BinomialExt4.sub_c0, BinomialExt4.sub_c1, BinomialExt4.sub_c2,
      BinomialExt4.sub_c3, BinomialExt4.mul_c0, BinomialExt4.mul_c1, BinomialExt4.mul_c2,
      BinomialExt4.mul_c3, mul_zero, zero_mul, add_zero, sub_zero]
  have hxe : (⟨x, 0, 0, 0⟩ : BinomialExt4 F W) * ⟨(x * x)⁻¹, 0, 0, 0⟩ = ⟨x⁻¹, 0, 0, 0⟩ := by
    ext <;> simp only [BinomialExt4.mul_c0, BinomialExt4.mul_c1, BinomialExt4.mul_c2,
      BinomialExt4.mul_c3, mul_zero, zero_mul, add_zero]
    by_cases hx : x = 0
    · subst hx
      rw [zero_mul, inv_zero]
    · rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]
  have hxo : (-(⟨0, 0, 0, 0⟩ : BinomialExt4 F W)) * ⟨(x * x)⁻¹, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
    change (-(0 : BinomialExt4 F W)) * _ = 0
    rw [neg_zero, zero_mul]
  apply (equivEvenOdd F W).injective
  change equivEvenOdd F W (invFn ⟨x, 0, 0, 0, 0, 0, 0, 0⟩) = (⟨x⁻¹, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  dsimp only [invFn]
  rw [hm, BinomialExt4.invFn_mk0, hxe, hxo, Equiv.apply_symm_apply]

private theorem tower_mul_conj (a : BinomialExt8 F W) :
    toTower F W a * (⟨⟨a.c0, a.c2, a.c4, a.c6⟩, -⟨a.c1, a.c3, a.c5, a.c7⟩⟩ :
      QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0) =
      ⟨(⟨a.c0, a.c2, a.c4, a.c6⟩ : BinomialExt4 F W) * ⟨a.c0, a.c2, a.c4, a.c6⟩ -
        BinomialExt4.gen * ((⟨a.c1, a.c3, a.c5, a.c7⟩ : BinomialExt4 F W) *
          ⟨a.c1, a.c3, a.c5, a.c7⟩), 0⟩ := by
  let e : BinomialExt4 F W := ⟨a.c0, a.c2, a.c4, a.c6⟩
  let o : BinomialExt4 F W := ⟨a.c1, a.c3, a.c5, a.c7⟩
  let c : QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0 := ⟨e, -o⟩
  have hre_a : (toTower F W a).re = e := rfl
  have him_a : (toTower F W a).im = o := rfl
  have hre_c : c.re = e := rfl
  have him_c : c.im = -o := rfl
  refine QuadraticAlgebra.ext ?_ ?_
  · exact show (toTower F W a * c).re = e * e - BinomialExt4.gen * (o * o) by
      rw [QuadraticAlgebra.re_mul, hre_a, him_a, hre_c, him_c]
      ring
  · exact show (toTower F W a * c).im = 0 by
      rw [QuadraticAlgebra.im_mul, hre_a, him_a, hre_c, him_c]
      ring

/-- Non-vanishing of the octic 3-step tower norm `d = n0 ^ 2 - W * n1 ^ 2` for `a ≠ 0` when
`X ^ 8 - C W` is irreducible over `F`. -/
theorem towerNorm_ne_zero [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : F[X]))]
    {a : BinomialExt8 F W} (ha : a ≠ 0) :
    let e : BinomialExt4 F W := ⟨a.c0, a.c2, a.c4, a.c6⟩
    let o : BinomialExt4 F W := ⟨a.c1, a.c3, a.c5, a.c7⟩
    let m : BinomialExt4 F W := e * e - BinomialExt4.gen * (o * o)
    let n0 : F := m.c0 * m.c0 + W * (m.c2 * m.c2) - 2 * W * (m.c1 * m.c3)
    let n1 : F := 2 * (m.c0 * m.c2) - (m.c1 * m.c1 + W * (m.c3 * m.c3))
    n0 * n0 - W * (n1 * n1) ≠ 0 := by
  intro e o m
  have lift {R S : Type u} [Zero R] [Zero S] [Mul R] [Mul S] (f : R → S)
      (hm : ∀ x y, f (x * y) = f x * f y) (hz : f 0 = 0) (hf : Function.Injective f)
      (hS : ∀ x y, x * y = 0 → x = 0 ∨ y = 0) (x y : R) (hxy : x * y = 0) : x = 0 ∨ y = 0 :=
    (hS _ _ (by rw [← hm, hxy, hz])).imp
      (fun h => hf (h.trans hz.symm)) (fun h => hf (h.trans hz.symm))
  let e8 := adjoinRootEquiv (F := F) (W := W)
  let eT := (towerRingEquiv (F := F) (W := W)).symm
  let e4 := algebraMap (BinomialExt4 F W)
    (QuadraticAlgebra (BinomialExt4 F W) (BinomialExt4.gen (F := F) (W := W)) 0)
  have hmul8 := lift e8 (map_mul e8) (map_zero e8) e8.injective (fun _ _ => mul_eq_zero.mp)
  have hmulT := lift eT (map_mul eT) (map_zero eT) eT.injective hmul8
  have hmul4 := lift e4 (map_mul e4) (map_zero e4) QuadraticAlgebra.algebraMap_injective hmulT
  refine BinomialExt4.towerNorm_ne_zero_of_noZeroDivisors hmul4 fun hm_zero => ?_
  let conj1 : QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0 := ⟨e, -o⟩
  have h1 : toTower F W a * conj1 = ⟨m, 0⟩ := tower_mul_conj a
  rw [hm_zero] at h1
  change toTower F W a * conj1 = 0 at h1
  rcases hmulT _ _ h1 with h | h
  · exact ha ((toTower F W).injective (h.trans toTower_zero.symm))
  · exact ha ((toTower F W).injective (QuadraticAlgebra.ext
      (congrArg QuadraticAlgebra.re h : e = 0)
      (neg_eq_zero.mp (congrArg QuadraticAlgebra.im h : -o = 0))))

private theorem mul_invFn_cancel
    [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : F[X]))]
    (a : BinomialExt8 F W) (ha : a ≠ 0) : a * invFn a = 1 := by
  let e : BinomialExt4 F W := ⟨a.c0, a.c2, a.c4, a.c6⟩
  let o : BinomialExt4 F W := ⟨a.c1, a.c3, a.c5, a.c7⟩
  let m : BinomialExt4 F W := e * e - BinomialExt4.gen * (o * o)
  let mInv : BinomialExt4 F W := BinomialExt4.invFn m
  have hm_mul : m * mInv = 1 := BinomialExt4.mul_invFn_of_towerNorm_ne_zero (towerNorm_ne_zero ha)
  apply (toTower F W).injective
  rw [toTower_mul, toTower_one]
  let x : QuadraticAlgebra (BinomialExt4 F W) BinomialExt4.gen 0 := ⟨e * mInv, (-o) * mInv⟩
  have hinv_t : toTower F W (invFn a) = x := rfl
  have hre_a : (toTower F W a).re = e := rfl
  have him_a : (toTower F W a).im = o := rfl
  have hre_x : x.re = e * mInv := rfl
  have him_x : x.im = (-o) * mInv := rfl
  rw [hinv_t]
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one, hre_a, him_a, hre_x, him_x]
    dsimp only [m] at hm_mul
    linear_combination hm_mul
  · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one, hre_a, him_a, hre_x, him_x]
    ring

private theorem invFn_zero : invFn (0 : BinomialExt8 F W) = 0 := by
  change invFn (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : BinomialExt8 F W) = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  rw [invFn_mk0, inv_zero]

private theorem div_cast_eq_mul_invFn (a b c : F) (h : c = a / b) :
    (⟨c, 0, 0, 0, 0, 0, 0, 0⟩ : BinomialExt8 F W) =
      ⟨a, 0, 0, 0, 0, 0, 0, 0⟩ * invFn ⟨b, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [h, div_eq_mul_inv, invFn_mk0]
  ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    mul_zero, zero_mul, add_zero]

private theorem nnqsmul_eq_mul (q : NNRat) (a : BinomialExt8 F W) :
    q • a = (q : BinomialExt8 F W) * a := by
  ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
    mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    nnratCast_c0, nnratCast_c1, nnratCast_c2, nnratCast_c3,
    nnratCast_c4, nnratCast_c5, nnratCast_c6, nnratCast_c7, NNRat.smul_def,
    mul_zero, zero_mul, add_zero]

private theorem qsmul_eq_mul (q : ℚ) (a : BinomialExt8 F W) :
    q • a = (q : BinomialExt8 F W) * a := by
  ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, smul_c4, smul_c5, smul_c6, smul_c7,
    mul_c0, mul_c1, mul_c2, mul_c3, mul_c4, mul_c5, mul_c6, mul_c7,
    ratCast_c0, ratCast_c1, ratCast_c2, ratCast_c3,
    ratCast_c4, ratCast_c5, ratCast_c6, ratCast_c7, Rat.smul_def,
    mul_zero, zero_mul, add_zero]

instance instField [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : F[X]))] :
    Field (BinomialExt8 F W) where
  inv := invFn
  mul_inv_cancel a ha := by exact mul_invFn_cancel a ha
  inv_zero := by exact invFn_zero
  nnratCast_def q := by
    exact div_cast_eq_mul_invFn (q.num : F) (q.den : F) (q : F) (by rw [NNRat.cast_def])
  ratCast_def q := by
    exact div_cast_eq_mul_invFn (q.num : F) (q.den : F) (q : F) (by rw [Rat.cast_def])
  nnqsmul := (· • ·)
  nnqsmul_def q a := by exact nnqsmul_eq_mul q a
  qsmul := (· • ·)
  qsmul_def q a := by exact qsmul_eq_mul q a
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg BinomialExt8.c0 h)⟩

end FieldInst

-- Verify `SMul`, `Module`, and `Algebra` instances on `BinomialExt8` are diamond-free.
private example {W : ℤ} :
    (⟨(inferInstance : CommRing (BinomialExt8 ℤ W)).nsmul⟩ : SMul ℕ (BinomialExt8 ℤ W)) =
      instSMul := by
  with_implicit rfl

private example {W : ℤ} :
    (⟨(inferInstance : CommRing (BinomialExt8 ℤ W)).zsmul⟩ : SMul ℤ (BinomialExt8 ℤ W)) =
      instSMul := by
  with_implicit rfl

private example {W : ℤ} :
    AddCommGroup.toIntModule (BinomialExt8 ℤ W) = Algebra.toModule := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : ℚ[X]))] :
    (NNRat.smulDivisionSemiring : SMul NNRat (BinomialExt8 ℚ W)) = instSMul := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : ℚ[X]))] :
    (Rat.smulDivisionRing : SMul ℚ (BinomialExt8 ℚ W)) = instSMul := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 8 - Polynomial.C W : ℚ[X]))] :
    (DivisionRing.toRatAlgebra : Algebra ℚ (BinomialExt8 ℚ W)) = instAlgebra := by
  with_implicit rfl

end BinomialExt8

/-! ### 2. Octic Binomial Irreducibility -/

section OcticIrreducibility

/-- `X ^ 8 - C w` is irreducible over any field `F` whenever `w` is not a square and `-1` is a
square in `F` (as holds for every prime `p ≡ 1 (mod 4)`). -/
theorem irreducible_X_pow_eight_sub_C {F : Type*} [Field F] {w : F}
    (hnsq : ¬ IsSquare w) (hneg : IsSquare (-1 : F)) :
    Irreducible (Polynomial.X ^ 8 - Polynomial.C w : F[X]) := by
  have : Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C w : F[X])) :=
    ⟨irreducible_X_pow_four_sub_C hnsq hneg⟩
  have hnegw : ¬ IsSquare (-w) := by
    obtain ⟨i, hi⟩ := hneg
    rintro ⟨r, hr⟩
    exact hnsq ⟨i * r, by linear_combination -hr - r ^ 2 * hi.symm⟩
  have : Fact (¬ IsSquare (BinomialExt4.gen (F := F) (W := w))) :=
    ⟨BinomialExt4.gen_not_isSquare hnegw⟩
  let e : AdjoinRoot (Polynomial.X ^ 8 - Polynomial.C w : F[X]) ≃+*
      QuadraticAlgebra (BinomialExt4 F w) (BinomialExt4.gen (F := F) (W := w)) 0 :=
    (BinomialExt8.adjoinRootEquiv (F := F) (W := w)).symm.toRingEquiv.trans
      BinomialExt8.towerRingEquiv
  have hdom : IsDomain (AdjoinRoot (Polynomial.X ^ 8 - Polynomial.C w : F[X])) :=
    e.toMulEquiv.isDomain _
  have hp_ne : (Polynomial.X ^ 8 - Polynomial.C w : F[X]) ≠ 0 :=
    (monic_X_pow_sub_C w (by decide)).ne_zero
  exact ((Ideal.span_singleton_prime hp_ne).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp hdom)).irreducible

end OcticIrreducibility

end Cslib
