/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Unreduced Signed Rational Arithmetic (`RatQ`)

`Cslib.RatQ` represents an exact signed rational number as a pair `(num : ℤ, den : ℕ)` with
`0 < den`, without forcing a `Nat.gcd` normalization on every arithmetic operation.

## Why `RatQ` alongside `ℚ`?

Proof-complexity and circuit formalizations frequently perform computable rational arithmetic where
explicit denominator tracking (or avoiding per-step `gcd` overhead during kernel reduction) is
required, while also supporting explicit `gcd` reduction (`RatQ.mkRed`, `RatQ.reduce`) when keeping
intermediate numerators and denominators compact. The exact homomorphism `RatQ.toRat : RatQ → ℚ`
and its semantic reflection equivalences (`eqv_iff_toRat_eq`, `le_iff_toRat_le`, `lt_iff_toRat_lt`)
transport all algebraic, order, absolute-value, and finite-sum reasoning directly onto Mathlib's
ordered field `ℚ`.

## Main definitions

* `Cslib.RatQ`: unreduced exact signed fraction `(num, den)` with `0 < den`.
* `Cslib.RatQ.ofInt`, `ofNat`, `ofNatDiv`, `ofRat`, `mkRed`, `reduce`, `toRat`: embeddings,
  `gcd`-reduced construction, and the exact homomorphism to `ℚ`.
* `Cslib.RatQ.zero`, `one`, `neg`, `add`, `sub`, `mul`, `abs`, `divNat`, `invPos`, `pow`,
  `eqv`, `le`, `lt`: computable arithmetic and decidable cross-multiplied relations.
* `Cslib.RatQ.finSum`, `Cslib.RatQ.listSum`: computable `Fin`-indexed and `List`-indexed sums.

## Main results

* `Cslib.RatQ.toRat_ofRat`, `toRat_mkRed`, `toRat_reduce`, `mkRed_coprime`: exact round-trip and
  lowest-terms reduction laws.
* `Cslib.RatQ.eqv_iff_toRat_eq`, `le_iff_toRat_le`, `lt_iff_toRat_lt`: reflection of `eqv`, `le`,
  and `lt` to `ℚ`.
* `Cslib.RatQ.finSum_cauchy_schwarz`: algebraic Cauchy–Schwarz inequality for `RatQ.finSum`.
-/

public section

namespace Cslib

/-- Exact signed unreduced rational number `num / den` with strictly positive natural denominator
`den`. Unlike Mathlib's reduced `ℚ`, arithmetic on `RatQ` performs no automatic `gcd`, while
`RatQ.toRat` provides an exact homomorphism to `ℚ`. -/
structure RatQ where
  /-- Signed numerator. -/
  num : ℤ
  /-- Positive denominator. -/
  den : ℕ
  /-- Positivity witness for `den`. -/
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatQ

/-! ### Constructors, reduction, and computable arithmetic -/

/-- Embed an integer `z` into `RatQ`. -/
@[expose] def ofInt (z : ℤ) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

/-- Embed a natural number `n` into `RatQ`. -/
@[expose] def ofNat (n : ℕ) : RatQ := ⟨(n : ℤ), 1, Nat.zero_lt_one⟩

/-- Construct `a / b` from natural numbers with `0 < b`. -/
@[expose] def ofNatDiv (a b : ℕ) (hb : 0 < b) : RatQ := ⟨(a : ℤ), b, hb⟩

/-- Convert a Mathlib rational `q : ℚ` to a reduced `RatQ`. -/
@[expose] def ofRat (q : ℚ) : RatQ := ⟨q.num, q.den, q.den_pos⟩

/-- Exact homomorphism from `RatQ` to Mathlib's `ℚ`. -/
@[expose] def toRat (x : RatQ) : ℚ := (x.num : ℚ) / (x.den : ℚ)

/-- Smart constructor reducing `(n, d)` by `Nat.gcd n.natAbs d`. -/
@[expose] def mkRed (n : ℤ) (d : ℕ) (hd : 0 < d) : RatQ :=
  let g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  ⟨n / (g : ℤ), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _)) hg⟩

/-- Reduce a `RatQ` fraction to lowest terms by dividing out `Nat.gcd x.num.natAbs x.den`. -/
@[expose] def reduce (x : RatQ) : RatQ := mkRed x.num x.den x.den_pos

/-- Zero in `RatQ`. -/
@[expose] def zero : RatQ := ofInt 0

/-- One in `RatQ`. -/
@[expose] def one : RatQ := ofInt 1

/-- Negation in `RatQ`. -/
@[expose] def neg (x : RatQ) : RatQ := ⟨-x.num, x.den, x.den_pos⟩

/-- Addition in `RatQ`. -/
@[expose] def add (x y : RatQ) : RatQ :=
  ⟨x.num * (y.den : ℤ) + y.num * (x.den : ℤ), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Subtraction in `RatQ`. -/
@[expose] def sub (x y : RatQ) : RatQ := add x (neg y)

/-- Multiplication in `RatQ`. -/
@[expose] def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

/-- Absolute value in `RatQ`. -/
@[expose] def abs (x : RatQ) : RatQ := ⟨(x.num.natAbs : ℤ), x.den, x.den_pos⟩

/-- Divide a `RatQ` by a strictly positive natural number `d`. -/
@[expose] def divNat (x : RatQ) (d : ℕ) (hd : 0 < d) : RatQ :=
  ⟨x.num, x.den * d, Nat.mul_pos x.den_pos hd⟩

/-- Reciprocal of a strictly positive `RatQ`. -/
@[expose] def invPos (x : RatQ) (hx : 0 < x.num) : RatQ :=
  ⟨(x.den : ℤ), x.num.toNat, Int.lt_toNat.mpr hx⟩

/-- Natural power in `RatQ`. -/
@[expose] def pow (x : RatQ) : ℕ → RatQ
  | 0 => one
  | n + 1 => mul x (pow x n)

/-- Semantic rational equality via cross-multiplication. -/
@[expose] def eqv (x y : RatQ) : Prop :=
  x.num * (y.den : ℤ) = y.num * (x.den : ℤ)

/-- Semantic rational non-strict order via cross-multiplication. -/
@[expose] def le (x y : RatQ) : Prop :=
  x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ)

/-- Semantic rational strict order via cross-multiplication. -/
@[expose] def lt (x y : RatQ) : Prop :=
  x.num * (y.den : ℤ) < y.num * (x.den : ℤ)

instance : DecidableRel eqv := fun _ _ => inferInstanceAs (Decidable (_ = _))
instance : DecidableRel le := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
instance : DecidableRel lt := fun _ _ => inferInstanceAs (Decidable (_ < _))

/-- Finite sum of `f : Fin n → RatQ` over `Fin n`. -/
@[expose] def finSum : (n : ℕ) → (Fin n → RatQ) → RatQ
  | 0, _ => zero
  | n + 1, f => add (finSum n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Finite sum of `f : α → RatQ` over a list `L : List α`. -/
@[expose] def listSum {α : Type*} (f : α → RatQ) : List α → RatQ
  | [] => zero
  | a :: rest => add (f a) (listSum f rest)

/-! ### Positivity of denominators and `toRat` homomorphism -/

/-- Denominator cast to `ℤ` is strictly positive. -/
theorem den_int_pos (x : RatQ) : (0 : ℤ) < (x.den : ℤ) :=
  Int.natCast_pos.mpr x.den_pos

/-- Denominator cast to `ℤ` is non-negative. -/
theorem den_int_nonneg (x : RatQ) : (0 : ℤ) ≤ (x.den : ℤ) :=
  Int.natCast_nonneg x.den

private theorem den_rat_pos (x : RatQ) : (0 : ℚ) < (x.den : ℚ) :=
  Nat.cast_pos.mpr x.den_pos

private theorem den_rat_ne_zero (x : RatQ) : (x.den : ℚ) ≠ 0 :=
  (den_rat_pos x).ne'

/-- Semantic equality `RatQ.eqv` reflects exact equality in `ℚ`. -/
theorem eqv_iff_toRat_eq (x y : RatQ) : eqv x y ↔ x.toRat = y.toRat := by
  simp only [eqv, toRat, div_eq_div_iff (den_rat_ne_zero x) (den_rat_ne_zero y)]
  exact_mod_cast Iff.rfl

/-- Semantic non-strict order `RatQ.le` reflects `≤` in `ℚ`. -/
theorem le_iff_toRat_le (x y : RatQ) : le x y ↔ x.toRat ≤ y.toRat := by
  simp only [le, toRat, div_le_div_iff₀ (den_rat_pos x) (den_rat_pos y)]
  exact_mod_cast Iff.rfl

/-- Semantic strict order `RatQ.lt` reflects `<` in `ℚ`. -/
theorem lt_iff_toRat_lt (x y : RatQ) : lt x y ↔ x.toRat < y.toRat := by
  simp only [lt, toRat, div_lt_div_iff₀ (den_rat_pos x) (den_rat_pos y)]
  exact_mod_cast Iff.rfl

@[simp]
theorem toRat_ofInt (z : ℤ) : (ofInt z).toRat = (z : ℚ) := by
  simp [toRat, ofInt]

@[simp]
theorem toRat_ofNat (n : ℕ) : (ofNat n).toRat = (n : ℚ) := by
  simp [toRat, ofNat]

@[simp]
theorem toRat_ofNatDiv (a b : ℕ) (hb : 0 < b) :
    (ofNatDiv a b hb).toRat = (a : ℚ) / (b : ℚ) := by
  simp [toRat, ofNatDiv]

@[simp]
theorem toRat_ofRat (q : ℚ) : (ofRat q).toRat = q :=
  Rat.num_div_den q

/-- `mkRed n d hd` is rationally equivalent to the raw fraction `⟨n, d, hd⟩`. -/
theorem mkRed_eqv (n : ℤ) (d : ℕ) (hd : 0 < d) : eqv (mkRed n d hd) ⟨n, d, hd⟩ := by
  unfold mkRed eqv
  dsimp only
  set g := Nat.gcd n.natAbs d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hgn : (g : ℤ) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
  have hgd : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hn : n / (g : ℤ) * (g : ℤ) = n := Int.ediv_mul_cancel hgn
  have hd' : ((d / g : ℕ) : ℤ) * (g : ℤ) = (d : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hgd
  apply Int.eq_of_mul_eq_mul_right (by omega : (g : ℤ) ≠ 0)
  calc n / (g : ℤ) * (d : ℤ) * (g : ℤ)
      = (n / (g : ℤ) * (g : ℤ)) * (d : ℤ) := by ring
    _ = n * (d : ℤ) := by rw [hn]
    _ = n * (((d / g : ℕ) : ℤ) * (g : ℤ)) := by rw [hd']
    _ = n * ((d / g : ℕ) : ℤ) * (g : ℤ) := by ring

/-- `mkRed` produces a fraction in lowest terms. -/
theorem mkRed_coprime (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (mkRed n d hd).num.natAbs.Coprime (mkRed n d hd).den := by
  unfold mkRed
  dsimp only
  have hgn : ((Nat.gcd n.natAbs d : ℕ) : ℤ) ∣ n :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left n.natAbs d)
  rw [Int.natAbs_ediv_of_dvd hgn, Int.natAbs_natCast]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right n.natAbs hd)

@[simp]
theorem toRat_mkRed (n : ℤ) (d : ℕ) (hd : 0 < d) :
    (mkRed n d hd).toRat = (n : ℚ) / (d : ℚ) :=
  (eqv_iff_toRat_eq (mkRed n d hd) ⟨n, d, hd⟩).mp (mkRed_eqv n d hd)

/-- `x.reduce` is rationally equivalent to `x`. -/
theorem reduce_eqv (x : RatQ) : eqv x.reduce x :=
  mkRed_eqv x.num x.den x.den_pos

@[simp]
theorem toRat_reduce (x : RatQ) : x.reduce.toRat = x.toRat :=
  toRat_mkRed x.num x.den x.den_pos

@[simp]
theorem toRat_zero : zero.toRat = 0 := by
  simp [zero]

@[simp]
theorem toRat_one : one.toRat = 1 := by
  simp [one]

@[simp]
theorem toRat_neg (x : RatQ) : (neg x).toRat = -x.toRat := by
  simp [toRat, neg, neg_div]

@[simp]
theorem toRat_add (x y : RatQ) : (add x y).toRat = x.toRat + y.toRat := by
  have hx := den_rat_ne_zero x
  have hy := den_rat_ne_zero y
  simp only [toRat, add]
  push_cast
  field_simp

@[simp]
theorem toRat_sub (x y : RatQ) : (sub x y).toRat = x.toRat - y.toRat := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem toRat_mul (x y : RatQ) : (mul x y).toRat = x.toRat * y.toRat := by
  simp only [toRat, mul]
  push_cast
  ring

@[simp]
theorem toRat_abs (x : RatQ) : (abs x).toRat = |x.toRat| := by
  simp only [toRat, abs, div_eq_mul_inv, _root_.abs_mul,
    abs_of_pos (inv_pos.mpr (den_rat_pos x)), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

@[simp]
theorem toRat_divNat (x : RatQ) (d : ℕ) (hd : 0 < d) :
    (divNat x d hd).toRat = x.toRat / (d : ℚ) := by
  have hx := den_rat_ne_zero x
  have hdq : (d : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp only [toRat, divNat]
  push_cast
  field_simp

@[simp]
theorem toRat_invPos (x : RatQ) (hx : 0 < x.num) : (invPos x hx).toRat = x.toRat⁻¹ := by
  have hto : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg (by omega)
  simp only [toRat, invPos, inv_div]
  rw [← Int.cast_natCast (R := ℚ), hto]
  simp

@[simp]
theorem toRat_pow (x : RatQ) (n : ℕ) : (pow x n).toRat = x.toRat ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, ih, pow_succ']

@[simp]
theorem toRat_finSum (n : ℕ) (f : Fin n → RatQ) :
    (finSum n f).toRat = ∑ i : Fin n, (f i).toRat := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp [finSum, Fin.sum_univ_castSucc, ih]

@[simp]
theorem toRat_listSum {α : Type*} (f : α → RatQ) (L : List α) :
    (listSum f L).toRat = (L.map (fun a => (f a).toRat)).sum := by
  induction L with
  | nil => simp [listSum]
  | cons a rest ih => simp [listSum, ih]

/-! ### Equivalence, order, and sign characterization -/

/-- Reflexivity of `RatQ.eqv`. -/
theorem eqv_refl (x : RatQ) : eqv x x := rfl

/-- Symmetry of `RatQ.eqv`. -/
theorem eqv_symm {x y : RatQ} (h : eqv x y) : eqv y x := h.symm

/-- Transitivity of `RatQ.eqv`. -/
theorem eqv_trans {x y z : RatQ} (h1 : eqv x y) (h2 : eqv y z) : eqv x z := by
  rw [eqv_iff_toRat_eq] at h1 h2 ⊢; exact h1.trans h2

/-- Reflexivity of `RatQ.le`. -/
theorem le_refl (x : RatQ) : le x x := Int.le_refl _

/-- Transitivity of `RatQ.le`. -/
theorem le_trans {x y z : RatQ} (h1 : le x y) (h2 : le y z) : le x z := by
  rw [le_iff_toRat_le] at h1 h2 ⊢; exact h1.trans h2

/-- Antisymmetry of `RatQ.le` up to `RatQ.eqv`. -/
theorem le_antisymm_eqv {x y : RatQ} (h1 : le x y) (h2 : le y x) : eqv x y :=
  Int.le_antisymm h1 h2

/-- Totality of `RatQ.le`. -/
theorem le_total (x y : RatQ) : le x y ∨ le y x := Int.le_total _ _

/-- Transitivity of `lt` followed by `le`. -/
theorem lt_of_lt_of_le {x y z : RatQ} (h1 : lt x y) (h2 : le y z) : lt x z := by
  rw [lt_iff_toRat_lt] at h1 ⊢; rw [le_iff_toRat_le] at h2; exact _root_.lt_of_lt_of_le h1 h2

/-- Transitivity of `le` followed by `lt`. -/
theorem lt_of_le_of_lt {x y z : RatQ} (h1 : le x y) (h2 : lt y z) : lt x z := by
  rw [le_iff_toRat_le] at h1; rw [lt_iff_toRat_lt] at h2 ⊢; exact _root_.lt_of_le_of_lt h1 h2

/-- `lt` implies `le`. -/
theorem le_of_lt {x y : RatQ} (h : lt x y) : le x y := Int.le_of_lt h

/-- `eqv` implies `le`. -/
theorem le_of_eqv {x y : RatQ} (h : eqv x y) : le x y := Int.le_of_eq h

/-- `0 ≤ x` iff `0 ≤ x.num`. -/
theorem nonneg_iff (x : RatQ) : le zero x ↔ 0 ≤ x.num := by
  simp [le, zero, ofInt]

/-- `0 < x` iff `0 < x.num`. -/
theorem pos_iff (x : RatQ) : lt zero x ↔ 0 < x.num := by
  simp [lt, zero, ofInt]

/-- `x ≈ 0` iff `x.num = 0`. -/
theorem eqv_zero_iff (x : RatQ) : eqv x zero ↔ x.num = 0 := by
  simp [eqv, zero, ofInt]

/-- `0 ≤ 1` in `RatQ`. -/
theorem zero_le_one : le zero one := by
  simp [le, zero, one, ofInt]

/-- Every embedded natural number is non-negative. -/
theorem ofNat_nonneg (n : ℕ) : le zero (ofNat n) := by
  simp [le, zero, ofNat, ofInt]

/-- Every natural fraction `a / b` is non-negative. -/
theorem ofNatDiv_nonneg (a b : ℕ) (hb : 0 < b) : le zero (ofNatDiv a b hb) := by
  simp [le, zero, ofNatDiv, ofInt]

/-- `ofNat` reflects and preserves `≤`. -/
theorem ofNat_le_iff (a b : ℕ) : le (ofNat a) (ofNat b) ↔ a ≤ b := by
  simp [le, ofNat]

/-- `ofNat` preserves addition. -/
theorem ofNat_add (a b : ℕ) : eqv (ofNat (a + b)) (add (ofNat a) (ofNat b)) := by
  simp [eqv_iff_toRat_eq]

/-- `ofNat` preserves multiplication. -/
theorem ofNat_mul (a b : ℕ) : eqv (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  simp [eqv_iff_toRat_eq]

/-! ### Ring laws and congruences modulo `eqv` -/

/-- Commutativity of `add`. -/
theorem add_comm (x y : RatQ) : eqv (add x y) (add y x) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.add_comm]

/-- Associativity of `add`. -/
theorem add_assoc (x y z : RatQ) : eqv (add (add x y) z) (add x (add y z)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.add_assoc]

/-- Right additive identity. -/
theorem add_zero (x : RatQ) : eqv (add x zero) x := by
  rw [eqv_iff_toRat_eq]; simp

/-- Left additive identity. -/
theorem zero_add (x : RatQ) : eqv (add zero x) x := by
  rw [eqv_iff_toRat_eq]; simp

/-- Right additive inverse. -/
theorem add_neg_self (x : RatQ) : eqv (add x (neg x)) zero := by
  rw [eqv_iff_toRat_eq]; simp

/-- Self-subtraction is zero. -/
theorem sub_self (x : RatQ) : eqv (sub x x) zero := by
  rw [eqv_iff_toRat_eq]; simp

/-- Commutativity of `mul`. -/
theorem mul_comm (x y : RatQ) : eqv (mul x y) (mul y x) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.mul_comm]

/-- Associativity of `mul`. -/
theorem mul_assoc (x y z : RatQ) : eqv (mul (mul x y) z) (mul x (mul y z)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.mul_assoc]

/-- Right multiplicative identity. -/
theorem mul_one (x : RatQ) : eqv (mul x one) x := by
  rw [eqv_iff_toRat_eq]; simp

/-- Left multiplicative identity. -/
theorem one_mul (x : RatQ) : eqv (mul one x) x := by
  rw [eqv_iff_toRat_eq]; simp

/-- Right multiplicative zero. -/
theorem mul_zero (x : RatQ) : eqv (mul x zero) zero := by
  rw [eqv_iff_toRat_eq]; simp

/-- Left multiplicative zero. -/
theorem zero_mul (x : RatQ) : eqv (mul zero x) zero := by
  rw [eqv_iff_toRat_eq]; simp

/-- Left distributivity of `mul` over `add`. -/
theorem mul_add (x y z : RatQ) : eqv (mul x (add y z)) (add (mul x y) (mul x z)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.mul_add]

/-- Right distributivity of `mul` over `add`. -/
theorem add_mul (x y z : RatQ) : eqv (mul (add x y) z) (add (mul x z) (mul y z)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.add_mul]

/-- `add` respects `eqv`. -/
theorem add_congr {x1 x2 y1 y2 : RatQ} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (add x1 y1) (add x2 y2) := by
  rw [eqv_iff_toRat_eq] at hx hy ⊢; simp [hx, hy]

/-- `sub` respects `eqv`. -/
theorem sub_congr {x1 x2 y1 y2 : RatQ} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (sub x1 y1) (sub x2 y2) := by
  rw [eqv_iff_toRat_eq] at hx hy ⊢; simp [hx, hy]

/-- `mul` respects `eqv`. -/
theorem mul_congr {x1 x2 y1 y2 : RatQ} (hx : eqv x1 x2) (hy : eqv y1 y2) :
    eqv (mul x1 y1) (mul x2 y2) := by
  rw [eqv_iff_toRat_eq] at hx hy ⊢; simp [hx, hy]

/-- `neg` respects `eqv`. -/
theorem neg_congr {x y : RatQ} (h : eqv x y) : eqv (neg x) (neg y) := by
  rw [eqv_iff_toRat_eq] at h ⊢; simp [h]

/-- `abs` respects `eqv`. -/
theorem abs_congr {x y : RatQ} (h : eqv x y) : eqv (abs x) (abs y) := by
  rw [eqv_iff_toRat_eq] at h ⊢; simp [h]

/-- `divNat` respects `eqv`. -/
theorem divNat_congr {x y : RatQ} (h : eqv x y) (d : ℕ) (hd : 0 < d) :
    eqv (divNat x d hd) (divNat y d hd) := by
  rw [eqv_iff_toRat_eq] at h ⊢; simp [h]

/-- `pow` respects `eqv`. -/
theorem pow_congr {x y : RatQ} (h : eqv x y) (n : ℕ) : eqv (pow x n) (pow y n) := by
  rw [eqv_iff_toRat_eq] at h ⊢; simp [h]

/-- Left inverse `invPos x * x ≈ 1`. -/
theorem invPos_mul (x : RatQ) (hx : 0 < x.num) : eqv (mul (invPos x hx) x) one := by
  rw [eqv_iff_toRat_eq]
  have hx0 : x.toRat ≠ 0 := by
    rw [toRat]; exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (den_rat_ne_zero x)
  simp [inv_mul_cancel₀ hx0]

/-- Right inverse `x * invPos x ≈ 1`. -/
theorem mul_invPos (x : RatQ) (hx : 0 < x.num) : eqv (mul x (invPos x hx)) one :=
  eqv_trans (mul_comm x (invPos x hx)) (invPos_mul x hx)

/-- Reciprocal of a strictly positive rational is strictly positive. -/
theorem invPos_pos (x : RatQ) (hx : 0 < x.num) : lt zero (invPos x hx) := by
  rw [pos_iff]; exact den_int_pos x

/-- `(x / d) * d ≈ x` for `0 < d`. -/
theorem divNat_mul_ofNat (x : RatQ) (d : ℕ) (hd : 0 < d) :
    eqv (mul (divNat x d hd) (ofNat d)) x := by
  rw [eqv_iff_toRat_eq]
  have hdq : (d : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp [div_mul_cancel₀ _ hdq]

/-- `(d * x) / d ≈ x` for `0 < d`. -/
theorem divNat_ofNat_mul (x : RatQ) (d : ℕ) (hd : 0 < d) :
    eqv (divNat (mul (ofNat d) x) d hd) x := by
  rw [eqv_iff_toRat_eq]
  have hdq : (d : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  simp [mul_div_cancel_left₀ _ hdq]

/-- `divNat x d hd` equals multiplication by `1 / d`. -/
theorem divNat_eqv_mul (x : RatQ) (d : ℕ) (hd : 0 < d) :
    eqv (divNat x d hd) (mul x (ofNatDiv 1 d hd)) := by
  rw [eqv_iff_toRat_eq]; simp [div_eq_mul_inv]

/-- `divNat` distributes over `add`. -/
theorem divNat_add (x y : RatQ) (d : ℕ) (hd : 0 < d) :
    eqv (divNat (add x y) d hd) (add (divNat x d hd) (divNat y d hd)) := by
  rw [eqv_iff_toRat_eq]; simp [add_div]

/-- `(x * y) ^ n ≈ x ^ n * y ^ n`. -/
theorem mul_pow (x y : RatQ) (n : ℕ) : eqv (pow (mul x y) n) (mul (pow x n) (pow y n)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.mul_pow]

/-- `(ofNat a) ^ n ≈ ofNat (a ^ n)`. -/
theorem pow_ofNat (a n : ℕ) : eqv (pow (ofNat a) n) (ofNat (a ^ n)) := by
  rw [eqv_iff_toRat_eq]; simp

/-- `(a / b) ^ n ≈ a ^ n / b ^ n`. -/
theorem pow_ofNatDiv (a b : ℕ) (hb : 0 < b) (n : ℕ) :
    eqv (pow (ofNatDiv a b hb) n) (ofNatDiv (a ^ n) (b ^ n) (Nat.pow_pos hb)) := by
  rw [eqv_iff_toRat_eq]; simp [div_pow]

/-- Common-denominator addition simplification. -/
theorem add_same_den (a b : ℤ) (d : ℕ) (hd : 0 < d) :
    eqv (add ⟨a, d, hd⟩ ⟨b, d, hd⟩) ⟨a + b, d, hd⟩ := by
  rw [eqv_iff_toRat_eq, toRat_add]; simp [toRat, add_div]

/-- Common-denominator subtraction simplification. -/
theorem sub_same_den (a b : ℤ) (d : ℕ) (hd : 0 < d) :
    eqv (sub ⟨a, d, hd⟩ ⟨b, d, hd⟩) ⟨a - b, d, hd⟩ := by
  rw [eqv_iff_toRat_eq, toRat_sub]; simp [toRat, sub_div]

/-! ### Order and absolute value laws -/

/-- `add` preserves `le`. -/
theorem add_le_add {x1 x2 y1 y2 : RatQ} (hx : le x1 x2) (hy : le y1 y2) :
    le (add x1 y1) (add x2 y2) := by
  rw [le_iff_toRat_le] at hx hy ⊢; simp; linarith

/-- Sum of non-negative rationals is non-negative. -/
theorem add_nonneg {x y : RatQ} (hx : le zero x) (hy : le zero y) : le zero (add x y) := by
  rw [le_iff_toRat_le] at hx hy ⊢; simp at hx hy ⊢; linarith

/-- Sum of two non-negative rationals is zero iff both are zero. -/
theorem add_eqv_zero_iff {x y : RatQ} (hx : le zero x) (hy : le zero y) :
    eqv (add x y) zero ↔ eqv x zero ∧ eqv y zero := by
  rw [le_iff_toRat_le] at hx hy
  simp only [eqv_iff_toRat_eq, toRat_add, toRat_zero] at hx hy ⊢
  exact add_eq_zero_iff_of_nonneg_left hx hy

/-- `0 ≤ x - y` iff `y ≤ x`. -/
theorem sub_nonneg_iff {x y : RatQ} : le zero (sub x y) ↔ le y x := by
  simp [le_iff_toRat_le]

/-- `x - y ≤ z` iff `x ≤ y + z`. -/
theorem sub_le_iff {x y z : RatQ} : le (sub x y) z ↔ le x (add y z) := by
  rw [le_iff_toRat_le, le_iff_toRat_le, toRat_sub, toRat_add, _root_.sub_le_iff_le_add']

/-- `x ≤ y - z` iff `x + z ≤ y`. -/
theorem le_sub_iff {x y z : RatQ} : le x (sub y z) ↔ le (add x z) y := by
  simp [le_iff_toRat_le, le_sub_iff_add_le]

/-- Left multiplication by a non-negative rational preserves `le`. -/
theorem mul_le_mul_of_nonneg_left {a b c : RatQ} (hab : le a b) (hc : le zero c) :
    le (mul c a) (mul c b) := by
  rw [le_iff_toRat_le] at hab hc ⊢
  simp only [toRat_zero, toRat_mul] at hc ⊢
  exact _root_.mul_le_mul_of_nonneg_left hab hc

/-- Right multiplication by a non-negative rational preserves `le`. -/
theorem mul_le_mul_of_nonneg_right {a b c : RatQ} (hab : le a b) (hc : le zero c) :
    le (mul a c) (mul b c) := by
  rw [le_iff_toRat_le] at hab hc ⊢
  simp only [toRat_zero, toRat_mul] at hc ⊢
  exact _root_.mul_le_mul_of_nonneg_right hab hc

/-- Product of non-negative inequalities `a ≤ b` and `0 ≤ c ≤ d` with `0 ≤ b`. -/
theorem mul_le_mul {a b c d : RatQ}
    (hab : le a b) (hcd : le c d) (hc : le zero c) (hb : le zero b) :
    le (mul a c) (mul b d) := by
  rw [le_iff_toRat_le] at hab hcd hc hb ⊢
  simp only [toRat_zero, toRat_mul] at hc hb ⊢
  exact _root_.mul_le_mul hab hcd hc hb

/-- Left multiplication by a strictly positive rational preserves `lt`. -/
theorem mul_lt_mul_of_pos_left {a b c : RatQ} (hab : lt a b) (hc : lt zero c) :
    lt (mul c a) (mul c b) := by
  rw [lt_iff_toRat_lt] at hab hc ⊢
  simp only [toRat_zero, toRat_mul] at hc ⊢
  exact _root_.mul_lt_mul_of_pos_left hab hc

/-- Canceling a strictly positive left factor from `RatQ.le`. -/
theorem le_of_mul_le_mul_left {a b c : RatQ} (h : le (mul c a) (mul c b)) (hc : lt zero c) :
    le a b := by
  rw [le_iff_toRat_le] at h ⊢
  rw [lt_iff_toRat_lt] at hc
  simp only [toRat_zero, toRat_mul] at h hc
  exact _root_.le_of_mul_le_mul_left h hc

/-- Product of non-negative rationals is non-negative. -/
theorem mul_nonneg {x y : RatQ} (hx : le zero x) (hy : le zero y) : le zero (mul x y) := by
  rw [le_iff_toRat_le] at hx hy ⊢
  simp only [toRat_zero, toRat_mul] at hx hy ⊢
  exact _root_.mul_nonneg hx hy

/-- Square of any rational is non-negative. -/
theorem sq_nonneg (x : RatQ) : le zero (mul x x) := by
  rw [le_iff_toRat_le]; simp [mul_self_nonneg]

/-- Monotonicity of `divNat`. -/
theorem divNat_le_divNat {x y : RatQ} (h : le x y) (d : ℕ) (hd : 0 < d) :
    le (divNat x d hd) (divNat y d hd) := by
  rw [le_iff_toRat_le] at h ⊢
  simp only [toRat_divNat]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg d)

/-- Non-negative rational raised to any power is non-negative. -/
theorem pow_nonneg {x : RatQ} (hx : le zero x) (n : ℕ) : le zero (pow x n) := by
  rw [le_iff_toRat_le] at hx ⊢
  simp only [toRat_zero, toRat_pow] at hx ⊢
  exact _root_.pow_nonneg hx n

/-- Strictly positive rational raised to any power is strictly positive. -/
theorem pow_pos {x : RatQ} (hx : lt zero x) (n : ℕ) : lt zero (pow x n) := by
  rw [lt_iff_toRat_lt] at hx ⊢
  simp only [toRat_zero, toRat_pow] at hx ⊢
  exact _root_.pow_pos hx n

/-- Monotonicity of `pow` for non-negative rationals. -/
theorem pow_le_pow {x y : RatQ} (hx : le zero x) (hxy : le x y) (n : ℕ) :
    le (pow x n) (pow y n) := by
  rw [le_iff_toRat_le] at hx hxy ⊢
  simp only [toRat_zero, toRat_pow] at hx ⊢
  exact pow_le_pow_left₀ hx hxy n

/-- `abs x` is non-negative. -/
theorem abs_nonneg (x : RatQ) : le zero (abs x) := by
  rw [le_iff_toRat_le]; simp

/-- `x ≤ |x|`. -/
theorem le_abs (x : RatQ) : le x (abs x) := by
  rw [le_iff_toRat_le]; simp [_root_.le_abs_self]

/-- `-x ≤ |x|`. -/
theorem neg_le_abs (x : RatQ) : le (neg x) (abs x) := by
  rw [le_iff_toRat_le]; simp [_root_.neg_le_abs]

/-- Triangle inequality `|x + y| ≤ |x| + |y|`. -/
theorem abs_add_le (x y : RatQ) : le (abs (add x y)) (add (abs x) (abs y)) := by
  rw [le_iff_toRat_le]; simp [_root_.abs_add_le]

/-- Multiplicativity of absolute value `|x * y| ≈ |x| * |y|`. -/
theorem abs_mul (x y : RatQ) : eqv (abs (mul x y)) (mul (abs x) (abs y)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.abs_mul]

/-- `|-x| ≈ |x|`. -/
theorem abs_neg (x : RatQ) : eqv (abs (neg x)) (abs x) := by
  rw [eqv_iff_toRat_eq]; simp

/-- `|x - y| ≈ |y - x|`. -/
theorem abs_sub_comm (x y : RatQ) : eqv (abs (sub x y)) (abs (sub y x)) := by
  rw [eqv_iff_toRat_eq]; simp [_root_.abs_sub_comm]

/-- If `a * a ≤ b * b` and `0 ≤ b`, then `|a| ≤ b`. -/
theorem abs_le_of_sq_le_sq {a b : RatQ}
    (h : le (mul a a) (mul b b)) (hb : le zero b) : le (abs a) b := by
  rw [le_iff_toRat_le] at h hb ⊢
  simp only [toRat_mul, toRat_zero, toRat_abs] at h hb ⊢
  exact _root_.abs_le_of_sq_le_sq (by simpa only [sq] using h) hb

/-! ### Finite `Fin` and `List` summation laws -/

/-- Congruence of `finSum` under `eqv`. -/
theorem finSum_congr {n : ℕ} {f g : Fin n → RatQ} (h : ∀ i, eqv (f i) (g i)) :
    eqv (finSum n f) (finSum n g) := by
  rw [eqv_iff_toRat_eq]; simp only [toRat_finSum]
  exact Finset.sum_congr rfl fun i _ => (eqv_iff_toRat_eq _ _).mp (h i)

/-- Pointwise monotonicity of `finSum` under `le`. -/
theorem finSum_le_finSum {n : ℕ} {f g : Fin n → RatQ} (h : ∀ i, le (f i) (g i)) :
    le (finSum n f) (finSum n g) := by
  rw [le_iff_toRat_le]; simp only [toRat_finSum]
  exact Finset.sum_le_sum fun i _ => (le_iff_toRat_le _ _).mp (h i)

/-- Non-negativity of `finSum`. -/
theorem finSum_nonneg {n : ℕ} {f : Fin n → RatQ} (h : ∀ i, le zero (f i)) :
    le zero (finSum n f) := by
  rw [le_iff_toRat_le]; simp only [toRat_zero, toRat_finSum]
  exact Finset.sum_nonneg fun i _ => by simpa [le_iff_toRat_le] using h i

/-- Additivity of `finSum`. -/
theorem finSum_add (n : ℕ) (f g : Fin n → RatQ) :
    eqv (finSum n (fun i => add (f i) (g i))) (add (finSum n f) (finSum n g)) := by
  rw [eqv_iff_toRat_eq]; simp [Finset.sum_add_distrib]

/-- Subtraction in `finSum`. -/
theorem finSum_sub (n : ℕ) (f g : Fin n → RatQ) :
    eqv (finSum n (fun i => sub (f i) (g i))) (sub (finSum n f) (finSum n g)) := by
  rw [eqv_iff_toRat_eq]; simp [Finset.sum_sub_distrib]

/-- Left scaling of `finSum`. -/
theorem finSum_mul_left (n : ℕ) (c : RatQ) (f : Fin n → RatQ) :
    eqv (finSum n (fun i => mul c (f i))) (mul c (finSum n f)) := by
  rw [eqv_iff_toRat_eq]; simp [Finset.mul_sum]

/-- Constant `finSum`. -/
theorem finSum_const (n : ℕ) (c : RatQ) :
    eqv (finSum n (fun _ => c)) (mul (ofNat n) c) := by
  rw [eqv_iff_toRat_eq]; simp

/-- Dividing `finSum` by `d > 0` distributes inside the sum. -/
theorem finSum_divNat (n : ℕ) (d : ℕ) (hd : 0 < d) (f : Fin n → RatQ) :
    eqv (divNat (finSum n f) d hd) (finSum n (fun i => divNat (f i) d hd)) := by
  rw [eqv_iff_toRat_eq]; simp [div_eq_mul_inv, Finset.sum_mul]

/-- Triangle inequality for `finSum`. -/
theorem abs_finSum_le (n : ℕ) (f : Fin n → RatQ) :
    le (abs (finSum n f)) (finSum n (fun i => abs (f i))) := by
  rw [le_iff_toRat_le]; simp only [toRat_abs, toRat_finSum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- If a `finSum` of non-negative rationals is zero, every term is zero. -/
theorem finSum_eqv_zero_of_nonneg {n : ℕ} {f : Fin n → RatQ}
    (hnn : ∀ i, le zero (f i)) (h0 : eqv (finSum n f) zero) :
    ∀ i, eqv (f i) zero := by
  rw [eqv_iff_toRat_eq, toRat_finSum, toRat_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => by simpa [le_iff_toRat_le] using hnn i] at h0
  intro i
  simpa [eqv_iff_toRat_eq] using h0 i (Finset.mem_univ i)

/-- Algebraic Cauchy–Schwarz inequality for `finSum`: `(∑ f_i g_i)² ≤ (∑ f_i²)(∑ g_i²)`. -/
theorem finSum_cauchy_schwarz (n : ℕ) (f g : Fin n → RatQ) :
    le (mul (finSum n (fun i => mul (f i) (g i))) (finSum n (fun i => mul (f i) (g i))))
      (mul (finSum n (fun i => mul (f i) (f i))) (finSum n (fun i => mul (g i) (g i)))) := by
  rw [le_iff_toRat_le]
  simp only [toRat_mul, toRat_finSum, ← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (f i).toRat) (fun i => (g i).toRat)

/-- Fubini swap of two nested `finSum` sums. -/
theorem finSum_comm (m n : ℕ) (f : Fin m → Fin n → RatQ) :
    eqv (finSum m (fun i => finSum n (fun j => f i j)))
      (finSum n (fun j => finSum m (fun i => f i j))) := by
  rw [eqv_iff_toRat_eq]; simp only [toRat_finSum]; exact Finset.sum_comm

/-- Splitting `finSum (a + b)` into `finSum a + finSum b`. -/
theorem finSum_split (a b : ℕ) (f : Fin (a + b) → RatQ) :
    eqv (finSum (a + b) f)
      (add (finSum a (fun i => f ⟨i.val, by omega⟩))
        (finSum b (fun j => f ⟨a + j.val, by omega⟩))) := by
  rw [eqv_iff_toRat_eq]; simp only [toRat_finSum, toRat_add]
  simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using
    Fin.sum_univ_add (fun i : Fin (a + b) => (f i).toRat)

/-- Cast of `finSum` along a length equality `a = b`. -/
theorem finSum_cast {a b : ℕ} (h : a = b) (f : Fin a → RatQ) :
    finSum a f = finSum b (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

/-- Pointwise monotonicity of `listSum`. -/
theorem listSum_le_listSum {α : Type*} {f g : α → RatQ} (L : List α)
    (h : ∀ a ∈ L, le (f a) (g a)) : le (listSum f L) (listSum g L) := by
  induction L with
  | nil => exact le_refl _
  | cons a rest ih =>
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

/-- Congruence of `listSum` under `eqv`. -/
theorem listSum_congr {α : Type*} {f g : α → RatQ} (L : List α)
    (h : ∀ a ∈ L, eqv (f a) (g a)) : eqv (listSum f L) (listSum g L) :=
  le_antisymm_eqv
    (listSum_le_listSum L fun a ha => le_of_eqv (h a ha))
    (listSum_le_listSum L fun a ha => le_of_eqv (eqv_symm (h a ha)))

/-- Left scaling of `listSum`. -/
theorem listSum_mul_left {α : Type*} (c : RatQ) (f : α → RatQ) (L : List α) :
    eqv (listSum (fun a => mul c (f a)) L) (mul c (listSum f L)) := by
  induction L with
  | nil => exact eqv_symm (mul_zero c)
  | cons a rest ih => exact eqv_trans (add_congr (eqv_refl _) ih) (eqv_symm (mul_add c _ _))

/-- Additivity of `listSum`. -/
theorem listSum_add {α : Type*} (f g : α → RatQ) (L : List α) :
    eqv (listSum (fun a => add (f a) (g a)) L) (add (listSum f L) (listSum g L)) := by
  induction L with
  | nil => exact eqv_symm (add_zero zero)
  | cons a rest ih =>
    rw [eqv_iff_toRat_eq] at ih ⊢
    simp only [listSum, toRat_add] at ih ⊢
    linarith

/-- Triangle inequality for `listSum`. -/
theorem abs_listSum_le {α : Type*} (f : α → RatQ) (L : List α) :
    le (abs (listSum f L)) (listSum (fun a => abs (f a)) L) := by
  induction L with
  | nil => exact le_refl _
  | cons a rest ih => exact le_trans (abs_add_le _ _) (add_le_add (le_refl _) ih)

end RatQ

end Cslib
