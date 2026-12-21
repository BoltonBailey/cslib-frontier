/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Rat.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Complex boxes with rational corners, outward rounding and the interval matrix product

A `Cslib.ComplexBox` is a closed rectangle of complex numbers with rational corners:
`reLo ≤ Re z ≤ reHi` and `imLo ≤ Im z ≤ imHi` (`ComplexBox.Mem`). Boxes add by adding their
bounds, and multiply by the rectangular interval product: with `z = x + i y` and `w = u + i v`,
`Re (z w) = x u - y v` and `Im (z w) = x v + y u`, and each real product `x u` of intervals
`[a, b] · [c, d]` lies between the least and the greatest of the four corner products
`a c, a d, b c, b d` (`ComplexBox.mulLo`, `ComplexBox.mulHi`; the factors may have either sign).
Both operations are **sound** (`ComplexBox.Mem.add`, `ComplexBox.Mem.mul`), as are negation,
conjugation (`ComplexBox.conj`) and the hull of two boxes (`ComplexBox.hull`), which contains
the segment between any point of one and any point of the other (`ComplexBox.Mem.hull`). The
rectangular product is not the tightest enclosure of the product set (that set is not a
rectangle), and interval arithmetic forgets dependencies between boxes, so a composed enclosure
is in general wider than the range of the exact expression. `Mathlib`'s `NonemptyInterval`
multiplication assumes multiplication monotone in both arguments, so it does not give the
mixed-sign rule.

## Sound rounding over the rationals

Exact interval products of rationals grow the numerators and denominators of the bounds with
every product. `ComplexBox.outward p` rounds each bound outward, lower bounds down and upper bounds
up (`roundBelow`, `roundAbove`), to a multiple of the scale `2^(e - p)` (`scale`). For a nonzero
bound `q`, `e = ⌊log₂ |num q|⌋ - ⌊log₂ (den q)⌋` is within one of `log₂ |q|`, so about `p`
significant bits are kept; either rounding leaves `0` fixed. The scale is a heuristic: soundness
holds at every positive scale, so the rounded box contains the box (`ComplexBox.Mem.outward`).

`ComplexBox.normSqLo` and `ComplexBox.normSqHi` bound the squared modulus of the points of a box
(`ComplexBox.Mem.normSq_mem`). `Cslib.sqrtBelow` and `Cslib.sqrtAbove` turn rational bounds on a
squared modulus into rational bounds on the modulus, within `2⁻³⁹`, by the integer square root
(`Cslib.sqrtBelow_le`, `Cslib.le_sqrtAbove`).

## Matrices of boxes

With the box operations, `Matrix m n ComplexBox` has the matrix product of `Mathlib`, which is the
**interval matrix product**: entry `(i, k)` of `P * Q` is the box sum over `j` of the box
products `P i j * Q j k`. If every entry of `M` lies in the matching entry of `P`
(`ComplexBox.MemMatrix`), and likewise `N` in `Q`, then `M * N` lies in `P * Q`
(`ComplexBox.MemMatrix.mul`). `ComplexBox.chain p Ps` multiplies a list of square box matrices
from the right, rounding outward after each product; it encloses the product of every list of
matrices enclosed entry by entry (`ComplexBox.memMatrix_chain`).

## Main definitions

* `Cslib.ComplexBox`, `ComplexBox.Mem`, the instances `+`, `-` and `*`, `ComplexBox.conj`,
  `ComplexBox.hull`, `ComplexBox.outward`, `ComplexBox.normSqLo`, `ComplexBox.normSqHi`.
* `Cslib.sqrtBelow`, `Cslib.sqrtAbove`.
* `ComplexBox.MemMatrix`, `ComplexBox.chain`.

## Main results

* `ComplexBox.Mem.add`, `ComplexBox.Mem.mul`, `ComplexBox.Mem.neg`, `ComplexBox.Mem.conj`,
  `ComplexBox.Mem.hull`, `ComplexBox.Mem.outward`, `ComplexBox.Mem.normSq_mem`: soundness of
  the box operations, of the rounding and of the modulus bounds.
* `Cslib.sqrtBelow_le`, `Cslib.le_sqrtAbove`: rational bounds on square roots.
* `ComplexBox.MemMatrix.mul`, `ComplexBox.memMatrix_chain`: the interval matrix product.

The proofs do not follow a source.
-/

public section

open Complex Matrix

namespace Cslib

/-! ### Rational bounds on square roots -/

/-- A rational lower bound on `√q`, within `2⁻⁴⁰`: `⌊√⌊4⁴⁰ q⌋⌋ / 2⁴⁰`. -/
@[expose] def sqrtBelow (q : ℚ) : ℚ := (Nat.sqrt ⌊q * 4 ^ 40⌋₊ : ℚ) / 2 ^ 40

/-- A rational upper bound on `√q`, within `2⁻³⁹` for `q ≥ 0`: `(⌊√⌈4⁴⁰ q⌉⌋ + 1) / 2⁴⁰`. -/
@[expose] def sqrtAbove (q : ℚ) : ℚ := ((Nat.sqrt ⌈q * 4 ^ 40⌉₊ + 1 : ℕ) : ℚ) / 2 ^ 40

/-- `sqrtBelow q` is at most every real `x ≥ 0` with `q ≤ x²`; in particular
`sqrtBelow q ≤ √q`. -/
theorem sqrtBelow_le {q : ℚ} {x : ℝ} (hx : 0 ≤ x) (h : (q : ℝ) ≤ x ^ 2) :
    (sqrtBelow q : ℝ) ≤ x := by
  rcases lt_or_ge q 0 with hq | hq
  · have h4 : (0 : ℚ) < 4 ^ 40 := by positivity
    rw [sqrtBelow, Nat.floor_eq_zero.2 (by nlinarith)]
    simpa using hx
  set m := ⌊q * 4 ^ 40⌋₊
  have h1 : ((Nat.sqrt m : ℚ)) ^ 2 ≤ m := by exact_mod_cast Nat.sqrt_le' m
  have h2 : (m : ℚ) ≤ q * 4 ^ 40 := Nat.floor_le (by positivity)
  have hsq : sqrtBelow q ^ 2 ≤ q := by
    rw [sqrtBelow, div_pow, div_le_iff₀ (by positivity)]
    calc (Nat.sqrt m : ℚ) ^ 2 ≤ q * 4 ^ 40 := h1.trans h2
      _ = q * (2 ^ 40) ^ 2 := by norm_num
  have h0 : (0 : ℝ) ≤ sqrtBelow q := by rw [sqrtBelow]; positivity
  have : ((sqrtBelow q : ℝ)) ^ 2 ≤ x ^ 2 := by
    calc ((sqrtBelow q : ℝ)) ^ 2 = ((sqrtBelow q ^ 2 : ℚ) : ℝ) := by push_cast; ring
      _ ≤ q := by exact_mod_cast hsq
      _ ≤ x ^ 2 := h
  exact (pow_le_pow_iff_left₀ h0 hx two_ne_zero).1 this

/-- `sqrtAbove q` is at least every real `x` with `x² ≤ q`; in particular
`√q ≤ sqrtAbove q` for `q ≥ 0`. -/
theorem le_sqrtAbove {q : ℚ} {x : ℝ} (h : x ^ 2 ≤ q) : x ≤ sqrtAbove q := by
  set m := ⌈q * 4 ^ 40⌉₊
  have h1 : (m : ℚ) < ((Nat.sqrt m + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' m
  have h2 : q * 4 ^ 40 ≤ m := Nat.le_ceil _
  have hsq : q ≤ sqrtAbove q ^ 2 := by
    rw [sqrtAbove, div_pow, le_div_iff₀ (by positivity)]
    calc q * (2 ^ 40) ^ 2 = q * 4 ^ 40 := by norm_num
      _ ≤ _ := (h2.trans h1.le)
  have h0 : (0 : ℝ) ≤ sqrtAbove q := by rw [sqrtAbove]; positivity
  have : x ^ 2 ≤ ((sqrtAbove q : ℝ)) ^ 2 := by
    calc x ^ 2 ≤ q := h
      _ ≤ ((sqrtAbove q ^ 2 : ℚ) : ℝ) := by exact_mod_cast hsq
      _ = ((sqrtAbove q : ℝ)) ^ 2 := by push_cast; ring
  exact le_of_sq_le_sq this h0

/-- A **complex box**: the closed rectangle `[reLo, reHi] + i [imLo, imHi]` with rational
corners. -/
@[ext] structure ComplexBox where
  /-- The lower bound on the real part. -/
  reLo : ℚ
  /-- The upper bound on the real part. -/
  reHi : ℚ
  /-- The lower bound on the imaginary part. -/
  imLo : ℚ
  /-- The upper bound on the imaginary part. -/
  imHi : ℚ
  deriving DecidableEq, Repr

namespace ComplexBox

/-- `z` lies in the box `b`. -/
@[expose] def Mem (b : ComplexBox) (z : ℂ) : Prop :=
  (b.reLo : ℝ) ≤ z.re ∧ z.re ≤ b.reHi ∧ (b.imLo : ℝ) ≤ z.im ∧ z.im ≤ b.imHi

/-! ### Interval products of reals -/

/-- The least of the four corner products of `[a, b] · [c, d]`. -/
@[expose] def mulLo (a b c d : ℚ) : ℚ := min (min (a * c) (a * d)) (min (b * c) (b * d))

/-- The greatest of the four corner products of `[a, b] · [c, d]`. -/
@[expose] def mulHi (a b c d : ℚ) : ℚ := max (max (a * c) (a * d)) (max (b * c) (b * d))

private theorem min_le_mul_right {a b x t : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    min (a * t) (b * t) ≤ x * t := by
  rcases le_total 0 t with ht | ht
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

private theorem mul_le_max_right {a b x t : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    x * t ≤ max (a * t) (b * t) := by
  rcases le_total 0 t with ht | ht
  · exact (by nlinarith : x * t ≤ b * t).trans (le_max_right _ _)
  · exact (by nlinarith : x * t ≤ a * t).trans (le_max_left _ _)

/-- **The interval product is sound, from below.** -/
private theorem mulLo_le {a b c d : ℚ} {x y : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (hc : (c : ℝ) ≤ y)
    (hd : y ≤ d) : (mulLo a b c d : ℝ) ≤ x * y := by
  have h1 := min_le_mul_right (t := y) ha hb
  have h2 : min ((a : ℝ) * c) (a * d) ≤ a * y := by
    simpa only [mul_comm (a : ℝ)] using min_le_mul_right (t := (a : ℝ)) hc hd
  have h3 : min ((b : ℝ) * c) (b * d) ≤ b * y := by
    simpa only [mul_comm (b : ℝ)] using min_le_mul_right (t := (b : ℝ)) hc hd
  simp only [mulLo, Rat.cast_min, Rat.cast_mul]
  exact (min_le_min h2 h3).trans h1

/-- **The interval product is sound, from above.** -/
private theorem le_mulHi {a b c d : ℚ} {x y : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b) (hc : (c : ℝ) ≤ y)
    (hd : y ≤ d) : x * y ≤ mulHi a b c d := by
  have h1 := mul_le_max_right (t := y) ha hb
  have h2 : (a : ℝ) * y ≤ max ((a : ℝ) * c) (a * d) := by
    simpa only [mul_comm (a : ℝ)] using mul_le_max_right (t := (a : ℝ)) hc hd
  have h3 : (b : ℝ) * y ≤ max ((b : ℝ) * c) (b * d) := by
    simpa only [mul_comm (b : ℝ)] using mul_le_max_right (t := (b : ℝ)) hc hd
  simp only [mulHi, Rat.cast_max, Rat.cast_mul]
  exact h1.trans (max_le_max h2 h3)

/-! ### Box arithmetic -/

/-- The point box `{0}`. -/
instance : Zero ComplexBox := ⟨⟨0, 0, 0, 0⟩⟩

/-- The point box `{1}`. -/
instance : One ComplexBox := ⟨⟨1, 1, 0, 0⟩⟩

/-- The sum of boxes: the bounds add. -/
instance : Add ComplexBox :=
  ⟨fun p q => ⟨p.reLo + q.reLo, p.reHi + q.reHi, p.imLo + q.imLo, p.imHi + q.imHi⟩⟩

/-- The rectangular product of boxes: `Re (z w) = x u - y v` and `Im (z w) = x v + y u`, each
real product enclosed by `mulLo` and `mulHi`. -/
instance : Mul ComplexBox :=
  ⟨fun p q =>
    ⟨mulLo p.reLo p.reHi q.reLo q.reHi - mulHi p.imLo p.imHi q.imLo q.imHi,
      mulHi p.reLo p.reHi q.reLo q.reHi - mulLo p.imLo p.imHi q.imLo q.imHi,
      mulLo p.reLo p.reHi q.imLo q.imHi + mulLo p.imLo p.imHi q.reLo q.reHi,
      mulHi p.reLo p.reHi q.imLo q.imHi + mulHi p.imLo p.imHi q.reLo q.reHi⟩⟩

/-- Boxes under addition form a commutative monoid (the Minkowski sum of rectangles). -/
instance : AddCommMonoid ComplexBox where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  nsmul := nsmulRec

@[simp] private theorem zero_reLo : (0 : ComplexBox).reLo = 0 := rfl
@[simp] private theorem zero_reHi : (0 : ComplexBox).reHi = 0 := rfl
@[simp] private theorem zero_imLo : (0 : ComplexBox).imLo = 0 := rfl
@[simp] private theorem zero_imHi : (0 : ComplexBox).imHi = 0 := rfl
@[simp] private theorem one_reLo : (1 : ComplexBox).reLo = 1 := rfl
@[simp] private theorem one_reHi : (1 : ComplexBox).reHi = 1 := rfl
@[simp] private theorem one_imLo : (1 : ComplexBox).imLo = 0 := rfl
@[simp] private theorem one_imHi : (1 : ComplexBox).imHi = 0 := rfl

@[simp] private theorem add_reLo (p q : ComplexBox) : (p + q).reLo = p.reLo + q.reLo := rfl
@[simp] private theorem add_reHi (p q : ComplexBox) : (p + q).reHi = p.reHi + q.reHi := rfl
@[simp] private theorem add_imLo (p q : ComplexBox) : (p + q).imLo = p.imLo + q.imLo := rfl
@[simp] private theorem add_imHi (p q : ComplexBox) : (p + q).imHi = p.imHi + q.imHi := rfl

private theorem mul_reLo (p q : ComplexBox) :
    (p * q).reLo = mulLo p.reLo p.reHi q.reLo q.reHi - mulHi p.imLo p.imHi q.imLo q.imHi := rfl
private theorem mul_reHi (p q : ComplexBox) :
    (p * q).reHi = mulHi p.reLo p.reHi q.reLo q.reHi - mulLo p.imLo p.imHi q.imLo q.imHi := rfl
private theorem mul_imLo (p q : ComplexBox) :
    (p * q).imLo = mulLo p.reLo p.reHi q.imLo q.imHi + mulLo p.imLo p.imHi q.reLo q.reHi := rfl
private theorem mul_imHi (p q : ComplexBox) :
    (p * q).imHi = mulHi p.reLo p.reHi q.imLo q.imHi + mulHi p.imLo p.imHi q.reLo q.reHi := rfl

/-- The point box `{0}` contains `0`. -/
theorem mem_zero : (0 : ComplexBox).Mem 0 := by simp [Mem]

/-- The point box `{1}` contains `1`. -/
theorem mem_one : (1 : ComplexBox).Mem 1 := by simp [Mem]

/-- **The box sum is sound.** -/
theorem Mem.add {p q : ComplexBox} {z w : ℂ} (hz : p.Mem z) (hw : q.Mem w) :
    (p + q).Mem (z + w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨k1, k2, k3, k4⟩ := hw
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [add_reLo, add_reHi, add_imLo, add_imHi, Rat.cast_add, add_re, add_im] <;>
    linarith

/-- **The box product is sound.** -/
theorem Mem.mul {p q : ComplexBox} {z w : ℂ} (hz : p.Mem z) (hw : q.Mem w) :
    (p * q).Mem (z * w) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨k1, k2, k3, k4⟩ := hw
  have a1 := mulLo_le h1 h2 k1 k2
  have a2 := le_mulHi h1 h2 k1 k2
  have b1 := mulLo_le h3 h4 k3 k4
  have b2 := le_mulHi h3 h4 k3 k4
  have c1 := mulLo_le h1 h2 k3 k4
  have c2 := le_mulHi h1 h2 k3 k4
  have d1 := mulLo_le h3 h4 k1 k2
  have d2 := le_mulHi h3 h4 k1 k2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mul_reLo, mul_reHi, mul_imLo, mul_imHi, Rat.cast_add, Rat.cast_sub, mul_re,
      mul_im] <;>
    linarith

/-- The negated box: the bounds swap and change sign. -/
instance : Neg ComplexBox := ⟨fun p => ⟨-p.reHi, -p.reLo, -p.imHi, -p.imLo⟩⟩

/-- The conjugate box: the imaginary bounds swap and change sign. -/
@[expose] def conj (p : ComplexBox) : ComplexBox := ⟨p.reLo, p.reHi, -p.imHi, -p.imLo⟩

/-- The **hull** of two boxes: the least box containing both. -/
@[expose] def hull (p q : ComplexBox) : ComplexBox :=
  ⟨min p.reLo q.reLo, max p.reHi q.reHi, min p.imLo q.imLo, max p.imHi q.imHi⟩

/-- **Negation is sound.** -/
theorem Mem.neg {p : ComplexBox} {z : ℂ} (hz : p.Mem z) : (-p).Mem (-z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Rat.cast_neg, neg_re, neg_im, show (-p).reLo = -p.reHi from rfl,
      show (-p).reHi = -p.reLo from rfl, show (-p).imLo = -p.imHi from rfl,
      show (-p).imHi = -p.imLo from rfl] <;>
    linarith

/-- **Conjugation is sound.** -/
theorem Mem.conj {p : ComplexBox} {z : ℂ} (hz : p.Mem z) : p.conj.Mem ((starRingEnd ℂ) z) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ComplexBox.conj, Rat.cast_neg, conj_re, conj_im] <;>
    linarith

private theorem mem_hull_aux {a b c d : ℚ} {x y t : ℝ} (ha : (a : ℝ) ≤ x) (hb : x ≤ b)
    (hc : (c : ℝ) ≤ y) (hd : y ≤ d) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ((min a c : ℚ) : ℝ) ≤ x + t * (y - x) ∧ x + t * (y - x) ≤ ((max b d : ℚ) : ℝ) := by
  rw [Rat.cast_min, Rat.cast_max]
  have e1 := (min_le_left (a : ℝ) c).trans ha
  have e2 := (min_le_right (a : ℝ) c).trans hc
  have e3 := hb.trans (le_max_left (b : ℝ) d)
  have e4 := hd.trans (le_max_right (b : ℝ) d)
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e1), mul_nonneg h0 (sub_nonneg.2 e2)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 e3), mul_nonneg h0 (sub_nonneg.2 e4)]

/-- **The hull contains the segment**: if `z` lies in `p` and `w` in `q`, then every point
`z + t (w - z)` with `t ∈ [0, 1]` lies in `p.hull q`. -/
theorem Mem.hull {p q : ComplexBox} {z w : ℂ} (hz : p.Mem z) (hw : q.Mem w) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (p.hull q).Mem (z + t * (w - z)) := by
  obtain ⟨h1', h2, h3, h4⟩ := hz
  obtain ⟨k1, k2, k3, k4⟩ := hw
  have hre := mem_hull_aux h1' h2 k1 k2 h0 h1
  have him := mem_hull_aux h3 h4 k3 k4 h0 h1
  simp only [ComplexBox.hull, Mem, add_re, add_im, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]
  exact ⟨hre.1, hre.2, him.1, him.2⟩

/-- **The sum of boxes over a finite set is sound.** -/
private theorem Mem.sum {ι : Type*} {s : Finset ι} {f : ι → ComplexBox} {g : ι → ℂ}
    (h : ∀ i ∈ s, (f i).Mem (g i)) : (∑ i ∈ s, f i).Mem (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-! ### Sound rounding -/

/-- The scale `2^(p - e)` for a bound `q`, with `e = ⌊log₂ |num q|⌋ - ⌊log₂ (den q)⌋`. For a
nonzero bound, `e` is within one of `log₂ |q|`, so rounding at this scale keeps about `p`
significant bits of `q`; either rounding leaves `0` fixed, at every scale. The choice affects only
the width of the rounded box, never its soundness. -/
@[expose] def scale (p : ℕ) (q : ℚ) : ℚ :=
  let k : ℤ := (p : ℤ) - ((Nat.log2 q.num.natAbs : ℤ) - Nat.log2 q.den)
  if 0 ≤ k then ((2 ^ k.toNat : ℕ) : ℚ) else 1 / ((2 ^ (-k).toNat : ℕ) : ℚ)

private theorem scale_pos (p : ℕ) (q : ℚ) : 0 < scale p q := by
  unfold scale
  dsimp only
  split
  · exact Nat.cast_pos.2 (Nat.pow_pos (by decide))
  · exact div_pos one_pos (Nat.cast_pos.2 (Nat.pow_pos (by decide)))

/-- `q` rounded down to about `p` significant bits. -/
@[expose] def roundBelow (p : ℕ) (q : ℚ) : ℚ := Rat.roundDown (scale p q) q

/-- `q` rounded up to about `p` significant bits. -/
@[expose] def roundAbove (p : ℕ) (q : ℚ) : ℚ := Rat.roundUp (scale p q) q

/-- **The box rounded outward** to about `p` significant bits: lower bounds down, upper bounds
up. -/
@[expose] def outward (p : ℕ) (b : ComplexBox) : ComplexBox :=
  ⟨roundBelow p b.reLo, roundAbove p b.reHi, roundBelow p b.imLo, roundAbove p b.imHi⟩

/-- **Outward rounding is sound**: the rounded box contains the box. -/
theorem Mem.outward {b : ComplexBox} {z : ℂ} (h : b.Mem z) (p : ℕ) : (b.outward p).Mem z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have lower (q : ℚ) : (roundBelow p q : ℝ) ≤ q :=
    Rat.cast_le.2 (Rat.roundDown_le (scale_pos p q) q)
  have upper (q : ℚ) : (q : ℝ) ≤ roundAbove p q :=
    Rat.cast_le.2 (Rat.le_roundUp (scale_pos p q) q)
  exact ⟨(lower _).trans h1, h2.trans (upper _), (lower _).trans h3, h4.trans (upper _)⟩

/-! ### The modulus on a box -/

/-- The distance of the interval `[lo, hi]` from `0`: `lo` if it is positive, `-hi` if that is
positive, `0` otherwise. -/
@[expose] def gap (lo hi : ℚ) : ℚ := max (max lo (-hi)) 0

/-- A lower bound on `‖z‖²` for `z` in the box: the squared distance of the box from `0`. -/
@[expose] def normSqLo (b : ComplexBox) : ℚ := gap b.reLo b.reHi ^ 2 + gap b.imLo b.imHi ^ 2

/-- An upper bound on `‖z‖²` for `z` in the box: the squared distance of the farthest corner. -/
@[expose] def normSqHi (b : ComplexBox) : ℚ :=
  max (b.reLo ^ 2) (b.reHi ^ 2) + max (b.imLo ^ 2) (b.imHi ^ 2)

private theorem gap_sq_le {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    (gap lo hi : ℝ) ^ 2 ≤ x ^ 2 := by
  have h0 : (0 : ℝ) ≤ gap lo hi := by simp [gap]
  have hle : (gap lo hi : ℝ) ≤ |x| := by
    simp only [gap, Rat.cast_max, Rat.cast_neg, Rat.cast_zero]
    refine max_le (max_le ?_ ?_) (abs_nonneg x)
    · exact h1.trans (le_abs_self x)
    · linarith [neg_abs_le x]
  rw [← sq_abs x]
  exact pow_le_pow_left₀ h0 hle 2

private theorem sq_le_max {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ hi) :
    x ^ 2 ≤ max ((lo : ℝ) ^ 2) ((hi : ℝ) ^ 2) := by
  rcases le_total 0 x with hx | hx
  · exact (pow_le_pow_left₀ hx h2 2).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith

/-- The squared modulus of every point of the box lies in `[normSqLo, normSqHi]`. -/
theorem Mem.normSq_mem {b : ComplexBox} {z : ℂ} (h : b.Mem z) :
    (b.normSqLo : ℝ) ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ b.normSqHi := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  constructor
  · simp only [normSqLo, Rat.cast_add, Rat.cast_pow]
    exact add_le_add (gap_sq_le h1 h2) (gap_sq_le h3 h4)
  · simp only [normSqHi, Rat.cast_add, Rat.cast_max, Rat.cast_pow]
    exact add_le_add (sq_le_max h1 h2) (sq_le_max h3 h4)

/-! ### Matrices of boxes -/

section Matrix

variable {l m n : Type*}

/-- Every entry of `M` lies in the matching entry of the box matrix `P`. -/
@[expose] def MemMatrix (P : Matrix m n ComplexBox) (M : Matrix m n ℂ) : Prop :=
  ∀ i j, (P i j).Mem (M i j)

/-- **The interval matrix product is sound**: if `M` lies in `P` and `N` in `Q`, then `M * N`
lies in `P * Q`. -/
theorem MemMatrix.mul [Fintype m] {P : Matrix l m ComplexBox} {Q : Matrix m n ComplexBox}
    {M : Matrix l m ℂ} {N : Matrix m n ℂ} (hM : MemMatrix P M) (hN : MemMatrix Q N) :
    MemMatrix (P * Q) (M * N) := fun i k => by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Mem.sum fun j _ => (hM i j).mul (hN j k)

/-- The identity matrix lies in the identity box matrix. -/
private theorem memMatrix_one [DecidableEq n] :
    MemMatrix (1 : Matrix n n ComplexBox) (1 : Matrix n n ℂ) :=
  fun i j => by
    by_cases h : i = j
    · subst h; simpa using mem_one
    · simpa [Matrix.one_apply_ne h] using mem_zero

/-- Rounding every entry outward keeps the enclosure. -/
private theorem MemMatrix.outward {P : Matrix m n ComplexBox} {M : Matrix m n ℂ} (h : MemMatrix P M)
    (p : ℕ) : MemMatrix (P.map (ComplexBox.outward p)) M :=
  fun i j => (h i j).outward p

/-- **The rounded chain product** of a list of square box matrices: their product, taken from
the right, each product rounded outward to about `p` significant bits; the identity for the empty
list. -/
@[expose] def chain [Fintype n] [DecidableEq n] (p : ℕ) :
    List (Matrix n n ComplexBox) → Matrix n n ComplexBox
  | [] => 1
  | P :: Ps => (P * chain p Ps).map (ComplexBox.outward p)

/-- **The rounded chain product is sound**: if each matrix of `Ms` lies in the matching box
matrix of `Ps`, then the product `Ms.prod` lies in `chain p Ps`. -/
theorem memMatrix_chain [Fintype n] [DecidableEq n] (p : ℕ) {Ps : List (Matrix n n ComplexBox)}
    {Ms : List (Matrix n n ℂ)} (h : List.Forall₂ MemMatrix Ps Ms) :
    MemMatrix (chain p Ps) Ms.prod := by
  induction h with
  | nil => exact memMatrix_one
  | cons hPM _ ih =>
    rw [List.prod_cons]
    exact (hPM.mul ih).outward p

end Matrix

end ComplexBox

end Cslib
