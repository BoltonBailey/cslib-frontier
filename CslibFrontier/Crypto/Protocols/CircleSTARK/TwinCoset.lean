/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.CircleSTARK.CircleGroup
public import CslibFrontier.Crypto.Protocols.CircleSTARK.Mersenne31

/-!
# Twin-Coset and Standard-Position Domains on the Circle Group

This module formalizes twin-coset domains `D = Q · ⟨g⟩ ∪ Q⁻¹ · ⟨g⟩` of size `2 ^ (n + 1)` on the
unit circle `C(F)` together with standard-position cosets `Q · ⟨Q²⟩`, the `2`-to-`1` halving
hierarchy `halve` / `halveIter`, and concrete Mersenne-31 standard-position domains of every
power-of-two size `2 ^ (n + 1) ≤ 2 ^ 30` ([HabockLevitPapini2024], locator not verified).

## Structure of a Twin-Coset Domain

A `TwinCoset F n` stores a shift `Q = shift : CirclePoint F` and a subgroup generator
`g = gen : CirclePoint F` of exact order `2 ^ n` over a field `F` with `(2 : F) ≠ 0` satisfying
the disjointness invariant `∀ k : ℕ, Q ^ 2 ≠ g ^ k` (equivalently `Q² ∉ ⟨g⟩`). This single
invariant guarantees:

* `pointPos j = Q * g ^ j` and `pointNeg j = J (pointPos j)` (`j : Fin (2 ^ n)`) are pairwise
  distinct, so `point : Fin (2 ^ (n + 1)) → CirclePoint F` and `xCoord : Fin (2 ^ n) → F` are both
  injective.
* Every point on `D` has nonzero `y`-coordinate (`yCoord_ne_zero`, `point_y_ne_zero`).
* Whenever `n ≥ 1`, every point on `D` also has nonzero `x`-coordinate (`xCoord_ne_zero`),
  shifting by half the `x`-domain negates `x` (`xCoord_add_half`), and squaring `π` maps `D`
  `2`-to-`1` onto the halved twin-coset `D.halve : TwinCoset F (n - 1)` with
  `piX (D.xCoord j) = D.halve.xCoord (j % 2 ^ (n - 1))`.
* Every standard-position coset `Q · ⟨Q²⟩` (`orderOf Q = 2 ^ (n + 2)`) is canonically a twin-coset
  (`TwinCoset.standard`) with vanishing constant `cosetX = 0`.

## Main definitions

* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset`: twin-coset domain of size `2 ^ (n + 1)` on `C(F)`.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.pointPos`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.pointNeg`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.point`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.xCoord`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.yCoord`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.cosetX`: indexed points, coordinates, and top
  vanishing constant `(shift ^ (2 ^ n)).x`.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.halve`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.halveIter`: single-step and `t`-step squaring
  halving maps preserving the twin-coset invariant.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.standard`,
  `Cslib.Crypto.Protocols.CircleSTARK.m31StandardCoset`: general and concrete Mersenne-31
  standard-position twin-cosets.

## Main results

* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.xCoord_injective`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.point_injective`: injectivity of `x`-coordinates
  and full circle-domain evaluations.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.yCoord_ne_zero`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.xCoord_ne_zero`: nonvanishing of all `y` and
  (for `n ≥ 1`) `x` butterfly denominators.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.xCoord_add_half`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.piX_xCoord`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.piX_iterate_xCoord`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.piX_iterate_top_xCoord`: exact `2`-to-`1` folding
  and vanishing identities across the entire halving tower.
* `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.standard_cosetX`,
  `Cslib.Crypto.Protocols.CircleSTARK.TwinCoset.mem_range_standard_iff`: standard-position cosets
  satisfy `cosetX = 0` and cover `{Q ^ (2 * r + 1) | r < 2 ^ (n + 1)}` identically.

## References

* [U. Haböck, D. Levit, S. Papini, *Circle STARKs*][HabockLevitPapini2024] (IACR Cryptology
  ePrint Archive, Paper 2024/278, locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.CircleSTARK

/-- A twin-coset domain `D = shift · ⟨gen⟩ ∪ shift⁻¹ · ⟨gen⟩` of size `2 ^ (n + 1)` on the unit
circle `C(F)` ([HabockLevitPapini2024], locator not verified): `gen` has exact order `2 ^ n` and
`shift² ∉ ⟨gen⟩`. -/
structure TwinCoset (F : Type*) [Field F] (n : ℕ) where
  /-- Coset shift `Q ∈ C(F)`. -/
  shift : CirclePoint F
  /-- Subgroup generator `g ∈ C(F)` of exact order `2 ^ n`. -/
  gen : CirclePoint F
  /-- Non-characteristic-`2` condition `(2 : F) ≠ 0`. -/
  h2 : (2 : F) ≠ 0
  /-- Exact subgroup order `orderOf gen = 2 ^ n`. -/
  horder : orderOf gen = 2 ^ n
  /-- Twin-coset disjointness `shift² ∉ ⟨gen⟩`. -/
  hdisj : ∀ k : ℕ, shift ^ 2 ≠ gen ^ k

namespace TwinCoset

variable {F : Type*} [Field F]

section Basic

variable {n : ℕ} (D : TwinCoset F n)

/-- Positive coset branch `j ↦ Q * g ^ j` of size `2 ^ n`. -/
def pointPos (j : Fin (2 ^ n)) : CirclePoint F :=
  D.shift * D.gen ^ j.val

/-- Conjugate coset branch `j ↦ J (Q * g ^ j) = Q⁻¹ * g ^ (-j)` of size `2 ^ n`. -/
def pointNeg (j : Fin (2 ^ n)) : CirclePoint F :=
  CirclePoint.J (D.pointPos j)

/-- Full indexed twin-coset evaluation map `Fin (2 ^ (n + 1)) → CirclePoint F`: the first `2 ^ n`
indices enumerate `pointPos` and the second `2 ^ n` indices enumerate their `J`-conjugates
`pointNeg`. -/
def point (i : Fin (2 ^ (n + 1))) : CirclePoint F :=
  if h : i.val < 2 ^ n then
    D.pointPos ⟨i.val, h⟩
  else
    D.pointNeg ⟨i.val - 2 ^ n, by
      have hi := i.isLt
      have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
      omega⟩

/-- The `x`-coordinate map `j ↦ (Q * g ^ j).x` on the half-domain `Fin (2 ^ n)`. -/
def xCoord (j : Fin (2 ^ n)) : F :=
  (D.pointPos j).x

/-- The `y`-coordinate map `j ↦ (Q * g ^ j).y` on the half-domain `Fin (2 ^ n)`. -/
def yCoord (j : Fin (2 ^ n)) : F :=
  (D.pointPos j).y

/-- The constant `c_D = (shift ^ (2 ^ n)).x` characterizing the vanishing polynomial
`v_D(x) = π_x^[n](x) - c_D`. -/
def cosetX : F :=
  (D.shift ^ (2 ^ n)).x

@[simp, scoped grind =]
theorem point_pos_idx (j : Fin (2 ^ n)) :
    D.point ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ =
      D.pointPos j := by
  simp only [point, j.isLt, ↓reduceDIte, Fin.eta]

@[simp, scoped grind =]
theorem point_neg_idx (j : Fin (2 ^ n)) :
    D.point ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ =
      D.pointNeg j := by
  have hnot : ¬ j.val + 2 ^ n < 2 ^ n := by omega
  simp only [point, hnot, ↓reduceDIte, Nat.add_sub_cancel]

@[simp, scoped grind =]
theorem pointPos_x (j : Fin (2 ^ n)) : (D.pointPos j).x = D.xCoord j := rfl

@[simp, scoped grind =]
theorem pointPos_y (j : Fin (2 ^ n)) : (D.pointPos j).y = D.yCoord j := rfl

@[simp, scoped grind =]
theorem pointNeg_x (j : Fin (2 ^ n)) : (D.pointNeg j).x = D.xCoord j := rfl

@[simp, scoped grind =]
theorem pointNeg_y (j : Fin (2 ^ n)) : (D.pointNeg j).y = -D.yCoord j := rfl

@[simp, scoped grind =]
theorem point_x (i : Fin (2 ^ (n + 1))) :
    (D.point i).x = D.xCoord ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩ := by
  unfold point
  split_ifs with h
  · simp [Nat.mod_eq_of_lt h]
  · have hi := i.isLt
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    have hmod : i.val % 2 ^ n = i.val - 2 ^ n := by
      have heq : i.val = (i.val - 2 ^ n) + 2 ^ n := by omega
      conv_lhs => rw [heq]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [hmod]

/-- Helper: `D.gen ^ (2 ^ n) = 1`. -/
@[simp, scoped grind =]
theorem gen_pow_two_pow : D.gen ^ (2 ^ n) = 1 :=
  D.horder ▸ pow_orderOf_eq_one D.gen

/-- Helper: `(D.gen ^ k)⁻¹ = D.gen ^ ((2 ^ n - 1) * k)`. -/
private theorem gen_pow_inv_eq (k : ℕ) : (D.gen ^ k)⁻¹ = D.gen ^ ((2 ^ n - 1) * k) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_add]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hexp : k + (2 ^ n - 1) * k = 2 ^ n * k := by
    calc k + (2 ^ n - 1) * k = (1 + (2 ^ n - 1)) * k := by ring
      _ = 2 ^ n * k := by rw [Nat.add_sub_of_le h1]
  rw [hexp, pow_mul, D.gen_pow_two_pow, one_pow]

/-- `pointPos` is injective on `Fin (2 ^ n)`. -/
theorem pointPos_injective : Function.Injective D.pointPos := by
  intro i j h
  have hpow : D.gen ^ i.val = D.gen ^ j.val := mul_left_cancel h
  have hi : i.val < orderOf D.gen := by rw [D.horder]; exact i.isLt
  have hj : j.val < orderOf D.gen := by rw [D.horder]; exact j.isLt
  exact Fin.ext (pow_injOn_Iio_orderOf hi hj hpow)

/-- The positive and conjugate branches `pointPos` and `pointNeg` are completely disjoint. -/
theorem pointPos_ne_pointNeg (i j : Fin (2 ^ n)) : D.pointPos i ≠ D.pointNeg j := by
  intro h
  have h1 : D.pointPos i * D.pointPos j = 1 := by
    rw [h, pointNeg, CirclePoint.J_eq_inv, inv_mul_cancel]
  have hmul : D.shift ^ 2 * D.gen ^ (i.val + j.val) = 1 := by
    calc D.shift ^ 2 * D.gen ^ (i.val + j.val)
        = (D.shift * D.gen ^ i.val) * (D.shift * D.gen ^ j.val) := by
          rw [sq, pow_add]; ac_rfl
      _ = 1 := h1
  have hsq : D.shift ^ 2 = (D.gen ^ (i.val + j.val))⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [D.gen_pow_inv_eq] at hsq
  exact D.hdisj _ hsq

/-- **Injectivity of `x`-coordinates on the half-domain `Fin (2 ^ n)`.** -/
theorem xCoord_injective : Function.Injective D.xCoord := by
  intro i j h
  rcases (CirclePoint.x_eq_iff (D.pointPos i) (D.pointPos j)).mp h with hEq | hJ
  · exact D.pointPos_injective hEq.symm
  · exact absurd hJ (D.pointPos_ne_pointNeg j i)

/-- **Injectivity of the full twin-coset evaluation map `D.point`.** -/
theorem point_injective : Function.Injective D.point := by
  intro i j h
  unfold point at h
  split_ifs at h with hi hj hj
  · exact Fin.ext (by simpa using congrArg Fin.val (D.pointPos_injective h))
  · exact absurd h (D.pointPos_ne_pointNeg _ _)
  · exact absurd h.symm (D.pointPos_ne_pointNeg _ _)
  · have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := Nat.pow_succ'
    have hpos : D.pointPos ⟨i.val - 2 ^ n, by have := i.isLt; omega⟩ =
        D.pointPos ⟨j.val - 2 ^ n, by have := j.isLt; omega⟩ := by
      have := congrArg CirclePoint.J h
      simpa only [pointNeg, CirclePoint.J_J] using this
    have hsub : i.val - 2 ^ n = j.val - 2 ^ n := by
      simpa using congrArg Fin.val (D.pointPos_injective hpos)
    exact Fin.ext (by omega)

/-- Every `y`-coordinate on the half-domain is nonzero (`J` acts freely on `D`). -/
theorem yCoord_ne_zero (j : Fin (2 ^ n)) : D.yCoord j ≠ 0 := by
  intro hy
  have hfix : CirclePoint.J (D.pointPos j) = D.pointPos j :=
    (CirclePoint.J_eq_self_iff D.h2 _).mpr hy
  exact D.pointPos_ne_pointNeg j j hfix.symm

/-- Every point of `D` has nonzero `y`-coordinate. -/
theorem point_y_ne_zero (i : Fin (2 ^ (n + 1))) : (D.point i).y ≠ 0 := by
  unfold point
  split_ifs with h
  · exact D.yCoord_ne_zero ⟨i.val, h⟩
  · simpa only [pointNeg_y, neg_ne_zero] using D.yCoord_ne_zero _

end Basic

/-! ### Section 2: Halving Hierarchy (`halve` and `halveIter`) -/

section Halving

/-- **Single-step squaring halving `D ↦ π(D)`:** squaring `shift` and `gen` halves a twin-coset of
size `2 ^ (n + 2)` to a twin-coset of size `2 ^ (n + 1)`. -/
def halve {n : ℕ} (D : TwinCoset F (n + 1)) : TwinCoset F n where
  shift := D.shift ^ 2
  gen := D.gen ^ 2
  h2 := D.h2
  horder := by
    rw [orderOf_pow' _ (by decide : (2 : ℕ) ≠ 0), D.horder]
    have hdvd : 2 ∣ 2 ^ (n + 1) := dvd_pow_self 2 (Nat.succ_ne_zero n)
    rw [Nat.gcd_eq_right hdvd, pow_succ, Nat.mul_div_cancel _ (by omega : 0 < 2)]
  hdisj k hk := by
    have hpi : CirclePoint.pi (D.shift ^ 2) = CirclePoint.pi (D.gen ^ k) := by
      rw [CirclePoint.pi_eq_sq, CirclePoint.pi_eq_sq, hk, ← pow_mul, ← pow_mul, mul_comm]
    rcases (CirclePoint.pi_eq_iff D.h2 (D.shift ^ 2) (D.gen ^ k)).mp hpi with heq | hneg
    · exact D.hdisj k heq.symm
    · have hnegOne : CirclePoint.negOne = D.gen ^ (2 ^ n) :=
        (CirclePoint.pow_two_pow_pred_eq_negOne D.h2 (Nat.succ_pos n) D.horder).symm
      have hsq : D.shift ^ 2 = D.gen ^ (2 ^ n + k) := by
        have h1 : D.shift ^ 2 = CirclePoint.negOne * D.gen ^ k := by
          calc D.shift ^ 2 = CirclePoint.negOne * (CirclePoint.negOne * D.shift ^ 2) := by
                rw [← mul_assoc, CirclePoint.negOne_mul_negOne, one_mul]
            _ = CirclePoint.negOne * D.gen ^ k := by rw [← hneg]
        rw [h1, hnegOne, pow_add]
      exact D.hdisj (2 ^ n + k) hsq

/-- For `n + 1`, shifting an `x`-domain index by `2 ^ n` negates `xCoord`. -/
theorem xCoord_add_half {n : ℕ} (D : TwinCoset F (n + 1)) (j : Fin (2 ^ n)) :
    D.xCoord ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ =
      -(D.xCoord ⟨j.val, lt_of_lt_of_le j.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩) := by
  have hneg : D.gen ^ (2 ^ n) = CirclePoint.negOne :=
    CirclePoint.pow_two_pow_pred_eq_negOne D.h2 (Nat.succ_pos n) D.horder
  have hpt : D.pointPos ⟨j.val + 2 ^ n, by rw [Nat.pow_succ']; omega⟩ =
      CirclePoint.negOne * D.pointPos ⟨j.val, lt_of_lt_of_le j.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩ := by
    simp only [pointPos, pow_add, hneg]
    ac_rfl
  simpa only [xCoord, CirclePoint.negOne_mul_x] using congrArg CirclePoint.x hpt

/-- **Nonvanishing of `x`-coordinates** on every twin-coset of size `≥ 4` (`n + 1 ≥ 1`). -/
theorem xCoord_ne_zero {n : ℕ} (D : TwinCoset F (n + 1)) (i : Fin (2 ^ (n + 1))) :
    D.xCoord i ≠ 0 := by
  intro hx
  have hpi : CirclePoint.pi (D.pointPos i) = CirclePoint.negOne :=
    (CirclePoint.pi_eq_negOne_iff D.h2 _).mpr hx
  have hneg : D.gen ^ (2 ^ n) = CirclePoint.negOne :=
    CirclePoint.pow_two_pow_pred_eq_negOne D.h2 (Nat.succ_pos n) D.horder
  rw [pointPos, CirclePoint.pi_mul, CirclePoint.pi_eq_sq, CirclePoint.pi_eq_sq, ← pow_mul,
    ← hneg] at hpi
  have hsq : D.shift ^ 2 = D.gen ^ (2 ^ n + (2 ^ (n + 1) - 1) * (i.val * 2)) := by
    calc D.shift ^ 2 = (D.shift ^ 2 * D.gen ^ (i.val * 2)) * (D.gen ^ (i.val * 2))⁻¹ := by
          rw [mul_inv_cancel_right]
      _ = D.gen ^ (2 ^ n) * D.gen ^ ((2 ^ (n + 1) - 1) * (i.val * 2)) := by
          rw [hpi, D.gen_pow_inv_eq]
      _ = D.gen ^ (2 ^ n + (2 ^ (n + 1) - 1) * (i.val * 2)) :=
          (pow_add D.gen (2 ^ n) ((2 ^ (n + 1) - 1) * (i.val * 2))).symm
  exact D.hdisj _ hsq

/-- `π_x` maps the `x`-coordinate at index `i` of `D` to index `i % 2 ^ n` of `D.halve`. -/
theorem piX_xCoord {n : ℕ} (D : TwinCoset F (n + 1)) (i : Fin (2 ^ (n + 1))) :
    CirclePoint.piX (D.xCoord i) =
      D.halve.xCoord ⟨i.val % 2 ^ n, Nat.mod_lt i.val (Nat.two_pow_pos n)⟩ := by
  rw [xCoord, ← CirclePoint.pi_x, pointPos, CirclePoint.pi_mul, CirclePoint.pi_eq_sq,
    CirclePoint.pi_eq_sq]
  have hpow : (D.gen ^ i.val) ^ 2 = (D.gen ^ 2) ^ (i.val % 2 ^ n) := by
    rw [← pow_mul, mul_comm i.val 2, pow_mul]
    have hdiv : i.val = 2 ^ n * (i.val / 2 ^ n) + i.val % 2 ^ n := (Nat.div_add_mod i.val _).symm
    have hkill : (D.gen ^ 2) ^ (2 ^ n * (i.val / 2 ^ n)) = 1 := by
      rw [← pow_mul, ← mul_assoc, ← pow_succ', pow_mul, D.gen_pow_two_pow, one_pow]
    conv_lhs => rw [hdiv, pow_add, hkill, one_mul]
  rw [hpow]
  rfl

/-- `π_x` maps the first-half `x`-coordinate `j` of `D` directly to `D.halve.xCoord j`. -/
@[simp, scoped grind =]
theorem piX_xCoord_fst {n : ℕ} (D : TwinCoset F (n + 1)) (j : Fin (2 ^ n)) :
    CirclePoint.piX (D.xCoord ⟨j.val, lt_of_lt_of_le j.isLt
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩) = D.halve.xCoord j := by
  simpa only [Nat.mod_eq_of_lt j.isLt, Fin.eta] using
    D.piX_xCoord ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ n))⟩

/-- `halve` preserves the top vanishing constant `cosetX`. -/
@[simp, scoped grind =]
theorem halve_cosetX {n : ℕ} (D : TwinCoset F (n + 1)) : D.halve.cosetX = D.cosetX := by
  simp only [cosetX, halve, ← pow_mul, ← pow_succ']

/-- Disjointness invariant for `t`-fold iterated halving `D ↦ π^[t](D)`. -/
private theorem halveIter_hdisj :
    ∀ {t n : ℕ} (D : TwinCoset F n), t ≤ n →
      ∀ k : ℕ, (D.shift ^ (2 ^ t)) ^ 2 ≠ (D.gen ^ (2 ^ t)) ^ k
  | 0, _, D, _, k, hk => by
    simp only [pow_zero, pow_one] at hk
    exact D.hdisj k hk
  | t + 1, 0, _, ht, _, _ => by omega
  | t + 1, m + 1, D, ht, k, hk => by
    have htm : t ≤ m := by omega
    have hsh : (D.shift ^ (2 ^ (t + 1))) ^ 2 = (D.halve.shift ^ (2 ^ t)) ^ 2 := by
      dsimp only [halve]
      rw [← pow_mul, ← pow_mul, ← pow_mul, pow_succ', mul_assoc]
    have hgn : (D.gen ^ (2 ^ (t + 1))) ^ k = (D.halve.gen ^ (2 ^ t)) ^ k := by
      dsimp only [halve]
      rw [← pow_mul, ← pow_mul, ← pow_mul, pow_succ', mul_assoc]
    exact halveIter_hdisj D.halve htm k (hsh.symm.trans (hk.trans hgn))

/-- `t`-fold iterated halving `D ↦ π^[t](D)` defined directly via `2 ^ t`-th powers without
dependent index casts. -/
def halveIter {n : ℕ} (D : TwinCoset F n) (t : ℕ) (ht : t ≤ n) : TwinCoset F (n - t) where
  shift := D.shift ^ (2 ^ t)
  gen := D.gen ^ (2 ^ t)
  h2 := D.h2
  horder := by
    rw [orderOf_pow' _ (Nat.two_pow_pos t).ne', D.horder]
    have hdvd : 2 ^ t ∣ 2 ^ n := Nat.pow_dvd_pow 2 ht
    rw [Nat.gcd_eq_right hdvd, Nat.pow_div ht (by omega : 0 < 2)]
  hdisj := by exact halveIter_hdisj D ht

@[simp, scoped grind =]
theorem halveIter_zero_xCoord {n : ℕ} (D : TwinCoset F n) (j : Fin (2 ^ n)) :
    (D.halveIter 0 (Nat.zero_le n)).xCoord j = D.xCoord j := by
  simp only [halveIter, xCoord, pointPos, pow_zero, pow_one]

/-- Iterating `π_x` `t` times maps `D.xCoord i` onto `(D.halveIter t ht).xCoord (i % 2 ^ (n - t))`.
-/
theorem piX_iterate_xCoord {n : ℕ} (D : TwinCoset F n) (t : ℕ) (ht : t ≤ n)
    (i : Fin (2 ^ n)) :
    CirclePoint.piX^[t] (D.xCoord i) =
      (D.halveIter t ht).xCoord ⟨i.val % 2 ^ (n - t), Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  rw [xCoord, ← CirclePoint.pow_two_pow_x, pointPos, mul_pow]
  have hpow : (D.gen ^ i.val) ^ (2 ^ t) = (D.gen ^ (2 ^ t)) ^ (i.val % 2 ^ (n - t)) := by
    rw [← pow_mul, mul_comm i.val (2 ^ t), pow_mul]
    have hdiv : i.val = 2 ^ (n - t) * (i.val / 2 ^ (n - t)) + i.val % 2 ^ (n - t) :=
      (Nat.div_add_mod i.val _).symm
    have hkill : (D.gen ^ (2 ^ t)) ^ (2 ^ (n - t) * (i.val / 2 ^ (n - t))) = 1 := by
      rw [← pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_of_le ht, pow_mul, D.gen_pow_two_pow,
        one_pow]
    conv_lhs => rw [hdiv, pow_add, hkill, one_mul]
  rw [hpow]
  rfl

/-- **Top vanishing identity:** `π_x^[n]` equals `D.cosetX` on every `x`-coordinate of `D`. -/
theorem piX_iterate_top_xCoord {n : ℕ} (D : TwinCoset F n) (i : Fin (2 ^ n)) :
    CirclePoint.piX^[n] (D.xCoord i) = D.cosetX := by
  have h := D.piX_iterate_xCoord n le_rfl i
  simp only [Nat.sub_self, pow_zero, Nat.mod_one, halveIter, xCoord, pointPos, mul_one] at h
  exact h

/-- `halveIter` preserves `cosetX`. -/
@[simp, scoped grind =]
theorem halveIter_cosetX {n : ℕ} (D : TwinCoset F n) (t : ℕ) (ht : t ≤ n) :
    (D.halveIter t ht).cosetX = D.cosetX := by
  simp only [cosetX, halveIter, ← pow_mul, ← pow_add, Nat.add_sub_of_le ht]

end Halving

/-! ### Section 3: Standard-Position Cosets and Concrete Mersenne-31 Instantiation -/

section StandardCoset

/-- **Standard-position coset as a twin-coset:** given `Q ∈ C(F)` of exact order `2 ^ (n + 2)`
over a field with `(2 : F) ≠ 0`, `D = Q · ⟨Q⁴⟩ ∪ Q⁻¹ · ⟨Q⁴⟩ = Q · ⟨Q²⟩` is a twin-coset of size
`2 ^ (n + 1)` with vanishing constant `cosetX = 0` ([HabockLevitPapini2024], locator not verified).
-/
def standard {n : ℕ} (Q : CirclePoint F) (h2 : (2 : F) ≠ 0) (hQ : orderOf Q = 2 ^ (n + 2)) :
    TwinCoset F n where
  shift := Q
  gen := Q ^ 4
  h2 := h2
  horder := by
    rw [orderOf_pow' Q (by decide : (4 : ℕ) ≠ 0), hQ]
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    have hdvd : 4 ∣ 2 ^ (n + 2) := h4 ▸ Nat.pow_dvd_pow 2 (Nat.le_add_left 2 n)
    rw [Nat.gcd_eq_right hdvd, h4, Nat.pow_div (Nat.le_add_left 2 n) (by omega : 0 < 2),
      Nat.add_sub_cancel]
  hdisj k hk := by
    have hpow : Q ^ (4 * k) = Q ^ 2 := by rw [← pow_mul] at hk; exact hk.symm
    have h1 : Q ^ (4 * k + (2 ^ (n + 2) - 2)) = 1 := by
      have hge : 2 ≤ 2 ^ (n + 2) :=
        (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 n))
      rw [pow_add, hpow, ← pow_add, Nat.add_sub_of_le hge, ← hQ, pow_orderOf_eq_one]
    have hdvd : orderOf Q ∣ 4 * k + (2 ^ (n + 2) - 2) := orderOf_dvd_of_pow_eq_one h1
    rw [hQ] at hdvd
    have h4pow : 4 ∣ 2 ^ (n + 2) :=
      (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_dvd_pow 2 (Nat.le_add_left 2 n)
    have h4dvd : 4 ∣ 4 * k + (2 ^ (n + 2) - 2) := h4pow.trans hdvd
    omega

/-- Every standard-position coset has vanishing constant `cosetX = 0`. -/
@[simp, scoped grind =]
theorem standard_cosetX {n : ℕ} (Q : CirclePoint F) (h2 : (2 : F) ≠ 0)
    (hQ : orderOf Q = 2 ^ (n + 2)) :
    (standard Q h2 hQ).cosetX = 0 := by
  have hneg : Q ^ (2 ^ (n + 1)) = CirclePoint.negOne :=
    CirclePoint.pow_two_pow_pred_eq_negOne h2 (by omega) hQ
  have hpi : CirclePoint.pi (Q ^ (2 ^ n)) = CirclePoint.negOne := by
    rw [CirclePoint.pi_eq_sq, ← pow_mul, ← pow_succ, hneg]
  exact (CirclePoint.pi_eq_negOne_iff h2 _).mp hpi

/-- **Standard-position coset enumeration:** the image of `(standard Q h2 hQ).point` is precisely
the single coset `{Q ^ (2 * r + 1) | r < 2 ^ (n + 1)}`. -/
theorem mem_range_standard_iff {n : ℕ} (Q : CirclePoint F) (h2 : (2 : F) ≠ 0)
    (hQ : orderOf Q = 2 ^ (n + 2)) (P : CirclePoint F) :
    P ∈ Set.range (standard Q h2 hQ).point ↔
      ∃ r : Fin (2 ^ (n + 1)), P = Q ^ (2 * r.val + 1) := by
  have hQpow : Q ^ (2 ^ (n + 2)) = 1 := hQ ▸ pow_orderOf_eq_one Q
  have hpow2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have hinv_eq : ∀ j r : ℕ, 4 * j + 1 + (2 * r + 1) = 2 ^ (n + 2) →
      (Q * (Q ^ 4) ^ j)⁻¹ = Q ^ (2 * r + 1) := fun j r hsum => by
    refine inv_eq_of_mul_eq_one_right ?_
    have hmul : Q * (Q ^ 4) ^ j = Q ^ (4 * j + 1) := by
      rw [← pow_mul, mul_comm, ← pow_succ]
    rw [hmul, ← pow_add, hsum, hQpow]
  constructor
  · rintro ⟨i, rfl⟩
    unfold point
    split_ifs with hi
    · refine ⟨⟨2 * i.val, by omega⟩, ?_⟩
      simp only [standard, pointPos, ← pow_mul]
      rw [mul_comm, ← pow_succ, show 4 * i.val + 1 = 2 * (2 * i.val) + 1 by omega]
    · set j := i.val - 2 ^ n
      have hj : j < 2 ^ n := by have := i.isLt; omega
      refine ⟨⟨2 ^ (n + 1) - 1 - 2 * j, by omega⟩, ?_⟩
      simpa only [standard, pointNeg, pointPos, CirclePoint.J_eq_inv] using
        hinv_eq j (2 ^ (n + 1) - 1 - 2 * j) (by omega)
  · rintro ⟨r, rfl⟩
    by_cases hev : r.val % 2 = 0
    · have hlt : r.val / 2 < 2 ^ n := by have := r.isLt; omega
      refine ⟨⟨r.val / 2, by have := r.isLt; omega⟩, ?_⟩
      rw [point_pos_idx (standard Q h2 hQ) ⟨r.val / 2, hlt⟩]
      simp only [standard, pointPos, ← pow_mul]
      rw [mul_comm, ← pow_succ, show 4 * (r.val / 2) + 1 = 2 * r.val + 1 by omega]
    · set j := (2 ^ (n + 1) - 1 - r.val) / 2
      have hj : j < 2 ^ n := by have := r.isLt; omega
      refine ⟨⟨j + 2 ^ n, by omega⟩, ?_⟩
      rw [point_neg_idx (standard Q h2 hQ) ⟨j, hj⟩]
      simpa only [standard, pointNeg, pointPos, CirclePoint.J_eq_inv] using
        hinv_eq j r.val (by have := r.isLt; omega)

end StandardCoset

end TwinCoset

/-- Concrete Mersenne-31 standard-position twin-coset of size `2 ^ (n + 1)` for every `n ≤ 29`
(up to size `2 ^ 30`). -/
def m31StandardCoset (n : ℕ) (hn : n ≤ 29) : TwinCoset M31 n :=
  TwinCoset.standard (m31SubgroupGen (n + 2)) two_ne_zero_m31 (orderOf_m31SubgroupGen (by omega))

end Cslib.Crypto.Protocols.CircleSTARK
