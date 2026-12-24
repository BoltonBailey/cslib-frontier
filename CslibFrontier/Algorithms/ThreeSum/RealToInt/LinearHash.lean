/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Almost-Additive Pairwise-Independent Linear Hashing

This module formalizes the prime-modulus almost-additive linear hash family used in
[FischerPolakSchmidt2026], §3.4 (Lemma 3.11, p. 19), following [Dietzfelbinger1996]:

For a universe bound `U : ℕ`, a target range `m : ℕ` (`1 ≤ m`), and a prime `p` satisfying
`4 * U < p` and `m ≤ p`, each seed `(a, b) : ZMod p × ZMod p` defines:
* `rawLinearHash p m (a, b) x := ((a * (x : ZMod p) + b).val * m) / p ∈ [0, m)`,
* `linearHash p m (a, b) x := (rawLinearHash p m (a, b) x : ℤ) - (rawLinearHash p m (a, b) 0 : ℤ)`.

The centered map `linearHash` takes values in `[-(m - 1), m - 1]` and simultaneously satisfies:
1. **Binary almost-additivity:**
   `linearHash x + linearHash y - linearHash (x + y) ∈ shiftSet2 m`,
   where `shiftSet2 m` is an explicit 9-element set independent of the seed `(a, b)`.
2. **Ternary almost-additivity:**
   `linearHash x + linearHash y + linearHash z - linearHash (x + y + z) ∈ shiftSet3 m`,
   where `shiftSet3 m` is an explicit 25-element symmetric set containing `0`, independent of
   `(a, b)`.
3. **Pairwise independence:** for distinct `x, y ∈ [-U, U]` and any `i, j < m`,
   `m ^ 2 * #{seed | rawLinearHash seed x = i ∧ rawLinearHash seed y = j} ≤ 4 * p ^ 2`.
4. **Difference & collision bounds:** for distinct `x, y ∈ [-U, U]` and any `d : ℤ`,
   `m * #{seed | linearHash seed x - linearHash seed y = d} ≤ 4 * p ^ 2`.
5. **Nonzero triple-sum false-positive bound:** for `x, y, z ∈ [-U, U]` with `x + y + z ≠ 0` and
   any target `c : ℤ`,
   `m * #{seed | linearHash seed x + linearHash seed y + linearHash seed z = c} ≤ 50 * p ^ 2`.

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.rawLinearHash`,
  `Cslib.Algorithms.ThreeSum.RealToInt.linearHash`: the prime-modulus linear hash family.
* `Cslib.Algorithms.ThreeSum.RealToInt.shiftSet2`,
  `Cslib.Algorithms.ThreeSum.RealToInt.shiftSet3`: explicit constant-size almost-additivity
  shift sets (sizes `≤ 9` and `≤ 25`).
* `Cslib.Algorithms.ThreeSum.RealToInt.LinearHashFamily`: bundled prime and seed family for
  universe `U` and range `m`.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.linearHash_add_sub_mem_shiftSet2`: binary almost-additivity.
* `Cslib.Algorithms.ThreeSum.RealToInt.linearHash_triple_sub_mem_shiftSet3`: ternary
  almost-additivity.
* `Cslib.Algorithms.ThreeSum.RealToInt.rawLinearHash_pairwise_le`: pairwise independence bound.
* `Cslib.Algorithms.ThreeSum.RealToInt.linearHash_sub_eq_const_le`: constant-shift difference
  collision bound `≤ 4 / m`.
* `Cslib.Algorithms.ThreeSum.RealToInt.linearHash_triple_eq_const_le`: nonzero triple-sum
  false-positive bound `≤ 50 / m`.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_linearHashFamily`: construction of a
  `LinearHashFamily U m` for any `U` and `1 ≤ m`.

## References

* [M. Dietzfelbinger, *Universal hashing and k-wise independent random variables via integer
  arithmetic without primes*][Dietzfelbinger1996].
* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §3.4 (Lemma 3.11, p. 19).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset

/-! ### Prime-modulus linear hash and explicit shift sets -/

/-- Raw prime-modulus linear hash mapping `x : ℤ` into `[0, m)` via
`((a * (x : ZMod p) + b).val * m) / p`. -/
@[expose] def rawLinearHash (p m : ℕ) (seed : ZMod p × ZMod p) (x : ℤ) : ℕ :=
  ((seed.1 * (x : ZMod p) + seed.2).val * m) / p

/-- Centered prime-modulus linear hash `rawLinearHash p m seed x - rawLinearHash p m seed 0`,
taking values in `[-(m - 1), m - 1]` with `linearHash p m seed 0 = 0`. -/
@[expose] def linearHash (p m : ℕ) (seed : ZMod p × ZMod p) (x : ℤ) : ℤ :=
  (rawLinearHash p m seed x : ℤ) - (rawLinearHash p m seed 0 : ℤ)

/-- Explicit 9-element shift set `{k * m + δ | k ∈ {-1, 0, 1}, δ ∈ {-1, 0, 1}}` for binary
almost-additivity of `linearHash`. -/
@[expose] def shiftSet2 (m : ℕ) : Finset ℤ :=
  (({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)).image fun p => p.1 * (m : ℤ) + p.2

/-- Explicit 25-element symmetric shift set
`{k * m + δ | k ∈ {-2, -1, 0, 1, 2}, δ ∈ {-2, -1, 0, 1, 2}}` for ternary almost-additivity of
`linearHash`. -/
@[expose] def shiftSet3 (m : ℕ) : Finset ℤ :=
  (({-2, -1, 0, 1, 2} : Finset ℤ) ×ˢ ({-2, -1, 0, 1, 2} : Finset ℤ)).image
    fun p => p.1 * (m : ℤ) + p.2

@[simp, scoped grind =]
theorem linearHash_zero (p m : ℕ) (seed : ZMod p × ZMod p) :
    linearHash p m seed 0 = 0 := by
  simp [linearHash]

private theorem rawLinearHash_lt {p m : ℕ} [NeZero p] (hm : 0 < m)
    (seed : ZMod p × ZMod p) (x : ℤ) :
    rawLinearHash p m seed x < m := by
  unfold rawLinearHash
  exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right
    (ZMod.val_lt (seed.1 * (x : ZMod p) + seed.2)) hm)

theorem linearHash_abs_le {p m : ℕ} [NeZero p] (hm : 0 < m) (seed : ZMod p × ZMod p) (x : ℤ) :
    |linearHash p m seed x| ≤ (m : ℤ) - 1 := by
  have hx := rawLinearHash_lt (p := p) hm seed x
  have h0 := rawLinearHash_lt (p := p) hm seed 0
  unfold linearHash
  rw [abs_le]
  omega

theorem card_shiftSet2_le (m : ℕ) : #(shiftSet2 m) ≤ 9 := by
  unfold shiftSet2
  exact card_image_le.trans (by decide)

theorem card_shiftSet3_le (m : ℕ) : #(shiftSet3 m) ≤ 25 := by
  unfold shiftSet3
  exact card_image_le.trans (by decide)

@[simp]
theorem zero_mem_shiftSet3 (m : ℕ) : (0 : ℤ) ∈ shiftSet3 m := by
  unfold shiftSet3
  exact mem_image.mpr ⟨(0, 0), by decide, by ring⟩

private theorem mem_band1_iff {z : ℤ} :
    z ∈ ({-1, 0, 1} : Finset ℤ) ↔ -1 ≤ z ∧ z ≤ 1 := by
  simp only [mem_insert, mem_singleton]
  omega

private theorem mem_band2_iff {z : ℤ} :
    z ∈ ({-2, -1, 0, 1, 2} : Finset ℤ) ↔ -2 ≤ z ∧ z ≤ 2 := by
  simp only [mem_insert, mem_singleton]
  omega

private theorem neg_mem_shiftSet3 {m : ℕ} {s : ℤ} (hs : s ∈ shiftSet3 m) : -s ∈ shiftSet3 m := by
  unfold shiftSet3 at hs ⊢
  obtain ⟨⟨k, δ⟩, hmem, rfl⟩ := mem_image.mp hs
  have hk := mem_band2_iff.mp (mem_product.mp hmem).1
  have hδ := mem_band2_iff.mp (mem_product.mp hmem).2
  exact mem_image.mpr ⟨(-k, -δ),
    mem_product.mpr ⟨mem_band2_iff.mpr (by omega), mem_band2_iff.mpr (by omega)⟩, by ring⟩

theorem shiftSet3_abs_le {m : ℕ} {s : ℤ} (hs : s ∈ shiftSet3 m) : |s| ≤ 2 * (m : ℤ) + 2 := by
  unfold shiftSet3 at hs
  obtain ⟨⟨k, δ⟩, hmem, rfl⟩ := mem_image.mp hs
  have hk := mem_band2_iff.mp (mem_product.mp hmem).1
  have hδ := mem_band2_iff.mp (mem_product.mp hmem).2
  rw [abs_le]
  constructor <;> nlinarith

/-! ### Almost-additivity of `linearHash` -/

/-- Exact quotient-remainder bracket for `q = (u * m) / p`. -/
private theorem mul_div_bracket (p m u : ℕ) (hp : 0 < p) :
    (p : ℤ) * (((u * m) / p : ℕ) : ℤ) ≤ (u : ℤ) * (m : ℤ) ∧
      (u : ℤ) * (m : ℤ) ≤ (p : ℤ) * (((u * m) / p : ℕ) : ℤ) + (p : ℤ) - 1 := by
  have hdm : p * ((u * m) / p) + (u * m) % p = u * m := Nat.div_add_mod (u * m) p
  have hmlt : (u * m) % p < p := Nat.mod_lt (u * m) hp
  constructor <;> omega

/-- If `z : ZMod p` vanishes as a cast of `d : ℤ`, then `(p : ℤ) ∣ d`. -/
private theorem dvd_of_zmod_intCast_eq_zero {p : ℕ} {d : ℤ}
    (h : (d : ZMod p) = 0) : (p : ℤ) ∣ d :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h

/-- **Binary almost-additivity** ([FischerPolakSchmidt2026], Lemma 3.11(ii), p. 19):
for every seed `(a, b)` and all `x, y : ℤ`,
`linearHash p m seed x + linearHash p m seed y - linearHash p m seed (x + y) ∈ shiftSet2 m`. -/
theorem linearHash_add_sub_mem_shiftSet2 {p m : ℕ} [NeZero p]
    (seed : ZMod p × ZMod p) (x y : ℤ) :
    linearHash p m seed x + linearHash p m seed y - linearHash p m seed (x + y) ∈ shiftSet2 m := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set zx : ZMod p := seed.1 * (x : ZMod p) + seed.2
  set zy : ZMod p := seed.1 * (y : ZMod p) + seed.2
  set zxy : ZMod p := seed.1 * ((x + y : ℤ) : ZMod p) + seed.2
  set z0 : ZMod p := seed.1 * ((0 : ℤ) : ZMod p) + seed.2
  have hz_eq : zx + zy = zxy + z0 := by
    simp only [zx, zy, zxy, z0, Int.cast_add, Int.cast_zero, mul_zero, zero_add]
    ring
  have hdvd : (p : ℤ) ∣ (zx.val : ℤ) + zy.val - zxy.val - z0.val := by
    apply dvd_of_zmod_intCast_eq_zero
    push_cast
    simp only [ZMod.natCast_zmod_val, hz_eq]
    ring
  obtain ⟨k, hk⟩ := hdvd
  have hxlt : zx.val < p := ZMod.val_lt zx
  have hylt : zy.val < p := ZMod.val_lt zy
  have hxylt : zxy.val < p := ZMod.val_lt zxy
  have h0lt : z0.val < p := ZMod.val_lt z0
  have hk_range : -1 ≤ k ∧ k ≤ 1 := by
    constructor <;> nlinarith
  have b1 := mul_div_bracket p m zx.val hp
  have b2 := mul_div_bracket p m zy.val hp
  have b3 := mul_div_bracket p m zxy.val hp
  have b4 := mul_div_bracket p m z0.val hp
  set S : ℤ := linearHash p m seed x + linearHash p m seed y - linearHash p m seed (x + y)
  have hS_eq : S = (((zx.val * m) / p : ℕ) : ℤ) + (((zy.val * m) / p : ℕ) : ℤ) -
      (((zxy.val * m) / p : ℕ) : ℤ) - (((z0.val * m) / p : ℕ) : ℤ) := by
    simp only [S, linearHash, rawLinearHash, zx, zy, zxy, z0]
    ring
  have hdiff : (p : ℤ) * (S - k * (m : ℤ)) < 2 * (p : ℤ) ∧
      -(2 * (p : ℤ)) < (p : ℤ) * (S - k * (m : ℤ)) := by
    have hmul : ((zx.val : ℤ) + zy.val - zxy.val - z0.val) * (m : ℤ) =
        (p : ℤ) * (k * (m : ℤ)) := by
      rw [hk]; ring
    rw [hS_eq]
    constructor <;> nlinarith
  have hδ : -1 ≤ S - k * (m : ℤ) ∧ S - k * (m : ℤ) ≤ 1 := by
    constructor <;> nlinarith
  unfold shiftSet2
  exact mem_image.mpr ⟨(k, S - k * (m : ℤ)),
    mem_product.mpr ⟨mem_band1_iff.mpr hk_range, mem_band1_iff.mpr hδ⟩, by ring⟩

/-- **Ternary almost-additivity**: for every seed `(a, b)` and all `x, y, z : ℤ`,
`linearHash x + linearHash y + linearHash z - linearHash (x + y + z) ∈ shiftSet3 m`. -/
theorem linearHash_triple_sub_mem_shiftSet3 {p m : ℕ} [NeZero p]
    (seed : ZMod p × ZMod p) (x y z : ℤ) :
    linearHash p m seed x + linearHash p m seed y + linearHash p m seed z -
      linearHash p m seed (x + y + z) ∈ shiftSet3 m := by
  obtain ⟨⟨k₁, δ₁⟩, h₁, heq₁⟩ := mem_image.mp (linearHash_add_sub_mem_shiftSet2 seed x y)
  obtain ⟨⟨k₂, δ₂⟩, h₂, heq₂⟩ := mem_image.mp (linearHash_add_sub_mem_shiftSet2 seed (x + y) z)
  obtain ⟨hk₁, hδ₁⟩ := mem_product.mp h₁
  obtain ⟨hk₂, hδ₂⟩ := mem_product.mp h₂
  rw [mem_band1_iff] at hk₁ hδ₁ hk₂ hδ₂
  unfold shiftSet3
  refine mem_image.mpr ⟨(k₁ + k₂, δ₁ + δ₂),
    mem_product.mpr ⟨mem_band2_iff.mpr ⟨by omega, by omega⟩,
      mem_band2_iff.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  dsimp only at heq₁ heq₂ ⊢
  linarith

/-- Specialization of ternary almost-additivity to zero-sum triples `x + y + z = 0`. -/
private theorem linearHash_triple_mem_shiftSet3_of_sum_zero {p m : ℕ} [NeZero p]
    (seed : ZMod p × ZMod p) {x y z : ℤ} (hsum : x + y + z = 0) :
    linearHash p m seed x + linearHash p m seed y + linearHash p m seed z ∈ shiftSet3 m := by
  have h := linearHash_triple_sub_mem_shiftSet3 (p := p) (m := m) seed x y z
  rwa [hsum, linearHash_zero, sub_zero] at h

/-- **Random-shift triple-sum completeness**: for any `a, b, c : α` with `f a + f b + f c = 0`,
at least a `1 / 25 ^ 3` fraction of shift assignments `lam : α → shiftSet3 m` satisfy
`(linearHash (f a) + lam a) + (linearHash (f b) + lam b) + (linearHash (f c) + lam c) = 0`. -/
theorem card_shiftSet3_zero_sum_ge {α : Type*} [Fintype α] [DecidableEq α]
    {p m : ℕ} [NeZero p] (seed : ZMod p × ZMod p) (f : α → ℤ)
    (a b c : α) (hsum : f a + f b + f c = 0) :
    Fintype.card (α → {s : ℤ // s ∈ shiftSet3 m}) ≤
      25 ^ 3 * #(Finset.univ.filter fun lam : α → {s : ℤ // s ∈ shiftSet3 m} =>
        (linearHash p m seed (f a) + (lam a).val) +
        (linearHash p m seed (f b) + (lam b).val) +
        (linearHash p m seed (f c) + (lam c).val) = 0) := by
  classical
  set S : ℤ := linearHash p m seed (f a) + linearHash p m seed (f b) + linearHash p m seed (f c)
  have hS_mem : S ∈ shiftSet3 m := linearHash_triple_mem_shiftSet3_of_sum_zero seed hsum
  have hnegS : -S ∈ shiftSet3 m := neg_mem_shiftSet3 hS_mem
  have h0_mem : (0 : ℤ) ∈ shiftSet3 m := zero_mem_shiftSet3 m
  set s0 : {s : ℤ // s ∈ shiftSet3 m} := ⟨0, h0_mem⟩
  set sNeg : {s : ℤ // s ∈ shiftSet3 m} := ⟨-S, hnegS⟩
  have hassign : ∃ u v w : {s : ℤ // s ∈ shiftSet3 m},
      (a = b → u = v) ∧ (b = c → v = w) ∧ (a = c → u = w) ∧
      u.val + v.val + w.val + S = 0 := by
    by_cases hab : a = b
    · by_cases hbc : b = c
      · have hfc : f c = 0 := by rw [hab, hbc] at hsum; omega
        have hS0 : S = 0 := by
          simp only [S, hab, hbc, hfc, linearHash_zero, add_zero]
        exact ⟨s0, s0, s0, fun _ => rfl, fun _ => rfl, fun _ => rfl, by simp [s0, hS0]⟩
      · have hac : a ≠ c := fun h => hbc (hab.symm.trans h)
        exact ⟨s0, s0, sNeg, fun _ => rfl, fun h => absurd h hbc,
          fun h => absurd h hac, by simp [s0, sNeg]⟩
    · by_cases hbc : b = c
      · have hac : a ≠ c := fun h => hab (h.trans hbc.symm)
        exact ⟨sNeg, s0, s0, fun h => absurd h hab, fun _ => rfl,
          fun h => absurd h hac, by simp [s0, sNeg]⟩
      · by_cases hac : a = c
        · exact ⟨s0, sNeg, s0, fun h => absurd h hab, fun h => absurd h hbc,
            fun _ => rfl, by simp [s0, sNeg]⟩
        · exact ⟨s0, s0, sNeg, fun h => absurd h hab, fun h => absurd h hbc,
            fun h => absurd h hac, by simp [s0, sNeg]⟩
  obtain ⟨u, v, w, hab, hbc, hac, huvw⟩ := hassign
  set G := Finset.univ.filter fun lam : α → {s : ℤ // s ∈ shiftSet3 m} =>
    (linearHash p m seed (f a) + (lam a).val) +
    (linearHash p m seed (f b) + (lam b).val) +
    (linearHash p m seed (f c) + (lam c).val) = 0
  let fix (lam : α → {s : ℤ // s ∈ shiftSet3 m}) (x : α) : {s : ℤ // s ∈ shiftSet3 m} :=
    if x = a then u else if x = b then v else if x = c then w else lam x
  have hfix_mem : ∀ lam, fix lam ∈ G := fun lam => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hfa : fix lam a = u := by simp only [fix, ↓reduceIte]
    have hfb : fix lam b = v := by
      by_cases h1 : b = a
      · simp only [fix, h1, ↓reduceIte]; exact hab h1.symm
      · simp only [fix, h1, ↓reduceIte]
    have hfc : fix lam c = w := by
      by_cases h1 : c = a
      · simp only [fix, h1, ↓reduceIte]; exact hac h1.symm
      · by_cases h2 : c = b
        · have hba : b ≠ a := h2 ▸ h1
          simp only [fix, h2, hba, ↓reduceIte]; exact hbc h2.symm
        · simp only [fix, h1, h2, ↓reduceIte]
    rw [hfa, hfb, hfc]
    have : (linearHash p m seed (f a) + u.val) + (linearHash p m seed (f b) + v.val) +
        (linearHash p m seed (f c) + w.val) = u.val + v.val + w.val + S := by
      dsimp only [S]; ring
    rw [this]; exact huvw
  have hfib : ∀ τ ∈ G,
      #(Finset.univ.filter fun lam => fix lam = τ) ≤ 25 ^ 3 := fun τ _ => by
    let proj (lam : α → {s : ℤ // s ∈ shiftSet3 m}) := (lam a, lam b, lam c)
    have hinj : Set.InjOn proj (Finset.univ.filter fun lam => fix lam = τ) := by
      intro l₁ h₁ l₂ h₂ h
      have hp1 := (Finset.mem_filter.mp h₁).2
      have hp2 := (Finset.mem_filter.mp h₂).2
      simp only [proj, Prod.mk.injEq] at h
      funext x
      by_cases hxa : x = a
      · exact hxa ▸ h.1
      · by_cases hxb : x = b
        · exact hxb ▸ h.2.1
        · by_cases hxc : x = c
          · exact hxc ▸ h.2.2
          · have e1 := congrFun hp1 x
            have e2 := congrFun hp2 x
            simp only [fix, hxa, hxb, hxc, ↓reduceIte] at e1 e2
            exact e1.trans e2.symm
    have hscard : Fintype.card {s : ℤ // s ∈ shiftSet3 m} ≤ 25 := by
      rw [Fintype.card_coe]; exact card_shiftSet3_le m
    calc #(Finset.univ.filter fun lam => fix lam = τ)
        ≤ Fintype.card ({s : ℤ // s ∈ shiftSet3 m} × {s : ℤ // s ∈ shiftSet3 m} ×
            {s : ℤ // s ∈ shiftSet3 m}) :=
          (Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj).trans
            (by simp only [Finset.card_univ, le_refl])
      _ = Fintype.card {s : ℤ // s ∈ shiftSet3 m} ^ 3 := by
          simp only [Fintype.card_prod]; ring
      _ ≤ 25 ^ 3 := Nat.pow_le_pow_left hscard 3
  calc Fintype.card (α → {s : ℤ // s ∈ shiftSet3 m})
      = (Finset.univ : Finset (α → {s : ℤ // s ∈ shiftSet3 m})).card := rfl
    _ = ∑ τ ∈ G, #(Finset.univ.filter fun lam => fix lam = τ) :=
        Finset.card_eq_sum_card_fiberwise (fun lam _ => hfix_mem lam)
    _ ≤ ∑ _τ ∈ G, 25 ^ 3 := Finset.sum_le_sum hfib
    _ = 25 ^ 3 * #G := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Pairwise independence, collision bounds, and nonzero-sum false-positive bounds -/

/-- Number of `z : ZMod p` whose scaled bucket `(z.val * m) / p` equals `i`. -/
private theorem card_zmod_bucket_le {p m : ℕ} [NeZero p] (hm : 0 < m) (i : ℕ) :
    #(Finset.univ.filter fun z : ZMod p => (z.val * m) / p = i) ≤ p / m + 1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let F := Finset.univ.filter fun z : ZMod p => (z.val * m) / p = i
  have hsub : F.image ZMod.val ⊆ Finset.Ico ((i * p + m - 1) / m)
      ((i * p + m - 1) / m + (p / m + 1)) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    have hdiv : (z.val * m) / p = i := (mem_filter.mp hz).2
    have hlo : i * p ≤ z.val * m := by
      have := Nat.div_mul_le_self (z.val * m) p
      rw [hdiv] at this
      exact this
    have hhi : z.val * m < (i + 1) * p := by
      have := Nat.lt_div_mul_add hp (a := z.val * m)
      rw [hdiv] at this
      linarith
    have hceil_lo : (i * p + m - 1) / m ≤ z.val := by
      have hlt : i * p + m - 1 < (z.val + 1) * m := by
        rw [add_mul, one_mul]; omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hm).mpr hlt)
    have hceil_hi : z.val < (i * p + m - 1) / m + (p / m + 1) := by
      have h1 : m * ((i * p + m - 1) / m) + (i * p + m - 1) % m = i * p + m - 1 :=
        Nat.div_add_mod _ m
      have h2 : (i * p + m - 1) % m < m := Nat.mod_lt _ hm
      have h3 : m * (p / m) + p % m = p := Nat.div_add_mod p m
      have h4 : p % m < m := Nat.mod_lt p hm
      have hlo1 : i * p ≤ m * ((i * p + m - 1) / m) := by omega
      have hlo2 : p < m * (p / m) + m := by omega
      by_contra hge
      push Not at hge
      have hmul := Nat.mul_le_mul_left m hge
      rw [mul_add, mul_add, mul_one, mul_comm m z.val] at hmul
      linarith
    exact mem_Ico.mpr ⟨hceil_lo, hceil_hi⟩
  have hinj : Set.InjOn ZMod.val (F : Set (ZMod p)) := fun _ _ _ _ h => ZMod.val_injective p h
  calc #F = #(F.image ZMod.val) := (card_image_of_injOn hinj).symm
    _ ≤ #(Finset.Ico ((i * p + m - 1) / m) ((i * p + m - 1) / m + (p / m + 1))) :=
        card_le_card hsub
    _ = p / m + 1 := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

/-- Elementary bound `m * (p / m + 1) ≤ 2 * p` whenever `m ≤ p`. -/
private theorem mul_div_succ_le_two_mul {p m : ℕ} (hmp : m ≤ p) :
    m * (p / m + 1) ≤ 2 * p := by
  have h1 : m * (p / m) ≤ p := Nat.mul_div_le p m
  rw [mul_add, mul_one]
  omega

/-- For a prime `p` with `|z| < p` and `z ≠ 0`, the integer cast `(z : ZMod p)` is nonzero. -/
private theorem zmod_intCast_ne_zero_of_abs_lt {p : ℕ} {z : ℤ}
    (hz0 : z ≠ 0) (hzlt : |z| < (p : ℤ)) : (z : ZMod p) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := dvd_of_zmod_intCast_eq_zero h0
  have hk0 : k ≠ 0 := by
    intro h; rw [h, mul_zero] at hk; exact hz0 hk
  rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)] at hzlt
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
  have h2 : (p : ℤ) * 1 ≤ (p : ℤ) * |k| := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg p)
  linarith

/-- Bijection `(a, b) ↦ (a * x + b, a * y + b)` on `ZMod p × ZMod p` for prime `p` and
`x ≠ y` in `ZMod p`. -/
private noncomputable def evalPairEquiv {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hxy : x ≠ y) :
    (ZMod p × ZMod p) ≃ (ZMod p × ZMod p) where
  toFun s := (s.1 * x + s.2, s.1 * y + s.2)
  invFun t := ((t.1 - t.2) * (x - y)⁻¹, t.1 - (t.1 - t.2) * (x - y)⁻¹ * x)
  left_inv s := by
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have h1 : (s.1 * x + s.2 - (s.1 * y + s.2)) * (x - y)⁻¹ = s.1 := by
      rw [show s.1 * x + s.2 - (s.1 * y + s.2) = s.1 * (x - y) by ring,
        mul_assoc, mul_inv_cancel₀ hne, mul_one]
    ext
    · exact h1
    · dsimp only; rw [h1]; ring
  right_inv t := by
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    ext
    · dsimp only; ring
    · dsimp only
      calc (t.1 - t.2) * (x - y)⁻¹ * y + (t.1 - (t.1 - t.2) * (x - y)⁻¹ * x)
          = t.1 - (t.1 - t.2) * ((x - y)⁻¹ * (x - y)) := by ring
        _ = t.1 - (t.1 - t.2) * 1 := by rw [inv_mul_cancel₀ hne]
        _ = t.2 := by ring

/-- **Pairwise independence of `rawLinearHash`** ([FischerPolakSchmidt2026], Lemma 3.11(i), p. 19):
for prime `p > 4 * U`, `1 ≤ m ≤ p`, distinct `x, y ∈ [-U, U]`, and any target buckets `i, j : ℕ`,
`m ^ 2 * #{seed | rawLinearHash p m seed x = i ∧ rawLinearHash p m seed y = j} ≤ 4 * p ^ 2`. -/
theorem rawLinearHash_pairwise_le {p U m : ℕ} [NeZero p] (hp : p.Prime) (hU : 4 * U < p)
    (hm : 1 ≤ m) (hmp : m ≤ p) {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hxy : x ≠ y) (i j : ℕ) :
    m ^ 2 * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      rawLinearHash p m seed x = i ∧ rawLinearHash p m seed y = j) ≤ 4 * p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiff_ne : ((x - y : ℤ) : ZMod p) ≠ 0 :=
    zmod_intCast_ne_zero_of_abs_lt (sub_ne_zero.mpr hxy) (by
      have := abs_sub x y; omega)
  have hxy_mod : (x : ZMod p) ≠ (y : ZMod p) := by
    intro h
    apply hdiff_ne
    rw [Int.cast_sub, h, sub_self]
  let e := evalPairEquiv hxy_mod
  set A := Finset.univ.filter fun z : ZMod p => (z.val * m) / p = i
  set B := Finset.univ.filter fun z : ZMod p => (z.val * m) / p = j
  have hcard_eq :
      #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
        rawLinearHash p m seed x = i ∧ rawLinearHash p m seed y = j) = #A * #B := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun seed _ => e seed) ?_ ?_ ?_
    · intro seed hseed
      obtain ⟨h1, h2⟩ := (mem_filter.mp hseed).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
    · intro s₁ _ s₂ _ h; exact e.injective h
    · intro t ht
      refine ⟨e.symm t, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply t⟩
      have h1 := (mem_filter.mp (mem_product.mp ht).1).2
      have h2 := (mem_filter.mp (mem_product.mp ht).2).2
      have hev : e (e.symm t) = t := e.apply_symm_apply t
      have he1 : (e.symm t).1 * (x : ZMod p) + (e.symm t).2 = t.1 := congrArg Prod.fst hev
      have he2 : (e.symm t).1 * (y : ZMod p) + (e.symm t).2 = t.2 := congrArg Prod.snd hev
      exact ⟨by unfold rawLinearHash; rw [he1]; exact h1,
        by unfold rawLinearHash; rw [he2]; exact h2⟩
  rw [hcard_eq]
  have hA : #A ≤ p / m + 1 := card_zmod_bucket_le (by omega) i
  have hB : #B ≤ p / m + 1 := card_zmod_bucket_le (by omega) j
  have hbm := mul_div_succ_le_two_mul hmp
  calc m ^ 2 * (#A * #B) = (m * #A) * (m * #B) := by ring
    _ ≤ (m * (p / m + 1)) * (m * (p / m + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m hA) (Nat.mul_le_mul_left m hB)
    _ ≤ (2 * p) * (2 * p) := Nat.mul_le_mul hbm hbm
    _ = 4 * p ^ 2 := by ring

/-- **Constant-shift difference collision bound**: for prime `p > 4 * U`, `1 ≤ m ≤ p`, distinct
`x, y ∈ [-U, U]`, and any integer shift `d : ℤ`,
`m * #{seed | linearHash p m seed x - linearHash p m seed y = d} ≤ 4 * p ^ 2`. -/
theorem linearHash_sub_eq_const_le {p U m : ℕ} [NeZero p] (hp : p.Prime) (hU : 4 * U < p)
    (hm : 1 ≤ m) (hmp : m ≤ p) {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hxy : x ≠ y) (d : ℤ) :
    m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x - linearHash p m seed y = d) ≤ 4 * p ^ 2 := by
  set S := Finset.univ.filter fun seed : ZMod p × ZMod p =>
    linearHash p m seed x - linearHash p m seed y = d
  set fib := fun j : Fin m => Finset.univ.filter fun seed : ZMod p × ZMod p =>
    rawLinearHash p m seed x = ((j.val : ℤ) + d).toNat ∧ rawLinearHash p m seed y = j.val
  have hsub : S ⊆ (Finset.univ : Finset (Fin m)).biUnion fib := by
    intro seed hseed
    have hdiff : linearHash p m seed x - linearHash p m seed y = d := (mem_filter.mp hseed).2
    have hraw : (rawLinearHash p m seed x : ℤ) - (rawLinearHash p m seed y : ℤ) = d := by
      unfold linearHash at hdiff; linarith
    have hy_lt : rawLinearHash p m seed y < m := rawLinearHash_lt (p := p) (by omega) seed y
    refine mem_biUnion.mpr ⟨⟨rawLinearHash p m seed y, hy_lt⟩, mem_univ _, ?_⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_, rfl⟩
    have : ((rawLinearHash p m seed y : ℤ) + d) = (rawLinearHash p m seed x : ℤ) := by omega
    rw [this, Int.toNat_natCast]
  have hcard_le : #S ≤ ∑ j : Fin m, #(fib j) :=
    (card_le_card hsub).trans card_biUnion_le
  have hmul : m ^ 2 * #S ≤ m * (4 * p ^ 2) := by
    calc m ^ 2 * #S
        ≤ m ^ 2 * ∑ j : Fin m, #(fib j) := Nat.mul_le_mul_left _ hcard_le
      _ = ∑ j : Fin m, m ^ 2 * #(fib j) := Finset.mul_sum _ _ _
      _ ≤ ∑ _j : Fin m, 4 * p ^ 2 := Finset.sum_le_sum fun j _ =>
          rawLinearHash_pairwise_le hp hU hm hmp hx hy hxy _ j.val
      _ = m * (4 * p ^ 2) := by simp only [Finset.sum_const, card_fin, smul_eq_mul]
  have hrew : m ^ 2 * #S = m * (m * #S) := by ring
  rw [hrew] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- **Collision bound for `linearHash`**: for distinct `x, y ∈ [-U, U]`,
`m * #{seed | linearHash p m seed x = linearHash p m seed y} ≤ 4 * p ^ 2`. -/
theorem linearHash_collision_le {p U m : ℕ} [NeZero p] (hp : p.Prime) (hU : 4 * U < p)
    (hm : 1 ≤ m) (hmp : m ≤ p) {x y : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hxy : x ≠ y) :
    m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x = linearHash p m seed y) ≤ 4 * p ^ 2 := by
  have heq : (Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x = linearHash p m seed y) =
    (Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x - linearHash p m seed y = 0) := by
    ext seed
    simp only [mem_filter, mem_univ, true_and, sub_eq_zero]
  rw [heq]
  exact linearHash_sub_eq_const_le hp hU hm hmp hx hy hxy 0

/-- Single-sum target bound: for nonzero `s ∈ [-3U, 3U]` and fixed `t : ℤ`,
`m * #{seed | linearHash p m seed s = t} ≤ 2 * p ^ 2`. -/
theorem linearHash_eq_const_le {p U m : ℕ} [NeZero p] (hp : p.Prime) (hU : 4 * U < p)
    (hm : 1 ≤ m) (hmp : m ≤ p) {s : ℤ} (hs0 : s ≠ 0) (hs : |s| ≤ 3 * (U : ℤ)) (t : ℤ) :
    m * #(Finset.univ.filter fun seed : ZMod p × ZMod p => linearHash p m seed s = t) ≤
      2 * p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have hs_ne : (s : ZMod p) ≠ 0 :=
    zmod_intCast_ne_zero_of_abs_lt hs0 (by omega)
  set F := Finset.univ.filter fun seed : ZMod p × ZMod p => linearHash p m seed s = t
  have hfib_le : ∀ b : ZMod p,
      #(Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) ≤ p / m + 1 := by
    intro b
    set tgt : ℤ := t + (((b.val * m) / p : ℕ) : ℤ)
    by_cases htgt : 0 ≤ tgt
    · let e : ZMod p ≃ ZMod p :=
        { toFun := fun a => a * (s : ZMod p) + b
          invFun := fun z => (z - b) * (s : ZMod p)⁻¹
          left_inv := fun a => by
            dsimp only
            rw [add_sub_cancel_right, mul_assoc, mul_inv_cancel₀ hs_ne, mul_one]
          right_inv := fun z => by
            dsimp only
            rw [mul_assoc, inv_mul_cancel₀ hs_ne, mul_one, sub_add_cancel] }
      have hcard :
          #(Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) =
            #(Finset.univ.filter fun z : ZMod p => (z.val * m) / p = tgt.toNat) := by
        refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
        · intro a ha
          have h := (mem_filter.mp ha).2
          have h0 : rawLinearHash p m (a, b) 0 = (b.val * m) / p := by
            simp only [rawLinearHash, Int.cast_zero, mul_zero, zero_add]
          have hraw : (rawLinearHash p m (a, b) s : ℤ) = tgt := by
            unfold linearHash at h; rw [h0] at h; dsimp only [tgt]; linarith
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have : rawLinearHash p m (a, b) s = tgt.toNat := by omega
          simpa only [rawLinearHash, e, Equiv.coe_fn_mk] using this
        · intro a₁ _ a₂ _ h; exact e.injective h
        · intro z hz
          have hzv : (z.val * m) / p = tgt.toNat := (mem_filter.mp hz).2
          refine ⟨e.symm z, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply z⟩
          have hev : (e.symm z) * (s : ZMod p) + b = z := e.apply_symm_apply z
          unfold linearHash rawLinearHash
          simp only [Int.cast_zero, mul_zero, zero_add, hev, hzv]
          omega
      rw [hcard]
      exact card_zmod_bucket_le (by omega) tgt.toNat
    · have hempty : (Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) = ∅ := by
        ext a
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        intro h
        have h0 : rawLinearHash p m (a, b) 0 = (b.val * m) / p := by
          simp only [rawLinearHash, Int.cast_zero, mul_zero, zero_add]
        unfold linearHash at h
        rw [h0] at h
        dsimp only [tgt] at htgt
        omega
      rw [hempty, card_empty]
      exact Nat.zero_le _
  have hF_card : #F = ∑ b : ZMod p,
      #(Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) := by
    have h1 : #F = ∑ b ∈ (Finset.univ : Finset (ZMod p)),
        #(F.filter fun seed => seed.2 = b) :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    rw [h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.card_bij (fun seed _ => seed.1) ?_ ?_ ?_
    · intro seed hs
      have hmem := mem_filter.mp hs
      have hlin := (mem_filter.mp hmem.1).2
      have h2 := hmem.2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      cases seed with | mk a' b' => dsimp only at h2 hlin ⊢; subst h2; exact hlin
    · intro s₁ h₁ s₂ h₂ h
      have hb1 := (mem_filter.mp h₁).2
      have hb2 := (mem_filter.mp h₂).2
      exact Prod.ext h (hb1.trans hb2.symm)
    · intro a ha
      exact ⟨(a, b), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, rfl⟩, rfl⟩
  have hbm := mul_div_succ_le_two_mul hmp
  calc m * #F
      = m * ∑ b : ZMod p,
          #(Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) := by rw [hF_card]
    _ = ∑ b : ZMod p, m * #(Finset.univ.filter fun a : ZMod p => linearHash p m (a, b) s = t) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ _b : ZMod p, 2 * p := Finset.sum_le_sum fun b _ =>
        (Nat.mul_le_mul_left m (hfib_le b)).trans hbm
    _ = p * (2 * p) := by simp only [Finset.sum_const, card_univ, ZMod.card, smul_eq_mul]
    _ = 2 * p ^ 2 := by ring

/-- **Nonzero triple-sum false-positive bound** (supporting step for Lemmas 5.7 & 5.8 of
[FischerPolakSchmidt2026], pp. 29–31): for any `x, y, z ∈ [-U, U]` with `x + y + z ≠ 0` and any
fixed target `c : ℤ`,
`m * #{seed | linearHash x + linearHash y + linearHash z = c} ≤ 50 * p ^ 2`. -/
theorem linearHash_triple_eq_const_le {p U m : ℕ} [NeZero p] (hp : p.Prime) (hU : 4 * U < p)
    (hm : 1 ≤ m) (hmp : m ≤ p) {x y z : ℤ} (hx : |x| ≤ (U : ℤ)) (hy : |y| ≤ (U : ℤ))
    (hz : |z| ≤ (U : ℤ)) (hsum : x + y + z ≠ 0) (c : ℤ) :
    m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
      linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c) ≤
      50 * p ^ 2 := by
  set S := Finset.univ.filter fun seed : ZMod p × ZMod p =>
    linearHash p m seed x + linearHash p m seed y + linearHash p m seed z = c
  let g (seed : ZMod p × ZMod p) : ℤ :=
    linearHash p m seed x + linearHash p m seed y + linearHash p m seed z -
      linearHash p m seed (x + y + z)
  have hcard_eq : #S = ∑ lam ∈ shiftSet3 m, #(S.filter fun seed => g seed = lam) :=
    Finset.card_eq_sum_card_fiberwise fun seed _ =>
      linearHash_triple_sub_mem_shiftSet3 (p := p) (m := m) seed x y z
  have hfib_le : ∀ lam : ℤ,
      #(S.filter fun seed => g seed = lam) ≤
        #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
          linearHash p m seed (x + y + z) = c - lam) := fun lam => by
    refine card_le_card fun seed hseed => ?_
    obtain ⟨hS, hg⟩ := mem_filter.mp hseed
    have hceq := (mem_filter.mp hS).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp only [g] at hg
    linarith
  have habs_s : |x + y + z| ≤ 3 * (U : ℤ) := by
    have t1 := abs_add_le (x + y) z
    have t2 := abs_add_le x y
    linarith
  calc m * #S
      = m * ∑ lam ∈ shiftSet3 m, #(S.filter fun seed => g seed = lam) := by rw [hcard_eq]
    _ = ∑ lam ∈ shiftSet3 m, m * #(S.filter fun seed => g seed = lam) := Finset.mul_sum _ _ _
    _ ≤ ∑ lam ∈ shiftSet3 m, m * #(Finset.univ.filter fun seed : ZMod p × ZMod p =>
          linearHash p m seed (x + y + z) = c - lam) :=
        Finset.sum_le_sum fun lam _ => Nat.mul_le_mul_left m (hfib_le lam)
    _ ≤ ∑ _lam ∈ shiftSet3 m, 2 * p ^ 2 := Finset.sum_le_sum fun lam _ =>
        linearHash_eq_const_le hp hU hm hmp hsum habs_s (c - lam)
    _ = #(shiftSet3 m) * (2 * p ^ 2) := by simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ 25 * (2 * p ^ 2) := Nat.mul_le_mul_right _ (card_shiftSet3_le m)
    _ = 50 * p ^ 2 := by ring

/-! ### Bundled family structure and existence theorem -/

/-- A prime-modulus linear hash family for integer universe `[-U, U]` and range parameter `m`
([FischerPolakSchmidt2026], Lemma 3.11, p. 19; [Dietzfelbinger1996]). -/
structure LinearHashFamily (U m : ℕ) where
  /-- The chosen prime modulus `p`. -/
  prime : ℕ
  /-- Primality of `prime`. -/
  prime_isPrime : prime.Prime
  /-- Universe clearance `4 * U < prime`, preventing wrap-around on differences and 3-sums. -/
  four_mul_lt : 4 * U < prime
  /-- Range clearance `m ≤ prime`. -/
  range_le : m ≤ prime
  /-- Bertrand upper bound `prime ≤ 2 * max (4 * U + 1) m`, bounding seed size. -/
  prime_le : prime ≤ 2 * max (4 * U + 1) m

instance LinearHashFamily.instNeZero {U m : ℕ} (F : LinearHashFamily U m) :
    NeZero F.prime :=
  ⟨F.prime_isPrime.ne_zero⟩

/-- Evaluate a `LinearHashFamily` at a seed `seed : ZMod F.prime × ZMod F.prime`. -/
@[expose] def LinearHashFamily.eval {U m : ℕ} (F : LinearHashFamily U m)
    (seed : ZMod F.prime × ZMod F.prime) (x : ℤ) : ℤ :=
  linearHash F.prime m seed x

/-- **Combinatorial existence step for an almost-additive pairwise-independent linear hash
family** (a step of [FischerPolakSchmidt2026], Lemma 3.11, p. 19; [Dietzfelbinger1996];
existence only, no machine sampling or evaluation runtime is proved): for every universe bound
`U : ℕ` and target range `m : ℕ`, Bertrand's postulate yields a prime modulus
`p ≤ 2 * max (4 * U + 1) m` forming a `LinearHashFamily U m`. -/
theorem exists_linearHashFamily (U m : ℕ) : Nonempty (LinearHashFamily U m) := by
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (max (4 * U + 1) m) (by omega)
  exact ⟨{
    prime := p
    prime_isPrime := hp_prime
    four_mul_lt := (Nat.lt_succ_self (4 * U)).trans ((le_max_left _ _).trans_lt hp_gt)
    range_le := (le_max_right _ _).trans hp_gt.le
    prime_le := hp_le
  }⟩

/-! ### Inline Non-Vacuity Examples -/

private example : (0 : ℤ) ∈ shiftSet3 5 ∧ #(shiftSet3 5) ≤ 25 :=
  ⟨zero_mem_shiftSet3 5, card_shiftSet3_le 5⟩

private example :
    linearHash 11 5 ((3 : ZMod 11), (2 : ZMod 11)) 1 +
      linearHash 11 5 ((3 : ZMod 11), (2 : ZMod 11)) 2 +
      linearHash 11 5 ((3 : ZMod 11), (2 : ZMod 11)) (-3) ∈ shiftSet3 5 := by
  have h := linearHash_triple_sub_mem_shiftSet3 (p := 11) (m := 5)
    ((3 : ZMod 11), (2 : ZMod 11)) 1 2 (-3)
  simpa only [show (1 : ℤ) + 2 + (-3) = 0 by decide, linearHash_zero, sub_zero] using h

private example :
    (∃ F : LinearHashFamily 1 1, F.prime = 7 ∧ F.prime ≤ 2 * max (4 * 1 + 1) 1) ∧
    (Nat.Prime 11 ∧ 4 * 1 < 11 ∧ 1 ≤ 11 ∧ ¬ (11 ≤ 2 * max (4 * 1 + 1) 1)) :=
  ⟨⟨⟨7, by decide, by decide, by decide, by decide⟩, rfl, by decide⟩,
    by decide, by decide, by decide, by decide⟩

end Cslib.Algorithms.ThreeSum.RealToInt
