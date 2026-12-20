/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.WramOmega
import Mathlib.Analysis.Complex.ExponentialBounds
public import CslibFrontier.Tactic.WramOmega.Init

/-!
# Pătrașcu Power-of-Two Spillover Representation

This file formalizes the power-of-two spillover encoding of Mihai Pătrașcu, *Succincter*
([Patrascu2008, Lemma 3]), as specialized in Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei
Zhou, *Dynamic Dictionary with Subconstant Wasted Bits per Key* ([LiLiangYuZhou2024, Section 3.4,
Lemma 3.8 and Footnote 4]; [arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF p. 11 /
printed p. 10).

Given a finite payload universe `Fin X` (`1 ≤ X`) and spillover parameter `r_sp ≥ 1`, we set
`M := memBits X r_sp` (`0` when `X ≤ r_sp`, and `⌊log₂(X / r_sp)⌋` otherwise) and
`K := spillUniv X r_sp := ⌈X / 2 ^ M⌉`. Because the memory-bit modulus `2 ^ M` is an exact power of
two, `encode` splits `x < X` into `(x / 2 ^ M, x % 2 ^ M) ∈ Fin K × Fin (2 ^ M)`, `decodeVal`
reconstructs `k * 2 ^ M + m` with exact round-trip identity, `K ≤ 2 * r_sp`, and the bit-redundancy
`M + log₂ K - log₂ X` is at most `2 / r_sp` bits (with multiplicative `ℕ`, `ℚ`, and `Nat.clog 2`
batch forms for `n` independent payloads at `r_sp = n`).

## Scope note

This module supplies the pure mathematical spillover primitive for the large-parameter-regime
dynamic dictionary of [LiLiangYuZhou2024, Section 5]. Word-RAM `O(1)` bit-shift and bit-mask
evaluation, variable-length adapter trees, strong history independence, dynamic resizing, and
super-polynomial key universes are not formalized here.

## Main definitions

* `Cslib.DataStructure.Dictionary.Spillover.memBits`: memory bit width `M`.
* `Cslib.DataStructure.Dictionary.Spillover.spillUniv`: spillover universe size `K = ⌈X / 2 ^ M⌉`.
* `Cslib.DataStructure.Dictionary.Spillover.encode`, `decodeVal`, `decode?`, `equiv`: spillover
  encoding, integer reconstruction, checked partial inverse, and exact subtype bijection.

## Main results

* `spillUniv_le_two_mul`, `le_spillUniv_of_le`, `lt_spillUniv_of_mul_two_pow_lt`: spillover
  universe bounds `r_sp ≤ K ≤ 2 * r_sp` (and strict `r_sp < K` when `r_sp * 2 ^ M < X`).
* `decodeVal_encode`, `encode_decodeVal`, `encode_injective`, `decode?_encode`,
  `decode?_eq_some_iff`: exact round-trip and injectivity laws.
* `mul_spillUniv_mul_two_pow_le`, `spillUniv_mul_two_pow_div_le_rat`,
  `memBits_add_logb_spillUniv_le`, `pow_spillUniv_mul_two_pow_le_three_mul`,
  `clog_mul_spillUniv_pow_add_le`: bit-redundancy bounds in `ℕ`, `ℚ`, `ℝ`, and `Nat.clog 2`.

## References

* [M. Pătrașcu, *Succincter*][Patrascu2008]
* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.Spillover

/-- Number of raw memory bits `M = ⌊log₂(X / r_sp)⌋` in the power-of-two spillover split of
`Fin X` with parameter `r_sp` (equals `0` when `X ≤ r_sp`, [LiLiangYuZhou2024, Footnote 4]). -/
@[expose]
def memBits (X r_sp : ℕ) : ℕ :=
  Nat.log 2 (X / r_sp)

/-- Spillover universe size `K = ⌈X / 2 ^ M⌉` for universe `X` and parameter `r_sp`. -/
@[expose, wram_arith]
def spillUniv (X r_sp : ℕ) : ℕ :=
  (X + 2 ^ memBits X r_sp - 1) / 2 ^ memBits X r_sp

@[simp]
theorem memBits_of_le {X r_sp : ℕ} (h : X ≤ r_sp) : memBits X r_sp = 0 :=
  Nat.log_of_lt <| (Nat.div_le_of_le_mul (by omega : X ≤ r_sp * 1)).trans_lt Nat.one_lt_two

/-- `memBits X r_sp` equals `Nat.log 2 (X / r_sp)` definitionally. -/
theorem memBits_eq_log_div (X r_sp : ℕ) : memBits X r_sp = Nat.log 2 (X / r_sp) :=
  rfl

@[simp]
theorem spillUniv_of_le {X r_sp : ℕ} (h : X ≤ r_sp) : spillUniv X r_sp = X := by
  simp [spillUniv, memBits_of_le h]

/-- `K * 2 ^ M` covers `X`. -/
theorem le_spillUniv_mul_two_pow (X r_sp : ℕ) :
    X ≤ spillUniv X r_sp * 2 ^ memBits X r_sp := by
  have := Nat.lt_div_mul_add (a := X + 2 ^ memBits X r_sp - 1) (Nat.two_pow_pos (memBits X r_sp))
  have := Nat.two_pow_pos (memBits X r_sp)
  wram_omega

/-- `K * 2 ^ M` overshoots `X` by strictly less than `2 ^ M`. -/
theorem spillUniv_mul_two_pow_lt (X r_sp : ℕ) :
    spillUniv X r_sp * 2 ^ memBits X r_sp < X + 2 ^ memBits X r_sp := by
  have := Nat.div_mul_le_self (X + 2 ^ memBits X r_sp - 1) (2 ^ memBits X r_sp)
  have := Nat.two_pow_pos (memBits X r_sp)
  wram_omega

theorem spillUniv_pos {X : ℕ} (hX : 1 ≤ X) (r_sp : ℕ) : 0 < spillUniv X r_sp :=
  Nat.pos_of_mul_pos_right (hX.trans (le_spillUniv_mul_two_pow X r_sp))

theorem encode_div_lt {X : ℕ} (r_sp : ℕ) (x : Fin X) :
    x.val / 2 ^ memBits X r_sp < spillUniv X r_sp :=
  Nat.div_lt_of_lt_mul <|
    (x.isLt.trans_le (le_spillUniv_mul_two_pow _ _)).trans_eq (Nat.mul_comm _ _)

/-- Encode `x : Fin X` into spillover index `k = x / 2 ^ M` and memory word `m = x % 2 ^ M`. -/
@[expose]
def encode {X : ℕ} (r_sp : ℕ) (x : Fin X) :
    Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp) :=
  (⟨x.val / 2 ^ memBits X r_sp, encode_div_lt r_sp x⟩,
   ⟨x.val % 2 ^ memBits X r_sp, Nat.mod_lt x.val (Nat.two_pow_pos _)⟩)

/-- Reconstruct the raw natural number `k * 2 ^ M + m` from a `(k, m)` spillover pair. -/
@[expose]
def decodeVal {X r_sp : ℕ} : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp) → ℕ
  | (k, m) => k.val * 2 ^ memBits X r_sp + m.val

/-- Checked partial inverse of `encode`, returning `some x` when `k * 2 ^ M + m < X`. -/
@[expose]
def decode? {X : ℕ} (r_sp : ℕ)
    (km : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp)) : Option (Fin X) :=
  if h : decodeVal km < X then some ⟨decodeVal km, h⟩ else none

@[simp]
theorem decodeVal_encode {X : ℕ} (r_sp : ℕ) (x : Fin X) :
    decodeVal (encode r_sp x) = x.val := by
  rw [encode, decodeVal, Nat.mul_comm, Nat.div_add_mod]

theorem decodeVal_injective (X r_sp : ℕ) :
    Function.Injective (decodeVal (X := X) (r_sp := r_sp)) := by
  rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
  dsimp only [decodeVal] at h
  have hk : k₁.val = k₂.val := by nlinarith [m₁.isLt, m₂.isLt]
  exact Prod.ext (Fin.ext hk) (Fin.ext (Nat.add_left_cancel (hk ▸ h)))

@[simp]
theorem encode_decodeVal {X r_sp : ℕ}
    (km : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp)) (h : decodeVal km < X) :
    encode r_sp ⟨decodeVal km, h⟩ = km :=
  decodeVal_injective X r_sp (decodeVal_encode r_sp ⟨decodeVal km, h⟩)

theorem encode_injective {X : ℕ} (r_sp : ℕ) :
    Function.Injective (encode (X := X) r_sp) := fun _ _ h =>
  Fin.ext (by simpa using congrArg decodeVal h)

@[simp]
theorem decode?_encode {X : ℕ} (r_sp : ℕ) (x : Fin X) :
    decode? r_sp (encode r_sp x) = some x := by
  simp [decode?, x.isLt]

theorem decode?_eq_some_iff {X : ℕ} (r_sp : ℕ)
    (km : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp)) (x : Fin X) :
    decode? r_sp km = some x ↔ encode r_sp x = km := by
  refine ⟨fun h => ?_, fun h => h ▸ decode?_encode r_sp x⟩
  simp only [decode?, dite_eq_iff, Option.some.injEq, reduceCtorEq, exists_false, or_false] at h
  obtain ⟨hlt, rfl⟩ := h
  exact encode_decodeVal km hlt

/-- Exact bijection between `Fin X` and valid spillover pairs `{km // decodeVal km < X}`. -/
def equiv (X r_sp : ℕ) :
    Fin X ≃ { km : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp) // decodeVal km < X } where
  toFun x := ⟨encode r_sp x, by simp [x.isLt]⟩
  invFun km := ⟨decodeVal km.val, km.property⟩
  left_inv x := Fin.ext (decodeVal_encode r_sp x)
  right_inv km := Subtype.ext (encode_decodeVal km.val km.property)

@[simp]
theorem coe_equiv {X r_sp : ℕ} (x : Fin X) :
    (equiv X r_sp x).val = encode r_sp x := by
  simp [equiv]

@[simp]
theorem val_equiv_symm {X r_sp : ℕ}
    (km : { km : Fin (spillUniv X r_sp) × Fin (2 ^ memBits X r_sp) // decodeVal km < X }) :
    ((equiv X r_sp).symm km).val = decodeVal km.val := by
  simp [equiv]

/-! ### Spillover universe and bit-redundancy bounds (Lemma 3.8) -/

private theorem mul_two_pow_memBits_le {X r_sp : ℕ} (hr : r_sp ≤ X) :
    r_sp * 2 ^ memBits X r_sp ≤ X := by
  rcases Nat.eq_zero_or_pos r_sp with rfl | hr0
  · simp
  · exact (Nat.mul_le_mul_left r_sp (Nat.pow_log_le_self 2 (Nat.div_pos hr hr0).ne')).trans
      (Nat.mul_div_le X r_sp)

/-- When `r_sp ≤ X`, `r_sp ≤ spillUniv X r_sp`. -/
theorem le_spillUniv_of_le {X r_sp : ℕ} (hrX : r_sp ≤ X) :
    r_sp ≤ spillUniv X r_sp :=
  Nat.le_of_mul_le_mul_right ((mul_two_pow_memBits_le hrX).trans (le_spillUniv_mul_two_pow X r_sp))
    (Nat.two_pow_pos _)

/-- When `r_sp * 2 ^ M < X` (for `r_sp ≤ X`, i.e. when `X ≠ r_sp * 2 ^ M`),
`r_sp < spillUniv X r_sp`. -/
theorem lt_spillUniv_of_mul_two_pow_lt {X r_sp : ℕ} (h : r_sp * 2 ^ memBits X r_sp < X) :
    r_sp < spillUniv X r_sp :=
  Nat.lt_of_mul_lt_mul_right (h.trans_le (le_spillUniv_mul_two_pow X r_sp))

/-- Upper bound `K ≤ 2 * r_sp` in Lemma 3.8. -/
theorem spillUniv_le_two_mul {X r_sp : ℕ} (hr : 1 ≤ r_sp) :
    spillUniv X r_sp ≤ 2 * r_sp := by
  have hlog : X / r_sp < 2 * 2 ^ memBits X r_sp := by
    simpa only [memBits_eq_log_div, Nat.pow_succ'] using
      Nat.lt_pow_succ_log_self Nat.one_lt_two (X / r_sp)
  have hXlt : X < 2 * r_sp * 2 ^ memBits X r_sp := by
    nlinarith [Nat.div_add_mod X r_sp, Nat.mod_lt X hr]
  exact Nat.le_of_lt_succ <| Nat.div_lt_of_lt_mul <| by
    have := Nat.two_pow_pos (memBits X r_sp)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.mul_comm (2 ^ _)]
    omega

/-- Exact multiplicative `ℕ` redundancy bound: `r_sp * (K * 2 ^ M) ≤ (r_sp + 1) * X`. -/
theorem mul_spillUniv_mul_two_pow_le (X r_sp : ℕ) :
    r_sp * (spillUniv X r_sp * 2 ^ memBits X r_sp) ≤ (r_sp + 1) * X := by
  by_cases hXr : X ≤ r_sp
  · rw [spillUniv_of_le hXr, memBits_of_le hXr]
    nlinarith
  · nlinarith [mul_two_pow_memBits_le (Nat.le_of_not_ge hXr), spillUniv_mul_two_pow_lt X r_sp]

/-- Rational ratio form of Lemma 3.8: `(K * 2 ^ M) / X ≤ 1 + 1 / r_sp`. -/
theorem spillUniv_mul_two_pow_div_le_rat {X r_sp : ℕ} (hX : 1 ≤ X) (hr : 1 ≤ r_sp) :
    ((spillUniv X r_sp * 2 ^ memBits X r_sp : ℕ) : ℚ) / X ≤ 1 + 1 / r_sp := by
  have hnat : (r_sp : ℚ) * (spillUniv X r_sp * 2 ^ memBits X r_sp : ℕ) ≤ ((r_sp : ℚ) + 1) * X := by
    exact_mod_cast mul_spillUniv_mul_two_pow_le X r_sp
  have hX0 : (0 : ℚ) < X := by positivity
  have hr0 : (0 : ℚ) < r_sp := by positivity
  rw [div_le_iff₀ hX0]
  nlinarith [show (1 + 1 / (r_sp : ℚ)) * X * r_sp = ((r_sp : ℚ) + 1) * X by field_simp]

/-- When `X ≤ r_sp`, the spillover representation incurs zero bit redundancy (`Footnote 4`). -/
theorem memBits_add_logb_spillUniv_eq_of_le {X r_sp : ℕ} (hXr : X ≤ r_sp) :
    (memBits X r_sp : ℝ) + Real.logb 2 (spillUniv X r_sp) = Real.logb 2 X := by
  simp [memBits_of_le hXr, spillUniv_of_le hXr]

/-- Logarithmic bit-redundancy bound (`Lemma 3.8` of Li–Liang–Yu–Zhou 2024; `Lemma 3` of
Pătrașcu 2008): `M + log₂ K ≤ log₂ X + 2 / r_sp`. -/
theorem memBits_add_logb_spillUniv_le {X r_sp : ℕ} (hX : 1 ≤ X) (hr : 1 ≤ r_sp) :
    (memBits X r_sp : ℝ) + Real.logb 2 (spillUniv X r_sp) ≤ Real.logb 2 X + 2 / (r_sp : ℝ) := by
  have hKpos : (0 : ℝ) < spillUniv X r_sp := by exact_mod_cast spillUniv_pos hX r_sp
  have hXpos : (0 : ℝ) < X := by positivity
  have hprod_le : (spillUniv X r_sp : ℝ) * (2 : ℝ) ^ memBits X r_sp ≤
      X * (1 + 1 / (r_sp : ℝ)) := by
    have hq := (Rat.cast_le (K := ℝ)).mpr (spillUniv_mul_two_pow_div_le_rat hX hr)
    push_cast at hq
    rwa [div_le_iff₀ hXpos, mul_comm (1 + _)] at hq
  have hlog2 : Real.log (1 + 1 / (r_sp : ℝ)) ≤ 2 / (r_sp : ℝ) * Real.log 2 := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left, div_mul_eq_mul_div]
    gcongr
    linarith [Real.log_two_gt_d9]
  have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Real.logb, Real.logb, ← mul_le_mul_iff_left₀ h2, add_mul, add_mul,
    div_mul_cancel₀ _ h2.ne', div_mul_cancel₀ _ h2.ne']
  real_log [hprod_le]

/-- Batch `ℕ` bound across `n` payloads at spillover parameter `r_sp = n`:
`(K * 2 ^ M) ^ n ≤ 3 * X ^ n` (since `(1 + 1 / n) ^ n ≤ e < 3`). -/
theorem pow_spillUniv_mul_two_pow_le_three_mul {X n : ℕ} (hn : 1 ≤ n) :
    (spillUniv X n * 2 ^ memBits X n) ^ n ≤ 3 * X ^ n := by
  have hpow_nat : (n + 1) ^ n ≤ 3 * n ^ n := by
    have h1n : (1 + 1 / (n : ℝ)) ^ n ≤ 3 :=
      (Real.one_add_div_pow_le_exp (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
        Real.exp_one_lt_three.le
    have hmul := mul_le_mul_of_nonneg_right h1n (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ n)
    rw [← mul_pow, show (1 + 1 / (n : ℝ)) * n = n + 1 by field_simp] at hmul
    exact_mod_cast hmul
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (n := n) hn)
  calc n ^ n * (spillUniv X n * 2 ^ memBits X n) ^ n
      = (n * (spillUniv X n * 2 ^ memBits X n)) ^ n := (Nat.mul_pow _ _ _).symm
    _ ≤ ((n + 1) * X) ^ n := Nat.pow_le_pow_left (mul_spillUniv_mul_two_pow_le X n) n
    _ = (n + 1) ^ n * X ^ n := Nat.mul_pow _ _ _
    _ ≤ 3 * n ^ n * X ^ n := Nat.mul_le_mul_right _ hpow_nat
    _ = n ^ n * (3 * X ^ n) := by ring

/-- Ceiling-logarithm batch bound: combining a header factor `A ≥ 1` (such as `C(U', n)`) with `n`
spillovers of universe `K = spillUniv X n` and `n * M` memory bits adds at most `2` bits over the
exact information-theoretic ceiling `⌈log₂ (A * X ^ n)⌉`. -/
theorem clog_mul_spillUniv_pow_add_le {A X n : ℕ} (hA : 1 ≤ A) (hX : 1 ≤ X) (hn : 1 ≤ n) :
    Nat.clog 2 (A * spillUniv X n ^ n) + n * memBits X n ≤ Nat.clog 2 (A * X ^ n) + 2 := by
  have hK := spillUniv_pos hX n
  rw [← Nat.clog_mul_base_pow Nat.one_lt_two (by positivity) (n * memBits X n),
    ← Nat.clog_mul_base_pow Nat.one_lt_two (by positivity) 2]
  refine Nat.clog_mono_right 2 ?_
  calc A * spillUniv X n ^ n * 2 ^ (n * memBits X n)
      = A * (spillUniv X n * 2 ^ memBits X n) ^ n := by
        rw [Nat.pow_mul', Nat.mul_assoc, ← Nat.mul_pow]
    _ ≤ A * (3 * X ^ n) := Nat.mul_le_mul_left A (pow_spillUniv_mul_two_pow_le_three_mul hn)
    _ ≤ A * X ^ n * 2 ^ 2 :=
        (by ring : A * (3 * X ^ n) = A * X ^ n * 3).trans_le (Nat.mul_le_mul_left _ (by decide))

end Cslib.DataStructure.Dictionary.Spillover
