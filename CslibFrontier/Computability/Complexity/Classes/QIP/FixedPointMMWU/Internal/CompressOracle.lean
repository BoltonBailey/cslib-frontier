/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Params
public import CslibFrontier.Computability.Complexity.Classes.QIP.Parallelization.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.SqrtRatio
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Arithmetic, Query Reduction, and Certificates for `QIP` Oracle Compression

Internal lower-layer support module for `QIP` round-compressed oracle evaluation, providing:

* exact integer floor rounding `floorMulTwoPowDivSqrt2 x p h = ⌊x / (√2) ^ h * 2 ^ p⌋` via
  exponent clamping and `Nat.sqrt`, together with a polynomial-space certificate
  requiring no polynomial value bound on `h` (exponents at least the bit length of
  `(x.natAbs * 2 ^ p) ^ 2` are clamped to `0` and collapse directly to `0` or `-1` without
  computing `2 ^ h`);
* binary bit-length bound and polynomial-time certificate for `Cslib.Quantum.halvingDepth`, plus
  per-level register metadata (`LevelMeta`, `compressedMeta`), its polynomial encoded-length bound
  and polynomial-time certificate;
* the sum-free syntactic query reduction (`ReducedQueryKind`, `ReducedQuery`, `unhalveEntry`,
  `unhalvePure`, `padOneQuery`, `padTwoQuery`, `compressStepQuery`), its recursion identity, and
  polynomial-time certificates;
* the inverse-gap bound `qip3FpGapInv_compressed_le` and polynomial-time certificate for the
  compressed soundness threshold `1 - (1 - s) / m ^ 2`.

## Main definitions

* `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2`: guarded exact integer floor of
  `x / (√2) ^ h * 2 ^ p`.
* `Cslib.Quantum.FixedPointMMWU.Internal.LevelMeta`,
  `Cslib.Quantum.FixedPointMMWU.Internal.compressedMeta`: per-level and compressed register
  metadata.
* `Cslib.Quantum.FixedPointMMWU.Internal.ReducedQueryKind`,
  `Cslib.Quantum.FixedPointMMWU.Internal.ReducedQuery`,
  `Cslib.Quantum.FixedPointMMWU.Internal.HalveSideCoords`,
  `Cslib.Quantum.FixedPointMMWU.Internal.HalveSideCoords.decode`,
  `Cslib.Quantum.FixedPointMMWU.Internal.compressStepQuery`: single-term compressed-query
  reduction and shared `(HalveVReg, HalveMReg)` coordinate decoding.

## Main results

* `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2_eq_floor`,
  `Cslib.Quantum.FixedPointMMWU.Internal.floorMulTwoPowDivSqrt2_ps`: exactness and
  polynomial-space computability of `floorMulTwoPowDivSqrt2`.
* `Cslib.Quantum.FixedPointMMWU.Internal.compressedMeta_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.unhalvePure_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.padQuery_pt`,
  `Cslib.Quantum.FixedPointMMWU.Internal.finishUnhalve_pt`: polynomial-time certificates for
  metadata and sum-free query reduction.
* `Cslib.Quantum.FixedPointMMWU.Internal.qip3FpGapInv_compressed_le`: polynomial inverse-gap bound
  after `m`-to-`3` compression.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
-/

public section

namespace Cslib.Quantum.FixedPointMMWU.Internal

open Turing.MultiTapeTM

/-! ### Exact Floor Rounding of `x / (√2) ^ h * 2 ^ p` -/

/-- Guarded integer-square-root rounding step for `floorMulTwoPowDivSqrt2`, taking the squared
scaled numerator `n = (x.natAbs * 2 ^ p) ^ 2`, exponent `h`, and pre-clamped denominator
`d = 2 ^ (if n.size ≤ h then 0 else h)`. When `n.size ≤ h`, the output collapses immediately to
`-1` (for `x < 0`) or `0` without inspecting `d`. -/
private def floorSqrt2Core (x : ℤ) (n h d : ℕ) : ℤ :=
  if n.size ≤ h then
    if x < 0 then -1 else 0
  else
    let q := Nat.sqrt (n / d)
    if x < 0 then
      if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)
    else
      (q : ℤ)

/-- Exact integer floor `⌊(x : ℝ) / (√2) ^ h * 2 ^ p⌋`, computed uniformly for even and odd `h`
with the exponent clamped to `0` whenever `((x.natAbs * 2 ^ p) ^ 2).size ≤ h` so `2 ^ h` is never
computed for out-of-range `h`. -/
def floorMulTwoPowDivSqrt2 (x : ℤ) (p h : ℕ) : ℤ :=
  let s := x.natAbs * 2 ^ p
  let n := s * s
  floorSqrt2Core x n h (2 ^ (if n.size ≤ h then 0 else h))

private theorem sqrt_div_two_pow_bounds (a p h : ℕ) :
    let n := (a * 2 ^ p) * (a * 2 ^ p)
    let d := 2 ^ h
    let q := Nat.sqrt (n / d)
    let r : ℝ := (a : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
    (q : ℝ) ≤ r ∧ r < (q : ℝ) + 1 ∧ (q * q * d = n → (q : ℝ) = r) ∧
      (q * q * d ≠ n → (q : ℝ) < r) := by
  intro n d q r
  have hd_pos : 0 < d := Nat.two_pow_pos h
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hr0 : 0 ≤ r := by positivity
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hsq2 : ((Real.sqrt 2) ^ h) ^ 2 = (d : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    simp [d]
  have hsqrt_pow : Real.sqrt (d : ℝ) = (Real.sqrt 2) ^ h :=
    (Real.sqrt_eq_iff_eq_sq hdR.le (by positivity)).mpr hsq2.symm
  have hq_floor : q = ⌊r⌋₊ := by
    have hbridge := Cslib.ForMathlib.Nat.sqrt_div_eq_floor_div_sqrt (a * 2 ^ p) d
    rw [sq] at hbridge
    refine hbridge.trans ?_
    congr 1
    rw [hsqrt_pow]
    push_cast
    ring
  obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff hr0).mp hq_floor.symm
  have hrsq : r ^ 2 = (n : ℝ) / (d : ℝ) := by
    have hpow : r ^ 2 = ((a : ℝ) * (2 : ℝ) ^ p) ^ 2 / ((Real.sqrt 2) ^ h) ^ 2 := by
      dsimp only [r]
      ring
    rw [hpow, hsq2]
    congr 1
    simp [n, sq]
  refine ⟨hlo, hhi, fun heq => ?_, fun hne => lt_of_le_of_ne hlo fun hqr => hne ?_⟩
  · have hsq : (q : ℝ) ^ 2 = r ^ 2 := by
      rw [hrsq, eq_div_iff hdR.ne']
      exact_mod_cast (show q ^ 2 * d = n by simpa only [sq] using heq)
    nlinarith
  · have hsq : (q : ℝ) ^ 2 * (d : ℝ) = (n : ℝ) := by
      rw [← eq_div_iff hdR.ne', ← hrsq, hqr]
    have hnat : q ^ 2 * d = n := by exact_mod_cast hsq
    simpa only [sq] using hnat

/-- `floorMulTwoPowDivSqrt2` equals the exact real floor `⌊x / (√2) ^ h * 2 ^ p⌋`. -/
theorem floorMulTwoPowDivSqrt2_eq_floor (x : ℤ) (p h : ℕ) :
    floorMulTwoPowDivSqrt2 x p h = ⌊(x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p⌋ := by
  set n := (x.natAbs * 2 ^ p) * (x.natAbs * 2 ^ p)
  set d := 2 ^ h
  set q := Nat.sqrt (n / d)
  set r : ℝ := (x.natAbs : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p
  obtain ⟨hlo, hhi, heq_imp, hne_imp⟩ := sqrt_div_two_pow_bounds x.natAbs p h
  have hdef : floorMulTwoPowDivSqrt2 x p h =
      if x < 0 then (if q * q * d = n then -(q : ℤ) else -((q + 1 : ℕ) : ℤ)) else (q : ℤ) := by
    change (if n.size ≤ h then (if x < 0 then -1 else 0) else
      let q' := Nat.sqrt (n / 2 ^ (if n.size ≤ h then 0 else h))
      if x < 0 then (if q' * q' * 2 ^ (if n.size ≤ h then 0 else h) = n then -(q' : ℤ)
        else -((q' + 1 : ℕ) : ℤ)) else (q' : ℤ)) = _
    by_cases hle : n.size ≤ h
    · have hlt : n < d :=
        (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      have hq0 : q = 0 := by simp [q, Nat.div_eq_of_lt hlt]
      by_cases hx : x < 0
      · have hs : 0 < x.natAbs * 2 ^ p :=
          Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_lt hx)) (Nat.two_pow_pos p)
        have hn : 0 ≠ n := (Nat.mul_pos hs hs).ne
        simp [hle, hx, hq0, hn]
      · simp [hle, hx, hq0]
    · simp only [hle, ↓reduceIte, d, q]
  rw [hdef, eq_comm, Int.floor_eq_iff]
  by_cases hx : x < 0
  · have hxR : (x : ℝ) = -(x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hx, Int.cast_neg, neg_neg]
    have hval : (x : ℝ) / (Real.sqrt 2) ^ h * (2 : ℝ) ^ p = -r := by
      simp only [hxR, r, neg_div, neg_mul]
    rw [hval, ite_eq_left hx]
    by_cases heq : q * q * d = n
    · have hqr : (q : ℝ) = r := heq_imp heq
      rw [ite_eq_left heq, Int.cast_neg, Int.cast_natCast]
      constructor <;> linarith
    · have hqr : (q : ℝ) < r := hne_imp heq
      rw [ite_eq_right heq, Int.cast_neg, Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith
  · have hxR : (x : ℝ) = (x.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hx)]
    rw [hxR, ite_eq_right hx, Int.cast_natCast]
    exact ⟨hlo, hhi⟩

/-! ### Halving Depth and Per-Level Metadata -/

/-- `halvingDepth m` is bounded by the binary bit length `m.size` for every `m`. -/
private theorem halvingDepth_le_size (m : ℕ) : halvingDepth m ≤ m.size := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [halvingDepth_of_lt_four]
  · have hlt : 2 ^ halvingDepth m < 2 ^ m.size :=
      (two_pow_halvingDepth_le hm).trans_lt (Nat.lt_size_self m)
    exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp hlt).le

/-- Message count, register dimensions, and initial basis indices at one halving level. -/
structure LevelMeta where
  /-- Message count at this level. -/
  msg : ℕ
  /-- Private-register dimension. -/
  dV : ℕ
  /-- Message-register dimension. -/
  dM : ℕ
  /-- Initial private-register index. -/
  v0 : ℕ
  /-- Initial message-register index. -/
  m0 : ℕ

/-- Right-nested framed binary encoding of `LevelMeta`. -/
enc_structure encLevelMeta : LevelMeta where
  msg : encNat, dV : encNat, dM : encNat, v0 : encNat, m0 : encNat

/-- Advance `LevelMeta` by one round-halving step (identity once `msg < 4`). -/
private def halveMetaStep (s : LevelMeta) : LevelMeta :=
  if 4 ≤ s.msg then
    ⟨halveMessages s.msg, 8 * s.dV, 2 * (s.dV * s.dM), 8 * s.v0, 2 * (s.m0 * s.dV + s.v0)⟩
  else
    s

/-- Metadata after `j` applications of `halveMetaStep`. -/
private def levelAt (s : LevelMeta) (j : ℕ) : LevelMeta :=
  halveMetaStep^[j] s

private theorem levelAt_zero (s : LevelMeta) : levelAt s 0 = s := rfl

private theorem levelAt_succ (s : LevelMeta) (j : ℕ) :
    levelAt s (j + 1) = levelAt (halveMetaStep s) j :=
  Function.iterate_succ_apply halveMetaStep j s

private theorem levelAt_msg_le (s : LevelMeta) (j : ℕ) : (levelAt s j).msg ≤ s.msg := by
  induction j generalizing s with
  | zero => exact le_rfl
  | succ j ih =>
    rw [levelAt_succ]
    refine (ih _).trans ?_
    dsimp only [halveMetaStep]
    split_ifs with h
    · exact (halveMessages_lt h).le
    · exact le_rfl

private theorem levelAt_eq_of_lt_four {s : LevelMeta} (hs : s.msg < 4) (j : ℕ) :
    levelAt s j = s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [levelAt_succ, show halveMetaStep s = s by simp [halveMetaStep, show ¬ 4 ≤ s.msg by omega],
      ih]

private theorem levelAt_eq_of_depth_le (s : LevelMeta) {j : ℕ} (hj : halvingDepth s.msg ≤ j) :
    levelAt s j = levelAt s (halvingDepth s.msg) := by
  induction j generalizing s with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj]
  | succ j ih =>
    by_cases h4 : 4 ≤ s.msg
    · rw [halvingDepth_of_four_le h4] at hj ⊢
      rw [levelAt_succ, levelAt_succ]
      have hmsg : (halveMetaStep s).msg = halveMessages s.msg := by simp [halveMetaStep, h4]
      rw [← hmsg] at hj ⊢
      exact ih (halveMetaStep s) (Nat.le_of_succ_le_succ hj)
    · rw [halvingDepth_of_lt_four (by omega), levelAt_zero, levelAt_eq_of_lt_four (by omega)]

/-- Metadata of the `3`-message compressed verifier (for `1 ≤ m`, output `msg = 3`; leaving
`m = 0` unchanged). -/
def compressedMeta (m dV dM v0 m0 : ℕ) : LevelMeta :=
  if 4 ≤ m then
    levelAt ⟨m, dV, dM, v0, m0⟩ (halvingDepth m)
  else if m = 2 then
    ⟨3, dV * dM, dM, v0 * dM + m0, m0⟩
  else
    ⟨if m = 0 then 0 else 3, dV, dM, v0, m0⟩

/-- `compressedMeta` on `0` messages passes `⟨0, dV, dM, v0, m0⟩` through unchanged. -/
@[simp] theorem compressedMeta_zero (dV dM v0 m0 : ℕ) :
    compressedMeta 0 dV dM v0 m0 = ⟨0, dV, dM, v0, m0⟩ := by
  simp [compressedMeta]

/-- `compressedMeta` on `1` message outputs `msg = 3` and preserves register metadata. -/
@[simp] theorem compressedMeta_one (dV dM v0 m0 : ℕ) :
    compressedMeta 1 dV dM v0 m0 = ⟨3, dV, dM, v0, m0⟩ := by
  simp [compressedMeta]

/-- `compressedMeta` on `2` messages outputs `msg = 3` and folds `MReg` into `VReg`. -/
@[simp] theorem compressedMeta_two (dV dM v0 m0 : ℕ) :
    compressedMeta 2 dV dM v0 m0 = ⟨3, dV * dM, dM, v0 * dM + m0, m0⟩ := by
  simp [compressedMeta]

/-- `compressedMeta` on `3` messages outputs `⟨3, dV, dM, v0, m0⟩`. -/
@[simp] theorem compressedMeta_three (dV dM v0 m0 : ℕ) :
    compressedMeta 3 dV dM v0 m0 = ⟨3, dV, dM, v0, m0⟩ := by
  simp [compressedMeta]

/-- One-step recursion equation for `compressedMeta` when `4 ≤ m`. -/
theorem compressedMeta_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM v0 m0 : ℕ) :
    compressedMeta m dV dM v0 m0 =
      compressedMeta (halveMessages m) (8 * dV) (2 * (dV * dM)) (8 * v0)
        (2 * (m0 * dV + v0)) := by
  have hstep : halveMetaStep ⟨m, dV, dM, v0, m0⟩ =
      ⟨halveMessages m, 8 * dV, 2 * (dV * dM), 8 * v0, 2 * (m0 * dV + v0)⟩ := by
    simp [halveMetaStep, hm]
  have h3 := three_le_halveMessages hm
  dsimp only [compressedMeta]
  rw [ite_eq_left hm, halvingDepth_of_four_le hm, levelAt_succ, hstep]
  by_cases h4 : 4 ≤ halveMessages m
  · rw [ite_eq_left h4]
  · rw [ite_eq_right h4, ite_eq_right (by omega), halvingDepth_of_lt_four (by omega), levelAt_zero,
      ite_eq_right (by omega)]
    simp only [show halveMessages m = 3 by omega]

/-- For every `1 ≤ m`, `compressedMeta` outputs compressed message count `msg = 3`. -/
theorem compressedMeta_msg {m : ℕ} (hm : 1 ≤ m) (dV dM v0 m0 : ℕ) :
    (compressedMeta m dV dM v0 m0).msg = 3 := by
  induction m using Nat.strong_induction_on generalizing dV dM v0 m0 with
  | ind m ih =>
    by_cases h4 : 4 ≤ m
    · rw [compressedMeta_of_four_le h4]
      exact ih (halveMessages m) (halveMessages_lt h4)
        (le_trans (by decide) (three_le_halveMessages h4)) _ _ _ _
    · match m with
      | 0 => omega
      | 1 => simp
      | 2 => simp
      | 3 => simp
      | _ + 4 => omega

/-- The `ok` bit (bit 1) of a low-bit-packed `HalveVReg` index. -/
@[expose, reducible] def halveOkBit (x : ℕ) : Bool :=
  decide (x / 2 % 2 = 1)

/-! ### Sum-Free Syntactic Query Reduction -/

/-- Outcome tag of reducing a compressed verifier-step entry query to the base verifier. -/
inductive ReducedQueryKind where
  /-- The matrix entry is identically `0`. -/
  | zero
  /-- The matrix entry is the real constant `(-1) ^ neg / (√2) ^ hPow`. -/
  | const
  /-- The matrix entry is `(-1) ^ neg / (√2) ^ hPow` times the (optionally conjugated)
  base entry. -/
  | base
  deriving @[expose] DecidableEq, Inhabited

private def ReducedQueryKind.toNat : ReducedQueryKind → ℕ
  | .zero => 0
  | .const => 1
  | .base => 2

private theorem ReducedQueryKind.toNat_injective : Function.Injective ReducedQueryKind.toNat := by
  intro a b h
  cases a <;> cases b <;> simp_all [ReducedQueryKind.toNat]

/-- `ReducedQueryKind` has three constructors and is therefore finite. -/
instance : Finite ReducedQueryKind :=
  Finite.of_injective (fun k : ReducedQueryKind => (⟨k.toNat, by cases k <;> decide⟩ : Fin 3))
    fun _ _ h => ReducedQueryKind.toNat_injective (congrArg Fin.val h)

/-- Binary encoding of `ReducedQueryKind` via `0, 1, 2`. -/
def encReducedQueryKind : ReducedQueryKind ↪ List Bool :=
  ⟨fun k => encNat k.toNat,
    fun _ _ h => ReducedQueryKind.toNat_injective (encNat.injective h)⟩

private theorem length_encReducedQueryKind_le (k : ReducedQueryKind) :
    (encReducedQueryKind k).length ≤ 2 := by
  cases k <;> decide

/-- Single-term symbolic representation of a compressed verifier-step matrix entry in terms of at
most one base-verifier entry `(stepIdx, rowV, rowM, colV, colM)`. -/
structure ReducedQuery where
  /-- Whether the entry is zero, a constant `±1 / (√2) ^ hPow`, or a scaled base entry. -/
  kind : ReducedQueryKind
  /-- Sign flag: `true` multiplies by `-1`. -/
  neg : Bool
  /-- Accumulated denominator exponent of `√2`. -/
  hPow : ℕ
  /-- Conjugation flag applied to the base entry when `kind = .base`. -/
  conj : Bool
  /-- Base verifier step index. -/
  stepIdx : ℕ
  /-- Base row private-register index. -/
  rowV : ℕ
  /-- Base row message-register index. -/
  rowM : ℕ
  /-- Base column private-register index. -/
  colV : ℕ
  /-- Base column message-register index. -/
  colM : ℕ
  deriving @[expose] DecidableEq, Inhabited

/-- Right-nested framed binary encoding of `ReducedQuery`. -/
enc_structure encReducedQuery : ReducedQuery where
  kind : encReducedQueryKind, neg : encBool, hPow : encNat, conj : encBool,
  stepIdx : encNat, rowV : encNat, rowM : encNat, colV : encNat, colM : encNat

/-- The identically zero `ReducedQuery`. -/
@[expose] def ReducedQuery.mkZero : ReducedQuery :=
  ⟨.zero, false, 0, false, 0, 0, 0, 0, 0⟩

/-- A constant `(-1) ^ neg / (√2) ^ hPow` `ReducedQuery`. -/
@[expose] def ReducedQuery.mkConst (neg : Bool) (hPow : ℕ) : ReducedQuery :=
  ⟨.const, neg, hPow, false, 0, 0, 0, 0, 0⟩

/-- An unscaled, unconjugated base `ReducedQuery` at `(t, rV, rM, cV, cM)`. -/
@[expose] def ReducedQuery.ofCoords (t rV rM cV cM : ℕ) : ReducedQuery :=
  ⟨.base, false, 0, false, t, rV, rM, cV, cM⟩

/-- In-bounds predicate for the base coordinates of a `ReducedQuery` (or raw query). -/
@[expose] def coordsInBounds (m dV dM t rV rM cV cM : ℕ) : Prop :=
  t < m / 2 + 1 ∧ rV < dV ∧ rM < dM ∧ cV < dV ∧ cM < dM

/-- Real scalar factor `(-1) ^ neg / (√2) ^ hPow` in `ℂ`. -/
@[expose] noncomputable def sqrt2Factor (neg : Bool) (hPow : ℕ) : ℂ :=
  (if neg then (-1 : ℂ) else 1) / ((Real.sqrt 2 : ℝ) : ℂ) ^ hPow

/-- Evaluate a `ReducedQuery` against a base entry function `f t rV rM cV cM : ℂ`. -/
@[expose] noncomputable def ReducedQuery.eval (rq : ReducedQuery)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  match rq.kind with
  | .zero => 0
  | .const => sqrt2Factor rq.neg rq.hPow
  | .base =>
    let z := f rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM
    sqrt2Factor rq.neg rq.hPow * (if rq.conj then star z else z)

/-- Substitute `inner` for the base entry of `outer` when `outer.kind = .base`. -/
@[expose] def ReducedQuery.compose (outer inner : ReducedQuery) : ReducedQuery :=
  match outer.kind with
  | .zero => outer
  | .const => outer
  | .base =>
    match inner.kind with
    | .zero => .mkZero
    | .const => .mkConst (xor outer.neg inner.neg) (outer.hPow + inner.hPow)
    | .base => ⟨.base, xor outer.neg inner.neg, outer.hPow + inner.hPow,
        xor outer.conj inner.conj, inner.stepIdx, inner.rowV, inner.rowM, inner.colV, inner.colM⟩

private theorem star_sqrt2Factor (neg : Bool) (hPow : ℕ) :
    star (sqrt2Factor neg hPow) = sqrt2Factor neg hPow := by
  dsimp only [sqrt2Factor]
  rw [Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal]
  cases neg <;> simp

private theorem sqrt2Factor_mul (n₁ n₂ : Bool) (h₁ h₂ : ℕ) :
    sqrt2Factor n₁ h₁ * sqrt2Factor n₂ h₂ = sqrt2Factor (xor n₁ n₂) (h₁ + h₂) := by
  dsimp only [sqrt2Factor]
  rw [div_mul_div_comm, ← pow_add]
  cases n₁ <;> cases n₂ <;> simp

/-- Soundness of `ReducedQuery.compose`. -/
theorem ReducedQuery.eval_compose (outer inner : ReducedQuery)
    {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (h : outer.kind = .base →
      f outer.stepIdx outer.rowV outer.rowM outer.colV outer.colM = inner.eval g) :
    (outer.compose inner).eval g = outer.eval f := by
  rcases outer with ⟨ko, no, ho, co, t₀, rVo, rMo, cVo, cMo⟩
  cases ko with
  | zero => rfl
  | const => rfl
  | base =>
    have hf := h rfl
    rcases inner with ⟨ki, ni, hi, ci, ti, rVi, rMi, cVi, cMi⟩
    cases ki with
    | zero =>
      simp only [ReducedQuery.compose, ReducedQuery.mkZero, ReducedQuery.eval, hf]
      cases co <;> simp
    | const =>
      simp only [ReducedQuery.compose, ReducedQuery.mkConst, ReducedQuery.eval, hf,
        ← sqrt2Factor_mul]
      cases co <;> simp [star_sqrt2Factor]
    | base =>
      simp only [ReducedQuery.compose, ReducedQuery.eval, hf, ← sqrt2Factor_mul]
      cases co <;> cases ci <;>
        simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, star_mul', star_sqrt2Factor, star_star, mul_assoc]

/-- Coordinate validity and `hPow` propagation through `ReducedQuery.compose`. -/
theorem ReducedQuery.compose_bounds (outer inner : ReducedQuery) {m dV dM h₁ h₂ : ℕ}
    (ho : outer.hPow ≤ h₁)
    (hi : outer.kind = .base →
      (inner.kind = .base →
        coordsInBounds m dV dM inner.stepIdx inner.rowV inner.rowM inner.colV inner.colM) ∧
      inner.hPow ≤ h₂) :
    ((outer.compose inner).kind = .base →
      coordsInBounds m dV dM (outer.compose inner).stepIdx (outer.compose inner).rowV
        (outer.compose inner).rowM (outer.compose inner).colV (outer.compose inner).colM) ∧
    (outer.compose inner).hPow ≤ h₁ + h₂ := by
  rcases outer with ⟨ko, no, ho', co, t₀, rVo, rMo, cVo, cMo⟩
  cases ko with
  | zero => exact ⟨(fun hb => nomatch hb), Nat.le_trans ho (Nat.le_add_right _ _)⟩
  | const => exact ⟨(fun hb => nomatch hb), Nat.le_trans ho (Nat.le_add_right _ _)⟩
  | base =>
    obtain ⟨hbd, hh⟩ := hi rfl
    rcases inner with ⟨ki, ni, hi', ci, ti, rVi, rMi, cVi, cMi⟩
    cases ki with
    | zero => exact ⟨(fun hb => nomatch hb), Nat.zero_le _⟩
    | const => exact ⟨(fun hb => nomatch hb), Nat.add_le_add ho hh⟩
    | base => exact ⟨fun _ => hbd rfl, Nat.add_le_add ho hh⟩

/-- Decoded `(coin, ok, tb, v, mb, mv, mm)` projections of one `(HalveVReg, HalveMReg)` index
pair. -/
structure HalveSideCoords where
  /-- Verifier coin-flip qubit. -/
  coin : Bool
  /-- Verifier acceptance-tracking (`ok`) qubit. -/
  ok : Bool
  /-- Verifier swapped-message-bit (`trash_b`) qubit. -/
  tb : Bool
  /-- Underlying verifier private-register index. -/
  v : ℕ
  /-- Halved message-register direction bit (`msg_b`). -/
  mb : Bool
  /-- Underlying verifier private-register copy inside the message register. -/
  mv : ℕ
  /-- Underlying verifier message-register index. -/
  mm : ℕ
  deriving @[expose] DecidableEq, Inhabited

private enc_structure encHalveSideCoords : HalveSideCoords where
  coin : encBool, ok : encBool, tb : encBool, v : encNat,
  mb : encBool, mv : encNat, mm : encNat

/-- Decode the seven projections of one `(HalveVReg, HalveMReg)` index pair `(xV, xM)` using base
dimension `dV`. -/
@[expose, reducible] def HalveSideCoords.decode (dV xV xM : ℕ) : HalveSideCoords :=
  { coin := decide (xV % 2 = 1)
    ok := halveOkBit xV
    tb := decide (xV / 4 % 2 = 1)
    v := xV / 8
    mb := decide (xM % 2 = 1)
    mv := xM / 2 % dV
    mm := xM / 2 / dV }

/-- One-step reduction for `step 0` of `halveVerifier`.

Valid-index domain: `4 ≤ s.msg`, `0 < s.dV`, `0 < s.dM`, `rV, cV < 8 * s.dV`, and
`rM, cM < 2 * (s.dV * s.dM)`. On `s.dV = 0` or out-of-range coordinates, `HalveSideCoords.decode`
falls back to raw integer `div`/`mod` without bounds clamping. -/
@[expose] def unhalveStepZero (s : LevelMeta) (rV rM cV cM : ℕ) : ReducedQuery :=
  let r := HalveSideCoords.decode s.dV rV rM
  let c := HalveSideCoords.decode s.dV cV cM
  if (r.ok == c.ok) && (r.tb == c.mb) && (r.mb == xor c.tb r.coin) && decide (r.mv = c.v) then
    if r.coin then
      ⟨.base, c.coin, 1, false, s.msg / 2 / 2, r.v, r.mm, c.mv, c.mm⟩
    else if decide (r.v = c.mv) && decide (r.mm = c.mm) then
      .mkConst false 1
    else .mkZero
  else .mkZero

/-- One-step reduction for `step t` (`t ≠ 0`) of `halveVerifier`, given `accBit` for `rV / 8`.

Valid-index domain: `4 ≤ s.msg`, `0 < s.dV`, `0 < s.dM`, `1 ≤ t ≤ halveMessages s.msg / 2`,
`rV, cV < 8 * s.dV`, `rM, cM < 2 * (s.dV * s.dM)`, and `accBit` matching the level's accepting
bit at `rV / 8`. At `t = 0` or `t > halveMessages s.msg / 2`, `r.coin = true` can emit `stepIdx`
above `s.msg / 2` and `r.coin = false` with `t > s.msg / 2 / 2` falls through to `.mkConst false 0`
on matching decoded coordinates. -/
@[expose] def unhalveStepSucc (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) :
    ReducedQuery :=
  let r := HalveSideCoords.decode s.dV rV rM
  let c := HalveSideCoords.decode s.dV cV cM
  let mid := s.msg / 2 / 2
  let flip :=
    if r.coin then decide (t = halveMessages s.msg / 2) && accBit
    else decide (t = mid) && decide (r.v = s.v0) &&
      (!decide (s.msg % 2 = 0) || decide (r.mm = s.m0))
  if (r.coin == c.coin) && (r.ok == xor c.ok flip) && (r.tb == c.tb) && (r.mb == c.mb) &&
      decide (r.mv = c.mv) then
    if r.coin then
      ⟨.base, false, 0, false, mid + t, r.v, r.mm, c.v, c.mm⟩
    else if t ≤ mid then
      ⟨.base, false, 0, true, mid - t, c.v, c.mm, r.v, r.mm⟩
    else if decide (r.v = c.v) && decide (r.mm = c.mm) then
      .mkConst false 0
    else .mkZero
  else .mkZero

/-- One-step reduction for any step `t` of `halveVerifier`.

Valid-index domain: `4 ≤ s.msg`, `0 < s.dV`, `0 < s.dM`, `t < halveMessages s.msg / 2 + 1`,
`rV, cV < 8 * s.dV`, `rM, cM < 2 * (s.dV * s.dM)`, and `accBit` matching the accepting bit at
`rV / 8` when `t ≠ 0`. -/
@[expose] def unhalveEntry (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) : ReducedQuery :=
  if t = 0 then unhalveStepZero s rV rM cV cM else unhalveStepSucc s accBit t rV rM cV cM

/-- Query reduction for the `m = 1` padding to `3` messages.

Valid-index domain: `t ∈ {0, 1}` and `rV, cV < dV`, `rM, cM < dM`. Any malformed `t ≥ 2` only
fails `t = 0` and behaves identically to `t = 1` (identity `.mkConst false 0` on the diagonal
`rV = cV ∧ rM = cM`, `.mkZero` off-diagonal). -/
@[expose] def padOneQuery (t rV rM cV cM : ℕ) : ReducedQuery :=
  if t = 0 then .ofCoords 0 rV rM cV cM
  else if decide (rV = cV) && decide (rM = cM) then .mkConst false 0
  else .mkZero

/-- Query reduction for the `m = 2` padding to `3` messages.

Valid-index domain: `0 < dM`, `t ∈ {0, 1}`, `rV, cV < dV * dM`, and `rM, cM < dM`. Any
malformed `t ≥ 2` behaves identically to `t = 1`, and `dM = 0` falls back to `rV / 0 = 0`,
`rV % 0 = rV`. -/
@[expose] def padTwoQuery (dM t rV rM cV cM : ℕ) : ReducedQuery :=
  let v := rV / dM
  let tm := rV % dM
  let v' := cV / dM
  let tm' := cV % dM
  if t = 0 then
    if tm = cM then .ofCoords 0 v rM v' tm' else .mkZero
  else
    if tm = tm' then .ofCoords 1 v rM v' cM else .mkZero

/-- Loop state for the oracle-free upper halving layers (`lvl` descending to `1`). -/
private structure UnhalveState where
  /-- Current halving level (stops at `≤ 1`). -/
  lvl : ℕ
  /-- Accumulated reduced query at level `lvl`. -/
  rq : ReducedQuery

private enc_structure encUnhalveState : UnhalveState where
  lvl : encNat, rq : encReducedQuery

/-- Compose `rq` with one `unhalveEntry` step at metadata `s` and acceptance bit `accBit`. -/
private def unhalveStep (s : LevelMeta) (accBit : Bool) (rq : ReducedQuery) : ReducedQuery :=
  rq.compose (unhalveEntry s accBit rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM)

/-- Shared downward transition from level `j + 1` to `j`: selects metadata `levelAt s₀ j` and
acceptance oracle `accBase` at `j = 0` or `halveOkBit` at `j ≥ 1`, then applies `unhalveStep`. -/
private def unhalveLevelStep (s₀ : LevelMeta) (accBase : ℕ → Bool) (j : ℕ)
    (rq : ReducedQuery) : ReducedQuery :=
  let acc := if j = 0 then accBase else halveOkBit
  unhalveStep (levelAt s₀ j) (acc (rq.rowV / 8)) rq

private theorem unhalveLevelStep_succ (s₀ : LevelMeta) (accBase : ℕ → Bool) (j : ℕ)
    (rq : ReducedQuery) :
    unhalveLevelStep s₀ accBase (j + 1) rq =
      unhalveLevelStep (halveMetaStep s₀) halveOkBit j rq := by
  rcases j with _ | j <;> simp [unhalveLevelStep, levelAt_succ, levelAt_zero]

/-- One oracle-free downward step from level `lvl ≥ 2` to `lvl - 1`. -/
private def unhalveLoopStep (s₀ : LevelMeta) (st : UnhalveState) : UnhalveState :=
  if st.lvl ≤ 1 then st
  else
    let j := st.lvl - 1
    ⟨j, unhalveLevelStep s₀ halveOkBit j st.rq⟩

/-- Oracle-free reduction from the certified starting depth `halvingDepth s₀.msg` down to level
`1` (returning `rq` unchanged when `s₀.msg < 4`, where `halvingDepth s₀.msg = 0`), running
`s₀.msg.size` iterations of `unhalveLoopStep` (sufficient because
`halvingDepth s₀.msg ≤ s₀.msg.size`). -/
def unhalvePure (s₀ : LevelMeta) (rq : ReducedQuery) : ReducedQuery :=
  ((unhalveLoopStep s₀)^[s₀.msg.size] ⟨halvingDepth s₀.msg, rq⟩).rq

private def unhalveDown (s₀ : LevelMeta) (accBase : ℕ → Bool) : ℕ → ReducedQuery → ReducedQuery
  | 0, rq => rq
  | j + 1, rq => unhalveDown s₀ accBase j (unhalveLevelStep s₀ accBase j rq)

private theorem unhalveLoopStep_iterate_eq (s₀ : LevelMeta) :
    ∀ (n k : ℕ) (rq : ReducedQuery), k ≤ n + 1 →
      ((unhalveLoopStep s₀)^[n] ⟨k, rq⟩).rq =
        unhalveDown (halveMetaStep s₀) halveOkBit (k - 1) rq
  | 0, 0, _, _ => rfl
  | 0, 1, _, _ => rfl
  | 0, _ + 2, _, hk => by omega
  | n + 1, 0, rq, _ => by
    rw [Function.iterate_succ_apply]
    simpa [unhalveLoopStep] using unhalveLoopStep_iterate_eq s₀ n 0 rq (by omega)
  | n + 1, 1, rq, _ => by
    rw [Function.iterate_succ_apply]
    simpa [unhalveLoopStep] using unhalveLoopStep_iterate_eq s₀ n 1 rq (by omega)
  | n + 1, j + 2, rq, hk => by
    rw [Function.iterate_succ_apply]
    have hst : unhalveLoopStep s₀ ⟨j + 2, rq⟩ =
        ⟨j + 1, unhalveLevelStep (halveMetaStep s₀) halveOkBit j rq⟩ := by
      simp [unhalveLoopStep, unhalveLevelStep_succ]
    rw [hst, unhalveLoopStep_iterate_eq s₀ n (j + 1) _ (by omega)]
    rfl

private theorem unhalveDown_succ (s₀ : LevelMeta) (accBase : ℕ → Bool) :
    ∀ (k : ℕ) (rq : ReducedQuery),
      unhalveDown s₀ accBase (k + 1) rq =
        unhalveLevelStep s₀ accBase 0 (unhalveDown (halveMetaStep s₀) halveOkBit k rq)
  | 0, _ => rfl
  | j + 1, rq => by
    rw [unhalveDown, unhalveLevelStep_succ]
    exact unhalveDown_succ s₀ accBase j _

/-- Sum-free reduction of a `3`-message entry query `(t, rV, rM, cV, cM)` on
`compressToThreeVerifier` to a single `ReducedQuery` on the base verifier. For `m = 0`, returns
`ReducedQuery.ofCoords` unchanged. -/
@[expose] def compressStepQuery (m dV dM v0 m0 : ℕ) (accBase : ℕ → Bool)
    (t rV rM cV cM : ℕ) : ReducedQuery :=
  if 4 ≤ m then
    let s₀ : LevelMeta := ⟨m, dV, dM, v0, m0⟩
    let rq₁ := unhalvePure s₀ (.ofCoords t rV rM cV cM)
    rq₁.compose (unhalveEntry s₀ (accBase (rq₁.rowV / 8))
      rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM)
  else if m = 1 then padOneQuery t rV rM cV cM
  else if m = 2 then padTwoQuery dM t rV rM cV cM
  else .ofCoords t rV rM cV cM

private theorem compressStepQuery_eq_unhalveDown {m : ℕ} (hm : 3 ≤ m) (dV dM v0 m0 : ℕ)
    (accBase : ℕ → Bool) (t rV rM cV cM : ℕ) :
    compressStepQuery m dV dM v0 m0 accBase t rV rM cV cM =
      unhalveDown ⟨m, dV, dM, v0, m0⟩ accBase (halvingDepth m) (.ofCoords t rV rM cV cM) := by
  dsimp only [compressStepQuery]
  by_cases h4 : 4 ≤ m
  · rw [ite_eq_left h4]
    have hpure : unhalvePure ⟨m, dV, dM, v0, m0⟩ (.ofCoords t rV rM cV cM) =
        unhalveDown (halveMetaStep ⟨m, dV, dM, v0, m0⟩) halveOkBit (halvingDepth m - 1)
          (.ofCoords t rV rM cV cM) :=
      unhalveLoopStep_iterate_eq _ m.size (halvingDepth m) _
        ((halvingDepth_le_size m).trans (by omega))
    rw [halvingDepth_of_four_le h4] at hpure ⊢
    rw [unhalveDown_succ, hpure]
    rfl
  · have hm3 : m = 3 := by omega
    subst hm3
    simp [halvingDepth_of_lt_four, unhalveDown]

/-- One-step recursion equation for `compressStepQuery` when `4 ≤ m`. -/
theorem compressStepQuery_of_four_le {m : ℕ} (hm : 4 ≤ m) (dV dM v0 m0 : ℕ)
    (accBase : ℕ → Bool) (t rV rM cV cM : ℕ) :
    compressStepQuery m dV dM v0 m0 accBase t rV rM cV cM =
      let rq₁ := compressStepQuery (halveMessages m) (8 * dV) (2 * (dV * dM)) (8 * v0)
        (2 * (m0 * dV + v0)) halveOkBit t rV rM cV cM
      rq₁.compose (unhalveEntry ⟨m, dV, dM, v0, m0⟩ (accBase (rq₁.rowV / 8))
        rq₁.stepIdx rq₁.rowV rq₁.rowM rq₁.colV rq₁.colM) := by
  rw [compressStepQuery_eq_unhalveDown (by omega), halvingDepth_of_four_le hm, unhalveDown_succ,
    show halveMetaStep ⟨m, dV, dM, v0, m0⟩ =
      ⟨halveMessages m, 8 * dV, 2 * (dV * dM), 8 * v0, 2 * (m0 * dV + v0)⟩ by
      simp [halveMetaStep, hm],
    ← compressStepQuery_eq_unhalveDown (three_le_halveMessages hm)]
  rfl

/-! ### Encoded-Length Bounds -/

/-- Input bundle for the final (level `1 → 0`) halving step. -/
structure FinishIn where
  /-- Base-level metadata. -/
  lvlMeta : LevelMeta
  /-- Reduced query at level `1`. -/
  rq : ReducedQuery
  /-- Base accepting-predicate bit for `rq.rowV / 8`. -/
  accBit : Bool

/-- Right-nested framed binary encoding of `FinishIn`. -/
enc_structure encFinishIn : FinishIn where
  lvlMeta : encLevelMeta, rq : encReducedQuery, accBit : encBool

section SizeBounds

private structure FloorIn where
  x : ℤ
  n : ℕ
  h : ℕ

private enc_structure encFloorIn : FloorIn where
  x : encIntBin, n : encNat, h : encNat

private structure LevelAtState where
  rem : ℕ
  cur : LevelMeta

private enc_structure encLevelAtState : LevelAtState where
  rem : encNat, cur : encLevelMeta

private def depthStep (st : ℕ × ℕ) : ℕ × ℕ :=
  if 4 ≤ st.1 then (halveMessages st.1, st.2 + 1) else st

private theorem depthStep_iterate_eq :
    ∀ (n m c : ℕ), halvingDepth m ≤ n → (depthStep^[n] (m, c)).2 = c + halvingDepth m
  | 0, m, c, h => by
    simp [Nat.eq_zero_of_le_zero h]
  | n + 1, m, c, h => by
    rw [Function.iterate_succ_apply]
    by_cases h4 : 4 ≤ m
    · rw [halvingDepth_of_four_le h4] at h ⊢
      simp only [depthStep, h4, ↓reduceIte]
      rw [depthStep_iterate_eq n (halveMessages m) (c + 1) (by omega)]
      omega
    · have hd : halvingDepth m = 0 := halvingDepth_of_lt_four (by omega)
      simp only [depthStep, h4, ↓reduceIte]
      rw [depthStep_iterate_eq n m c (by omega)]

private theorem depthStep_iterate_bounds (m : ℕ) :
    ∀ i, (depthStep^[i] (m, 0)).1 ≤ m ∧ (depthStep^[i] (m, 0)).2 ≤ i
  | 0 => ⟨le_rfl, le_rfl⟩
  | i + 1 => by
    obtain ⟨h1, h2⟩ := depthStep_iterate_bounds m i
    rw [Function.iterate_succ_apply']
    dsimp only [depthStep]
    split_ifs with h4
    · exact ⟨(halveMessages_lt h4).le.trans h1, by omega⟩
    · exact ⟨h1, by omega⟩

private def levelAtStep (st : LevelAtState) : LevelAtState :=
  if 0 < st.rem then ⟨st.rem - 1, halveMetaStep st.cur⟩ else st

private theorem levelAtStep_iterate_eq :
    ∀ (n j : ℕ) (s : LevelMeta),
      (levelAtStep^[n] ⟨j, s⟩).rem ≤ j ∧ (levelAtStep^[n] ⟨j, s⟩).cur = levelAt s (min n j)
  | 0, _, _ => ⟨le_rfl, rfl⟩
  | n + 1, 0, s => by
    rw [Function.iterate_succ_apply]
    simpa [levelAtStep, levelAt_zero] using levelAtStep_iterate_eq n 0 s
  | n + 1, j + 1, s => by
    rw [Function.iterate_succ_apply,
      show levelAtStep ⟨j + 1, s⟩ = ⟨j, halveMetaStep s⟩ by simp [levelAtStep]]
    obtain ⟨hr, hc⟩ := levelAtStep_iterate_eq n j (halveMetaStep s)
    exact ⟨by omega, by rw [hc, ← levelAt_succ, Nat.succ_min_succ]⟩

private theorem levelAt_size_bounds (s : LevelMeta) (i : ℕ) :
    (levelAt s i).msg.size ≤ s.msg.size ∧
    (levelAt s i).dV.size ≤ s.dV.size + 4 * i ∧
    (levelAt s i).v0.size ≤ s.v0.size + 4 * i ∧
    (levelAt s i).dM.size ≤ s.dM.size + i * (s.dV.size + 4 * i + 2) ∧
    (levelAt s i).m0.size ≤ s.m0.size + i * (s.dV.size + s.v0.size + 8 * i + 3) := by
  have h8 : (8 : ℕ).size = 4 := by decide
  have h2 : (2 : ℕ).size = 2 := by decide
  induction i with
  | zero => simp [levelAt_zero]
  | succ i ih =>
    have hnext : levelAt s (i + 1) = halveMetaStep (levelAt s i) :=
      Function.iterate_succ_apply' halveMetaStep i s
    rw [hnext]
    set t := levelAt s i
    obtain ⟨hm, hdV, hv0, hdM, hm0⟩ := ih
    dsimp only [halveMetaStep]
    split_ifs with h4
    · dsimp only
      refine ⟨(Nat.size_le_size (halveMessages_lt h4).le).trans hm, ?_, ?_, ?_, ?_⟩
      · have := Nat.size_mul_le 8 t.dV
        omega
      · have := Nat.size_mul_le 8 t.v0
        omega
      · have h1 := Nat.size_mul_le 2 (t.dV * t.dM)
        have h3 := Nat.size_mul_le t.dV t.dM
        nlinarith
      · have h1 := Nat.size_mul_le 2 (t.m0 * t.dV + t.v0)
        have h3 := Nat.size_add_le (t.m0 * t.dV) t.v0
        have h5 := Nat.size_mul_le t.m0 t.dV
        nlinarith
    · exact ⟨hm, by omega, by omega, by nlinarith, by nlinarith⟩

private theorem length_encLevelAtState_le (s : LevelMeta) (j i : ℕ) (hi : i ≤ s.msg.size) :
    (encLevelAtState (levelAtStep^[i] ⟨j, s⟩)).length ≤
      20 * ((encProd encLevelMeta encNat (s, j)).length + 1) ^ 2 := by
  set L := (encProd encLevelMeta encNat (s, j)).length
  have hL : s.msg.size + s.dV.size + s.dM.size + s.v0.size + s.m0.size + j.size ≤ L := by
    enc_len [L, encLevelMeta_apply, encLevelMetaFields, length_encNat_eq_size]
  obtain ⟨hr, hc⟩ := levelAtStep_iterate_eq i j s
  obtain ⟨hm, hdV, hv0, hdM, hm0⟩ := levelAt_size_bounds s (min i j)
  have hmin : min i j ≤ s.msg.size := (Nat.min_le_left i j).trans hi
  have hrem : (levelAtStep^[i] ⟨j, s⟩).rem.size ≤ j.size := Nat.size_le_size hr
  simp only [encLevelAtState_apply, encLevelAtStateFields, encLevelMeta_apply,
    encLevelMetaFields, length_encProd, length_encNat_eq_size, hc]
  nlinarith

private def rqCoordMax (rq : ReducedQuery) : ℕ :=
  max (max rq.rowV rq.rowM) (max rq.colV rq.colM)

private theorem unhalveEntry_bounds (s : LevelMeta) (accBit : Bool) (t rV rM cV cM : ℕ) :
    let rq := unhalveEntry s accBit t rV rM cV cM
    rq.hPow ≤ 1 ∧ rq.stepIdx ≤ t + s.msg ∧
      rqCoordMax rq ≤ max (max rV rM) (max cV cM) := by
  have h1 : rM / 2 / s.dV ≤ rM := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have h2 : cM / 2 / s.dV ≤ cM := (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
  have h3 : cM / 2 % s.dV ≤ cM := (Nat.mod_le _ _).trans (Nat.div_le_self _ _)
  dsimp only [unhalveEntry, unhalveStepZero, unhalveStepSucc]
  repeat' split_ifs
  all_goals
    simp only [ReducedQuery.mkZero, ReducedQuery.mkConst, rqCoordMax]
    omega

private theorem unhalveLevelStep_bounds (s₀ : LevelMeta) (accBase : ℕ → Bool) (j : ℕ)
    (rq : ReducedQuery) :
    let rq' := unhalveLevelStep s₀ accBase j rq
    rq'.hPow ≤ rq.hPow + 1 ∧ rq'.stepIdx ≤ rq.stepIdx + s₀.msg ∧
      rqCoordMax rq' ≤ rqCoordMax rq := by
  have hmsg : (levelAt s₀ j).msg ≤ s₀.msg := levelAt_msg_le s₀ _
  obtain ⟨eh, et, ec⟩ := unhalveEntry_bounds (levelAt s₀ j)
    ((if j = 0 then accBase else halveOkBit) (rq.rowV / 8))
    rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM
  dsimp only [unhalveLevelStep, unhalveStep, ReducedQuery.compose]
  cases rq.kind <;> dsimp only
  · exact ⟨by omega, by omega, le_rfl⟩
  · exact ⟨by omega, by omega, le_rfl⟩
  · set inn := unhalveEntry (levelAt s₀ j) ((if j = 0 then accBase else halveOkBit) (rq.rowV / 8))
      rq.stepIdx rq.rowV rq.rowM rq.colV rq.colM
    cases inn.kind <;>
      simp only [ReducedQuery.mkZero, ReducedQuery.mkConst, rqCoordMax] at ec ⊢
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, by omega⟩
    · exact ⟨by omega, by omega, ec⟩

private theorem unhalveLoopStep_bounds (s₀ : LevelMeta) (k : ℕ) (rq : ReducedQuery) :
    ∀ i, let st := (unhalveLoopStep s₀)^[i] ⟨k, rq⟩
      st.lvl ≤ k ∧ st.rq.hPow ≤ rq.hPow + i ∧
        st.rq.stepIdx ≤ rq.stepIdx + i * s₀.msg ∧ rqCoordMax st.rq ≤ rqCoordMax rq
  | 0 => by simp
  | i + 1 => by
    obtain ⟨hl, hh, ht, hc⟩ := unhalveLoopStep_bounds s₀ k rq i
    dsimp only
    rw [Function.iterate_succ_apply']
    set st := (unhalveLoopStep s₀)^[i] ⟨k, rq⟩
    dsimp only [unhalveLoopStep]
    split_ifs with hle
    · exact ⟨hl, by omega, by nlinarith, hc⟩
    · obtain ⟨eh, et, ec⟩ := unhalveLevelStep_bounds s₀ halveOkBit (st.lvl - 1) st.rq
      dsimp only
      exact ⟨by omega, by omega, by nlinarith, ec.trans hc⟩

private theorem length_encUnhalveState_le (s₀ : LevelMeta) (rq : ReducedQuery) (i : ℕ)
    (hi : i ≤ s₀.msg.size) :
    (encUnhalveState ((unhalveLoopStep s₀)^[i] ⟨halvingDepth s₀.msg, rq⟩)).length ≤
      24 * ((encProd encLevelMeta encReducedQuery (s₀, rq)).length + 1) := by
  set L := (encProd encLevelMeta encReducedQuery (s₀, rq)).length
  have hL : s₀.msg.size + rq.hPow.size + rq.stepIdx.size + rq.rowV.size + rq.rowM.size +
      rq.colV.size + rq.colM.size ≤ L := by
    simp only [L, length_encProd, encLevelMeta_apply, encLevelMetaFields, encReducedQuery_apply,
      encReducedQueryFields, length_encNat_eq_size]
    omega
  obtain ⟨hl, hh, ht, hc⟩ := unhalveLoopStep_bounds s₀ (halvingDepth s₀.msg) rq i
  set st := (unhalveLoopStep s₀)^[i] ⟨halvingDepth s₀.msg, rq⟩
  have hmax (a b : ℕ) : (max a b).size ≤ a.size + b.size := by
    rcases le_total a b with h | h <;> simp [h]
  have hlvl : st.lvl.size ≤ s₀.msg.size :=
    (Nat.size_le_self _).trans (hl.trans (halvingDepth_le_size s₀.msg))
  have hi_sz : i.size ≤ s₀.msg.size := (Nat.size_le_self i).trans hi
  have hhPow : st.rq.hPow.size ≤ rq.hPow.size + s₀.msg.size + 1 :=
    ((Nat.size_le_size hh).trans (Nat.size_add_le rq.hPow i)).trans (by omega)
  have hstep : st.rq.stepIdx.size ≤ rq.stepIdx.size + 2 * s₀.msg.size + 1 := by
    have h1 := (Nat.size_le_size ht).trans (Nat.size_add_le rq.stepIdx (i * s₀.msg))
    have h2 := Nat.size_mul_le i s₀.msg
    omega
  have hM : (rqCoordMax rq).size ≤ rq.rowV.size + rq.rowM.size + rq.colV.size + rq.colM.size := by
    have h1 := hmax (max rq.rowV rq.rowM) (max rq.colV rq.colM)
    have h2 := hmax rq.rowV rq.rowM
    have h3 := hmax rq.colV rq.colM
    dsimp only [rqCoordMax]
    omega
  have hrV : st.rq.rowV.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_left _ _).trans ((le_max_left _ _).trans hc))
  have hrM : st.rq.rowM.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_right _ _).trans ((le_max_left _ _).trans hc))
  have hcV : st.rq.colV.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_left _ _).trans ((le_max_right _ _).trans hc))
  have hcM : st.rq.colM.size ≤ (rqCoordMax rq).size :=
    Nat.size_le_size ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  have hkind := length_encReducedQueryKind_le st.rq.kind
  enc_len [encUnhalveState_apply, encUnhalveStateFields, encReducedQuery_apply,
    encReducedQueryFields, length_encNat_eq_size]

private theorem floorIn_n_size_le (u : FloorIn) : u.n.size ≤ (encFloorIn u).length := by
  enc_len [encFloorIn_apply, encFloorInFields, length_encNat_eq_size]

private theorem packLevelMeta_pt :
    ComputableInPolyTime
      (fun (m, dV, dM, v0, m0) => LevelMeta.mk m dV dM v0 m0)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))) encLevelMeta :=
  ComputableInPolyTime.of_eq fun (_, _, _, _, _) => rfl

/-- Pack `(lvlMeta, rq, accBit)` into `FinishIn` in polynomial time (identical encoded word). -/
theorem packFinishIn_pt :
    ComputableInPolyTime
      (fun (s, rq, b) => FinishIn.mk s rq b)
      (encProd encLevelMeta (encProd encReducedQuery encBool)) encFinishIn :=
  ComputableInPolyTime.of_eq fun (_, _, _) => rfl

end SizeBounds

/-! ### Polynomial-Time and Polynomial-Space Certificates -/

section Certificates

open ComputableInPolyTime

attribute [local irreducible] encNat encIntBin encRat encReducedQueryKind encReducedQuery
  encHalveSideCoords encLevelMeta encLevelAtState encUnhalveState encFinishIn encFloorIn

private theorem halveMessages_pt : ComputableInPolyTime halveMessages encNat encNat :=
  binary_add' (binary_mul' (const 2)
    (binary_div' (binary_add' (binary_div' .id' (const 2)) (const 1)) (const 2))) (const 1)

/-- `halvingDepth` is computable in polynomial time on binary naturals. -/
private theorem halvingDepth_pt : ComputableInPolyTime halvingDepth encNat encNat := by
  have hstep : ComputableInPolyTime depthStep (encProd encNat encNat) (encProd encNat encNat) :=
    (binary_le' (const 4) (fst encNat encNat)).ite_decide
      ((halveMessages_pt.comp (fst encNat encNat)).prod
        (binary_add' (snd encNat encNat) (const 1))) .id'
  have hiter := ComputableInPolyTime.iterate (count := Nat.size)
    (init := fun m : ℕ => (m, 0)) binary_size (ComputableInPolyTime.id'.prod (const 0)) hstep
    (bound := fun m : ℕ => 3 * (encNat m).length + 1) (by growth_poly) fun m i hi => by
      obtain ⟨h1, h2⟩ := depthStep_iterate_bounds m i
      have hs1 := length_encNat_mono h1
      have hs2 : (encNat (depthStep^[i] (m, 0)).2).length ≤ (encNat m).length :=
        (length_encNat_le_self _).trans (h2.trans (by rwa [length_encNat_eq_size]))
      enc_len
  refine hiter.snd'.of_enc_eq fun m => congrArg encNat ?_
  simpa using (depthStep_iterate_eq m.size m 0 (halvingDepth_le_size m)).symm

private theorem halveMetaStep_pt :
    ComputableInPolyTime halveMetaStep encLevelMeta encLevelMeta := by
  have hm := encLevelMeta_msg_polyTime .id'
  have hdV := encLevelMeta_dV_polyTime .id'
  have hdM := encLevelMeta_dM_polyTime .id'
  have hv0 := encLevelMeta_v0_polyTime .id'
  have hm0 := encLevelMeta_m0_polyTime .id'
  exact (binary_le' (const 4) hm).ite_decide
    (encLevelMeta_mk_polyTime (halveMessages_pt.comp hm) (binary_mul' (const 8) hdV)
      (binary_mul' (const 2) (binary_mul' hdV hdM)) (binary_mul' (const 8) hv0)
      (binary_mul' (const 2) (binary_add' (binary_mul' hm0 hdV) hv0))) .id'

private theorem levelAt_pt :
    ComputableInPolyTime (fun p : LevelMeta × ℕ => levelAt p.1 p.2)
      (encProd encLevelMeta encNat) encLevelMeta := by
  have hstep : ComputableInPolyTime levelAtStep encLevelAtState encLevelAtState := by
    have hrem := encLevelAtState_rem_polyTime .id'
    have hcur := encLevelAtState_cur_polyTime .id'
    exact (binary_lt' (const 0) hrem).ite_decide
      (encLevelAtState_mk_polyTime (binary_sub' hrem (const 1)) (halveMetaStep_pt.comp hcur)) .id'
  have hcount : ComputableInPolyTime (fun p : LevelMeta × ℕ => p.1.msg.size)
      (encProd encLevelMeta encNat) encUnary :=
    binary_size.comp (encLevelMeta_msg_polyTime (fst encLevelMeta encNat))
  have hinit := encLevelAtState_mk_polyTime (snd encLevelMeta encNat) (fst encLevelMeta encNat)
  have hiter := ComputableInPolyTime.iterate hcount hinit hstep
    (bound := fun p : LevelMeta × ℕ => 20 * ((encProd encLevelMeta encNat p).length + 1) ^ 2)
    (by growth_poly) fun ⟨s, j⟩ i hi => length_encLevelAtState_le s j i hi
  refine (encLevelAtState_cur_polyTime hiter).of_enc_eq fun ⟨s, j⟩ => congrArg encLevelMeta ?_
  rw [(levelAtStep_iterate_eq s.msg.size j s).2]
  by_cases hj : j ≤ s.msg.size
  · rw [Nat.min_eq_right hj]
  · rw [Nat.min_eq_left (by omega), levelAt_eq_of_depth_le s (halvingDepth_le_size s.msg),
      levelAt_eq_of_depth_le s ((halvingDepth_le_size s.msg).trans (by omega))]

/-- `compressedMeta` is computable in polynomial time on `encLevelMeta`. -/
theorem compressedMeta_pt :
    ComputableInPolyTime (fun s : LevelMeta => compressedMeta s.msg s.dV s.dM s.v0 s.m0)
      encLevelMeta encLevelMeta := by
  have hm := encLevelMeta_msg_polyTime .id'
  have hdV := encLevelMeta_dV_polyTime .id'
  have hdM := encLevelMeta_dM_polyTime .id'
  have hv0 := encLevelMeta_v0_polyTime .id'
  have hm0 := encLevelMeta_m0_polyTime .id'
  have htop := levelAt_pt.comp (ComputableInPolyTime.id'.prod (halvingDepth_pt.comp hm))
  have htwo := encLevelMeta_mk_polyTime (const 3) (binary_mul' hdV hdM) hdM
    (binary_add' (binary_mul' hv0 hdM) hm0) hm0
  have hother := encLevelMeta_mk_polyTime
    ((decide_eq' hm (const 0)).ite_decide (const 0) (const 3)) hdV hdM hv0 hm0
  exact ((binary_le' (const 4) hm).ite_decide htop
    ((decide_eq' hm (const 2)).ite_decide htwo hother)).of_enc_eq fun ⟨_, _, _, _, _⟩ => rfl

/-- Assemble a `LevelMeta` from five polynomial-space binary naturals. -/
theorem mkLevelMeta_ps {α : Type} {enc : α ↪ List Bool} {m dV dM v0 m0 : α → ℕ}
    (hm : ComputableInPolySpace m enc encNat) (hdV : ComputableInPolySpace dV enc encNat)
    (hdM : ComputableInPolySpace dM enc encNat) (hv0 : ComputableInPolySpace v0 enc encNat)
    (hm0 : ComputableInPolySpace m0 enc encNat) :
    ComputableInPolySpace (fun a => LevelMeta.mk (m a) (dV a) (dM a) (v0 a) (m0 a))
      enc encLevelMeta :=
  (ComputableInPolySpace.of_polyTime packLevelMeta_pt).comp
    (hm.prod (hdV.prod (hdM.prod (hv0.prod hm0))))

private theorem compose_pt :
    ComputableInPolyTime (fun p : ReducedQuery × ReducedQuery => p.1.compose p.2)
      (encProd encReducedQuery encReducedQuery) encReducedQuery := by
  have h1 := fst encReducedQuery encReducedQuery
  have h2 := snd encReducedQuery encReducedQuery
  refine (ComputableInPolyTime.finite_cases (tag := fun p : ReducedQuery × ReducedQuery => p.1.kind)
    (branch := fun k₁ p => ({ p.1 with kind := k₁ } : ReducedQuery).compose p.2)
    (encReducedQuery_kind_polyTime h1) fun k₁ => ?_).of_enc_eq fun _ => rfl
  cases k₁ with
  | zero => polytime [ReducedQuery.compose]
  | const => polytime [ReducedQuery.compose]
  | base =>
    refine (ComputableInPolyTime.finite_cases
      (tag := fun p : ReducedQuery × ReducedQuery => p.2.kind)
      (branch := fun k₂ p =>
        ({ p.1 with kind := .base } : ReducedQuery).compose { p.2 with kind := k₂ })
      (encReducedQuery_kind_polyTime h2) fun k₂ => ?_).of_enc_eq fun _ => rfl
    cases k₂ <;> polytime [ReducedQuery.compose, ReducedQuery.mkZero, ReducedQuery.mkConst]

private theorem halveOkBit_pt {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encNat) :
    ComputableInPolyTime (fun a => halveOkBit (f a)) enc encBool :=
  decide_eq' (binary_mod' (binary_div' hf (const 2)) (const 2)) (const 1)

private theorem decodeHalveSide_pt :
    ComputableInPolyTime
      (fun p : ℕ × ℕ × ℕ => HalveSideCoords.decode p.1 p.2.1 p.2.2)
      (encProd encNat (encProd encNat encNat)) encHalveSideCoords := by
  have hdV := fst encNat (encProd encNat encNat)
  have hxy := snd encNat (encProd encNat encNat)
  have hxV := (fst encNat encNat).comp hxy
  have hxM := (snd encNat encNat).comp hxy
  have hbit {f : ℕ × ℕ × ℕ → ℕ}
      (hf : ComputableInPolyTime f (encProd encNat (encProd encNat encNat)) encNat) :=
    decide_eq' (binary_mod' hf (const 2)) (const 1)
  exact encHalveSideCoords_mk_polyTime
    (hbit hxV) (halveOkBit_pt hxV) (hbit (binary_div' hxV (const 4)))
    (binary_div' hxV (const 8))
    (hbit hxM) (binary_mod' (binary_div' hxM (const 2)) hdV)
    (binary_div' (binary_div' hxM (const 2)) hdV)

private theorem unhalveEntry_pt :
    ComputableInPolyTime
      (fun u : FinishIn =>
        unhalveEntry u.lvlMeta u.accBit u.rq.stepIdx u.rq.rowV u.rq.rowM u.rq.colV u.rq.colM)
      encFinishIn encReducedQuery := by
  have hm := encFinishIn_lvlMeta_polyTime .id'
  have hq := encFinishIn_rq_polyTime .id'
  have hmsg := encLevelMeta_msg_polyTime hm
  have hdV := encLevelMeta_dV_polyTime hm
  have ht := encReducedQuery_stepIdx_polyTime hq
  have hr := decodeHalveSide_pt.comp
    (hdV.prod ((encReducedQuery_rowV_polyTime hq).prod (encReducedQuery_rowM_polyTime hq)))
  have hc := decodeHalveSide_pt.comp
    (hdV.prod ((encReducedQuery_colV_polyTime hq).prod (encReducedQuery_colM_polyTime hq)))
  have hxor {a b : FinishIn → Bool} (ha : ComputableInPolyTime a encFinishIn encBool)
      (hb : ComputableInPolyTime b encFinishIn encBool) := bool_xor.comp (ha.prod hb)
  have hunpack {f : FinishIn → HalveSideCoords}
      (hf : ComputableInPolyTime f encFinishIn encHalveSideCoords) :=
    And.intro (encHalveSideCoords_coin_polyTime hf)
      (And.intro (encHalveSideCoords_ok_polyTime hf)
        (And.intro (encHalveSideCoords_tb_polyTime hf)
          (And.intro (encHalveSideCoords_v_polyTime hf)
            (And.intro (encHalveSideCoords_mb_polyTime hf)
              (And.intro (encHalveSideCoords_mv_polyTime hf)
                (encHalveSideCoords_mm_polyTime hf))))))
  obtain ⟨hcoin, hok, htb, hv, hmb, hmv, hmm⟩ := hunpack hr
  obtain ⟨hcoin', hok', htb', hv', hmb', hmv', hmm'⟩ := hunpack hc
  have hmid := binary_div' (binary_div' hmsg (const 2)) (const 2)
  have hzero : ComputableInPolyTime (fun _ : FinishIn => ReducedQuery.mkZero)
      encFinishIn encReducedQuery := const ReducedQuery.mkZero
  have hz := (bool_and' (bool_and' (bool_and' (hok.beq hok') (htb.beq hmb'))
      (hmb.beq (hxor htb' hcoin))) (decide_eq' hmv hv')).ite'
    (hcoin.ite'
      (encReducedQuery_mk_polyTime (const .base) hcoin' (const 1) (const false)
        hmid hv hmm hmv' hmm')
      ((bool_and' (decide_eq' hv hmv') (decide_eq' hmm hmm')).ite'
        (const (ReducedQuery.mkConst false 1)) hzero)) hzero
  have hfl := hcoin.ite'
    (bool_and' (decide_eq' ht (binary_div' (halveMessages_pt.comp hmsg) (const 2)))
      (encFinishIn_accBit_polyTime .id'))
    (bool_and' (bool_and' (decide_eq' ht hmid) (decide_eq' hv (encLevelMeta_v0_polyTime hm)))
      (bool_or.comp ((bool_not.comp (decide_eq' (binary_mod' hmsg (const 2)) (const 0))).prod
        (decide_eq' hmm (encLevelMeta_m0_polyTime hm)))))
  have hs := (bool_and' (bool_and' (bool_and' (bool_and' (hcoin.beq hcoin')
      (hok.beq (hxor hok' hfl))) (htb.beq htb')) (hmb.beq hmb')) (decide_eq' hmv hmv')).ite'
    (hcoin.ite'
      (encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const false)
        (binary_add' hmid ht) hv hmm hv' hmm')
      ((binary_le' ht hmid).ite_decide
        (encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const true)
          (binary_sub' hmid ht) hv' hmm' hv hmm)
        ((bool_and' (decide_eq' hv hv') (decide_eq' hmm hmm')).ite'
          (const (ReducedQuery.mkConst false 0)) hzero))) hzero
  exact (decide_eq' ht (const 0)).ite_decide hz hs

/-- The final (level `1 → 0`) halving step is computable in polynomial time. -/
theorem finishUnhalve_pt :
    ComputableInPolyTime
      (fun u : FinishIn =>
        u.rq.compose (unhalveEntry u.lvlMeta u.accBit
          u.rq.stepIdx u.rq.rowV u.rq.rowM u.rq.colV u.rq.colM))
      encFinishIn encReducedQuery :=
  compose_pt.comp ((encFinishIn_rq_polyTime .id').prod unhalveEntry_pt)

/-- The oracle-free upper-layer reduction `unhalvePure` is computable in polynomial time. -/
theorem unhalvePure_pt :
    ComputableInPolyTime
      (fun p : LevelMeta × ReducedQuery => unhalvePure p.1 p.2)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := by
  have hstep : ComputableInPolyTime
      (fun p : LevelMeta × UnhalveState => unhalveLoopStep p.1 p.2)
      (encProd encLevelMeta encUnhalveState) encUnhalveState := by
    have hs := fst encLevelMeta encUnhalveState
    have hst := snd encLevelMeta encUnhalveState
    have hlvl := encUnhalveState_lvl_polyTime hst
    have hrq := encUnhalveState_rq_polyTime hst
    have hj := binary_sub' hlvl (const 1)
    have hok := halveOkBit_pt (binary_div' (encReducedQuery_rowV_polyTime hrq) (const 8))
    have hnext := finishUnhalve_pt.comp
      (encFinishIn_mk_polyTime (levelAt_pt.comp (hs.prod hj)) hrq hok)
    exact ((binary_le' hlvl (const 1)).ite_decide hst
      (encUnhalveState_mk_polyTime hj hnext)).of_enc_eq fun ⟨s₀, st⟩ => by
        simp [unhalveLoopStep, unhalveLevelStep, unhalveStep]
  have hpar := fst encLevelMeta encReducedQuery
  have hcount := binary_size.comp (encLevelMeta_msg_polyTime hpar)
  have hinit := encUnhalveState_mk_polyTime
    (halvingDepth_pt.comp (encLevelMeta_msg_polyTime hpar)) (snd encLevelMeta encReducedQuery)
  have hiter := ComputableInPolyTime.iterateWith hpar hcount hinit hstep
    (bound := fun p : LevelMeta × ReducedQuery =>
      24 * ((encProd encLevelMeta encReducedQuery p).length + 1))
    (by growth_poly) fun ⟨s₀, rq⟩ i hi => length_encUnhalveState_le s₀ rq i hi
  exact encUnhalveState_rq_polyTime hiter

/-- The small-round (`m < 4`) query reduction is computable in polynomial time. -/
theorem padQuery_pt :
    ComputableInPolyTime
      (fun p : LevelMeta × ReducedQuery =>
        if p.1.msg = 1 then padOneQuery p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM
        else if p.1.msg = 2 then
          padTwoQuery p.1.dM p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM
        else .ofCoords p.2.stepIdx p.2.rowV p.2.rowM p.2.colV p.2.colM)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := by
  have hs := fst encLevelMeta encReducedQuery
  have hq := snd encLevelMeta encReducedQuery
  have hmsg := encLevelMeta_msg_polyTime hs
  have hdM := encLevelMeta_dM_polyTime hs
  have ht := encReducedQuery_stepIdx_polyTime hq
  have hrV := encReducedQuery_rowV_polyTime hq
  have hrM := encReducedQuery_rowM_polyTime hq
  have hcV := encReducedQuery_colV_polyTime hq
  have hcM := encReducedQuery_colM_polyTime hq
  have hof {t a b c d : LevelMeta × ReducedQuery → ℕ}
      (pt : ComputableInPolyTime t (encProd encLevelMeta encReducedQuery) encNat)
      (pa : ComputableInPolyTime a (encProd encLevelMeta encReducedQuery) encNat)
      (pb : ComputableInPolyTime b (encProd encLevelMeta encReducedQuery) encNat)
      (pc : ComputableInPolyTime c (encProd encLevelMeta encReducedQuery) encNat)
      (pd : ComputableInPolyTime d (encProd encLevelMeta encReducedQuery) encNat) :=
    encReducedQuery_mk_polyTime (const .base) (const false) (const 0) (const false) pt pa pb pc pd
  have hzero : ComputableInPolyTime (fun _ : LevelMeta × ReducedQuery => ReducedQuery.mkZero)
      (encProd encLevelMeta encReducedQuery) encReducedQuery := const ReducedQuery.mkZero
  have hp1 := (decide_eq' ht (const 0)).ite_decide (hof (const 0) hrV hrM hcV hcM)
    ((bool_and' (decide_eq' hrV hcV) (decide_eq' hrM hcM)).ite'
      (const (ReducedQuery.mkConst false 0)) hzero)
  have hv := binary_div' hrV hdM
  have htm := binary_mod' hrV hdM
  have hv' := binary_div' hcV hdM
  have htm' := binary_mod' hcV hdM
  have hp2 := (decide_eq' ht (const 0)).ite_decide
    ((decide_eq' htm hcM).ite_decide (hof (const 0) hv hrM hv' htm') hzero)
    ((decide_eq' htm htm').ite_decide (hof (const 1) hv hrM hv' hcM) hzero)
  exact (decide_eq' hmsg (const 1)).ite_decide hp1
    ((decide_eq' hmsg (const 2)).ite_decide hp2 (hof ht hrV hrM hcV hcM))

private theorem floorSqrt2_ps :
    ComputableInPolySpace
      (fun u : FloorIn => floorSqrt2Core u.x u.n u.h (2 ^ (if u.n.size ≤ u.h then 0 else u.h)))
      encFloorIn encIntBin := by
  have hsz : ComputableInPolyTime (fun u : FloorIn => u.n.size) encFloorIn encNat :=
    unary_to_binary.comp (binary_size.comp (encFloorIn_n_polyTime .id'))
  have hclamp : ComputableInPolyTime
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) encFloorIn encNat :=
    (binary_le' hsz (encFloorIn_h_polyTime .id')).ite_decide (const 0) (encFloorIn_h_polyTime .id')
  have hclamp_bd : PolyBounded (fun u : FloorIn => (encFloorIn u).length)
      (fun u : FloorIn => if u.n.size ≤ u.h then 0 else u.h) :=
    PolyBounded.self.mono fun u => by
      have hn := floorIn_n_size_le u
      split_ifs <;> omega
  have hd := ComputableInPolySpace.twoPow (.of_polyTime hclamp) hclamp_bd
  have hcore : ComputableInPolyTime
      (fun p : FloorIn × ℕ => floorSqrt2Core p.1.x p.1.n p.1.h p.2)
      (encProd encFloorIn encNat) encIntBin := by
    have hu := fst encFloorIn encNat
    have hd' := snd encFloorIn encNat
    have hx := encFloorIn_x_polyTime hu
    have hn := encFloorIn_n_polyTime hu
    have hneg := intBin_isNeg.comp hx
    have hq := binary_sqrt' (binary_div' hn hd')
    have hqZ := intBin_natCast.comp hq
    have hq1Z := intBin_natCast.comp (binary_add' hq (const 1))
    have heq := decide_eq' (binary_mul' (binary_mul' hq hq) hd') hn
    exact (binary_le' (hsz.comp hu) (encFloorIn_h_polyTime hu)).ite_decide
      (hneg.ite_decide (const (-1)) (const 0))
      (hneg.ite_decide (heq.ite_decide (intBin_neg.comp hqZ) (intBin_neg.comp hq1Z)) hqZ)
  exact (ComputableInPolySpace.of_polyTime hcore).comp (ComputableInPolySpace.id'.prod hd)

/-- `floorMulTwoPowDivSqrt2` is computable in polynomial space from binary `x`, `2 ^ p`, and
arbitrary binary `h` (no polynomial value bound on `h` is required). -/
theorem floorMulTwoPowDivSqrt2_ps {α : Type} {enc : α ↪ List Bool}
    {x : α → ℤ} {p h : α → ℕ}
    (hx : ComputableInPolySpace x enc encIntBin)
    (htwoP : ComputableInPolySpace (fun a => 2 ^ p a) enc encNat)
    (hh : ComputableInPolySpace h enc encNat) :
    ComputableInPolySpace (fun a => floorMulTwoPowDivSqrt2 (x a) (p a) (h a)) enc encIntBin := by
  have hs := binary_mul' (intBin_natAbs.comp (fst encIntBin encNat)) (snd encIntBin encNat)
  have hn := (ComputableInPolySpace.of_polyTime (binary_mul' hs hs)).comp (hx.prod htwoP)
  have hpack : ComputableInPolyTime
      (fun (a, b, c) => FloorIn.mk a b c)
      (encProd encIntBin (encProd encNat encNat)) encFloorIn :=
    encFloorIn_mk_polyTime (fst encIntBin (encProd encNat encNat))
      ((fst encNat encNat).comp (snd encIntBin (encProd encNat encNat)))
      ((snd encNat encNat).comp (snd encIntBin (encProd encNat encNat)))
  have hin := (ComputableInPolySpace.of_polyTime hpack).comp (hx.prod (hn.prod hh))
  exact floorSqrt2_ps.comp hin

/-- The compressed soundness threshold `1 - (1 - s) / m ^ 2` is computable in polynomial time. -/
theorem compressedSoundness_pt :
    ComputableInPolyTime (fun q : ℚ × ℕ => 1 - (1 - q.1) / (q.2 : ℚ) ^ 2)
      (encProd encRat encNat) encRat := by
  have hq1 := fst encRat encNat
  have hmQ := rat_natCast.comp (snd encRat encNat)
  refine (rat_sub' (const 1)
    (rat_div' (rat_sub' (const 1) hq1) (rat_mul' hmQ hmQ))).of_enc_eq fun ⟨_, _⟩ => ?_
  simp only [sq, Function.comp_apply]

end Certificates

/-! ### Compressed Soundness Gap Bound -/

/-- `m`-to-`3` round compression inflates `qip3FpGapInv 1 s` by at most a factor of `m ^ 2` (plus
`1`). -/
theorem qip3FpGapInv_compressed_le {s : ℚ} (hs : s < 1) {m : ℕ} (hm : 1 ≤ m) :
    qip3FpGapInv 1 (1 - (1 - s) / (m : ℚ) ^ 2) ≤ m ^ 2 * qip3FpGapInv 1 s + 1 := by
  have hmQ : (0 : ℚ) < (m : ℚ) ^ 2 := by positivity
  have hs' : 1 - (1 - s) / (m : ℚ) ^ 2 < 1 :=
    sub_lt_self 1 (div_pos (sub_pos.mpr hs) hmQ)
  have hup := (qip3FpGapInv_bounds hs').2
  have hlo := (qip3FpGapInv_bounds hs).1
  have hg : 1 - (1 - (1 - s) / (m : ℚ) ^ 2) = (1 - s) / (m : ℚ) ^ 2 := by ring
  have hrec : 1 / (1 - (1 - (1 - s) / (m : ℚ) ^ 2)) = (m : ℚ) ^ 2 * (1 / (1 - s)) := by
    rw [hg, one_div_div, div_eq_mul_inv, one_div]
  have hmul : (m : ℚ) ^ 2 * (1 / (1 - s)) ≤ (m : ℚ) ^ 2 * (qip3FpGapInv 1 s : ℚ) :=
    mul_le_mul_of_nonneg_left hlo hmQ.le
  have hbound : (qip3FpGapInv 1 (1 - (1 - s) / (m : ℚ) ^ 2) : ℚ) ≤
      ((m ^ 2 * qip3FpGapInv 1 s + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    linarith
  exact_mod_cast hbound

/-- Range bounds for `1 - (1 - s) / m ^ 2` when `s < 1` and `1 ≤ m`. -/
theorem compressedSoundness_bounds {s : ℚ} (hs : s < 1) {m : ℕ} (hm : 1 ≤ m) :
    1 - (1 - s) / (m : ℚ) ^ 2 < 1 ∧ (0 ≤ s → 0 ≤ 1 - (1 - s) / (m : ℚ) ^ 2) := by
  have hm1 : (1 : ℚ) ≤ (m : ℚ) ^ 2 := by exact_mod_cast Nat.one_le_pow 2 m hm
  have hmQ : (0 : ℚ) < (m : ℚ) ^ 2 := lt_of_lt_of_le one_pos hm1
  refine ⟨by linarith [div_pos (sub_pos.mpr hs) hmQ], fun h0 => ?_⟩
  linarith [div_le_self (show (0 : ℚ) ≤ 1 - s by linarith) hm1]

/-! ### Inline Boundary Witnesses -/

/-- Exact, odd-exponent, guard-brushing (`x = ±1, p = 0, h = 1`), in-range inexact/exact
(`x = -2, p = 0, h ∈ {1, 2}`), and direct `n.size ≤ h` floor-clamp evaluations. -/
private example :
    floorMulTwoPowDivSqrt2 3 1 2 = 3 ∧
    floorMulTwoPowDivSqrt2 (-1) 1 2 = -1 ∧
    floorMulTwoPowDivSqrt2 3 2 3 = 4 ∧
    floorMulTwoPowDivSqrt2 (-3) 2 3 = -5 ∧
    floorMulTwoPowDivSqrt2 1 4 1 = 11 ∧
    floorMulTwoPowDivSqrt2 (-1) 4 1 = -12 ∧
    floorMulTwoPowDivSqrt2 1 0 1 = 0 ∧
    floorMulTwoPowDivSqrt2 (-1) 0 1 = -1 ∧
    floorMulTwoPowDivSqrt2 (-2) 0 1 = -2 ∧
    floorMulTwoPowDivSqrt2 (-2) 0 2 = -1 ∧
    floorMulTwoPowDivSqrt2 0 3 0 = 0 ∧
    floorMulTwoPowDivSqrt2 1 2 20 = 0 ∧
    floorMulTwoPowDivSqrt2 (-1) 2 20 = -1 ∧
    floorSqrt2Core 1 1 1 999 = 0 ∧
    floorSqrt2Core (-1) 1 1 0 = -1 ∧
    floorSqrt2Core 0 0 0 42 = 0 := by
  have hsq (n q : ℕ) (h1 : q * q ≤ n) (h2 : n < (q + 1) * (q + 1)) : Nat.sqrt n = q :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr h2)) (Nat.le_sqrt.mpr h1)
  have h0 : Nat.sqrt 0 = 0 := hsq 0 0 (by decide) (by decide)
  have h1 : Nat.sqrt 1 = 1 := hsq 1 1 (by decide) (by decide)
  have h2 : Nat.sqrt 2 = 1 := hsq 2 1 (by decide) (by decide)
  have h9 : Nat.sqrt 9 = 3 := hsq 9 3 (by decide) (by decide)
  have h18 : Nat.sqrt 18 = 4 := hsq 18 4 (by decide) (by decide)
  have h128 : Nat.sqrt 128 = 11 := hsq 128 11 (by decide) (by decide)
  simp only [floorMulTwoPowDivSqrt2, floorSqrt2Core]
  have hs0 : (0 : ℕ).size = 0 := by decide
  have hs1 : (1 : ℕ).size = 1 := by decide
  have hs4 : (4 : ℕ).size = 3 := by decide
  have hs16 : (16 : ℕ).size = 5 := by decide
  have hs36 : (36 : ℕ).size = 6 := by decide
  have hs144 : (144 : ℕ).size = 8 := by decide
  have hs256 : (256 : ℕ).size = 9 := by decide
  norm_num [h0, h1, h2, h9, h18, h128, hs0, hs1, hs4, hs16, hs36, hs144, hs256]

/-- Output message count (`msg = 3` for `1 ≤ m`, `0` for `m = 0`) and dimensions of
`compressedMeta` on `m ∈ {0, 1, 2, 3, 4, 6}`. -/
private example :
    (compressedMeta 0 2 3 1 2) = ⟨0, 2, 3, 1, 2⟩ ∧
    (compressedMeta 1 2 3 1 2) = ⟨3, 2, 3, 1, 2⟩ ∧
    (compressedMeta 2 2 3 1 2) = ⟨3, 6, 3, 5, 2⟩ ∧
    (compressedMeta 3 2 3 1 2) = ⟨3, 2, 3, 1, 2⟩ ∧
    (compressedMeta 4 2 2 0 0) = ⟨3, 16, 8, 0, 0⟩ ∧
    (compressedMeta 6 1 1 0 0) = ⟨3, 64, 32, 0, 0⟩ := by
  have hm4 : halveMessages 4 = 3 := rfl
  have hm5 : halveMessages 5 = 3 := rfl
  have hm6 : halveMessages 6 = 5 := rfl
  simp only [compressedMeta_zero, compressedMeta_one, compressedMeta_two, compressedMeta_three,
    compressedMeta_of_four_le (by decide : 4 ≤ 4),
    compressedMeta_of_four_le (by decide : 4 ≤ 6),
    compressedMeta_of_four_le (by decide : 4 ≤ 5), hm4, hm5, hm6]
  decide

/-- Concrete `compressStepQuery` and `unhalvePure` evaluations for `m ∈ {0, 1, 2, 3}`, single
halving (`m = 4`: `step 0` Hadamard sign/exponent, `step 1` conjugate-transpose swap, and `accBase`
flip), and repeated halving (`m = 6`, combining `neg`, `hPow = 1`, and `conj`). -/
private example :
    compressStepQuery 0 2 2 0 0 (fun _ => false) 0 1 0 1 0 = .ofCoords 0 1 0 1 0 ∧
    compressStepQuery 1 2 2 0 0 (fun _ => false) 1 1 0 1 0 = .mkConst false 0 ∧
    compressStepQuery 2 2 3 0 1 (fun _ => false) 0 5 1 4 2 = .ofCoords 0 1 1 1 1 ∧
    compressStepQuery 3 2 2 0 0 (fun _ => false) 1 1 0 0 1 = .ofCoords 1 1 0 0 1 ∧
    compressStepQuery 4 2 2 0 0 (fun _ => false) 0 1 1 1 0 =
      ⟨.base, true, 1, false, 1, 0, 0, 0, 0⟩ ∧
    compressStepQuery 4 2 2 0 0 (fun _ => false) 1 8 0 0 4 =
      ⟨.base, false, 0, true, 0, 0, 1, 1, 0⟩ ∧
    compressStepQuery 4 2 2 0 0 (fun v => decide (v = 1)) 1 11 0 9 0 =
      .ofCoords 2 1 0 1 0 ∧
    compressStepQuery 6 1 1 0 0 (fun _ => true) 0 17 1 1 0 =
      ⟨.base, true, 1, true, 0, 0, 0, 0, 0⟩ ∧
    unhalvePure ⟨3, 2, 2, 0, 0⟩ (.ofCoords 1 1 0 0 1) = .ofCoords 1 1 0 0 1 ∧
    unhalvePure ⟨4, 2, 2, 0, 0⟩ (.ofCoords 0 1 1 1 0) = .ofCoords 0 1 1 1 0 ∧
    unhalvePure ⟨6, 1, 1, 0, 0⟩ (.ofCoords 0 17 1 1 0) =
      ⟨.base, true, 1, false, 1, 2, 0, 0, 0⟩ := by
  have hm4 : halveMessages 4 = 3 := rfl
  have hm5 : halveMessages 5 = 3 := rfl
  have hm6 : halveMessages 6 = 5 := rfl
  simp only [compressStepQuery_of_four_le (by decide : 4 ≤ 4),
    compressStepQuery_of_four_le (by decide : 4 ≤ 6),
    compressStepQuery_of_four_le (by decide : 4 ≤ 5),
    unhalvePure, halvingDepth_of_lt_four (by decide : 3 < 4),
    halvingDepth_of_four_le (by decide : 4 ≤ 4),
    halvingDepth_of_four_le (by decide : 4 ≤ 6),
    halvingDepth_of_four_le (by decide : 4 ≤ 5),
    hm4, hm5, hm6]
  decide

/-- Raw padding and halving index-boundary witnesses: malformed `step 2` matches valid `step 1` in
`padOneQuery` and `padTwoQuery`, `unhalveStepSucc` at `t > mid` emits identity `.mkConst false 0`,
and `unhalveEntry` dispatches `t = 0` vs `t ≠ 0`. -/
private example :
    padOneQuery 2 1 0 1 0 = padOneQuery 1 1 0 1 0 ∧
    padOneQuery 2 1 0 1 0 = .mkConst false 0 ∧
    padOneQuery 2 1 0 0 0 = .mkZero ∧
    padTwoQuery 3 2 5 1 2 2 = padTwoQuery 3 1 5 1 2 2 ∧
    padTwoQuery 3 2 5 1 2 2 = .ofCoords 1 1 1 0 2 ∧
    unhalveStepZero ⟨4, 2, 2, 0, 0⟩ 0 0 0 0 = .mkConst false 1 ∧
    unhalveStepSucc ⟨4, 2, 2, 0, 0⟩ false 2 0 0 0 0 = .mkConst false 0 ∧
    unhalveEntry ⟨4, 2, 2, 0, 0⟩ false 0 1 1 1 0 = unhalveStepZero ⟨4, 2, 2, 0, 0⟩ 1 1 1 0 ∧
    unhalveEntry ⟨4, 2, 2, 0, 0⟩ false 1 8 0 0 4 =
      unhalveStepSucc ⟨4, 2, 2, 0, 0⟩ false 1 8 0 0 4 := by
  decide

end Cslib.Quantum.FixedPointMMWU.Internal
