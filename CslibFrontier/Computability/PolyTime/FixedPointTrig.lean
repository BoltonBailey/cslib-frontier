/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Logic.Function.Iterate
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Polynomial-time fixed-point cosine and `arccos(√(num / den))`

Deterministic multi-tape Turing machine polynomial-time (`Turing.MultiTapeTM.ComputableInPolyTime`)
fixed-point trigonometric evaluators in unary precision `prec`, paralleling
`CslibFrontier.Computability.PolyTime.FixedPointExp`:

1. `Cslib.FixedPointTrig.fixedCos`: fixed-point approximation to `2 ^ prec * cos(x)` for
   `x = angleNum / 2 ^ prec ∈ [0, 8]` (covering `[0, π / 2]`, `[0, π]`, and `[0, 2π]`), computed by
   the alternating Taylor series on `[0, 1]` followed by three clamped double-angle steps
   `cos(2 y) = 2 cos²(y) - 1`, with certified error at most `2 ^ (-prec)`.
2. `Cslib.FixedPointTrig.dyadicHalfPiAngle` and `Cslib.FixedPointTrig.fixedArccosSqrt`: `prec`-bit
   dyadic angle `m ≤ 2 ^ prec` approximating `arccos(√(num / den))` on `[0, π / 2]` via binary
   search comparing `cos²(m' π / 2^(prec + 2))` against `num / den` (avoiding square-root
   evaluation), with certified amplitude error at most `2 ^ (-prec)` for both `cos` and `sin`.

## Main definitions

* `Cslib.FixedPointTrig.fixedCos`: `prec`-bit fixed-point cosine on `[0, 8]`.
* `Cslib.FixedPointTrig.dyadicHalfPiAngle`: real angle `m * π / 2 ^ (prec + 1) ∈ [0, π / 2]`.
* `Cslib.FixedPointTrig.fixedArccosSqrt`: binary-search dyadic `arccos(√(num / den))`.

## Main results

* `Cslib.FixedPointTrig.natAbs_fixedCos_le`,
  `Cslib.FixedPointTrig.abs_fixedCos_div_sub_cos_le`,
  `Cslib.FixedPointTrig.computableInPolyTime_fixedCos`: range, error, and polynomial-time
  certificates for `fixedCos`.
* `Cslib.FixedPointTrig.dyadicHalfPiAngle_mem_Icc`,
  `Cslib.FixedPointTrig.fixedArccosSqrt_le`,
  `Cslib.FixedPointTrig.fixedArccosSqrt_spec`,
  `Cslib.FixedPointTrig.computableInPolyTime_fixedArccosSqrt`: range, amplitude accuracy, and
  polynomial-time certificates for `fixedArccosSqrt`.
-/

public section

namespace Cslib.FixedPointTrig

open Turing.MultiTapeTM ComputableInPolyTime Cslib.FixedPointExp

attribute [local fun_prop] binary_div' binary_min'

/-! ### 1. Fixed-point cosine on `[0, 8]` -/

/-- Fixed-point parameters `(scale, xSq)` for the alternating Taylor loop of `cos` on `[0, 1]`. -/
private structure CosParam where
  /-- Fixed-point scale `2 ^ qBits`. -/
  scale : ℕ
  /-- Squared clamped numerator `(min yFp scale) ^ 2`. -/
  xSq : ℕ

/-- Binary encoding of `CosParam` in field order `(scale, xSq)`. -/
private enc_structure encCosParam : CosParam where
  scale : encNat, xSq : encNat

/-- State of the alternating `cos` Taylor loop: term index `idx`, nonnegative magnitude `term`, and
signed alternating accumulator `acc`. -/
private structure CosState where
  /-- Current series index `k`. -/
  idx : ℕ
  /-- Current nonnegative fixed-point term `⌊scale * y^(2k) / (2k)!⌋`. -/
  term : ℕ
  /-- Current signed alternating partial sum accumulator. -/
  acc : ℤ

/-- Binary encoding of `CosState` in field order `(idx, term, acc)`. -/
private enc_structure encCosState : CosState where
  idx : encNat, term : encNat, acc : encIntBin

private def cosStep (par : CosParam) (st : CosState) : CosState :=
  let acc' : ℤ := if st.idx % 2 = 0 then st.acc + (st.term : ℤ) else st.acc - (st.term : ℤ)
  let denom := (2 * st.idx + 1) * (2 * st.idx + 2) * par.scale * par.scale
  let term' := (st.term * par.xSq) / denom
  ⟨st.idx + 1, term', acc'⟩

/-- Fixed-point approximation to `2 ^ qBits * cos(yFp / 2 ^ qBits)` for `yFp ≤ 2 ^ qBits`. -/
private def cosSeriesUnit (qBits yFp : ℕ) : ℤ :=
  let S := 2 ^ qBits
  let yC := min yFp S
  ((cosStep ⟨S, yC * yC⟩)^[qBits + 2] ⟨0, S, 0⟩).acc

private theorem cosStep_idx (par : CosParam) (st : CosState) (i : ℕ) :
    ((cosStep par)^[i] st).idx = st.idx + i :=
  Function.Semiconj.iterate_right_add_one (g := CosState.idx) (f := cosStep par)
    (fun _ => rfl) i st

private theorem cosStep_bounds (S yC : ℕ) (hy : yC ≤ S) (i : ℕ) :
    let st := (cosStep ⟨S, yC * yC⟩)^[i] ⟨0, S, 0⟩
    st.term ≤ S ∧ st.acc.natAbs ≤ i * S := by
  induction i with
  | zero => simp
  | succ i ih =>
    set st := (cosStep ⟨S, yC * yC⟩)^[i] ⟨0, S, 0⟩ with hst_def
    have hidx : st.idx = i := by simpa [hst_def] using cosStep_idx ⟨S, yC * yC⟩ ⟨0, S, 0⟩ i
    have hterm_le : (st.term * (yC * yC)) / ((2 * i + 1) * (2 * i + 2) * S * S) ≤ st.term :=
      Nat.div_le_of_le_mul <| by
        have h1 : st.term * (yC * yC) ≤ st.term * (S * S) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hy hy)
        have h2 : 1 * (S * S * st.term) ≤ (2 * i + 1) * (2 * i + 2) * (S * S * st.term) :=
          Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (by omega))
        linarith
    rw [Function.iterate_succ_apply']
    dsimp only [cosStep] at ih ⊢
    rw [← hst_def, hidx]
    refine ⟨hterm_le.trans ih.1, ?_⟩
    have hadd : (st.acc + (st.term : ℤ)).natAbs ≤ st.acc.natAbs + st.term := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_add_le st.acc (st.term : ℤ)
    have hsub : (st.acc - (st.term : ℤ)).natAbs ≤ st.acc.natAbs + st.term := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le st.acc (st.term : ℤ)
    split_ifs <;> nlinarith [ih.1, ih.2]

private theorem cosStep_term_error (qBits yFp : ℕ) (hy : yFp ≤ 2 ^ qBits) (k : ℕ) :
    let S : ℕ := 2 ^ qBits
    let y : ℝ := (yFp : ℝ) / (S : ℝ)
    let term := ((cosStep ⟨S, yFp * yFp⟩)^[k] ⟨0, S, 0⟩).term
    (term : ℝ) ≤ (S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) ∧
      (S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) - (term : ℝ) ≤ 2 := by
  set S : ℕ := 2 ^ qBits
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hy1 : y ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast hy)
  induction k with
  | zero => simp [S]
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [cosStep]
    set st := (cosStep ⟨S, yFp * yFp⟩)^[k] ⟨0, S, 0⟩
    have hidx : st.idx = k := by simpa [st] using cosStep_idx ⟨S, yFp * yFp⟩ ⟨0, S, 0⟩ k
    rw [hidx]
    set term := st.term
    set A : ℝ := (S : ℝ) * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)
    set r : ℝ := y ^ 2 / ((2 * k + 1 : ℝ) * (2 * k + 2 : ℝ))
    have hdiv := cast_div_bounds (term * (yFp * yFp)) ((2 * k + 1) * (2 * k + 2) * S * S)
    have hterm_eq :
        ((term * (yFp * yFp) : ℕ) : ℝ) / (((2 * k + 1) * (2 * k + 2) * S * S : ℕ) : ℝ) =
          (term : ℝ) * r := by
      simp only [y, r]
      push_cast
      field_simp [hSpos.ne']
    rw [hterm_eq] at hdiv
    have hpow_step : (S : ℝ) * y ^ (2 * (k + 1)) / (Nat.factorial (2 * (k + 1)) : ℝ) = A * r := by
      dsimp only [A, r]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
        pow_succ, pow_succ]
      push_cast
      field_simp [Nat.factorial_ne_zero (2 * k)]
      ring
    have hr_le : r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hySq : y ^ 2 ≤ 1 := by nlinarith [show 0 ≤ y by positivity]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    rw [hpow_step]
    refine ⟨hdiv.1.trans (mul_le_mul_of_nonneg_right ih.1 (by positivity)), ?_⟩
    have herr_mul : (A - (term : ℝ)) * r ≤ 1 :=
      (mul_le_mul ih.2 hr_le (by positivity) (by norm_num)).trans_eq (by norm_num)
    linarith [hdiv.2]

private theorem abs_cosSeriesUnit_div_sub_cos_le (qBits yFp : ℕ) (hy : yFp ≤ 2 ^ qBits) :
    |(cosSeriesUnit qBits yFp : ℝ) / (2 : ℝ) ^ qBits -
        Real.cos ((yFp : ℝ) / (2 : ℝ) ^ qBits)| ≤
      (2 * ((qBits : ℝ) + 2) + 1) / (2 : ℝ) ^ qBits := by
  set S : ℕ := 2 ^ qBits
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ qBits := by simp only [S, Nat.cast_pow, Nat.cast_ofNat]
  have hSpos : (0 : ℝ) < (S : ℝ) := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast hy)
  have hgen : ∀ n : ℕ,
      |(((cosStep ⟨S, yFp * yFp⟩)^[n] ⟨0, S, 0⟩).acc : ℝ) -
          (S : ℝ) * ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := cosStep_term_error qBits yFp hy n
      set st := (cosStep ⟨S, yFp * yFp⟩)^[n] ⟨0, S, 0⟩
      have hidx : st.idx = n := by simpa [st] using cosStep_idx ⟨S, yFp * yFp⟩ ⟨0, S, 0⟩ n
      dsimp only at ht
      have ht_err :
          |(st.term : ℝ) - (S : ℝ) * (y ^ (2 * n) / (Nat.factorial (2 * n) : ℝ))| ≤ 2 := by
        rw [← mul_div_assoc, abs_le]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      dsimp only [cosStep]
      rw [hidx]
      have hcast :
          ((if n % 2 = 0 then st.acc + (st.term : ℤ) else st.acc - (st.term : ℤ) : ℤ) : ℝ) =
            if n % 2 = 0 then (st.acc : ℝ) + st.term else (st.acc : ℝ) - st.term := by
        split_ifs <;> push_cast <;> rfl
      rw [hcast]
      refine (abs_altStep_real_sub_le (by ring) ih ht_err).trans_eq ?_
      push_cast
      ring
  set N : ℕ := qBits + 2
  have hsum_err :
      |(cosSeriesUnit qBits yFp : ℝ) / (S : ℝ) -
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        2 * ((qBits : ℝ) + 2) / (S : ℝ) := by
    rw [show cosSeriesUnit qBits yFp = ((cosStep ⟨S, yFp * yFp⟩)^[N] ⟨0, S, 0⟩).acc by
      simp only [cosSeriesUnit, S, N, min_eq_left hy]]
    exact abs_div_sub_le_of_abs_sub_mul_le hSpos
      ((hgen N).trans_eq (by simp only [N, Nat.cast_add, Nat.cast_ofNat]))
  have htail :
      |Real.cos y -
          ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)| ≤
        1 / (S : ℝ) := by
    have hfac : 2 ^ qBits ≤ Nat.factorial (2 * N) := calc
      2 ^ qBits ≤ Nat.factorial 1 * 2 ^ (2 * N - 1) := by
        simpa only [Nat.factorial_one, one_mul] using Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ Nat.factorial (1 + (2 * N - 1)) := Nat.factorial_mul_pow_le_factorial
      _ = Nat.factorial (2 * N) := congrArg Nat.factorial (by omega)
    calc
      _ ≤ |y| ^ (2 * N) / (Nat.factorial (2 * N) : ℝ) :=
        Real.abs_cos_sub_sum_range_le (r := y) (by rwa [abs_of_nonneg hy0]) N
      _ ≤ 1 / (Nat.factorial (2 * N) : ℝ) := div_le_div_of_nonneg_right
        ((abs_of_nonneg hy0).symm ▸ pow_le_one₀ hy0 hy1) (by positivity)
      _ ≤ 1 / (S : ℝ) := div_le_div_of_nonneg_left zero_le_one hSpos (by exact_mod_cast hfac)
  rw [← hS_cast, add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add hsum_err (abs_sub_comm (Real.cos y) _ ▸ htail))

@[local fun_prop]
private theorem computableInPolyTime_cosSeriesUnit :
    ComputableInPolyTime (fun p : ℕ × ℕ => cosSeriesUnit p.1 p.2)
      (encProd encUnary encNat) encIntBin := by
  have := binary_two_pow
  have hstep : ComputableInPolyTime (fun q : CosParam × CosState => cosStep q.1 q.2)
      (encProd encCosParam encCosState) encCosState := by
    have hcond : ComputableInPolyTime (fun q : CosParam × CosState => decide (q.2.idx % 2 = 0))
        (encProd encCosParam encCosState) encBool :=
      (binary_mod' (encCosState_idx_polyTime (snd encCosParam encCosState))
        (const 2)).decide_eq' (const 0)
    unfold cosStep
    exact encCosState_mk_polyTime (by polytime) (by polytime) (by polytime)
  have hiter := iterateWith (encIn := encProd encUnary encNat) (encPar := encCosParam)
    (encState := encCosState)
    (par := fun p : ℕ × ℕ =>
      (⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩ : CosParam))
    (count := fun p : ℕ × ℕ => p.1 + 2)
    (init := fun p : ℕ × ℕ => (⟨0, 2 ^ p.1, 0⟩ : CosState))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 16 * (encProd encUnary encNat p).length + 40) (by growth_poly)
    (fun p i hi => by
      have hinv := cosStep_bounds (2 ^ p.1) (min p.2 (2 ^ p.1)) (min_le_right _ _) i
      have hidx : ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
          ⟨0, 2 ^ p.1, 0⟩).idx = i := by
        simpa using cosStep_idx ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩ ⟨0, 2 ^ p.1, 0⟩ i
      dsimp only at hinv
      have hacc_lt :
          ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
            ⟨0, 2 ^ p.1, 0⟩).acc.natAbs < 2 ^ (2 * p.1 + 3) := by
        have hi2 : i < 2 ^ (p.1 + 3) := lt_of_le_of_lt hi
          (lt_trans (by omega : p.1 + 2 < p.1 + 3) Nat.lt_two_pow_self)
        calc
          _ ≤ i * 2 ^ p.1 := hinv.2
          _ < 2 ^ (p.1 + 3) * 2 ^ p.1 := Nat.mul_lt_mul_of_pos_right hi2 (by positivity)
          _ = 2 ^ (2 * p.1 + 3) := by
            rw [← pow_add]
            congr 1
            omega
      have hl1 := length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hi Nat.lt_two_pow_self)
      have hl2 :=
        length_encNat_le_of_lt_two_pow (hinv.1.trans_lt (Nat.pow_lt_pow_succ one_lt_two))
      have hl3 : (encIntBin ((cosStep ⟨2 ^ p.1, min p.2 (2 ^ p.1) * min p.2 (2 ^ p.1)⟩)^[i]
          ⟨0, 2 ^ p.1, 0⟩).acc).length ≤ 2 * p.1 + 4 := by
        rw [length_encIntBin]
        have := Nat.size_le.mpr hacc_lt
        omega
      simp only [encCosState_apply, length_encProd, encUnary_apply, List.length_replicate,
        hidx] at hl1 hl2 hl3 ⊢
      omega)
  exact encCosState_acc_polyTime hiter

/-- Clamping a real value to `[a, b]` contracts its distance to any target `t ∈ [a, b]`. -/
private theorem abs_clamp_sub_le {a b x t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    |max a (min b x) - t| ≤ |x - t| := by
  have ht : max a (min b t) = t := by rw [min_eq_right hb, max_eq_right ha]
  calc |max a (min b x) - t|
      = |max a (min b x) - max a (min b t)| := by rw [ht]
    _ ≤ max |a - a| |min b x - min b t| := abs_max_sub_max_le_max _ _ _ _
    _ = |min b x - min b t| := by simp
    _ ≤ max |b - b| |x - t| := abs_min_sub_min_le_max _ _ _ _
    _ = |x - t| := by simp

/-- Clamp a signed fixed-point integer to `[-S, S]`. -/
private def clampScale (S : ℕ) (z : ℤ) : ℤ :=
  if (S : ℤ) < z then (S : ℤ) else if z < -(S : ℤ) then -(S : ℤ) else z

private theorem natAbs_clampScale_le (S : ℕ) (z : ℤ) : (clampScale S z).natAbs ≤ S := by
  unfold clampScale
  split_ifs <;> omega

private theorem abs_clampScale_div_sub_le (S : ℕ) (hS : 0 < S) (z : ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |(clampScale S z : ℝ) / (S : ℝ) - t| ≤ |(z : ℝ) / (S : ℝ) - t| := by
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hclamp : (clampScale S z : ℝ) / (S : ℝ) = max (-1) (min 1 ((z : ℝ) / (S : ℝ))) := by
    unfold clampScale
    split_ifs with hhi hlo
    · have hz : 1 < (z : ℝ) / (S : ℝ) := (one_lt_div hSpos).mpr (by exact_mod_cast hhi)
      rw [Int.cast_natCast, div_self hSpos.ne', min_eq_left hz.le, max_eq_right (by norm_num)]
    · have hz : (z : ℝ) / (S : ℝ) < -1 := (div_lt_iff₀ hSpos).mpr (by cast_linarith only [hlo])
      rw [Int.cast_neg, Int.cast_natCast, neg_div, div_self hSpos.ne',
        min_eq_right (by linarith), max_eq_left hz.le]
    · have hz1 : (z : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hSpos).mpr (by exact_mod_cast not_lt.mp hhi)
      have hz2 : -1 ≤ (z : ℝ) / (S : ℝ) :=
        (le_div_iff₀ hSpos).mpr (by cast_linarith only [not_lt.mp hlo])
      rw [min_eq_right hz1, max_eq_right hz2]
  rw [hclamp]
  exact abs_clamp_sub_le (abs_le.mp ht).1 (abs_le.mp ht).2

/-- Clamped fixed-point double-angle step approximating `S * cos(2 y) = S * (2 cos²(y) - 1)`. -/
private def doubleCosClamped (S : ℕ) (c : ℤ) : ℤ :=
  clampScale S ((((2 * c.natAbs * c.natAbs) / S : ℕ) : ℤ) - (S : ℤ))

private theorem abs_doubleCosClamped_div_sub_le (S : ℕ) (hS : 0 < S) (c : ℤ) (hc : c.natAbs ≤ S)
    {y ε : ℝ} (herr : |(c : ℝ) / (S : ℝ) - Real.cos y| ≤ ε) :
    |(doubleCosClamped S c : ℝ) / (S : ℝ) - Real.cos (2 * y)| ≤ 4 * ε + 1 / (S : ℝ) := by
  refine (abs_clampScale_div_sub_le S hS _ (Real.abs_cos_le_one (2 * y))).trans ?_
  have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hcSq : ((c.natAbs : ℝ)) ^ 2 = (c : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have h1 :
      |(((((2 * c.natAbs * c.natAbs) / S : ℕ) : ℤ) - (S : ℤ) : ℤ) : ℝ) / (S : ℝ) -
          (2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1)| ≤ 1 / (S : ℝ) := by
    have hnum_eq : ((2 * c.natAbs * c.natAbs : ℕ) : ℝ) / (S : ℝ) / (S : ℝ) =
        2 * ((c : ℝ) / (S : ℝ)) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← sq, hcSq]
      field_simp [hSpos.ne']
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div, div_self hSpos.ne',
      sub_sub_sub_cancel_right, ← hnum_eq]
    exact abs_cast_div_div_sub_le (2 * c.natAbs * c.natAbs) S hSpos
  have hc_abs : |(c : ℝ) / (S : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hSpos, div_le_one hSpos, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast]
    exact_mod_cast hc
  have h2 : |2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1 - Real.cos (2 * y)| ≤ 4 * ε := by
    rw [Real.cos_two_mul,
      show 2 * ((c : ℝ) / (S : ℝ)) ^ 2 - 1 - (2 * Real.cos y ^ 2 - 1) =
        2 * ((c : ℝ) / (S : ℝ) - Real.cos y) * ((c : ℝ) / (S : ℝ) + Real.cos y) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum : |(c : ℝ) / (S : ℝ) + Real.cos y| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith [Real.abs_cos_le_one y])
    have hε0 : 0 ≤ ε := (abs_nonneg _).trans herr
    exact (mul_le_mul (mul_le_mul_of_nonneg_left herr (by norm_num)) hsum
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

/-- Symmetric round-to-nearest downshift of a signed integer by `2 ^ g`. -/
private def roundDivTwoPow (z : ℤ) (g : ℕ) : ℤ :=
  let q := (z.natAbs + 2 ^ (g - 1)) / 2 ^ g
  if z < 0 then -(q : ℤ) else (q : ℤ)

private theorem abs_roundDivTwoPow_sub_le (z : ℤ) (g : ℕ) (hg : 1 ≤ g) :
    |(roundDivTwoPow z g : ℝ) - (z : ℝ) / (2 : ℝ) ^ g| ≤ 1 / 2 := by
  have h := abs_div_two_pow_round_sub_le z.natAbs g hg
  unfold roundDivTwoPow
  dsimp only
  split_ifs with hz
  · have habs : (z.natAbs : ℝ) = -(z : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hz.le, Int.cast_neg]
    rw [habs] at h
    rw [Int.cast_neg, Int.cast_natCast, ← abs_neg]
    simpa only [neg_sub, sub_neg_eq_add, neg_div, add_comm] using h
  · have habs : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp hz)]
    simpa only [habs, Int.cast_natCast] using h

private theorem natAbs_roundDivTwoPow_le (z : ℤ) (prec g : ℕ) (hg : 1 ≤ g)
    (hz : z.natAbs ≤ 2 ^ (prec + g)) :
    (roundDivTwoPow z g).natAbs ≤ 2 ^ prec := by
  have hq := div_two_pow_round_le z.natAbs prec g hg hz
  unfold roundDivTwoPow
  dsimp only
  split_ifs <;> simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hq

/-- Guard bits for `fixedCos prec` ensuring series, double-angle, and downshift errors stay below
`2 ^ (-prec)`. -/
private def cosGuard (prec : ℕ) : ℕ := Nat.clog 2 (prec + 16) + 12

private theorem cosGuard_bound (prec : ℕ) :
    2 * (128 * (prec + cosGuard prec) + 341) ≤ 2 ^ cosGuard prec := by
  have hA : prec + 16 ≤ 2 ^ Nat.clog 2 (prec + 16) := Nat.le_pow_clog Nat.one_lt_two _
  have hc : Nat.clog 2 (prec + 16) ≤ 2 ^ Nat.clog 2 (prec + 16) :=
    (Nat.clog_le_self 2 (prec + 16)).trans hA
  unfold cosGuard
  generalize Nat.clog 2 (prec + 16) = c at hA hc ⊢
  rw [pow_add]
  generalize 2 ^ c = A at hA hc ⊢
  omega

/-- Fixed-point approximation to `2 ^ prec * cos(angleNum / 2 ^ prec)` for `angleNum ≤ 8 * 2 ^ prec`
(covering `[0, π / 2]`, `[0, π]`, and `[0, 2π]`), via Taylor evaluation on `[0, 1]` and three
double-angle steps. -/
def fixedCos (prec angleNum : ℕ) : ℤ :=
  let g := cosGuard prec
  let qBits := prec + g
  let S := 2 ^ qBits
  let yFp := min (angleNum * 2 ^ (g - 3)) S
  let c0 := clampScale S (cosSeriesUnit qBits yFp)
  let c1 := doubleCosClamped S c0
  let c2 := doubleCosClamped S c1
  let c3 := doubleCosClamped S c2
  roundDivTwoPow c3 g

/-- `fixedCos prec angleNum` stays within `[-2 ^ prec, 2 ^ prec]`. -/
theorem natAbs_fixedCos_le (prec angleNum : ℕ) : (fixedCos prec angleNum).natAbs ≤ 2 ^ prec := by
  unfold fixedCos doubleCosClamped
  exact natAbs_roundDivTwoPow_le _ prec (cosGuard prec)
    (by unfold cosGuard; omega) (natAbs_clampScale_le _ _)

/-- Fixed-point cosine error bound: for `angleNum ≤ 8 * 2 ^ prec` (i.e. `x ∈ [0, 8]`),
`fixedCos prec angleNum / 2 ^ prec` approximates `Real.cos (angleNum / 2 ^ prec)` within
`2 ^ (-prec)`. -/
theorem abs_fixedCos_div_sub_cos_le (prec angleNum : ℕ) (h : angleNum ≤ 8 * 2 ^ prec) :
    |(fixedCos prec angleNum : ℝ) / (2 : ℝ) ^ prec -
        Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by
  have hg12 : 12 ≤ cosGuard prec := Nat.le_add_left 12 _
  have hgb_nat : 2 * (128 * (prec + cosGuard prec) + 341) ≤ 2 ^ cosGuard prec :=
    cosGuard_bound prec
  unfold fixedCos
  generalize cosGuard prec = g at hg12 hgb_nat ⊢
  set qBits := prec + g
  set S : ℕ := 2 ^ qBits
  have hSpos : 0 < S := Nat.pow_pos (by omega)
  have hS_cast : (S : ℝ) = (2 : ℝ) ^ qBits := by simp only [S, Nat.cast_pow, Nat.cast_ofNat]
  have hy_le : angleNum * 2 ^ (g - 3) ≤ S := by
    have h8 : 8 * 2 ^ prec * 2 ^ (g - 3) = S := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
      exact congrArg (2 ^ ·) (by omega)
    exact (Nat.mul_le_mul_right _ h).trans_eq h8
  dsimp only
  rw [min_eq_left hy_le]
  set yFp := angleNum * 2 ^ (g - 3)
  set y : ℝ := (yFp : ℝ) / (S : ℝ)
  have h8y : 2 * (2 * (2 * y)) = (angleNum : ℝ) / (2 : ℝ) ^ prec := by
    dsimp only [y, yFp]
    rw [hS_cast, show qBits = prec + (g - 3) + 3 by omega, pow_add, pow_add,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  set c0 := clampScale S (cosSeriesUnit qBits yFp)
  set c1 := doubleCosClamped S c0
  set c2 := doubleCosClamped S c1
  set c3 := doubleCosClamped S c2
  have he0 : |(c0 : ℝ) / (S : ℝ) - Real.cos y| ≤ (2 * (qBits : ℝ) + 5) / (S : ℝ) :=
    (abs_clampScale_div_sub_le S hSpos _ (Real.abs_cos_le_one y)).trans
      (by simpa only [y, hS_cast, show 2 * ((qBits : ℝ) + 2) + 1 = 2 * (qBits : ℝ) + 5 by ring]
        using abs_cosSeriesUnit_div_sub_cos_le qBits yFp hy_le)
  have he1 := abs_doubleCosClamped_div_sub_le S hSpos c0 (natAbs_clampScale_le _ _) he0
  have he2 := abs_doubleCosClamped_div_sub_le S hSpos c1 (natAbs_clampScale_le _ _) he1
  have he3_raw : |(c3 : ℝ) / (2 : ℝ) ^ qBits - Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤
      (128 * (qBits : ℝ) + 341) / (2 : ℝ) ^ qBits := by
    rw [← h8y, ← hS_cast]
    exact (abs_doubleCosClamped_div_sub_le S hSpos c2 (natAbs_clampScale_le _ _) he2).trans_eq
      (by ring)
  have he3 : |(c3 : ℝ) / (2 : ℝ) ^ qBits - Real.cos ((angleNum : ℝ) / (2 : ℝ) ^ prec)| ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    refine he3_raw.trans ?_
    rw [zpow_neg, zpow_natCast, pow_add 2 prec g, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    cast_nlinarith only [hgb_nat, show (0 : ℝ) < (2 : ℝ) ^ prec by positivity]
  have hshift := abs_div_two_pow_sub_div_add_le prec g (abs_roundDivTwoPow_sub_le c3 g (by omega))
  exact ((abs_sub_le _ _ _).trans (add_le_add hshift he3)).trans_eq (by ring)

@[local fun_prop]
private theorem computableInPolyTime_cosGuard :
    ComputableInPolyTime cosGuard encUnary encUnary := by
  have := binary_clog_two
  polytime [cosGuard]

@[local fun_prop]
private theorem computableInPolyTime_clampScale :
    ComputableInPolyTime (fun p : ℕ × ℤ => clampScale p.1 p.2)
      (encProd encNat encIntBin) encIntBin := by
  polytime [clampScale]

@[local fun_prop]
private theorem computableInPolyTime_doubleCosClamped :
    ComputableInPolyTime (fun p : ℕ × ℤ => doubleCosClamped p.1 p.2)
      (encProd encNat encIntBin) encIntBin := by
  polytime [doubleCosClamped]

@[local fun_prop]
private theorem computableInPolyTime_roundDivTwoPow :
    ComputableInPolyTime (fun p : ℤ × ℕ => roundDivTwoPow p.1 p.2)
      (encProd encIntBin encUnary) encIntBin := by
  have := binary_two_pow
  have hq : ComputableInPolyTime (fun p : ℤ × ℕ => (p.1.natAbs + 2 ^ (p.2 - 1)) / 2 ^ p.2)
      (encProd encIntBin encUnary) encNat := by polytime
  exact (intBin_signMagnitude' (intBin_isNeg.comp (fst encIntBin encUnary)) hq).of_enc_eq fun p =>
    congrArg encIntBin (by
      unfold roundDivTwoPow
      by_cases h : p.1 < 0 <;>
        simp only [Function.comp_apply, h, decide_true, decide_false, ↓reduceIte,
          Bool.false_eq_true])

section FixedCosPolyTime
attribute [local irreducible] encUnary encNat encIntBin
  cosGuard cosSeriesUnit clampScale doubleCosClamped roundDivTwoPow

/-- `fixedCos` is computable in polynomial time in unary precision `prec` and binary `angleNum`. -/
@[fun_prop]
theorem computableInPolyTime_fixedCos :
    ComputableInPolyTime (fun p : ℕ × ℕ => fixedCos p.1 p.2)
      (encProd encUnary encNat) encIntBin := by
  have := binary_two_pow
  have hg : ComputableInPolyTime (fun p : ℕ × ℕ => cosGuard p.1)
      (encProd encUnary encNat) encUnary := by polytime
  have hqBits : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + cosGuard p.1)
      (encProd encUnary encNat) encUnary := by polytime
  have hS : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ (p.1 + cosGuard p.1))
      (encProd encUnary encNat) encNat := by polytime
  have hyFp : ComputableInPolyTime
      (fun p : ℕ × ℕ => min (p.2 * 2 ^ (cosGuard p.1 - 3)) (2 ^ (p.1 + cosGuard p.1)))
      (encProd encUnary encNat) encNat := by polytime
  have hc0 := computableInPolyTime_clampScale.comp
    (hS.prod (computableInPolyTime_cosSeriesUnit.comp (hqBits.prod hyFp)))
  have hc1 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc0)
  have hc2 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc1)
  have hc3 := computableInPolyTime_doubleCosClamped.comp (hS.prod hc2)
  unfold fixedCos
  dsimp only
  exact computableInPolyTime_roundDivTwoPow.comp (hc3.prod hg)

end FixedCosPolyTime

/-! ### 2. Fixed-point `arccos(√(num / den))` via binary search -/

/-- Dyadic multiple of `π / 2`: `m * π / 2 ^ (prec + 1) ∈ [0, π / 2]` for `m ≤ 2 ^ prec`. -/
@[expose] noncomputable def dyadicHalfPiAngle (prec m : ℕ) : ℝ :=
  (m : ℝ) * Real.pi / (2 : ℝ) ^ (prec + 1)

/-- For `m ≤ 2 ^ prec`, `dyadicHalfPiAngle prec m` lies in `[0, π / 2]`. -/
theorem dyadicHalfPiAngle_mem_Icc {prec m : ℕ} (hm : m ≤ 2 ^ prec) :
    0 ≤ dyadicHalfPiAngle prec m ∧ dyadicHalfPiAngle prec m ≤ Real.pi / 2 := by
  unfold dyadicHalfPiAngle
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, ← div_div, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by positivity)]
  cast_nlinarith only [hm, Real.pi_pos]

/-- Nonnegative fixed-point approximation to `2 ^ qBits * cos(m * π / 2 ^ (gridBits + 1))`. -/
private def cosDyadicHalfPi (qBits gridBits m : ℕ) : ℕ :=
  let xNum := (m * piApprox (qBits + 2)) / 2 ^ (gridBits + 3)
  min (2 ^ qBits) (fixedCos qBits xNum).toNat

private theorem cosDyadicHalfPi_le (qBits gridBits m : ℕ) :
    cosDyadicHalfPi qBits gridBits m ≤ 2 ^ qBits :=
  Nat.min_le_left _ _

private theorem piApprox_le_four_mul (k : ℕ) (hk : 2 ≤ k) : piApprox k ≤ 4 * 2 ^ k := by
  have hpi := abs_piApprox_div_sub_pi_le k
  have hpow : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (Nat.pow_le_pow_right (by omega) hk : 2 ^ 2 ≤ 2 ^ k))
  have hreal : (piApprox k : ℝ) / (2 : ℝ) ^ k ≤ 4 := by
    linarith [(abs_le.mp hpi).2, Real.pi_lt_d2]
  exact_mod_cast (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mp hreal

private theorem abs_cosDyadicHalfPi_sq_sub_le (qBits gridBits m : ℕ) (hm : m ≤ 2 ^ gridBits) :
    |((cosDyadicHalfPi qBits gridBits m : ℝ) / (2 : ℝ) ^ qBits) ^ 2 -
        (Real.cos (dyadicHalfPiAngle gridBits m)) ^ 2| ≤ 6 / (2 : ℝ) ^ qBits := by
  set xNum := (m * piApprox (qBits + 2)) / 2 ^ (gridBits + 3)
  set φ := dyadicHalfPiAngle gridBits m
  have h2q : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have hxNum_le : xNum ≤ 8 * 2 ^ qBits := Nat.div_le_of_le_mul <| calc
    m * piApprox (qBits + 2) ≤ 2 ^ gridBits * (4 * 2 ^ (qBits + 2)) :=
      Nat.mul_le_mul hm (piApprox_le_four_mul _ (by omega))
    _ = 2 ^ (gridBits + 3) * (2 * 2 ^ qBits) := by
      rw [pow_add 2 qBits 2, pow_add 2 gridBits 3]
      ring
    _ ≤ 2 ^ (gridBits + 3) * (8 * 2 ^ qBits) := Nat.mul_le_mul_left _ (by omega)
  have hx_err : |(xNum : ℝ) / (2 : ℝ) ^ qBits - φ| ≤ (9 / 8 : ℝ) / (2 : ℝ) ^ qBits := by
    have h1 := abs_cast_div_div_sub_le (m * piApprox (qBits + 2)) (2 ^ (gridBits + 3)) h2q
    have hQ :
        ((m * piApprox (qBits + 2) : ℕ) : ℝ) / ((2 ^ (gridBits + 3) : ℕ) : ℝ) / (2 : ℝ) ^ qBits =
          ((m : ℝ) / (2 : ℝ) ^ (gridBits + 1)) *
            ((piApprox (qBits + 2) : ℝ) / (2 : ℝ) ^ (qBits + 2)) := by
      push_cast
      rw [pow_add 2 gridBits 3, pow_add 2 gridBits 1, pow_add 2 qBits 2]
      field_simp
    have h2 :
        |((m : ℝ) / (2 : ℝ) ^ (gridBits + 1)) *
            ((piApprox (qBits + 2) : ℝ) / (2 : ℝ) ^ (qBits + 2)) - φ| ≤
          (1 / 8 : ℝ) / (2 : ℝ) ^ qBits := by
      rw [show φ = ((m : ℝ) / (2 : ℝ) ^ (gridBits + 1)) * Real.pi from mul_div_right_comm _ _ _,
        ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have hm_div : (m : ℝ) / (2 : ℝ) ^ (gridBits + 1) ≤ 1 / 2 := by
        rw [pow_succ, ← div_div, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        exact (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
      have hpi' : |(piApprox (qBits + 2) : ℝ) / (2 : ℝ) ^ (qBits + 2) - Real.pi| ≤
          (1 / 4 : ℝ) / (2 : ℝ) ^ qBits := by
        refine (abs_piApprox_div_sub_pi_le (qBits + 2)).trans_eq ?_
        rw [zpow_neg, zpow_natCast, pow_add]
        field_simp
        norm_num
      exact (mul_le_mul hm_div hpi' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    exact ((abs_sub_le _ _ _).trans (add_le_add (hQ ▸ h1) h2)).trans_eq (by ring)
  have hcos_raw : |(fixedCos qBits xNum : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ| ≤
      3 / (2 : ℝ) ^ qBits := by
    have hfc := abs_fixedCos_div_sub_cos_le qBits xNum hxNum_le
    rw [zpow_neg, zpow_natCast, ← one_div] at hfc
    have htri := (abs_sub_le _ (Real.cos ((xNum : ℝ) / (2 : ℝ) ^ qBits)) _).trans
      (add_le_add hfc ((Real.abs_cos_sub_cos_le _ _).trans hx_err))
    linarith [div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) + 9 / 8 ≤ 3) h2q.le,
      add_div (1 : ℝ) (9 / 8 : ℝ) ((2 : ℝ) ^ qBits)]
  have hcos_nn : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, (dyadicHalfPiAngle_mem_Icc hm).1],
      (dyadicHalfPiAngle_mem_Icc hm).2⟩
  set c := cosDyadicHalfPi qBits gridBits m
  have hc_err : |(c : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ| ≤ 3 / (2 : ℝ) ^ qBits := by
    have hc_clamp : (c : ℝ) / (2 : ℝ) ^ qBits =
        max 0 (min 1 ((fixedCos qBits xNum : ℝ) / (2 : ℝ) ^ qBits)) := by
      dsimp only [c, cosDyadicHalfPi]
      rw [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.ofNat_toNat,
        Int.cast_max, Int.cast_zero, max_comm, ← min_div_div_right h2q.le, div_self h2q.ne',
        ← max_div_div_right h2q.le, zero_div, min_max_distrib_left, min_eq_right zero_le_one]
    exact hc_clamp ▸ (abs_clamp_sub_le hcos_nn (Real.cos_le_one φ)).trans hcos_raw
  have hc_le1 : (c : ℝ) / (2 : ℝ) ^ qBits ≤ 1 :=
    (div_le_one h2q).mpr (by exact_mod_cast cosDyadicHalfPi_le qBits gridBits m)
  rw [show ((c : ℝ) / (2 : ℝ) ^ qBits) ^ 2 - (Real.cos φ) ^ 2 =
      ((c : ℝ) / (2 : ℝ) ^ qBits - Real.cos φ) * ((c : ℝ) / (2 : ℝ) ^ qBits + Real.cos φ) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (by positivity) hcos_nn)]
  exact (mul_le_mul hc_err
    (show (c : ℝ) / (2 : ℝ) ^ qBits + Real.cos φ ≤ 2 by linarith [Real.cos_le_one φ])
    (by positivity) (by positivity)).trans_eq (by ring)

/-- Parameters for the binary-search `arccos(√(num / den))` loop. -/
private structure ArccosParam where
  /-- Cosine evaluation precision `2 * prec + 9` (unary). -/
  qBits : ℕ
  /-- Grid exponent `prec + 1` (unary). -/
  gridBits : ℕ
  /-- Rational ratio numerator `num`. -/
  num : ℕ
  /-- Rational ratio denominator `den`. -/
  den : ℕ
  /-- Squared cosine scale `(2 ^ qBits) ^ 2`. -/
  scaleSq : ℕ

/-- Framing encoding of `ArccosParam` with unary precisions and binary ratio operands. -/
private enc_structure encArccosParam : ArccosParam where
  qBits : encUnary, gridBits : encUnary, num : encNat, den : encNat, scaleSq : encNat

/-- Binary search bracket `[lo, hi]` on `[0, 2 ^ gridBits]`. -/
private structure ArccosState where
  /-- Lower grid endpoint `lo`. -/
  lo : ℕ
  /-- Upper grid endpoint `hi`. -/
  hi : ℕ

/-- Binary encoding of `ArccosState`. -/
private enc_structure encArccosState : ArccosState where
  lo : encNat, hi : encNat

private def arccosStep (par : ArccosParam) (st : ArccosState) : ArccosState :=
  let mid := (st.lo + st.hi) / 2
  let c := cosDyadicHalfPi par.qBits par.gridBits mid
  if par.num * par.scaleSq ≤ c * c * par.den then ⟨mid, st.hi⟩ else ⟨st.lo, mid⟩

/-- Binary-search fixed-point evaluator for `arccos(√(num / den))` on `[0, π / 2]`.
Outputs `m ≤ 2 ^ prec` representing the dyadic angle `m * π / 2 ^ (prec + 1)`, without computing
any square root. -/
def fixedArccosSqrt (prec num den : ℕ) : ℕ :=
  let gridBits := prec + 1
  let qBits := 2 * prec + 9
  let S := 2 ^ qBits
  let st := (arccosStep ⟨qBits, gridBits, num, den, S * S⟩)^[gridBits] ⟨0, 2 ^ gridBits⟩
  (st.lo + 1) / 2

private theorem arccosStep_bracket (par : ArccosParam) (i : ℕ) (hi : i ≤ par.gridBits) :
    let st := (arccosStep par)^[i] ⟨0, 2 ^ par.gridBits⟩
    st.hi = st.lo + 2 ^ (par.gridBits - i) ∧ st.hi ≤ 2 ^ par.gridBits := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hdiff, hhi⟩ := ih (by omega)
    set st := (arccosStep par)^[i] ⟨0, 2 ^ par.gridBits⟩ with hst_def
    have hpow : 2 ^ (par.gridBits - i) = 2 * 2 ^ (par.gridBits - (i + 1)) := by
      conv_lhs => rw [show par.gridBits - i = (par.gridBits - (i + 1)) + 1 by omega]
      rw [pow_succ']
    have hmid : (st.lo + st.hi) / 2 = st.lo + 2 ^ (par.gridBits - (i + 1)) := by
      rw [hdiff, hpow]
      omega
    dsimp only
    rw [Function.iterate_succ_apply', ← hst_def]
    dsimp only [arccosStep]
    rw [hmid]
    split_ifs <;> dsimp only <;> omega

/-- `fixedArccosSqrt prec num den` stays in `[0, 2 ^ prec]`. -/
theorem fixedArccosSqrt_le (prec num den : ℕ) : fixedArccosSqrt prec num den ≤ 2 ^ prec := by
  unfold fixedArccosSqrt
  dsimp only
  set par : ArccosParam :=
    ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
  have hbr := arccosStep_bracket par (prec + 1) le_rfl
  dsimp only at hbr
  have h2p : 2 ^ (prec + 1) = 2 * 2 ^ prec := pow_succ' 2 prec
  have hpar_g : par.gridBits = prec + 1 := rfl
  rw [hpar_g, Nat.sub_self, pow_zero] at hbr
  omega

private theorem arccosStep_invariant (prec num den : ℕ) (hden : 0 < den) (hle : num ≤ den)
    (i : ℕ) (hi : i ≤ prec + 1) :
    let par : ArccosParam :=
      ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
    let st := (arccosStep par)^[i] ⟨0, 2 ^ (prec + 1)⟩
    (num : ℝ) / (den : ℝ) - 6 / (2 : ℝ) ^ (2 * prec + 9) ≤
        (Real.cos (dyadicHalfPiAngle (prec + 1) st.lo)) ^ 2 ∧
      (Real.cos (dyadicHalfPiAngle (prec + 1) st.hi)) ^ 2 ≤
        (num : ℝ) / (den : ℝ) + 6 / (2 : ℝ) ^ (2 * prec + 9) := by
  set gridBits := prec + 1
  set qBits := 2 * prec + 9
  set S := 2 ^ qBits
  set par : ArccosParam := ⟨qBits, gridBits, num, den, S * S⟩
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hSpos : (0 : ℝ) < (2 : ℝ) ^ qBits := by positivity
  have hη_nn : (0 : ℝ) ≤ 6 / (2 : ℝ) ^ qBits := by positivity
  have hp0 : (0 : ℝ) ≤ (num : ℝ) / (den : ℝ) := by positivity
  have hp1 : (num : ℝ) / (den : ℝ) ≤ 1 := (div_le_one hden_pos).mpr (by exact_mod_cast hle)
  induction i with
  | zero =>
    dsimp only
    rw [Function.iterate_zero, id_eq]
    have h0 : dyadicHalfPiAngle gridBits 0 = 0 := by simp [dyadicHalfPiAngle]
    have h1 : dyadicHalfPiAngle gridBits (2 ^ gridBits) = Real.pi / 2 := by
      unfold dyadicHalfPiAngle
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) gridBits,
        mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ gridBits ≠ 0)]
    rw [h0, h1, Real.cos_zero, Real.cos_pi_div_two]
    constructor <;> linarith
  | succ i ih =>
    obtain ⟨hlo_ih, hhi_ih⟩ := ih (by omega)
    have hbr := arccosStep_bracket par i (by change i ≤ gridBits; omega)
    set st := (arccosStep par)^[i] ⟨0, 2 ^ gridBits⟩ with hst_def
    have hbr' : st.hi = st.lo + 2 ^ (gridBits - i) ∧ st.hi ≤ 2 ^ gridBits := hbr
    have hlo_le : st.lo ≤ st.hi := by rw [hbr'.1]; exact Nat.le_add_right _ _
    set mid := (st.lo + st.hi) / 2
    have hmid_le : mid ≤ 2 ^ gridBits := by
      have := hbr'.2
      dsimp only [mid]
      omega
    have hcos_sq := abs_cosDyadicHalfPi_sq_sub_le qBits gridBits mid hmid_le
    set c := cosDyadicHalfPi qBits gridBits mid
    have hiff : num * (S * S) ≤ c * c * den ↔
        (num : ℝ) / (den : ℝ) ≤ ((c : ℝ) / (2 : ℝ) ^ qBits) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ hden_pos (pow_pos hSpos 2)]
      exact_mod_cast (show num * (S * S) ≤ c * c * den ↔
        num * (2 ^ qBits) ^ 2 ≤ c ^ 2 * den by simp only [S, sq])
    dsimp only
    rw [Function.iterate_succ_apply', ← hst_def]
    dsimp only [arccosStep]
    split_ifs with hcmp
    · exact ⟨by linarith [hiff.mp hcmp, (abs_le.mp hcos_sq).2], hhi_ih⟩
    · exact ⟨hlo_ih, by linarith [not_le.mp (hiff.not.mp hcmp), (abs_le.mp hcos_sq).1]⟩

private theorem abs_sub_le_sqrt_abs_sq_sub_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a - b| ≤ Real.sqrt |a ^ 2 - b ^ 2| := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul,
    abs_of_nonneg (add_nonneg ha hb), sq_abs]
  have h1 : |a - b| ≤ a + b := by rw [abs_le]; constructor <;> linarith
  have h2 : (a - b) ^ 2 = |a - b| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (a - b)]

private theorem abs_cos_sin_of_neighbor {φ ψ p η step : ℝ}
    (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ Real.pi / 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdist : |φ - ψ| ≤ step) (herr : |(Real.cos ψ) ^ 2 - p| ≤ η) :
    |Real.cos φ - Real.sqrt p| ≤ step + Real.sqrt η ∧
      |Real.sin φ - Real.sqrt (1 - p)| ≤ step + Real.sqrt η := by
  have hcos0 : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hψ1⟩
  have hsin0 : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ0 (by linarith [Real.pi_pos])
  have hc : |Real.cos ψ - Real.sqrt p| ≤ Real.sqrt η := calc
    |Real.cos ψ - Real.sqrt p| ≤ Real.sqrt |(Real.cos ψ) ^ 2 - (Real.sqrt p) ^ 2| :=
      abs_sub_le_sqrt_abs_sq_sub_sq hcos0 (Real.sqrt_nonneg p)
    _ = Real.sqrt |(Real.cos ψ) ^ 2 - p| := by rw [Real.sq_sqrt hp0]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt herr
  have hsin_sq : (Real.sin ψ) ^ 2 - (1 - p) = -((Real.cos ψ) ^ 2 - p) := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  have hs : |Real.sin ψ - Real.sqrt (1 - p)| ≤ Real.sqrt η := calc
    |Real.sin ψ - Real.sqrt (1 - p)| ≤
        Real.sqrt |(Real.sin ψ) ^ 2 - (Real.sqrt (1 - p)) ^ 2| :=
      abs_sub_le_sqrt_abs_sq_sub_sq hsin0 (Real.sqrt_nonneg _)
    _ = Real.sqrt |(Real.cos ψ) ^ 2 - p| := by rw [Real.sq_sqrt (by linarith), hsin_sq, abs_neg]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt herr
  exact ⟨(abs_sub_le _ (Real.cos ψ) _).trans
      (add_le_add ((Real.abs_cos_sub_cos_le φ ψ).trans hdist) hc),
    (abs_sub_le _ (Real.sin ψ) _).trans
      (add_le_add ((Real.abs_sin_sub_sin_le φ ψ).trans hdist) hs)⟩

/-- Amplitude accuracy certificate for `fixedArccosSqrt`: for `0 < den` and `num ≤ den`, the
dyadic angle `φ = dyadicHalfPiAngle prec (fixedArccosSqrt prec num den)` approximates both
`√(num / den)` via `cos φ` and `√(1 - num / den)` via `sin φ` within `2 ^ (-prec)`. -/
theorem fixedArccosSqrt_spec (prec num den : ℕ) (hden : 0 < den) (hle : num ≤ den) :
    let φ := dyadicHalfPiAngle prec (fixedArccosSqrt prec num den)
    let p : ℝ := (num : ℝ) / (den : ℝ)
    |Real.cos φ - Real.sqrt p| ≤ (2 : ℝ) ^ (-(prec : ℤ)) ∧
      |Real.sin φ - Real.sqrt (1 - p)| ≤ (2 : ℝ) ^ (-(prec : ℤ)) := by
  set par : ArccosParam :=
    ⟨2 * prec + 9, prec + 1, num, den, 2 ^ (2 * prec + 9) * 2 ^ (2 * prec + 9)⟩
  set st := (arccosStep par)^[prec + 1] ⟨0, 2 ^ (prec + 1)⟩
  set p : ℝ := (num : ℝ) / (den : ℝ)
  set η : ℝ := 6 / (2 : ℝ) ^ (2 * prec + 9)
  set φ_lo := dyadicHalfPiAngle (prec + 1) st.lo
  set φ_hi := dyadicHalfPiAngle (prec + 1) st.hi
  set φ := dyadicHalfPiAngle prec ((st.lo + 1) / 2)
  have hbr : st.hi = st.lo + 1 ∧ st.hi ≤ 2 ^ (prec + 1) := by
    have h := arccosStep_bracket par (prec + 1) le_rfl
    change st.hi = st.lo + 2 ^ (prec + 1 - (prec + 1)) ∧ st.hi ≤ 2 ^ (prec + 1) at h
    rwa [Nat.sub_self, pow_zero] at h
  obtain ⟨hinv_lo, hinv_hi⟩ := arccosStep_invariant prec num den hden hle (prec + 1) le_rfl
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hden)).mpr (by exact_mod_cast hle)
  have hlo_mem : 0 ≤ φ_lo ∧ φ_lo ≤ Real.pi / 2 :=
    dyadicHalfPiAngle_mem_Icc (by omega : st.lo ≤ 2 ^ (prec + 1))
  have hhi_mem : 0 ≤ φ_hi ∧ φ_hi ≤ Real.pi / 2 := dyadicHalfPiAngle_mem_Icc hbr.2
  have hstep : φ_hi - φ_lo = Real.pi / (2 : ℝ) ^ (prec + 2) := by
    dsimp only [φ_hi, φ_lo, dyadicHalfPiAngle]
    rw [hbr.1, Nat.cast_add, Nat.cast_one]
    ring
  have hstep_le : φ_hi - φ_lo ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    rw [hstep, zpow_neg, zpow_natCast, pow_add, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [Real.pi_lt_d2, show (0 : ℝ) < (2 : ℝ) ^ prec by positivity]
  have hsqrtη_le : Real.sqrt η ≤ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ)) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show ((1 / 8 : ℝ) * (2 : ℝ) ^ (-(prec : ℤ))) ^ 2 = (1 / 64 : ℝ) / (2 : ℝ) ^ (2 * prec) by
      rw [mul_pow, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm prec 2, ← div_eq_mul_inv]
      norm_num, show η = 6 / ((2 : ℝ) ^ (2 * prec) * 512) by
      dsimp only [η]
      rw [pow_add]
      norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show (0 : ℝ) < (2 : ℝ) ^ (2 * prec) by positivity]
  have hm_eq : φ = φ_lo ∨ φ = φ_hi := by
    have hrew : φ = dyadicHalfPiAngle (prec + 1) (2 * ((st.lo + 1) / 2)) := by
      dsimp only [φ, dyadicHalfPiAngle]
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
      ring
    rcases (show 2 * ((st.lo + 1) / 2) = st.lo ∨ 2 * ((st.lo + 1) / 2) = st.hi by omega) with h | h
    · exact Or.inl (by rw [hrew, h])
    · exact Or.inr (by rw [hrew, h])
  have hlo_hi : φ_lo ≤ φ_hi := by linarith [show 0 ≤ Real.pi / (2 : ℝ) ^ (prec + 2) by positivity]
  have hmem {ψ : ℝ} (hlo : φ_lo ≤ ψ) (hhi : ψ ≤ φ_hi) : |φ - ψ| ≤ φ_hi - φ_lo := by
    rcases hm_eq with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  have ⟨ψ, hψ0, hψ1, hψ_dist, hψ_err⟩ :
      ∃ ψ, 0 ≤ ψ ∧ ψ ≤ Real.pi / 2 ∧ |φ - ψ| ≤ φ_hi - φ_lo ∧ |(Real.cos ψ) ^ 2 - p| ≤ η := by
    by_cases h1 : (Real.cos φ_lo) ^ 2 ≤ p
    · exact ⟨φ_lo, hlo_mem.1, hlo_mem.2, hmem le_rfl hlo_hi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · by_cases h2 : p ≤ (Real.cos φ_hi) ^ 2
      · exact ⟨φ_hi, hhi_mem.1, hhi_mem.2, hmem hlo_hi le_rfl,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · refine ⟨Real.arccos (Real.sqrt p), Real.arccos_nonneg _,
          Real.arccos_le_pi_div_two.mpr (Real.sqrt_nonneg p), hmem ?_ ?_, ?_⟩
        · rw [← Real.arccos_cos hlo_mem.1 (by linarith [Real.pi_pos, hlo_mem.2])]
          exact Real.antitone_arccos (Real.sqrt_le_iff.mpr
            ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hlo_mem.1], hlo_mem.2⟩,
              le_of_not_ge h1⟩)
        · rw [← Real.arccos_cos hhi_mem.1 (by linarith [Real.pi_pos, hhi_mem.2])]
          exact Real.antitone_arccos (Real.le_sqrt_of_sq_le (le_of_not_ge h2))
        · rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr hp1),
            Real.sq_sqrt hp0, sub_self, abs_zero]
          positivity
  obtain ⟨hc, hs⟩ := abs_cos_sin_of_neighbor hψ0 hψ1 hp0 hp1 hψ_dist hψ_err
  change |Real.cos φ - Real.sqrt p| ≤ (2 : ℝ) ^ (-(prec : ℤ)) ∧
    |Real.sin φ - Real.sqrt (1 - p)| ≤ (2 : ℝ) ^ (-(prec : ℤ))
  exact ⟨by linarith, by linarith⟩

@[local fun_prop]
private theorem computableInPolyTime_cosDyadicHalfPi :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => cosDyadicHalfPi p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) encNat) encNat := by
  have := binary_two_pow
  polytime [cosDyadicHalfPi]

/-- `fixedArccosSqrt` is computable in polynomial time in unary `prec` and binary `num, den`. -/
@[fun_prop]
theorem computableInPolyTime_fixedArccosSqrt :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => fixedArccosSqrt p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encNat) encNat) encNat := by
  have := binary_two_pow
  let mkPar : (ℕ × ℕ) × ℕ → ArccosParam := fun p =>
    ⟨2 * p.1.1 + 9, p.1.1 + 1, p.1.2, p.2, 2 ^ (2 * p.1.1 + 9) * 2 ^ (2 * p.1.1 + 9)⟩
  have hstep : ComputableInPolyTime (fun q : ArccosParam × ArccosState => arccosStep q.1 q.2)
      (encProd encArccosParam encArccosState) encArccosState := by
    have hf := fst encArccosParam encArccosState
    have hs := snd encArccosParam encArccosState
    have hmid : ComputableInPolyTime (fun q : ArccosParam × ArccosState => (q.2.lo + q.2.hi) / 2)
        (encProd encArccosParam encArccosState) encNat := by polytime
    have hc : ComputableInPolyTime
        (fun q : ArccosParam × ArccosState =>
          cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2))
        (encProd encArccosParam encArccosState) encNat :=
      computableInPolyTime_cosDyadicHalfPi.comp
        (((encArccosParam_qBits_polyTime hf).prod (encArccosParam_gridBits_polyTime hf)).prod hmid)
    have hcond : ComputableInPolyTime
        (fun q : ArccosParam × ArccosState =>
          decide (q.1.num * q.1.scaleSq ≤
            cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2) *
            cosDyadicHalfPi q.1.qBits q.1.gridBits ((q.2.lo + q.2.hi) / 2) * q.1.den))
        (encProd encArccosParam encArccosState) encBool :=
      binary_le'
        (binary_mul' (encArccosParam_num_polyTime hf) (encArccosParam_scaleSq_polyTime hf))
        (binary_mul' (binary_mul' hc hc) (encArccosParam_den_polyTime hf))
    exact ite_decide hcond
      (encArccosState_mk_polyTime hmid (encArccosState_hi_polyTime hs))
      (encArccosState_mk_polyTime (encArccosState_lo_polyTime hs) hmid)
  have hiter := iterateWith
    (encIn := encProd (encProd encUnary encNat) encNat)
    (encPar := encArccosParam) (encState := encArccosState)
    (par := mkPar) (count := fun p : (ℕ × ℕ) × ℕ => p.1.1 + 1)
    (init := fun p : (ℕ × ℕ) × ℕ => (⟨0, 2 ^ (p.1.1 + 1)⟩ : ArccosState))
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun p => 8 * (encProd (encProd encUnary encNat) encNat p).length + 20)
    (by growth_poly)
    (fun p i hi => by
      have hbr := arccosStep_bracket (mkPar p) i hi
      set st := (arccosStep (mkPar p))^[i] ⟨0, 2 ^ (p.1.1 + 1)⟩
      have hbr' : st.hi = st.lo + 2 ^ (p.1.1 + 1 - i) ∧ st.hi ≤ 2 ^ (p.1.1 + 1) := hbr
      have hlo_le : st.lo ≤ 2 ^ (p.1.1 + 1) := (Nat.le_add_right _ _).trans (hbr'.1 ▸ hbr'.2)
      have hlo_lt : st.lo < 2 ^ (p.1.1 + 2) :=
        lt_of_le_of_lt hlo_le (Nat.pow_lt_pow_succ one_lt_two)
      have hhi_lt : st.hi < 2 ^ (p.1.1 + 2) :=
        lt_of_le_of_lt hbr'.2 (Nat.pow_lt_pow_succ one_lt_two)
      have hl1 := length_encNat_le_of_lt_two_pow hlo_lt
      have hl2 := length_encNat_le_of_lt_two_pow hhi_lt
      simp only [encArccosState_apply, length_encProd, encUnary_apply, List.length_replicate]
        at hl1 hl2 ⊢
      omega)
  have hlo := encArccosState_lo_polyTime hiter
  unfold fixedArccosSqrt
  exact binary_div' (binary_add' hlo (const 1)) (const 2)

/-! ### 3. Concrete verification examples -/

/-- At angle `0`, `fixedCos 4 0 = 16` (`cos(0) = 1` at scale `2 ^ 4`). -/
private example : fixedCos 4 0 = 16 := by decide

/-- At angle `1` (`16 / 2 ^ 4`), `fixedCos 4 16 = 9` (`cos(1) ≈ 0.5403`, `16 * cos(1) ≈ 8.645`). -/
private example : fixedCos 4 16 = 9 := by decide

/-- Exact computed output of `fixedArccosSqrt` at `p = 1 / 2`: `fixedArccosSqrt 1 1 2 = 1`
(`φ = π / 4`), verified directly from `fixedArccosSqrt_le` and `fixedArccosSqrt_spec`. -/
private example : fixedArccosSqrt 1 1 2 = 1 := by
  have hle := fixedArccosSqrt_le 1 1 2
  have hspec := fixedArccosSqrt_spec 1 1 2 (by omega) (by omega)
  dsimp only at hspec
  norm_num at hspec hle
  have hhalf_lt : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num) (by positivity),
      Real.sqrt_lt' (by norm_num)]
    norm_num
  have hcases : fixedArccosSqrt 1 1 2 = 0 ∨ fixedArccosSqrt 1 1 2 = 1 ∨
      fixedArccosSqrt 1 1 2 = 2 := by omega
  rcases hcases with h | h | h
  · have h2 := hspec.2
    rw [h] at h2
    have h0 : dyadicHalfPiAngle 1 0 = 0 := by simp [dyadicHalfPiAngle]
    rw [h0, Real.sin_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h2
    linarith
  · exact h
  · have h1 := hspec.1
    rw [h] at h1
    have h2 : dyadicHalfPiAngle 1 2 = Real.pi / 2 := by
      unfold dyadicHalfPiAngle
      ring
    rw [h2, Real.cos_pi_div_two, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith

end Cslib.FixedPointTrig
