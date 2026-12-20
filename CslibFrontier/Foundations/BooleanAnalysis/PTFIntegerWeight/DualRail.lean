/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
import CslibFrontier.Foundations.BooleanAnalysis.CharacterProjection
import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.TensorHadamard
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dual-rail integer weight lower bounds for degree-`d` PTFs

Original formalization proving an unconditional `M ^ M = ((2 ^ t) ^ d) ^ ((2 ^ t) ^ d)` lower
bound on the top-degree Fourier coefficients of every real unit-margin degree-`d` PTF
representation — and hence `M ^ M` in the `{-1, +1}ⁿ` integer basis and `2 ^ (d - 1) * M ^ M`
in the `{0, 1}ⁿ` integer basis — for an explicit degree-`d` polynomial threshold function on
`n = 4 * d * 2 ^ t + d + 1` Boolean variables (`d ≥ 1`, `t : ℕ`).

## Proof overview

1. **Tensor Sylvester–Hadamard matrix**: `H_M = Cslib.BitString.tensorHadamard ℤ d t` of
   order `M = (2 ^ t) ^ d`, imported from `PTFIntegerWeight.TensorHadamard`, satisfies
   `|H_M a b| = 1` and `H_M * H_M = M • I_M`.
2. **Explicit unimodular solver and dual certificate**: for the `(2M + 1) × (2M + 1)` cyclic-break
   matrix `A` (with cyclic shift via Mathlib's `finRotate`), we give an explicit integer
   right-inverse via `bidiagInv` (avoiding determinants altogether) and an explicit integer
   left-vector `c_γ` satisfying `c_γᵀ A = e_{2M}ᵀ` and `‖c_γ‖₁ ≥ 2 M ^ M`.
3. **Dual-rail features and equivariant symmetrization**: on `4dk + d + 1` dual-rail Boolean
   variables (`k = 2 ^ t`), the degree-`d` integer-valued feature map realizes every row of `A` on
   a single Boolean input and is equivariant under the product symmetry group `G_sign × G_swap`,
   which annihilates all off-support monomials of degree at most `d`.

## Main results

* `Cslib.BitString.exists_ptf_dualRail_intWeight_ge`: for all `d ≥ 1` and `t : ℕ` (`k = 2 ^ t`,
  `M = k ^ d`), there exists a degree-`d` PTF on `4 * d * k + d + 1` Boolean variables whose every
  real unit-margin representation has a degree-`d` Fourier coefficient of magnitude at least
  `M ^ M`, every `{-1, +1}ⁿ` integer representation has weight at least `M ^ M`, and every
  `{0, 1}ⁿ` integer representation has a degree-`d` coefficient and weight at least
  `2 ^ (d - 1) * M ^ M`.

## References

Background on polynomial threshold functions and linear threshold weights:

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994], Section 1 (linear case)
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Definition 5.4, Exercise 5.1(b)
-/

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

/-! ### Section 1: Order and endpoint indices -/

section TensorHadamard

private theorem order_pos (d t : ℕ) : 0 < (2 ^ t) ^ d :=
  pow_pos (pow_pos (by norm_num : 0 < 2) t) d

/-- Zero index in `Fin ((2 ^ t) ^ d)`. -/
private def zeroIdx (d t : ℕ) : Fin ((2 ^ t) ^ d) :=
  ⟨0, order_pos d t⟩

/-- Last index `(2 ^ t) ^ d - 1` in `Fin ((2 ^ t) ^ d)`. -/
private def lastIdx (d t : ℕ) : Fin ((2 ^ t) ^ d) :=
  ⟨(2 ^ t) ^ d - 1, Nat.sub_lt (order_pos d t) Nat.one_pos⟩

end TensorHadamard

/-! ### Section 2: Cyclic shift, explicit integer solver, and dual certificate -/

section CyclicAndSolver

/-- Cyclic predecessor modulo `M = (2 ^ t) ^ d` via Mathlib's `finRotate`. -/
private abbrev predMEquiv (d t : ℕ) : Fin ((2 ^ t) ^ d) ≃ Fin ((2 ^ t) ^ d) :=
  (finRotate ((2 ^ t) ^ d)).symm

/-- Cyclic predecessor `q ↦ (q - 1) mod M` via `(finRotate M).symm`. -/
private abbrev predM (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) : Fin ((2 ^ t) ^ d) :=
  (finRotate ((2 ^ t) ^ d)).symm q

/-- Cyclic successor `p ↦ (p + 1) mod M` via `finRotate M`. -/
private abbrev succM (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) : Fin ((2 ^ t) ^ d) :=
  finRotate ((2 ^ t) ^ d) p

private theorem succM_predM (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    succM d t (predM d t q) = q :=
  (finRotate ((2 ^ t) ^ d)).apply_symm_apply q

private theorem succM_val (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) :
    (succM d t p).val = (p.val + 1) % (2 ^ t) ^ d := by
  have : NeZero ((2 ^ t) ^ d) := ⟨(order_pos d t).ne'⟩
  rw [succM, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem succM_last (d t : ℕ) : succM d t (lastIdx d t) = zeroIdx d t := by
  ext
  simp only [succM_val, lastIdx, zeroIdx, Nat.sub_add_cancel (order_pos d t), Nat.mod_self]

private theorem predM_zero (d t : ℕ) : predM d t (zeroIdx d t) = lastIdx d t :=
  (finRotate ((2 ^ t) ^ d)).symm_apply_eq.2 (succM_last d t).symm

private theorem predM_val_of_ne_zero (d t : ℕ) {q : Fin ((2 ^ t) ^ d)} (hq : q ≠ zeroIdx d t) :
    (predM d t q).val = q.val - 1 := by
  have hne : (predM d t q).val ≠ (2 ^ t) ^ d - 1 := fun h =>
    hq (by rw [← succM_predM d t q, show predM d t q = lastIdx d t from Fin.ext h, succM_last])
  have hq_val := congrArg Fin.val (succM_predM d t q)
  rw [succM_val, Nat.mod_eq_of_lt (by omega)] at hq_val
  omega

private theorem predM_eq_last_iff (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    predM d t q = lastIdx d t ↔ q = zeroIdx d t := by
  rw [predM, Equiv.symm_apply_eq, ← succM, succM_last, eq_comm]

/-- Named solution bundle `(x, y, z)` to `A_{2M+1} (x, y, z) = (b1, b2, b0)`. -/
private structure DualRailSol (M : ℕ) where
  x : Fin M → ℤ
  y : Fin M → ℤ
  z : ℤ

/-- Explicit integer solution `(x, y, z)` to `A_{2M+1} (x, y, z) = (b1, b2, b0)`. -/
private noncomputable def solveDualRail (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) : DualRailSol ((2 ^ t) ^ d) :=
  let M := (2 ^ t) ^ d
  let H := tensorHadamard ℤ d t
  let sb0 : Fin M → ℤ := Pi.single (lastIdx d t) b0
  let r : Fin M → ℤ := b1 + H.mulVec b2 - (M : ℤ) • sb0
  let y : Fin M → ℤ := (bidiagInv ℤ M (M : ℤ)).mulVec r
  { x := H.mulVec ((upperShiftMatrix ℤ M).mulVec y + sb0) - b2
    y := y
    z := y (zeroIdx d t) - b0 }

private theorem solveDualRail_eq_row1 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (tensorHadamard ℤ d t).mulVec (solveDualRail d t b1 b2 b0).x +
      (solveDualRail d t b1 b2 b0).y = b1 := by
  dsimp only [solveDualRail]
  set r := b1 + (tensorHadamard ℤ d t).mulVec b2 -
    (((2 ^ t) ^ d : ℕ) : ℤ) • Pi.single (lastIdx d t) b0
  have hy : (1 + (((2 ^ t) ^ d : ℕ) : ℤ) • upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec
      ((bidiagInv ℤ ((2 ^ t) ^ d) (((2 ^ t) ^ d : ℕ) : ℤ)).mulVec r) = r := by
    rw [Matrix.mulVec_mulVec, one_add_smul_upperShiftMatrix_mul_bidiagInv, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hy
  rw [Matrix.mulVec_sub, tensorHadamard_mulVec_mulVec, smul_add]
  ext i
  have hi := congrFun hy i
  simp only [r, Pi.add_apply, Pi.sub_apply, Pi.smul_apply] at hi ⊢
  linarith

private theorem solveDualRail_eq_row2 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) (rIdx : Fin ((2 ^ t) ^ d)) :
    -(solveDualRail d t b1 b2 b0).x rIdx +
      (∑ q : Fin ((2 ^ t) ^ d),
        tensorHadamard ℤ d t rIdx (predM d t q) * (solveDualRail d t b1 b2 b0).y q) -
      tensorHadamard ℤ d t rIdx (lastIdx d t) * (solveDualRail d t b1 b2 b0).z = b2 rIdx := by
  dsimp only [solveDualRail]
  set y := (bidiagInv ℤ ((2 ^ t) ^ d) (((2 ^ t) ^ d : ℕ) : ℤ)).mulVec
    (b1 + (tensorHadamard ℤ d t).mulVec b2 -
      (((2 ^ t) ^ d : ℕ) : ℤ) • Pi.single (lastIdx d t) b0)
  have hshift : ∑ q : Fin ((2 ^ t) ^ d), tensorHadamard ℤ d t rIdx (predM d t q) * y q =
      (tensorHadamard ℤ d t).mulVec (fun p => y (succM d t p)) rIdx :=
    Fintype.sum_equiv (predMEquiv d t) _ _ fun q => by
      simp only [predMEquiv, succM, Equiv.apply_symm_apply]
  have hdiff : (fun p : Fin ((2 ^ t) ^ d) => y (succM d t p)) -
      Pi.single (lastIdx d t) (y (zeroIdx d t) - b0) =
      (upperShiftMatrix ℤ ((2 ^ t) ^ d)).mulVec y + Pi.single (lastIdx d t) b0 := by
    ext p
    simp only [Pi.sub_apply, Pi.add_apply, upperShiftMatrix_mulVec]
    split_ifs with hp
    · have hne : p ≠ lastIdx d t := Fin.ne_of_val_ne (by simp only [lastIdx]; omega)
      have hsucc : succM d t p = ⟨p.val + 1, hp⟩ :=
        Fin.ext (by rw [succM_val, Nat.mod_eq_of_lt hp])
      simp [hsucc, Pi.single_eq_of_ne hne]
    · obtain rfl : p = lastIdx d t := Fin.ext (by simp only [lastIdx]; omega)
      rw [succM_last]
      simp
  rw [hshift, ← hdiff, Matrix.mulVec_sub]
  simp only [Pi.sub_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply]
  ring

private theorem solveDualRail_eq_row0 (d t : ℕ)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (solveDualRail d t b1 b2 b0).y (zeroIdx d t) - (solveDualRail d t b1 b2 b0).z = b0 := by
  dsimp only [solveDualRail]
  ring

/-- First `M` entries of the dual left-vector `c_γ`: `(-M) ^ q`. -/
private def c1 (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) : ℤ :=
  (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ q.val

/-- Middle `M` entries of `c_γ`: `(c1^T H_M)_r`. -/
private noncomputable def c2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : ℤ :=
  ∑ q : Fin ((2 ^ t) ^ d), c1 d t q * tensorHadamard ℤ d t q r

/-- Last entry of `c_γ`: `(-M) ^ M - 1`. -/
private def cCyc (d t : ℕ) : ℤ :=
  (-(((2 ^ t) ^ d : ℕ) : ℤ)) ^ ((2 ^ t) ^ d) - 1

private theorem sum_c2_mul_tensorHadamard (d t : ℕ) (p : Fin ((2 ^ t) ^ d)) :
    ∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard ℤ d t r p =
      (((2 ^ t) ^ d : ℕ) : ℤ) * c1 d t p := by
  change ((c1 d t ᵥ* tensorHadamard ℤ d t) ᵥ* tensorHadamard ℤ d t) p = _
  rw [Matrix.vecMul_vecMul, tensorHadamard_mul_self, Matrix.vecMul_smul, Matrix.vecMul_one]
  rfl

private theorem cGamma_col1 (d t : ℕ) (j : Fin ((2 ^ t) ^ d)) :
    (∑ r : Fin ((2 ^ t) ^ d), c1 d t r * tensorHadamard ℤ d t r j) - c2 d t j = 0 := by
  simp only [c2, sub_self]

private theorem cGamma_col2 (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    c1 d t q + (∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard ℤ d t r (predM d t q)) +
      (if q = zeroIdx d t then cCyc d t else 0) = 0 := by
  rw [sum_c2_mul_tensorHadamard]
  split_ifs with hq
  · subst hq
    rw [predM_zero]
    simp only [c1, cCyc, zeroIdx, lastIdx, pow_zero]
    linarith [mul_pow_sub_one (order_pos d t).ne' (-(((2 ^ t) ^ d : ℕ) : ℤ))]
  · simp only [c1, predM_val_of_ne_zero d t hq]
    linarith [mul_pow_sub_one (show q.val ≠ 0 from fun h => hq (Fin.ext h))
      (-(((2 ^ t) ^ d : ℕ) : ℤ))]

private theorem cGamma_col0 (d t : ℕ) :
    -(∑ r : Fin ((2 ^ t) ^ d), c2 d t r * tensorHadamard ℤ d t r (lastIdx d t)) - cCyc d t = 1 := by
  rw [sum_c2_mul_tensorHadamard]
  simp only [c1, cCyc, lastIdx]
  linarith [mul_pow_sub_one (order_pos d t).ne' (-(((2 ^ t) ^ d : ℕ) : ℤ))]

/-- Dual identity `c_γᵀ A w = w₀` over `ℝ` for every `(w₁, w₂, w₀)`. -/
private theorem cGamma_dual_identity (d t : ℕ)
    (w1 w2 : Fin ((2 ^ t) ^ d) → ℝ) (w0 : ℝ) :
    (∑ r : Fin ((2 ^ t) ^ d), (c1 d t r : ℝ) *
        ((∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard ℤ d t r q : ℝ) * w1 q) + w2 r)) +
    (∑ r : Fin ((2 ^ t) ^ d), (c2 d t r : ℝ) *
        (-w1 r + (∑ q : Fin ((2 ^ t) ^ d), (tensorHadamard ℤ d t r (predM d t q) : ℝ) * w2 q) -
          (tensorHadamard ℤ d t r (lastIdx d t) : ℝ) * w0)) +
    (cCyc d t : ℝ) * (w2 (zeroIdx d t) - w0) = w0 := by
  have h1 (q : Fin ((2 ^ t) ^ d)) :
      (∑ r, (c1 d t r : ℝ) * (tensorHadamard ℤ d t r q : ℝ)) - (c2 d t q : ℝ) = 0 := by
    exact_mod_cast cGamma_col1 d t q
  have h2 (q : Fin ((2 ^ t) ^ d)) :
      (c1 d t q : ℝ) + (∑ r, (c2 d t r : ℝ) * (tensorHadamard ℤ d t r (predM d t q) : ℝ)) +
        (if q = zeroIdx d t then (cCyc d t : ℝ) else 0) = 0 := by
    exact_mod_cast cGamma_col2 d t q
  have h0 :
      -(∑ r, (c2 d t r : ℝ) * (tensorHadamard ℤ d t r (lastIdx d t) : ℝ)) - (cCyc d t : ℝ) = 1 := by
    exact_mod_cast cGamma_col0 d t
  have hcyc : (cCyc d t : ℝ) * w2 (zeroIdx d t) =
      ∑ q : Fin ((2 ^ t) ^ d), (if q = zeroIdx d t then (cCyc d t : ℝ) else 0) * w2 q := by
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  calc _ = (∑ q, ((∑ r, (c1 d t r : ℝ) * (tensorHadamard ℤ d t r q : ℝ)) - (c2 d t q : ℝ)) * w1 q) +
        (∑ q, ((c1 d t q : ℝ) +
          (∑ r, (c2 d t r : ℝ) * (tensorHadamard ℤ d t r (predM d t q) : ℝ)) +
          (if q = zeroIdx d t then (cCyc d t : ℝ) else 0)) * w2 q) +
        (-(∑ r, (c2 d t r : ℝ) * (tensorHadamard ℤ d t r (lastIdx d t) : ℝ)) -
          (cCyc d t : ℝ)) * w0 := by
          rw [mul_sub, hcyc]
          sum_ring
    _ = w0 := by simp only [h1, h2, h0, zero_mul, sum_const_zero, zero_add, one_mul]

/-- Exact `ℓ₁` lower bound `‖c_γ‖₁ ≥ 2 M ^ M` (holds for all `d, t`). -/
private theorem cGamma_l1_lower_bound (d t : ℕ) :
    2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℤ) ≤
      (∑ q : Fin ((2 ^ t) ^ d), |c1 d t q|) +
      (∑ r : Fin ((2 ^ t) ^ d), |c2 d t r|) + |cCyc d t| := by
  set M := (2 ^ t) ^ d with hM_def
  set S : ℤ := ∑ q ∈ univ.erase (lastIdx d t), |c1 d t q|
  have habs_c1 (q : Fin M) : |c1 d t q| = (M : ℤ) ^ q.val := by
    simp only [c1, abs_pow, abs_neg, Nat.abs_cast, hM_def]
  have habs_H (a b : Fin M) : |tensorHadamard ℤ d t a b| = 1 := by
    rcases tensorHadamard_apply_eq_one_or_neg_one ℤ d t a b with h | h <;>
      simp only [h, abs_one, abs_neg]
  have hsum_c1 : ∑ q : Fin M, |c1 d t q| = (M : ℤ) * S + 1 := by
    rw [← Fintype.sum_equiv (finRotate M) (fun q => |c1 d t (succM d t q)|) _ fun _ => rfl,
      ← add_sum_erase _ _ (mem_univ (lastIdx d t)), succM_last, habs_c1, zeroIdx, pow_zero,
      add_comm, mul_sum]
    refine congrArg (· + 1) (sum_congr rfl fun q hq => ?_)
    have hlt : q.val + 1 < (2 ^ t) ^ d := by
      have : q.val ≠ (2 ^ t) ^ d - 1 := fun h => (mem_erase.1 hq).1 (Fin.ext h)
      omega
    simp only [habs_c1, succM_val, Nat.mod_eq_of_lt hlt, pow_succ']
  have hc2_each (r : Fin M) : (M : ℤ) ^ (M - 1) - S ≤ |c2 d t r| := by
    have htail : |∑ q ∈ univ.erase (lastIdx d t), c1 d t q * tensorHadamard ℤ d t q r| ≤ S :=
      (abs_sum_le_sum_abs _ _).trans_eq (by simp only [S, abs_mul, habs_H, mul_one])
    have hsplit : c1 d t (lastIdx d t) * tensorHadamard ℤ d t (lastIdx d t) r +
        ∑ q ∈ univ.erase (lastIdx d t), c1 d t q * tensorHadamard ℤ d t q r = c2 d t r :=
      add_sum_erase univ (fun q => c1 d t q * tensorHadamard ℤ d t q r) (mem_univ (lastIdx d t))
    have hrev := abs_sub_abs_le_abs_sub
      (c1 d t (lastIdx d t) * tensorHadamard ℤ d t (lastIdx d t) r)
      (-(∑ q ∈ univ.erase (lastIdx d t), c1 d t q * tensorHadamard ℤ d t q r))
    rw [sub_neg_eq_add, hsplit] at hrev
    simp only [abs_mul, habs_c1, habs_H, mul_one, abs_neg] at hrev
    change (M : ℤ) ^ (M - 1) - _ ≤ |c2 d t r| at hrev
    linarith
  have hsum_c2 : (M : ℤ) ^ M - (M : ℤ) * S ≤ ∑ r : Fin M, |c2 d t r| := by
    have h1 := sum_le_sum (s := (univ : Finset (Fin M))) fun r _ => hc2_each r
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    linarith [mul_pow_sub_one (order_pos d t).ne' (M : ℤ)]
  have hcCyc_ge : (M : ℤ) ^ M - 1 ≤ |cCyc d t| := by
    simpa only [cCyc, ← hM_def, abs_pow, abs_neg, Nat.abs_cast, abs_one] using
      abs_sub_abs_le_abs_sub ((-((M : ℤ))) ^ M) (1 : ℤ)
  rw [Nat.cast_pow]
  linarith

end CyclicAndSolver

/-! ### Section 3: Dual-rail variables, features, and single-input row realizations -/

section DualRailVars

/-- The `4dk + d + 1` dual-rail Boolean variables: two dual-rail blocks `rail false` (`X`) and
`rail true` (`U`), plus the cyclic-break rail `s0` and `d - 1` single-rail variables `sRest`. -/
private inductive VarA (d k : ℕ) where
  | rail (isU : Bool) (s : Fin d) (i : Fin k) (r : Bool)
  | s0 (r : Bool)
  | sRest (j : Fin (d - 1))
  deriving DecidableEq

private def varAEquiv (d k : ℕ) :
    VarA d k ≃ (Bool × Fin d × Fin k × Bool) ⊕ (Bool ⊕ Fin (d - 1)) where
  toFun
    | .rail b s i r => Sum.inl (b, s, i, r)
    | .s0 r => Sum.inr (Sum.inl r)
    | .sRest j => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (b, s, i, r) => .rail b s i r
    | Sum.inr (Sum.inl r) => .s0 r
    | Sum.inr (Sum.inr j) => .sRest j
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with ⟨b, s, i, r⟩ | (r | j) <;> rfl

private instance instFintypeVarA (d k : ℕ) : Fintype (VarA d k) :=
  Fintype.ofEquiv _ (varAEquiv d k).symm

private theorem card_varA {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    Fintype.card (VarA d k) = 4 * d * k + d + 1 := by
  rw [Fintype.card_congr (varAEquiv d k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  grind

/-- Integer sign of a Boolean bit: `false ↦ 1`, `true ↦ -1`. -/
private def signInt (b : Bool) : ℤ :=
  if b then -1 else 1

private theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> simp [signInt]

private theorem signInt_xor (a b : Bool) : signInt (a ^^ b) = signInt a * signInt b := by
  cases a <;> cases b <;> rfl

private theorem prod_signInt_eq_signInt_sum {α : Type*} (s : Finset α) (f : α → Bool) :
    ∏ i ∈ s, signInt (f i) = signInt (∑ i ∈ s, f i) :=
  Int.cast_injective (α := ℝ) (by simp only [Int.cast_prod, signInt_cast, signVal_sum])

/-- Dual-rail ternary integer value `(signInt b₁ + signInt b₂) / 2 ∈ {-1, 0, 1}`. -/
private def railValInt (b1 b2 : Bool) : ℤ :=
  if b1 = b2 then signInt b1 else 0

private theorem railValInt_cast (b1 b2 : Bool) :
    (railValInt b1 b2 : ℝ) = (signVal b1 + signVal b2) / 2 := by
  cases b1 <;> cases b2 <;> norm_num [railValInt, signInt, signVal_false, signVal_true]

private theorem railValInt_comm (b1 b2 : Bool) : railValInt b1 b2 = railValInt b2 b1 := by
  cases b1 <;> cases b2 <;> rfl

private theorem railValInt_xor (b1 b2 e : Bool) :
    railValInt (b1 ^^ e) (b2 ^^ e) = signInt e * railValInt b1 b2 := by
  cases b1 <;> cases b2 <;> cases e <;> rfl

/-- Encode a ternary value `v ∈ {-1, 0, 1}` into a dual-rail pair `Bool → Bool`. -/
private def pairOfTernary (v : ℤ) (rail : Bool) : Bool :=
  if v = 1 then false
  else if v = -1 then true
  else rail

private theorem railValInt_pairOfTernary {v : ℤ} (hv : v = 1 ∨ v = -1 ∨ v = 0) :
    railValInt (pairOfTernary v false) (pairOfTernary v true) = v := by
  rcases hv with rfl | rfl | rfl <;> rfl

/-- Bijection indexing rail block `b`: identity on `X` (`false`), cyclic predecessor on `U`
(`true`). -/
private abbrev railIdxEquiv (d t : ℕ) (b : Bool) : Fin ((2 ^ t) ^ d) ≃ Fin ((2 ^ t) ^ d) :=
  if b then predMEquiv d t else Equiv.refl _

/-- Integer-valued feature block `Φ^{(1)}_q` (`b = false`) or `Φ^{(2)}_q` (`b = true`). -/
private noncomputable def phiRailInt (d t : ℕ) (b : Bool) (Z : VarA d (2 ^ t) → Bool)
    (q : Fin ((2 ^ t) ^ d)) : ℤ :=
  ∏ s : Fin d,
    railValInt (Z (.rail b s (finFunctionFinEquiv.symm (railIdxEquiv d t b q) s) false))
      (Z (.rail b s (finFunctionFinEquiv.symm (railIdxEquiv d t b q) s) true))

/-- Integer-valued cyclic-break feature `Φ_cyc(Z)`. -/
private def phiCycInt (d k : ℕ) (Z : VarA d k → Bool) : ℤ :=
  railValInt (Z (.s0 false)) (Z (.s0 true)) * ∏ j : Fin (d - 1), signInt (Z (.sRest j))

private theorem signVal_coord_mem_lowDegree {ι : Type*} (v : ι) :
    (fun Z : ι → Bool => signVal (Z v)) ∈ lowDegree ℝ ι 1 := by
  convert chi_mem_lowDegree (F := ℝ) ({v} : Finset ι) using 1
  · rw [card_singleton]
  · exact funext fun Z => (chi_singleton v Z).symm

private theorem railVal_mem_lowDegree {ι : Type*} (v1 v2 : ι) :
    (fun Z : ι → Bool => (railValInt (Z v1) (Z v2) : ℝ)) ∈ lowDegree ℝ ι 1 := by
  convert Submodule.smul_mem _ (1 / 2 : ℝ)
    (Submodule.add_mem _ (signVal_coord_mem_lowDegree v1) (signVal_coord_mem_lowDegree v2)) using 1
  funext Z
  simp only [railValInt_cast, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem phiRail_mem_lowDegree (d t : ℕ) (b : Bool) (q : Fin ((2 ^ t) ^ d)) :
    (fun Z : VarA d (2 ^ t) → Bool => (phiRailInt d t b Z q : ℝ)) ∈
      lowDegree ℝ (VarA d (2 ^ t)) d := by
  convert prod_mem_lowDegree (R := ℝ) (ι := VarA d (2 ^ t)) (a := 1) (univ : Finset (Fin d))
    (fun s _ => railVal_mem_lowDegree
      (VarA.rail b s (finFunctionFinEquiv.symm (railIdxEquiv d t b q) s) false)
      (VarA.rail b s (finFunctionFinEquiv.symm (railIdxEquiv d t b q) s) true)) using 1
  · simp only [card_univ, Fintype.card_fin, mul_one]
  · funext Z
    simp only [phiRailInt, Int.cast_prod, Finset.prod_apply]

private theorem phiCyc_mem_lowDegree {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    (fun Z : VarA d k → Bool => (phiCycInt d k Z : ℝ)) ∈ lowDegree ℝ (VarA d k) d := by
  convert mul_mem_lowDegree (railVal_mem_lowDegree (ι := VarA d k) (.s0 false) (.s0 true))
    (prod_mem_lowDegree (R := ℝ) (ι := VarA d k) (a := 1) (univ : Finset (Fin (d - 1)))
      fun j _ => signVal_coord_mem_lowDegree (ι := VarA d k) (.sRest j)) using 1
  · congr 1
    simp only [card_univ, Fintype.card_fin, mul_one]
    omega
  · funext Z
    simp only [phiCycInt, Int.cast_mul, Int.cast_prod, signInt_cast, Pi.mul_apply,
      Finset.prod_apply]

/-- Single Boolean input realizing top block row `r` of `A_{2M+1}`. -/
private noncomputable def zRow1 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : VarA d (2 ^ t) → Bool
  | .rail false s i rail =>
      pairOfTernary (Matrix.sylvesterHadamard ℤ t (finFunctionFinEquiv.symm r s) i) rail
  | .rail true s i rail =>
      pairOfTernary (if i = finFunctionFinEquiv.symm (predM d t r) s then 1 else 0) rail
  | .s0 rail => pairOfTernary 0 rail
  | .sRest _ => false

/-- Single Boolean input realizing middle block row `r` of `A_{2M+1}`. -/
private noncomputable def zRow2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) : VarA d (2 ^ t) → Bool
  | .rail false s i rail =>
      pairOfTernary
        (if i = finFunctionFinEquiv.symm r s then (if s.val = 0 then -1 else 1) else 0) rail
  | .rail true s i rail =>
      pairOfTernary (Matrix.sylvesterHadamard ℤ t (finFunctionFinEquiv.symm r s) i) rail
  | .s0 rail => pairOfTernary (-(tensorHadamard ℤ d t r (lastIdx d t))) rail
  | .sRest _ => false

/-- Single Boolean input realizing the cyclic-break row `2M` of `A_{2M+1}`. -/
private noncomputable def zCyc (d t : ℕ) : VarA d (2 ^ t) → Bool
  | .rail false _ _ rail => pairOfTernary 0 rail
  | .rail true s i rail =>
      pairOfTernary (if i = finFunctionFinEquiv.symm (lastIdx d t) s then 1 else 0) rail
  | .s0 rail => pairOfTernary (-1) rail
  | .sRest _ => false

private theorem prod_railValInt_hadamard (d t : ℕ) (r p : Fin ((2 ^ t) ^ d)) :
    (∏ s : Fin d,
      railValInt
        (pairOfTernary (Matrix.sylvesterHadamard ℤ t (finFunctionFinEquiv.symm r s)
          (finFunctionFinEquiv.symm p s)) false)
        (pairOfTernary (Matrix.sylvesterHadamard ℤ t (finFunctionFinEquiv.symm r s)
          (finFunctionFinEquiv.symm p s)) true)) =
      tensorHadamard ℤ d t r p := by
  simp only [tensorHadamard_apply]
  exact prod_congr rfl fun s _ => railValInt_pairOfTernary
    ((Matrix.sylvesterHadamard_apply_eq_one_or_neg_one ℤ t _ _).imp_right Or.inl)

private theorem prod_railValInt_kronecker (d t : ℕ) (p q : Fin ((2 ^ t) ^ d)) (c : Fin d → ℤ)
    (hc : ∀ s, c s = 1 ∨ c s = -1) :
    (∏ s : Fin d,
      railValInt
        (pairOfTernary
          (if finFunctionFinEquiv.symm q s = finFunctionFinEquiv.symm p s then c s else 0) false)
        (pairOfTernary
          (if finFunctionFinEquiv.symm q s = finFunctionFinEquiv.symm p s then c s else 0) true)) =
      if q = p then ∏ s : Fin d, c s else 0 := by
  trans ∏ s : Fin d, if finFunctionFinEquiv.symm q s = finFunctionFinEquiv.symm p s then c s else 0
  · refine prod_congr rfl fun s _ => ?_
    split_ifs <;> exact railValInt_pairOfTernary (by grind)
  · split_ifs with hqp
    · subst hqp
      simp only [↓reduceIte]
    · obtain ⟨s, hs⟩ := Function.ne_iff.1 (finFunctionFinEquiv.symm.injective.ne hqp)
      exact prod_eq_zero (mem_univ s) (by simp only [hs, ↓reduceIte])

private theorem phiRailInt_zRow1_false (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t false (zRow1 d t r) q = tensorHadamard ℤ d t r q :=
  prod_railValInt_hadamard d t r q

private theorem phiRailInt_zRow1_true (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t true (zRow1 d t r) q = if q = r then 1 else 0 := by
  simpa only [phiRailInt, zRow1, railIdxEquiv, ↓reduceIte, prod_const_one,
    (predMEquiv d t).apply_eq_iff_eq] using
    prod_railValInt_kronecker d t (predM d t r) (predM d t q) (fun _ => 1) (fun _ => Or.inl rfl)

private theorem phiCycInt_zRow1 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) :
    phiCycInt d (2 ^ t) (zRow1 d t r) = 0 := by
  simp only [phiCycInt, zRow1]
  rw [railValInt_pairOfTernary (Or.inr (Or.inr rfl)), zero_mul]

private theorem phiRailInt_zRow2_false {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t false (zRow2 d t r) q = if q = r then -1 else 0 := by
  have hprod : ∏ s : Fin d, (if s.val = 0 then (-1 : ℤ) else 1) = -1 := by
    have hiff (s : Fin d) : s.val = 0 ↔ s = ⟨0, hd⟩ := by simp [Fin.ext_iff]
    simp [hiff]
  simpa only [phiRailInt, zRow2, railIdxEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply,
    hprod] using
    prod_railValInt_kronecker d t r q (fun s => if s.val = 0 then -1 else 1)
      (fun s => by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl])

private theorem phiRailInt_zRow2_true (d t : ℕ) (r q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t true (zRow2 d t r) q = tensorHadamard ℤ d t r (predM d t q) :=
  prod_railValInt_hadamard d t r (predM d t q)

private theorem phiCycInt_zRow2 (d t : ℕ) (r : Fin ((2 ^ t) ^ d)) :
    phiCycInt d (2 ^ t) (zRow2 d t r) = -tensorHadamard ℤ d t r (lastIdx d t) := by
  simp only [phiCycInt, zRow2, signInt, Bool.false_eq_true, ↓reduceIte, prod_const_one, mul_one]
  exact railValInt_pairOfTernary (by
    rcases tensorHadamard_apply_eq_one_or_neg_one ℤ d t r (lastIdx d t) with h | h <;> grind)

private theorem phiRailInt_zCyc_false {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t false (zCyc d t) q = 0 := by
  simp only [phiRailInt, zCyc]
  exact prod_eq_zero (mem_univ (⟨0, hd⟩ : Fin d)) (railValInt_pairOfTernary (Or.inr (Or.inr rfl)))

private theorem phiRailInt_zCyc_true (d t : ℕ) (q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t true (zCyc d t) q = if q = zeroIdx d t then 1 else 0 := by
  simpa only [phiRailInt, zCyc, railIdxEquiv, ↓reduceIte, prod_const_one, predM_eq_last_iff] using
    prod_railValInt_kronecker d t (lastIdx d t) (predM d t q) (fun _ => 1) (fun _ => Or.inl rfl)

private theorem phiCycInt_zCyc (d t : ℕ) :
    phiCycInt d (2 ^ t) (zCyc d t) = -1 := by
  simp only [phiCycInt, zCyc, signInt, Bool.false_eq_true, ↓reduceIte, prod_const_one, mul_one]
  exact railValInt_pairOfTernary (Or.inr (Or.inl rfl))

end DualRailVars

/-! ### Section 4: Equivariant symmetry group `G_sign × G_swap` -/

section EquivariantSymmetry

/-- Free parameterization of the sign-symmetry group `G_sign` (`|G_sign| = 2^(3d - 2)`):
`g.1` holds the `X`-slot bits, while `g.2 false` and `g.2 true` hold the `U`- and `S`-tail bits. -/
private abbrev GSign (d : ℕ) :=
  (Fin d → Bool) × (Bool → Fin (d - 1) → Bool)

/-- Character `χ(g) = ∑ s, ε_{X, s}` of `GSign d` (as a `Bool` parity). -/
private def gSignChi {d : ℕ} (g : GSign d) : Bool :=
  ∑ s : Fin d, g.1 s

/-- Shared slot-parity map for tail blocks `U` (`isS = false`) and `S` (`isS = true`). -/
private def tailEps {d : ℕ} (g : GSign d) (isS : Bool) (s : Fin d) : Bool :=
  if h : s.val = 0 then gSignChi g + ∑ j : Fin (d - 1), g.2 isS j
  else g.2 isS ⟨s.val - 1, by omega⟩

private theorem gSignChi_add {d : ℕ} (g1 g2 : GSign d) :
    gSignChi (g1 + g2) = gSignChi g1 + gSignChi g2 := by
  simp only [gSignChi, Prod.fst_add, Pi.add_apply, sum_add_distrib]

private theorem sum_tailEps_split {d : ℕ} (hd : 1 ≤ d) (g : GSign d) (isS : Bool) :
    tailEps g isS ⟨0, hd⟩ + ∑ j : Fin (d - 1), tailEps g isS ⟨j.val + 1, by omega⟩ =
      gSignChi g := by
  simp only [tailEps, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
    add_assoc, BooleanRing.add_self, add_zero]

private theorem sum_tailEps {d : ℕ} (hd : 1 ≤ d) (g : GSign d) (isS : Bool) :
    ∑ s : Fin d, tailEps g isS s = gSignChi g := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_succ, ← Fin.zero_eta]
  exact sum_tailEps_split hd g isS

/-- Block-and-slot index `(b, s) ∈ Fin 3 × Fin d` of each variable (`0 = X`, `1 = U`, `2 = S`). -/
private def varSlot {d k : ℕ} (hd : 1 ≤ d) : VarA d k → Fin 3 × Fin d
  | .rail b s _ _ => (if b then 1 else 0, s)
  | .s0 _ => (2, ⟨0, hd⟩)
  | .sRest j => (2, ⟨j.val + 1, by omega⟩)

/-- Slot sign flip induced by `g : GSign d` on `Fin 3 × Fin d`. -/
private def slotEps {d : ℕ} (g : GSign d) : Fin 3 × Fin d → Bool
  | (⟨0, _⟩, s) => g.1 s
  | (⟨1, _⟩, s) => tailEps g false s
  | (⟨2, _⟩, s) => tailEps g true s

private theorem slotEps_add {d : ℕ} (g1 g2 : GSign d) (p : Fin 3 × Fin d) :
    slotEps (g1 + g2) p = slotEps g1 p + slotEps g2 p := by
  rcases p with ⟨b, s⟩
  fin_cases b
  · rfl
  all_goals
    simp only [slotEps, tailEps, gSignChi_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
    split_ifs <;> abel

/-- Coordinatewise XOR mask induced by `g : GSign d`, pulled back along `varSlot hd`. -/
private def signMask {d k : ℕ} (hd : 1 ≤ d) (g : GSign d) (v : VarA d k) : Bool :=
  slotEps g (varSlot hd v)

private theorem signMask_add {d k : ℕ} (hd : 1 ≤ d) (g1 g2 : GSign d) :
    signMask (k := k) hd (g1 + g2) = signMask hd g1 + signMask hd g2 :=
  funext fun v => slotEps_add g1 g2 (varSlot hd v)

/-- Orthogonality of `g ↦ signVal (gSignChi g) * chi ℝ T (signMask hd g)` on `GSign d`. -/
private theorem expect_gSign_char {d k : ℕ} (hd : 1 ≤ d) (T : Finset (VarA d k)) :
    𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask hd g) =
      if ∀ g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask hd g) = 1 then 1 else 0 := by
  let φ : GSign d → Bool := fun g => gSignChi g + ∑ v ∈ T, signMask hd g v
  have hψ (g : GSign d) : signVal (gSignChi g) * chi ℝ T (signMask hd g) = signVal (φ g) := by
    simp only [φ, chi_eq_prod_signVal, ← signVal_sum, ← signVal_xor, ← Bool.add_eq_xor]
  have hadd (g1 g2 : GSign d) : φ (g1 + g2) = φ g1 + φ g2 := by
    simp only [φ, gSignChi_add, signMask_add, Pi.add_apply, sum_add_distrib]
    abel
  split_ifs with hall
  · simp only [hall, expect_const univ_nonempty]
  · obtain ⟨h, hh⟩ := not_forall.1 hall
    have hφh : φ h = true := by cases h' : φ h <;> simp_all
    have hshift : 𝔼 g : GSign d, signVal (φ g) = -(𝔼 g : GSign d, signVal (φ g)) := by
      conv_lhs =>
        rw [← Fintype.expect_equiv (Equiv.addRight h) (fun g => signVal (φ (g + h))) _ fun _ => rfl]
      simp only [hadd, hφh, Bool.add_eq_xor, signVal_xor, signVal_true, mul_neg_one,
        expect_neg_distrib]
    simp only [hψ]
    linarith

/-- Surviving monomial family in rail block `b` (`false = X`, `true = U`). -/
private def setRail {d k : ℕ} (b : Bool) (i : Fin d → Fin k) (r : Fin d → Bool) :
    Finset (VarA d k) :=
  univ.image fun s : Fin d => VarA.rail b s (i s) (r s)

/-- Surviving monomial family in block `S`. -/
private def setS {d k : ℕ} (r : Bool) : Finset (VarA d k) :=
  insert (VarA.s0 r) (univ.image VarA.sRest)

private theorem card_setRail {d k : ℕ} (b : Bool) (i : Fin d → Fin k) (r : Fin d → Bool) :
    #(setRail b i r) = d := by
  rw [setRail, card_image_of_injective _ fun _ _ h => (VarA.rail.inj h).2.1]
  simp only [card_univ, Fintype.card_fin]

private theorem card_setS {d k : ℕ} (hd : 1 ≤ d) (r : Bool) :
    #(setS (d := d) (k := k) r) = d := by
  rw [setS, card_insert_of_notMem (by simp),
    card_image_of_injective _ fun _ _ h => VarA.sRest.inj h]
  simp only [card_univ, Fintype.card_fin]
  omega

private theorem setRail_injective {d k : ℕ} (hd : 1 ≤ d) {b1 b2 : Bool}
    {i1 i2 : Fin d → Fin k} {r1 r2 : Fin d → Bool}
    (heq : setRail b1 i1 r1 = setRail b2 i2 r2) : b1 = b2 ∧ i1 = i2 ∧ r1 = r2 := by
  have hpt (s : Fin d) : b1 = b2 ∧ i1 s = i2 s ∧ r1 s = r2 s := by
    have hmem : VarA.rail b1 s (i1 s) (r1 s) ∈ setRail b2 i2 r2 :=
      heq ▸ mem_image_of_mem _ (mem_univ s)
    obtain ⟨_, _, h⟩ := mem_image.1 hmem
    obtain ⟨rfl, rfl, hi, hr⟩ := VarA.rail.inj h
    exact ⟨rfl, hi.symm, hr.symm⟩
  exact ⟨(hpt ⟨0, hd⟩).1, funext fun s => (hpt s).2.1, funext fun s => (hpt s).2.2⟩

private theorem setS_false_ne_true (d k : ℕ) :
    setS (d := d) (k := k) false ≠ setS true := by
  intro heq
  have hmem : VarA.s0 (d := d) (k := k) false ∈ setS true := heq ▸ mem_insert_self _ _
  simp [setS] at hmem

private theorem setRail_ne_setS {d k : ℕ} (hd : 1 ≤ d)
    (b : Bool) (i : Fin d → Fin k) (r : Fin d → Bool) (rs : Bool) :
    setRail b i r ≠ setS rs := by
  intro heq
  have hmem : VarA.rail b ⟨0, hd⟩ (i ⟨0, hd⟩) (r ⟨0, hd⟩) ∈ setS rs :=
    heq ▸ mem_image_of_mem _ (mem_univ _)
  simp [setS] at hmem

private theorem gSign_invariant_setRail {d k : ℕ} (hd : 1 ≤ d)
    (b : Bool) (i : Fin d → Fin k) (r : Fin d → Bool) (g : GSign d) :
    signVal (gSignChi g) * chi ℝ (setRail b i r) (signMask hd g) = 1 := by
  rw [chi_eq_prod_signVal, setRail, prod_image (fun _ _ _ _ h => (VarA.rail.inj h).2.1)]
  cases b
  · simp only [signMask, varSlot, Bool.false_eq_true, ↓reduceIte, slotEps, ← signVal_sum, gSignChi,
      signVal_mul_self]
  · simp only [signMask, varSlot, ↓reduceIte, slotEps, ← signVal_sum, sum_tailEps hd,
      signVal_mul_self]

private theorem gSign_invariant_setS {d k : ℕ} (hd : 1 ≤ d) (r : Bool) (g : GSign d) :
    signVal (gSignChi g) * chi ℝ (setS (d := d) (k := k) r) (signMask hd g) = 1 := by
  rw [chi_eq_prod_signVal, setS, prod_insert (by simp),
    prod_image (fun _ _ _ _ h => VarA.sRest.inj h)]
  simp only [signMask, varSlot, slotEps, ← signVal_sum, ← signVal_xor, ← Bool.add_eq_xor,
    sum_tailEps_split hd, BooleanRing.add_self, Bool.zero_eq_false, signVal_false]

/-- `GSign`-invariance forces `P = projectSet (varSlot hd) T` to contain `(b, 0)` for some block
`b ∈ Fin 3` and to have uniform membership across all slots `s : Fin d` within every block. -/
private theorem mem_projectSet_iff_zero {d : ℕ} (hd : 1 ≤ d) {P : Finset (Fin 3 × Fin d)}
    (hchi : ∀ g : GSign d, signVal (gSignChi g) * chi ℝ P (slotEps g) = 1) :
    (∃ b : Fin 3, (b, ⟨0, hd⟩) ∈ P) ∧ ∀ (b : Fin 3) (s : Fin d), (b, s) ∈ P ↔ (b, ⟨0, hd⟩) ∈ P := by
  let ind (p q : Fin 3 × Fin d) : Bool := if q = p then true else 0
  have hlin (g : GSign d) : gSignChi g + ∑ p ∈ P, slotEps g p = false := by
    have h := hchi g
    rw [chi_eq_prod_signVal, ← signVal_sum, ← signVal_xor, ← Bool.add_eq_xor] at h
    cases hb : gSignChi g + ∑ p ∈ P, slotEps g p <;> first | rfl | norm_num [hb] at h
  have hx (s : Fin d) : (if ((0 : Fin 3), s) ∈ P then true else 0) +
      (if ((1 : Fin 3), ⟨0, hd⟩) ∈ P then true else 0) +
      (if ((2 : Fin 3), ⟨0, hd⟩) ∈ P then true else 0) = true := by
    let g : GSign d := (Pi.single s true, 0)
    have hcg : gSignChi g = true := by simp only [g, gSignChi, Fintype.sum_pi_single']
    have hslot (p : Fin 3 × Fin d) :
        slotEps g p = ind (0, s) p + ind (1, ⟨0, hd⟩) p + ind (2, ⟨0, hd⟩) p := by
      rcases p with ⟨b, u⟩
      fin_cases b <;> simp [ind, slotEps, tailEps, g, hcg, Pi.single_apply, Fin.ext_iff]
    have h := hlin g
    simp only [hcg, hslot, ind, sum_add_distrib, sum_ite_eq'] at h
    simpa only [Bool.add_eq_xor, Bool.true_xor, Bool.not_eq_false'] using h
  have htail (isS : Bool) (s : Fin d) (hs : s ≠ ⟨0, hd⟩) :
      ((if isS then (2 : Fin 3) else 1), s) ∈ P ↔
        ((if isS then (2 : Fin 3) else 1), ⟨0, hd⟩) ∈ P := by
    let b0 : Fin 3 := if isS then 2 else 1
    let g : GSign d := (0, Pi.single isS (Pi.single ⟨s.val - 1, by omega⟩ true))
    have hcg : gSignChi g = false := sum_const_zero
    have hs0 : s.val ≠ 0 := Fin.val_ne_of_ne hs
    have htail_same (u : Fin d) :
        tailEps g isS u = (if u = ⟨0, hd⟩ then true else 0) + (if u = s then true else 0) := by
      by_cases hu : u.val = 0
      · obtain rfl : u = ⟨0, hd⟩ := Fin.ext hu
        simp [tailEps, hcg, g, hs.symm, Bool.zero_eq_false, Bool.add_eq_xor]
      · have hiff : (⟨u.val - 1, by omega⟩ : Fin (d - 1)) = ⟨s.val - 1, by omega⟩ ↔ u = s := by
          simp only [Fin.ext_iff]
          omega
        simp [tailEps, hu, g, show u ≠ ⟨0, hd⟩ from fun h => hu (congrArg Fin.val h),
          Pi.single_apply, hiff]
    have hslot (p : Fin 3 × Fin d) : slotEps g p = ind (b0, ⟨0, hd⟩) p + ind (b0, s) p := by
      rcases p with ⟨b, u⟩
      fin_cases b <;> cases isS <;> simp [ind, b0, slotEps, htail_same]
      all_goals simp [tailEps, g, hcg]
    have h := hlin g
    simp only [hcg, hslot, ind, sum_add_distrib, sum_ite_eq'] at h
    by_cases h1 : (b0, s) ∈ P <;> by_cases h2 : (b0, ⟨0, hd⟩) ∈ P <;>
      simp [b0, h1, h2, Bool.zero_eq_false, Bool.add_eq_xor] at h ⊢
  refine ⟨?_, fun b s => ?_⟩
  · by_contra hall
    push Not at hall
    simpa [hall, Bool.zero_eq_false, Bool.add_eq_xor] using hx ⟨0, hd⟩
  · rcases eq_or_ne s ⟨0, hd⟩ with rfl | hs
    · rfl
    · fin_cases b
      · have h1 := hx s
        have h2 := hx ⟨0, hd⟩
        by_cases h1' : ((0 : Fin 3), s) ∈ P <;> by_cases h0 : ((0 : Fin 3), ⟨0, hd⟩) ∈ P <;>
          simp_all [Bool.zero_eq_false, Bool.add_eq_xor]
      · exact htail false s hs
      · exact htail true s hs

/-- Classification of `GSign`-surviving monomials of degree at most `d`, via mod-2 character
projection `projectSet (varSlot hd) T`. -/
private theorem gSign_surviving_classification {d k : ℕ} (hd : 1 ≤ d)
    {T : Finset (VarA d k)} (hT : #T ≤ d)
    (hinv : ∀ g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask hd g) = 1) :
    (∃ b i r, T = setRail b i r) ∨ (∃ r, T = setS r) := by
  obtain ⟨⟨b, hb0⟩, hunif⟩ := mem_projectSet_iff_zero hd (P := projectSet (varSlot hd) T)
    fun g => (chi_comp_eq_chi_projectSet (varSlot hd) T (slotEps g)) ▸ hinv g
  have hmem (s : Fin d) : ∃ v ∈ T, varSlot hd v = (b, s) :=
    exists_mem_of_mem_projectSet ((hunif b s).2 hb0)
  have hrail (isU : Bool) (hb : b = if isU then 1 else 0) : ∃ i r, T = setRail isU i r := by
    subst hb
    have hex (s : Fin d) : ∃ i : Fin k, ∃ r : Bool, VarA.rail isU s i r ∈ T := by
      obtain ⟨v, hvT, hslot⟩ := hmem s
      cases v with
      | rail b' s' i r =>
        have : b' = isU ∧ s' = s := by cases b' <;> cases isU <;> simp_all [varSlot]
        exact ⟨i, r, this.1 ▸ this.2 ▸ hvT⟩
      | s0 _ | sRest _ => cases isU <;> simp [varSlot] at hslot
    choose i r hir using hex
    exact ⟨i, r, (Finset.eq_of_subset_of_card_le
      (image_subset_iff.2 fun s _ => hir s) (hT.trans_eq (card_setRail isU i r).symm)).symm⟩
  fin_cases b
  · exact Or.inl ⟨false, hrail false rfl⟩
  · exact Or.inl ⟨true, hrail true rfl⟩
  · right
    obtain ⟨v0, hv0T, hslot0⟩ := hmem ⟨0, hd⟩
    obtain ⟨r, hr⟩ : ∃ r : Bool, VarA.s0 r ∈ T := by
      cases v0 with
      | s0 r => exact ⟨r, hv0T⟩
      | rail b' _ _ _ => cases b' <;> simp [varSlot] at hslot0
      | sRest j => simp [varSlot, Fin.ext_iff] at hslot0
    have hrest (j : Fin (d - 1)) : VarA.sRest j ∈ T := by
      obtain ⟨v, hvT, hslot⟩ := hmem ⟨j.val + 1, by omega⟩
      cases v with
      | sRest j' =>
        simp only [varSlot, Prod.mk.injEq, Fin.ext_iff] at hslot
        exact (Fin.ext (by omega) : j' = j) ▸ hvT
      | rail b' _ _ _ => cases b' <;> simp [varSlot] at hslot
      | s0 _ => simp [varSlot, Fin.ext_iff] at hslot
    exact ⟨r, (Finset.eq_of_subset_of_card_le
      (insert_subset hr (image_subset_iff.2 fun j _ => hrest j))
      (hT.trans_eq (card_setS hd r).symm)).symm⟩

/-- Free parameterization of the dual-rail swap group `G_swap`:
`sw.1 false` / `sw.1 true` swap the `X`/`U` dual rails, and `sw.2` swaps `s0`. -/
private abbrev GSwap (d k : ℕ) :=
  (Bool → Fin d → Fin k → Bool) × Bool

private def swapVar {d k : ℕ} (sw : GSwap d k) : VarA d k → VarA d k
  | .rail b s i r => .rail b s i (r ^^ sw.1 b s i)
  | .s0 r => .s0 (r ^^ sw.2)
  | .sRest j => .sRest j

/-- Combined group action of `H = GSign d × GSwap d k` on Boolean inputs `VarA d k → Bool`. -/
private def actH {d k : ℕ} (hd : 1 ≤ d) (h : GSign d × GSwap d k) (Z : VarA d k → Bool) :
    VarA d k → Bool :=
  (fun v => Z (swapVar h.2 v)) + signMask hd h.1

private theorem railValInt_xor_swap (val : Bool → Bool) (sw e : Bool) :
    railValInt (val (false ^^ sw) ^^ e) (val (true ^^ sw) ^^ e) =
      signInt e * railValInt (val false) (val true) := by
  rw [railValInt_xor]
  cases sw <;> first | rfl | exact congrArg _ (railValInt_comm _ _)

private theorem phiRailInt_actH {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (b : Bool)
    (h : GSign d × GSwap d (2 ^ t)) (Z : VarA d (2 ^ t) → Bool) (q : Fin ((2 ^ t) ^ d)) :
    phiRailInt d t b (actH hd h Z) q = signInt (gSignChi h.1) * phiRailInt d t b Z q := by
  simp only [phiRailInt, actH, Pi.add_apply, Bool.add_eq_xor, swapVar, signMask, varSlot]
  rw [prod_congr rfl fun s _ => railValInt_xor_swap (fun r => Z (.rail b s _ r)) _ _]
  simp only [prod_mul_distrib, prod_signInt_eq_signInt_sum]
  cases b
  · rfl
  · simp only [↓reduceIte, slotEps, sum_tailEps hd]

private theorem phiCycInt_actH {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (h : GSign d × GSwap d k)
    (Z : VarA d k → Bool) :
    phiCycInt d k (actH hd h Z) = signInt (gSignChi h.1) * phiCycInt d k Z := by
  simp only [phiCycInt, actH, Pi.add_apply, Bool.add_eq_xor, swapVar, signMask, varSlot, slotEps,
    signInt_xor, prod_mul_distrib, prod_signInt_eq_signInt_sum]
  rw [railValInt_xor_swap (fun r => Z (.s0 r)), ← sum_tailEps_split hd h.1 true,
    Bool.add_eq_xor, signInt_xor]
  ring

private theorem expect_eval {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (a : α) (g : β → ℝ) :
    𝔼 f : α → β, g (f a) = 𝔼 b : β, g b := by
  rw [Fintype.expect_equiv (Equiv.piSplitAt a fun _ => β) (fun f => g (f a)) (fun p => g p.1)
    fun _ => rfl, ← univ_product_univ, expect_product]
  simp only [expect_const univ_nonempty]

/-- Expectation of a single flipped bit over `Fin k → Bool` averages the two rail signs. -/
private theorem expect_signVal_row_flip {k : ℕ} (i : Fin k) (r : Bool) (val : Bool → Bool) :
    𝔼 row : Fin k → Bool, signVal (val (r ^^ row i)) =
      (railValInt (val false) (val true) : ℝ) := by
  rw [expect_eval i (fun b => signVal (val (r ^^ b))), expect_eq_sum_div_card, Fintype.sum_bool]
  simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat, railValInt_cast]
  cases r <;> simp [add_comm]

private theorem expect_gSwap_setRail (d t : ℕ) (b : Bool) (q : Fin ((2 ^ t) ^ d))
    (r : Fin d → Bool) (Z : VarA d (2 ^ t) → Bool) :
    𝔼 sw : GSwap d (2 ^ t),
        chi ℝ (setRail b (finFunctionFinEquiv.symm (railIdxEquiv d t b q)) r)
          (fun v => Z (swapVar sw v)) =
      (phiRailInt d t b Z q : ℝ) := by
  let idx := finFunctionFinEquiv.symm (railIdxEquiv d t b q)
  simp only [chi_eq_prod_signVal, setRail, prod_image (fun _ _ _ _ h => (VarA.rail.inj h).2.1),
    swapVar, phiRailInt, Int.cast_prod]
  rw [← univ_product_univ, expect_product]
  simp only [expect_const univ_nonempty]
  rw [expect_eval b (fun f : Fin d → Fin (2 ^ t) → Bool =>
      ∏ s : Fin d, signVal (Z (.rail b s (idx s) (r s ^^ f s (idx s))))),
    expect_pi_prod (fun s (row : Fin (2 ^ t) → Bool) =>
      signVal (Z (.rail b s (idx s) (r s ^^ row (idx s)))))]
  exact prod_congr rfl fun s _ =>
    expect_signVal_row_flip (idx s) (r s) (fun c => Z (.rail b s (idx s) c))

private theorem expect_gSwap_setS (d k : ℕ) (r : Bool) (Z : VarA d k → Bool) :
    𝔼 sw : GSwap d k, chi ℝ (setS r) (fun v => Z (swapVar sw v)) =
      (phiCycInt d k Z : ℝ) := by
  have hnot : VarA.s0 (d := d) (k := k) r ∉ univ.image VarA.sRest := by simp
  simp_rw [chi_eq_prod_signVal, setS, prod_insert hnot,
    prod_image (fun _ _ _ _ h => VarA.sRest.inj h), swapVar]
  rw [← expect_mul, ← univ_product_univ, expect_product]
  simp only [expect_const univ_nonempty, expect_eq_sum_div_card, Fintype.sum_bool,
    card_univ, Fintype.card_bool, Nat.cast_ofNat, phiCycInt, Int.cast_mul, Int.cast_prod,
    signInt_cast, railValInt_cast]
  cases r <;> simp [add_comm]

private theorem expect_actH_eq_sum_fourier {d t : ℕ} (hd : 1 ≤ d)
    (q : (VarA d (2 ^ t) → Bool) → ℝ) (Z : VarA d (2 ^ t) → Bool) :
    (𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH hd h Z)) =
      ∑ T : Finset (VarA d (2 ^ t)),
        fourierCoeff q T *
          ((𝔼 g : GSign d, signVal (gSignChi g) * chi ℝ T (signMask hd g)) *
           (𝔼 sw : GSwap d (2 ^ t), chi ℝ T (fun v => Z (swapVar sw v)))) := by
  simp_rw [← sum_fourierCoeff_mul_chi q (actH hd _ Z), actH, chi_add, mul_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← univ_product_univ, expect_product, expect_mul, mul_expect]
  refine expect_congr rfl fun g _ => ?_
  rw [mul_expect, mul_expect]
  exact expect_congr rfl fun sw _ => by ring

/-- Exact equivariant projection: the `H`-equivariant projection of any real degree-`d`
polynomial `q` is an exact linear combination of `(Φ^{(1)}, Φ^{(2)}, Φ_cyc)` whose
`Φ_cyc`-coefficient is `q̂(setS false) + q̂(setS true)`. -/
private theorem equivariant_projection_eq {d t : ℕ} (hd : 1 ≤ d)
    (q : (VarA d (2 ^ t) → Bool) → ℝ)
    (hdeg : ∀ S : Finset (VarA d (2 ^ t)), d < #S → fourierCoeff q S = 0)
    (Z : VarA d (2 ^ t) → Bool) :
    (𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH hd h Z)) =
      (∑ b : Bool, ∑ a : Fin ((2 ^ t) ^ d),
        (∑ r : Fin d → Bool,
          fourierCoeff q (setRail b (finFunctionFinEquiv.symm (railIdxEquiv d t b a)) r)) *
          (phiRailInt d t b Z a : ℝ)) +
      (fourierCoeff q (setS false) + fourierCoeff q (setS true)) *
        (phiCycInt d (2 ^ t) Z : ℝ) := by
  let fRail : Bool × Fin ((2 ^ t) ^ d) × (Fin d → Bool) → Finset (VarA d (2 ^ t)) :=
    fun p => setRail p.1 (finFunctionFinEquiv.symm (railIdxEquiv d t p.1 p.2.1)) p.2.2
  let famRail := univ.image fRail
  let famS : Finset (Finset (VarA d (2 ^ t))) := {setS false, setS true}
  have hfRail_inj : Function.Injective fRail := fun ⟨b1, a1, r1⟩ ⟨b2, a2, r2⟩ heq => by
    dsimp only [fRail] at heq
    obtain ⟨rfl, hi, rfl⟩ := setRail_injective hd heq
    simp [(railIdxEquiv d t b1).injective (finFunctionFinEquiv.symm.injective hi)]
  have hdisj : Disjoint famRail famS := Finset.disjoint_left.2 fun _ hT hTS => by
    obtain ⟨_, _, rfl⟩ := mem_image.1 hT
    simp only [famS, mem_insert, mem_singleton] at hTS
    rcases hTS with h | h <;> exact setRail_ne_setS hd _ _ _ _ h
  rw [expect_actH_eq_sum_fourier hd, ← sum_subset (subset_univ (famRail ∪ famS)),
    sum_union hdisj, sum_pair (setS_false_ne_true d (2 ^ t))]
  · congr 1
    · rw [sum_image (fun _ _ _ _ h => hfRail_inj h)]
      simp_rw [Fintype.sum_prod_type]
      simp only [sum_mul, fRail, gSign_invariant_setRail hd, expect_const univ_nonempty, one_mul,
        expect_gSwap_setRail]
    · simp only [gSign_invariant_setS hd, expect_const univ_nonempty, one_mul, expect_gSwap_setS]
      ring
  · intro T _ hTnot
    by_cases hTd : d < #T
    · rw [hdeg T hTd, zero_mul]
    · rw [expect_gSign_char hd]
      split_ifs with hinv
      · rcases gSign_surviving_classification hd (not_lt.1 hTd) hinv with ⟨b, i, r, rfl⟩ | ⟨r, rfl⟩
        · exact False.elim (hTnot (mem_union_left _ (mem_image.2
            ⟨(b, (railIdxEquiv d t b).symm (finFunctionFinEquiv i), r), mem_univ _,
              by simp [fRail]⟩)))
        · exact False.elim (hTnot (mem_union_right _ (by cases r <;> simp [famS])))
      · simp only [zero_mul, mul_zero]

end EquivariantSymmetry

/-! ### Section 5: Proof on `VarA d (2 ^ t)` and transport to `Fin (4 * d * k + d + 1)` -/

section CoreProof

private noncomputable def dualRailTarget (d t : ℕ) (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ)
    (Z : VarA d (2 ^ t) → Bool) : ℤ :=
  let sol := solveDualRail d t b1 b2 b0
  (∑ q : Fin ((2 ^ t) ^ d), sol.x q * phiRailInt d t false Z q) +
  (∑ q : Fin ((2 ^ t) ^ d), sol.y q * phiRailInt d t true Z q) +
  sol.z * phiCycInt d (2 ^ t) Z

private theorem isPTF_dualRailTarget {d t : ℕ} (hd : 1 ≤ d)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    IsPTF d (fun Z : VarA d (2 ^ t) → Bool => decide (dualRailTarget d t b1 b2 b0 Z < 0)) := by
  let sol := solveDualRail d t b1 b2 b0
  let P : (VarA d (2 ^ t) → Bool) → ℝ := fun Z => (dualRailTarget d t b1 b2 b0 Z : ℝ) + 1 / 2
  have hdeg : P ∈ lowDegree ℝ (VarA d (2 ^ t)) d := by
    convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ (sol.x q : ℝ) (phiRail_mem_lowDegree d t false q))
      (Submodule.sum_mem _ fun q _ =>
        Submodule.smul_mem _ (sol.y q : ℝ) (phiRail_mem_lowDegree d t true q)))
      (Submodule.smul_mem _ (sol.z : ℝ) (phiCyc_mem_lowDegree hd (2 ^ t))))
      (const_mem_lowDegree d (1 / 2 : ℝ)) using 1
    exact funext fun Z => by
      simp only [P, dualRailTarget, sol, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast
      rfl
  have hne (Z) : P Z ≠ 0 := fun h => by
    have hP : (dualRailTarget d t b1 b2 b0 Z : ℝ) + 1 / 2 = 0 := h
    have : (2 * dualRailTarget d t b1 b2 b0 Z + 1 : ℤ) = 0 :=
      Int.cast_injective (α := ℝ) (by cast_linarith)
    omega
  convert isPTF_decide_lt_zero hdeg hne using 1
  funext Z
  simp only [P, decide_eq_decide]
  exact ⟨fun h => by cast_linarith, fun h => not_le.1 fun hge => by cast_linarith⟩

private theorem dualRailLinear_eval_rows {R : Type*} [CommRing R] {d t : ℕ} (hd : 1 ≤ d)
    (w1 w2 : Fin ((2 ^ t) ^ d) → R) (w0 : R) :
    let eval (Z : VarA d (2 ^ t) → Bool) : R :=
      (∑ a : Fin ((2 ^ t) ^ d), w1 a * (phiRailInt d t false Z a : R)) +
      (∑ a : Fin ((2 ^ t) ^ d), w2 a * (phiRailInt d t true Z a : R)) +
      w0 * (phiCycInt d (2 ^ t) Z : R)
    (∀ r, eval (zRow1 d t r) =
      (∑ a : Fin ((2 ^ t) ^ d), (tensorHadamard ℤ d t r a : R) * w1 a) + w2 r) ∧
    (∀ r, eval (zRow2 d t r) =
      -w1 r + (∑ a : Fin ((2 ^ t) ^ d), (tensorHadamard ℤ d t r (predM d t a) : R) * w2 a) -
        (tensorHadamard ℤ d t r (lastIdx d t) : R) * w0) ∧
    eval (zCyc d t) = w2 (zeroIdx d t) - w0 := by
  refine ⟨fun r => ?_, fun r => ?_, ?_⟩
  · simp only [phiRailInt_zRow1_false, phiRailInt_zRow1_true, phiCycInt_zRow1, Int.cast_zero,
      mul_zero, add_zero, Int.cast_ite, Int.cast_one, mul_ite, mul_one, sum_ite_eq', mem_univ,
      ↓reduceIte, mul_comm (w1 _)]
  · simp only [phiRailInt_zRow2_false hd, phiRailInt_zRow2_true, phiCycInt_zRow2, Int.cast_ite,
      Int.cast_neg, Int.cast_one, Int.cast_zero, mul_ite, mul_neg_one, mul_zero, sum_ite_eq',
      mem_univ, ↓reduceIte, mul_comm (w2 _)]
    ring
  · simp only [phiRailInt_zCyc_false hd, phiRailInt_zCyc_true, phiCycInt_zCyc, Int.cast_zero,
      mul_zero, sum_const_zero, zero_add, Int.cast_ite, Int.cast_one, Int.cast_neg, mul_ite,
      mul_one, sum_ite_eq', mem_univ, ↓reduceIte]
    ring

private theorem dualRailTarget_eval_rows {d t : ℕ} (hd : 1 ≤ d)
    (b1 b2 : Fin ((2 ^ t) ^ d) → ℤ) (b0 : ℤ) :
    (∀ h Z, dualRailTarget d t b1 b2 b0 (actH hd h Z) =
        signInt (gSignChi h.1) * dualRailTarget d t b1 b2 b0 Z) ∧
    (∀ r, dualRailTarget d t b1 b2 b0 (zRow1 d t r) = b1 r) ∧
    (∀ r, dualRailTarget d t b1 b2 b0 (zRow2 d t r) = b2 r) ∧
    dualRailTarget d t b1 b2 b0 (zCyc d t) = b0 := by
  let sol := solveDualRail d t b1 b2 b0
  obtain ⟨he1, he2, he0⟩ := dualRailLinear_eval_rows (R := ℤ) hd sol.x sol.y sol.z
  refine ⟨fun h Z => ?_, fun r => ?_, fun r => ?_, ?_⟩
  · sum_ring [dualRailTarget, phiRailInt_actH hd, phiCycInt_actH hd]
  · have hrow := congrFun (solveDualRail_eq_row1 d t b1 b2 b0) r
    simpa only [dualRailTarget, sol, Int.cast_id, Pi.add_apply, Matrix.mulVec, dotProduct] using
      (he1 r).trans hrow
  · simpa only [dualRailTarget, sol, Int.cast_id] using
      (he2 r).trans (solveDualRail_eq_row2 d t b1 b2 b0 r)
  · simpa only [dualRailTarget, sol, Int.cast_id] using
      he0.trans (solveDualRail_eq_row0 d t b1 b2 b0)

private theorem exists_varA_ptf_unitMargin_ge {d t : ℕ} (hd : 1 ≤ d) :
    ∃ f : (VarA d (2 ^ t) → Bool) → Bool,
      IsPTF d f ∧
      ∀ q : (VarA d (2 ^ t) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (VarA d (2 ^ t)),
          #S = d ∧ ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ |fourierCoeff q S| := by
  let b1 r := if 0 ≤ c1 d t r then (1 : ℤ) else -1
  let b2 r := if 0 ≤ c2 d t r then (1 : ℤ) else -1
  let b0 := if 0 ≤ cCyc d t then (1 : ℤ) else -1
  let pStarInt := dualRailTarget d t b1 b2 b0
  let f Z := decide (pStarInt Z < 0)
  obtain ⟨hpStar_actH, hpStar_row1, hpStar_row2, hpStar_cyc⟩ :=
    dualRailTarget_eval_rows hd b1 b2 b0
  refine ⟨f, isPTF_dualRailTarget hd b1 b2 b0, fun q hq => ?_⟩
  let qTilde Z := 𝔼 h : GSign d × GSwap d (2 ^ t), signVal (gSignChi h.1) * q (actH hd h Z)
  let w1 a := ∑ r : Fin d → Bool, fourierCoeff q (setRail false (finFunctionFinEquiv.symm a) r)
  let w2 a :=
    ∑ r : Fin d → Bool, fourierCoeff q (setRail true (finFunctionFinEquiv.symm (predM d t a)) r)
  let w0 := fourierCoeff q (setS false) + fourierCoeff q (setS true)
  have hproj (Z) : qTilde Z = (∑ a, w1 a * (phiRailInt d t false Z a : ℝ)) +
      (∑ a, w2 a * (phiRailInt d t true Z a : ℝ)) + w0 * (phiCycInt d (2 ^ t) Z : ℝ) := by
    rw [show qTilde Z = _ from equivariant_projection_eq hd q hq.1 Z, Fintype.sum_bool]
    simp only [railIdxEquiv, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply, w1, w2, w0]
    ring
  obtain ⟨hqRow1, hqRow2, hqCyc⟩ := dualRailLinear_eval_rows (R := ℝ) hd w1 w2 w0
  have hterm_le {Z : VarA d (2 ^ t) → Bool} {c : ℤ}
      (hZ : pStarInt Z = if 0 ≤ c then 1 else -1) : |(c : ℝ)| ≤ (c : ℝ) * qTilde Z := by
    conv_rhs => rw [int_cast_eq_abs_mul_sign_ite c, mul_assoc]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    simp only [qTilde, mul_expect]
    refine (expect_const univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun h _ => ?_)
    have hsign : signVal (f (actH hd h Z)) =
        signVal (gSignChi h.1) * ((if 0 ≤ c then (1 : ℤ) else -1 : ℤ) : ℝ) := by
      simp only [f]
      rw [show pStarInt (actH hd h Z) = _ from (hpStar_actH h Z).trans (congrArg _ hZ)]
      cases gSignChi h.1 <;> by_cases hc : 0 ≤ c <;> simp [hc, signInt]
    linarith [hsign ▸ hq.2 (actH hd h Z)]
  have hl1 : 2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤
      (∑ r, |(c1 d t r : ℝ)|) + (∑ r, |(c2 d t r : ℝ)|) + |(cCyc d t : ℝ)| := by
    exact_mod_cast cGamma_l1_lower_bound d t
  have hw0_ge : 2 * ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ w0 := by
    have hcomb : (∑ r, (c1 d t r : ℝ) * qTilde (zRow1 d t r)) +
        (∑ r, (c2 d t r : ℝ) * qTilde (zRow2 d t r)) + (cCyc d t : ℝ) * qTilde (zCyc d t) = w0 := by
      simpa only [hproj, hqRow1, hqRow2, hqCyc] using cGamma_dual_identity d t w1 w2 w0
    linarith [sum_le_sum fun r (_ : r ∈ univ) => hterm_le (hpStar_row1 r),
      sum_le_sum fun r (_ : r ∈ univ) => hterm_le (hpStar_row2 r), hterm_le hpStar_cyc]
  by_cases hleft : ((((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ |fourierCoeff q (setS false)|
  · exact ⟨setS false, card_setS hd false, hleft⟩
  · exact ⟨setS true, card_setS hd true, by
      linarith [le_abs_self (fourierCoeff q (setS false)),
        le_abs_self (fourierCoeff q (setS true))]⟩

private theorem exists_ptf_unitMargin_ge_pow_self {d t : ℕ} (hd : 1 ≤ d) :
    let k := 2 ^ t
    let M := k ^ d
    ∃ f : (Fin (4 * d * k + d + 1) → Bool) → Bool,
      IsPTF d f ∧
      ∀ q : (Fin (4 * d * k + d + 1) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((M ^ M : ℕ) : ℝ) ≤ |fourierCoeff q S| := by
  let k := 2 ^ t
  let e : VarA d k ≃ Fin (4 * d * k + d + 1) := Fintype.equivFinOfCardEq (card_varA hd k)
  obtain ⟨fA, hfA, hLB⟩ := exists_varA_ptf_unitMargin_ge (t := t) hd
  refine ⟨fun y => fA fun v => y (e v), hfA.comp_equiv e, fun q hq => ?_⟩
  obtain ⟨S, hSd, hge⟩ := hLB (fun x => q fun j => x (e.symm j)) (hq.comp_equiv_symm e)
  refine ⟨S.map e.toEmbedding, by simpa only [card_map] using hSd, ?_⟩
  rwa [fourierCoeff_comp_arrowCongr e q S] at hge

end CoreProof

public section

/-- **Dual-rail degree-`d` PTF weight lower bounds in both bases**: for every `d ≥ 1` and `t : ℕ`
(`k = 2 ^ t`, `M = k ^ d`), there exists an explicit degree-`d` polynomial threshold function `f`
on `4 * d * k + d + 1` Boolean variables simultaneously satisfying:
1. every real unit-margin degree-`d` representation `q` has a degree-`d` Fourier coefficient
   `|q̂(S)| ≥ M ^ M`;
2. every `{-1, +1}ⁿ`-basis integer degree-`d` representation has weight `W ≥ M ^ M`;
3. every `{0, 1}ⁿ`-basis integer degree-`d` representation `(a, θ)` has a degree-`d` monomial
   coefficient `|a S| ≥ 2 ^ (d - 1) * M ^ M` and weight `W ≥ 2 ^ (d - 1) * M ^ M`. -/
theorem exists_ptf_dualRail_intWeight_ge {d t : ℕ} (hd : 1 ≤ d) :
    let k := 2 ^ t
    let M := k ^ d
    ∃ f : (Fin (4 * d * k + d + 1) → Bool) → Bool,
      IsPTF d f ∧
      (∀ q : (Fin (4 * d * k + d + 1) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((M ^ M : ℕ) : ℝ) ≤ |fourierCoeff q S|) ∧
      (∀ W : ℕ, HasIntPTFWeight d W f → M ^ M ≤ W) ∧
      (∀ (a : Finset (Fin (4 * d * k + d + 1)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ∃ S : Finset (Fin (4 * d * k + d + 1)),
          #S = d ∧ ((2 ^ (d - 1) * M ^ M : ℕ) : ℝ) ≤ |(a S : ℝ)|) ∧
      (∀ W : ℕ, HasBitPTFWeight d W f → 2 ^ (d - 1) * M ^ M ≤ W) := by
  obtain ⟨f, hfPTF, hUM⟩ := exists_ptf_unitMargin_ge_pow_self (t := t) hd
  have hBit (a : Finset (Fin (4 * d * 2 ^ t + d + 1)) → ℤ) (θ : ℤ) (hrep : IsBitPTFRep d f a θ) :
      ∃ S, #S = d ∧ ((2 ^ (d - 1) * ((2 ^ t) ^ d) ^ ((2 ^ t) ^ d) : ℕ) : ℝ) ≤ |(a S : ℝ)| := by
    obtain ⟨S, hSd, hge⟩ := hrep.exists_top_coeff_ge_of_unitMargin hd hUM
    exact ⟨S, hSd, by simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hge⟩
  refine ⟨f, hfPTF, hUM, fun W hW => ?_, hBit, fun W ⟨a, θ, hrep, hbound⟩ => ?_⟩
  · obtain ⟨q, hq, hbound⟩ := hW.exists_isUnitMarginPTF
    obtain ⟨S, _, hge⟩ := hUM q hq
    exact Nat.cast_le.1 (hge.trans (hbound S))
  · obtain ⟨S, _, hge⟩ := hBit a θ hrep
    exact Nat.cast_le.1 (hge.trans (by exact_mod_cast hbound S))

end

end Cslib.BitString
