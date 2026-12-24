/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode.Relabel
public import CslibFrontier.Computability.Circuit.Quantum.GaussianStatePrep
public import CslibFrontier.Crypto.Computational.Lattice.RegevQuantumStep

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat -- shake: keep
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Product Discrete Gaussian State Preparation

This module is an intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum
worst-case to average-case lattice reduction after `[Regev2009]`), not a registered cited result
in `CslibFrontierResults/`. It bridges 1-D discrete Gaussian state preparation
(`CslibFrontier/Computability/Circuit/Quantum/GaussianStatePrep.lean`) to the `2n`-fold product
input register expected by `Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep`
(`CslibFrontier/Crypto/Computational/Lattice/RegevQuantumStep.lean`):

1. **Bit-encoding bijection and zero-SWAP wire remapping:** for `t ≥ 1`, reversing each
   `t`-bit block (`j ↦ i * t + (t - 1 - j)`) and flipping its most significant bit maps the
   big-endian offset-binary encoding `Cslib.Quantum.dyadicInt t` on `[-2^(t-1), 2^(t-1))` to the
   LSB-first two's-complement layout `Cslib.Quantum.encodeVecModPow2` modulo `2 ^ t`, preserving
   squared centered representatives `(valMinAbs)²` and Gaussian weights identically.
   Wire remapping uses `Cslib.Quantum.DyadicGateCode.relabel`
   (`CslibFrontier/Computability/Circuit/Quantum/DyadicCode/Relabel.lean`).
2. **Exact tensor-product factorization:** `Cslib.Quantum.productGaussianInputState_eq_tensor`
   shows that `Cslib.Crypto.productGaussianInputState` factors identically as the `2n`-fold tensor
   product of `Cslib.Quantum.truncatedGaussianState` under the wire-reversal and MSB-flip map.
3. **Shared-ancilla product preparation circuit:** `Cslib.Quantum.productGaussianPrepCodes` runs
   the 1-D circuit `n` times at `sSq_u = T² / 2` and `n` times at `sSq_z = rZ² / 2` while reusing
   a clean ancilla block on wires `(n + n) * t ..`; unitary telescoping yields
   `Cslib.Quantum.norm_productGaussianPrep_sub_le`.
4. **Uniform polynomial-time family:** `Cslib.Quantum.exists_productGaussianPrepFamily` gives the
   uniform `ComputableInPolyTime` family matching `exists_regevQuantumStepPrimalCodes_of_prep`.

**Scope.** Uses unbounded-precision dyadic rotation gates (`DyadicGateCode`), not a finite
universal gate set, and targets finite-parameter instances rather than asymptotic `GapSVP`/`SIVP`
reductions (tracked in `#1213`).

## Main definitions

* `Cslib.Quantum.dyadicBitEquivZMod`: bijection between big-endian offset-binary `BitString t`
  and `ZMod (2 ^ t)` obtained by flipping the MSB.
* `Cslib.Quantum.productGaussianPrepCodes`: shared-ancilla `2n`-fold state-preparation circuit.
* `Cslib.Quantum.ProductGaussianPrepInstance`: classical parameter record for `2n`-fold state
  preparation.

## Main results

* `Cslib.Quantum.productGaussianInputState_eq_tensor`: exact tensor-product factorization of
  `productGaussianInputState`.
* `Cslib.Quantum.productGaussianInputState_zero_depth`: zero-depth (`t = 0`) identity reducing
  `productGaussianInputState` to the all-zero state `ket (inputState W [])`.
* `Cslib.Quantum.norm_productGaussianPrep_sub_le`: `L²` preparation error bound via shared-ancilla
  unitary telescoping.
* `Cslib.Quantum.exists_productGaussianPrepFamily`: uniform polynomial-time `2n`-fold discrete
  Gaussian preparation family.

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset Turing.MultiTapeTM
open Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.ForMathlib.ZMod ProbabilityTheory

/-! ### 1. Big-endian offset-binary to LSB-first two's-complement bijection -/

/-- Flip the most significant bit (index `0`, when `t ≥ 1`) of a `t`-bit string `x`. -/
@[expose] def flipMSB (t : ℕ) (x : BitString t) : BitString t :=
  fun j => if j.val = 0 then !(x j) else x j

@[simp] theorem flipMSB_flipMSB (t : ℕ) (x : BitString t) :
    flipMSB t (flipMSB t x) = x := by
  funext j
  simp only [flipMSB]
  split_ifs <;> simp

private theorem flipMSB_injective (t : ℕ) : Function.Injective (flipMSB t) :=
  Function.LeftInverse.injective (flipMSB_flipMSB t)

/-- Canonical bijection `BitString t ≃ ZMod (2 ^ t)` sending big-endian offset-binary `x` to
the signed residue `dyadicInt t x (mod 2^t)` via MSB inversion followed by `bitsEquivZMod t`. -/
@[expose] def dyadicBitEquivZMod (t : ℕ) : BitString t ≃ ZMod (2 ^ t) :=
  Equiv.trans
    { toFun := flipMSB t
      invFun := flipMSB t
      left_inv := flipMSB_flipMSB t
      right_inv := flipMSB_flipMSB t }
    (bitsEquivZMod t)

/-- `dyadicBitEquivZMod t x` equals the modular residue `(dyadicInt t x : ZMod (2 ^ t))`. -/
theorem dyadicBitEquivZMod_apply (t : ℕ) (x : BitString t) :
    dyadicBitEquivZMod t x = (dyadicInt t x : ZMod (2 ^ t)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : Subsingleton (ZMod (2 ^ 0)) := by
      rw [pow_zero]
      infer_instance
    exact Subsingleton.elim _ _
  · change bitsEquivZMod t (flipMSB t x) = (dyadicInt t x : ZMod (2 ^ t))
    rw [bitsEquivZMod_apply]
    let i0 : Fin t := ⟨0, ht⟩
    let S : ℕ := ∑ i ∈ Finset.univ.erase i0, if x i then 2 ^ (t - 1 - i.val) else 0
    have hsum_x : bitsToNatBE t x = (if x i0 then 2 ^ (t - 1) else 0) + S := by
      rw [bitsToNatBE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      rfl
    have hS : (∑ i ∈ Finset.univ.erase i0,
        if flipMSB t x i then 2 ^ (t - 1 - i.val) else 0) = S := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [flipMSB, hne]
    have hsum_fx : bitsToNatBE t (flipMSB t x) = (if !(x i0) then 2 ^ (t - 1) else 0) + S := by
      rw [bitsToNatBE, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hS]
      simp [flipMSB, i0]
    rw [hsum_fx, dyadicInt, hsum_x]
    cases hx0 : x i0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_add]
      have hpow : 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
        rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two ht]
      rw [← Int.cast_natCast (2 ^ (t - 1) + S), ← sub_eq_zero, ← Int.cast_sub]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨1, ?_⟩
      push_cast
      linarith [hpow]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, zero_add]
      push_cast
      ring

/-- Since `(-2^(t-1))² = (+2^(t-1))²`, the squared centered representative
`(dyadicBitEquivZMod t x).valMinAbs ^ 2` equals `(dyadicInt t x) ^ 2` for every `t ≥ 1` and
`x : BitString t`. -/
theorem valMinAbs_dyadicBitEquivZMod_sq {t : ℕ} (ht : 1 ≤ t) (x : BitString t) :
    ((dyadicBitEquivZMod t x).valMinAbs : ℝ) ^ 2 = (dyadicInt t x : ℝ) ^ 2 := by
  rw [dyadicBitEquivZMod_apply]
  have hlt := bitsToNatBE_lt t x
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := (Nat.two_pow_pred_mul_two ht).symm.trans (Nat.mul_comm _ _)
  by_cases hbot : bitsToNatBE t x = 0
  · have hdy : dyadicInt t x = -((2 ^ (t - 1) : ℕ) : ℤ) := by simp [dyadicInt, hbot]
    have hmod : (dyadicInt t x : ZMod (2 ^ t)) = (((2 ^ (t - 1) : ℕ) : ℤ) : ZMod (2 ^ t)) := by
      rw [hdy, ← sub_eq_zero, ← Int.cast_sub]
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨-1, ?_⟩
      rw [hpow]
      push_cast
      ring
    have hhalf : (((2 ^ (t - 1) : ℕ) : ℤ) : ZMod (2 ^ t)).valMinAbs = ((2 ^ (t - 1) : ℕ) : ℤ) := by
      have : NeZero (2 ^ t) := ⟨Nat.ne_of_gt (Nat.two_pow_pos t)⟩
      refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ?_⟩
      have hdiv : ((2 ^ t : ℕ) : ℤ) / 2 = ((2 ^ (t - 1) : ℕ) : ℤ) := by omega
      have hpos : (0 : ℤ) < ((2 ^ (t - 1) : ℕ) : ℤ) := by positivity
      omega
    rw [hmod, hhalf, hdy]
    push_cast
    ring
  · have h2 : 2 * |dyadicInt t x| < ((2 ^ t : ℕ) : ℤ) := by
      rw [dyadicInt]
      have hpos : 0 < bitsToNatBE t x := Nat.pos_of_ne_zero hbot
      rcases le_or_gt (2 ^ (t - 1)) (bitsToNatBE t x) with h | h
      · rw [abs_of_nonneg (by omega)]
        omega
      · rw [abs_of_neg (by omega)]
        omega
    rw [valMinAbs_intCast_of_two_mul_abs_lt h2]

private theorem testBit_bitsEquivZMod {t : ℕ} (y : BitString t) {j : ℕ} (hj : j < t) :
    (bitsEquivZMod t y).val.testBit j = y ⟨t - 1 - j, by omega⟩ := by
  have heqv : bitsToNatBE t y = (BitString.equivFin t (y ∘ Fin.rev) : ℕ) := by
    rw [bitsToNatBE, BitString.val_equivFin_eq_sum]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have hrev : t - 1 - i.val = (Fin.rev i).val := by simp [Fin.val_rev]; omega
    cases hy : y i <;> simp [hrev, hy]
  rw [bitsEquivZMod_val, heqv, BitString.testBit_equivFin (y ∘ Fin.rev) ⟨j, hj⟩]
  simp only [Function.comp_apply]
  congr 1
  exact Fin.ext (by simp; omega)

/-- Bitwise layout of `encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))` on `q < n * t`:
block `i = q / t` stores `flipMSB t (X i)` in LSB-first order (bit `q % t` equals
`flipMSB t (X i) (t - 1 - q % t)`). -/
private theorem getD_encodeVecModPow2_dyadicBitEquivZMod {n t : ℕ} (X : Fin n → BitString t)
    {q : ℕ} (hq : q < n * t) :
    (encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))).getD q false =
      flipMSB t (X ⟨q / t, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)⟩)
        ⟨t - 1 - q % t, by
          have ht : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
          have := Nat.mod_lt q ht
          omega⟩ := by
  have hlen : q < (encodeVecModPow2 (fun i => dyadicBitEquivZMod t (X i))).length := by
    simpa using hq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simp only [encodeVecModPow2, Cslib.Matrix.toBinary, List.getElem_ofFn, BitString.blocksEquiv,
    Equiv.coe_fn_symm_mk, finProdFinEquiv_symm_apply, Matrix.of_apply, Fin.coe_modNat, one_mul,
    Fin.val_cast, Nat.mod_mod]
  have ht : 0 < t := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hq)
  change (bitsEquivZMod t (flipMSB t (X (Fin.cast _ ⟨q, _⟩).divNat))).val.testBit (q % t) = _
  rw [testBit_bitsEquivZMod _ (Nat.mod_lt q ht)]
  congr 2
  exact Fin.ext (by simp [Fin.coe_divNat])

/-! ### 2. Exact tensor-product factorization of `productGaussianInputState` -/

private noncomputable def gauss1DAmp (sSq : ℝ) (t : ℕ) (x : BitString t) : ℝ :=
  Real.sqrt (Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / sSq) / gaussianRootMass sSq t)

private theorem truncatedGaussianState_ofLp_self {t : ℕ} (sSq : ℝ) (x : BitString t) :
    (truncatedGaussianState t sSq t).ofLp x = (gauss1DAmp sSq t x : ℂ) := by
  have hket (y : BitString t) : inputState t (List.ofFn y) = y := by
    funext i
    simp [inputState]
  rw [truncatedGaussianState]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, hket,
    ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, gauss1DAmp]

private theorem sum_gauss1DAmp_sq {t : ℕ} (ht : 1 ≤ t) (sSq : ℝ) :
    ∑ x : BitString t, gauss1DAmp sSq t x ^ 2 = 1 := by
  have hinj : Function.Injective (fun x : BitString t => inputState t (List.ofFn x)) :=
    fun _ _ h => List.ofFn_injective (inputState_inj (by simp) (by simp) h)
  have hnorm := norm_truncatedGaussianState (W := t) ht le_rfl sSq
  rw [truncatedGaussianState, norm_sum_smul_ket_of_injOn hinj.injOn] at hnorm
  have hsq := congrArg (· ^ 2) hnorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs, gauss1DAmp] using hsq

private theorem gauss1DAmp_half_sq (s : ℝ) (t : ℕ) (x : BitString t) :
    gauss1DAmp (s ^ 2 / 2) t x =
      Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) /
        Real.sqrt (gaussianRootMass (s ^ 2 / 2) t) := by
  have hexp : Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / (s ^ 2 / 2)) =
      Real.exp (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) ^ 2 := by
    rw [div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc,
      show (2 : ℝ) * (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) =
        ((2 : ℕ) : ℝ) * (-Real.pi * (dyadicInt t x : ℝ) ^ 2 / s ^ 2) by norm_num,
      Real.exp_natCast_mul]
  rw [gauss1DAmp, hexp, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

private theorem gaussianWeight_toVecℤ {n : ℕ} (s : ℝ) (v : Fin n → ℤ) :
    gaussianWeight s (toVecℤ v) = ∏ i : Fin n, Real.exp (-Real.pi * (v i : ℝ) ^ 2 / s ^ 2) := by
  rw [gaussianWeight, ← norm_sq_toVecℤ, Finset.mul_sum, Finset.sum_div, Real.exp_sum]

/-- MSB-flipped LSB-first partial bit string on `W` qubits holding `m` blocks from `P`. -/
private def prodMSBFlippedBits {t : ℕ} (W m : ℕ) (P : Fin m → BitString t) : BitString W :=
  fun q =>
    if hq : 0 < t ∧ q.val / t < m then
      flipMSB t (P ⟨q.val / t, hq.2⟩) ⟨t - 1 - q.val % t, by
        have := Nat.mod_lt q.val hq.1
        omega⟩
    else false

private theorem mul_add_le_mul {k m t : ℕ} (h : k < m) : k * t + t ≤ m * t :=
  Nat.succ_mul k t ▸ Nat.mul_le_mul_right t h

private theorem blockRev_div_mod {t j r : ℕ} (hr : r < t) :
    (j * t + (t - 1 - r)) / t = j ∧ (j * t + (t - 1 - r)) % t = t - 1 - r := by
  have hlt : t - 1 - r < t := by omega
  exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]⟩

private theorem prodMSBFlippedBits_at {t W m : ℕ} (P : Fin m → BitString t)
    (j : Fin m) (r : Fin t) (q : Fin W) (hq : q.val = j.val * t + (t - 1 - r.val)) :
    prodMSBFlippedBits W m P q = flipMSB t (P j) r := by
  obtain ⟨hd, hm⟩ := blockRev_div_mod (j := j.val) r.isLt
  have hd' : q.val / t = j.val := hq ▸ hd
  have hm' : q.val % t = t - 1 - r.val := hq ▸ hm
  rw [prodMSBFlippedBits, dite_eq_left ⟨r.pos, by omega⟩]
  exact congr (congrArg (fun k => flipMSB t (P k)) (Fin.ext hd')) (Fin.ext (by simp [hm']; omega))

/-- Relating the `encodeVecModPow2` concatenation of `(dyadicBitEquivZMod t)` blocks to
`prodMSBFlippedBits`. -/
private theorem inputState_encodeVecModPow2_dyadicBitEquivZMod {n t W : ℕ}
    (X : Fin (n + n) → BitString t) :
    inputState W
      (encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.castAdd n i))) ++
       encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.natAdd n i)))) =
      prodMSBFlippedBits W (n + n) X := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hnil (v : Fin n → ZMod (2 ^ 0)) : encodeVecModPow2 v = [] :=
      List.eq_nil_of_length_eq_zero (by simp)
    funext q
    simp [hnil, inputState, prodMSBFlippedBits]
  funext q
  have hlenc (v : Fin n → ZMod (2 ^ t)) : (encodeVecModPow2 v).length = n * t := by simp
  simp only [inputState, prodMSBFlippedBits, List.getD_eq_getElem?_getD]
  by_cases hq : q.val < (n + n) * t
  · have hqdiv : q.val / t < n + n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hq)
    rw [dite_eq_left ⟨ht, hqdiv⟩]
    by_cases h1 : q.val < n * t
    · rw [List.getElem?_append_left (by simp [h1]), ← List.getD_eq_getElem?_getD,
        getD_encodeVecModPow2_dyadicBitEquivZMod _ h1]
      rfl
    · have hge : n * t ≤ q.val := not_lt.mp h1
      have hsub : q.val - n * t < n * t := by
        rw [Nat.add_mul] at hq
        omega
      rw [List.getElem?_append_right (by simp [hge]), hlenc, ← List.getD_eq_getElem?_getD,
        getD_encodeVecModPow2_dyadicBitEquivZMod _ hsub]
      have hd : (q.val - n * t) / t + n = q.val / t := by
        conv_rhs => rw [← Nat.sub_add_cancel hge, Nat.add_mul_div_right _ _ ht]
      have hm : (q.val - n * t) % t = q.val % t := by
        have hqeq : q.val = (q.val - n * t) + n * t := (Nat.sub_add_cancel hge).symm
        conv_rhs => rw [hqeq, Nat.add_mul_mod_self_right]
      congr 2
      · exact Fin.ext (by simp [hd])
      · simp [hm]
  · have hndiv : ¬ (0 < t ∧ q.val / t < n + n) := fun h => by
      have h1 := (Nat.le_div_iff_mul_le ht).mpr (by simpa [Nat.mul_comm] using not_lt.mp hq)
      omega
    rw [dite_eq_right hndiv, List.getElem?_eq_none]
    · rfl
    · rw [List.length_append, hlenc, hlenc, ← Nat.add_mul]
      omega

private theorem prodMSBFlippedBits_inj {t W m : ℕ} (hW : m * t ≤ W) :
    Function.Injective (prodMSBFlippedBits (t := t) W m) := by
  intro P₁ P₂ h
  funext k
  refine flipMSB_injective t (funext fun j => ?_)
  have hkt := mul_add_le_mul (t := t) k.isLt
  let q : Fin W := ⟨k.val * t + (t - 1 - j.val), by omega⟩
  simpa only [prodMSBFlippedBits_at _ k j q rfl] using congrFun h q

private noncomputable def ampK (n t : ℕ) (T rZ : ℝ) (k : ℕ) (x : BitString t) : ℝ :=
  gauss1DAmp (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t x

private noncomputable def partialProductState (n t W : ℕ) (T rZ : ℝ) (m : ℕ) : Qubits W :=
  ∑ P : Fin m → BitString t,
    ((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ) • ket (prodMSBFlippedBits W m P)

private theorem sum_prod_fin_eq_one {t : ℕ} (g : ℕ → BitString t → ℝ)
    (hg : ∀ k, ∑ x : BitString t, g k x = 1) (m : ℕ) :
    ∑ P : Fin m → BitString t, ∏ k : Fin m, g k.val (P k) = 1 := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ m ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (m + 1) => BitString t)).sum_comp
        (fun P => ∏ k : Fin (m + 1), g k.val (P k)),
      Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    simp only [← Finset.sum_mul, ih, one_mul, hg m]

private theorem sum_norm_sq_partialAmp {n t : ℕ} (ht : 1 ≤ t) (T rZ : ℝ) (m : ℕ) :
    ∑ P : Fin m → BitString t, ‖((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  have hterm (P : Fin m → BitString t) :
      ‖((∏ k : Fin m, ampK n t T rZ k.val (P k) : ℝ) : ℂ)‖ ^ 2 =
        ∏ k : Fin m, ampK n t T rZ k.val (P k) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.prod_pow]
  simp_rw [hterm]
  exact sum_prod_fin_eq_one (fun k x => ampK n t T rZ k x ^ 2)
    (fun k => sum_gauss1DAmp_sq ht _) m

private theorem norm_partialProductState {n t W : ℕ} (ht : 1 ≤ t) (T rZ : ℝ) {m : ℕ}
    (hW : m * t ≤ W) : ‖partialProductState n t W T rZ m‖ = 1 := by
  rw [partialProductState, norm_sum_smul_ket_of_injOn (prodMSBFlippedBits_inj hW).injOn,
    sum_norm_sq_partialAmp ht T rZ m, Real.sqrt_one]

private theorem partialProductState_zero (n t W : ℕ) (T rZ : ℝ) :
    partialProductState n t W T rZ 0 = ket (inputState W []) := by
  rw [partialProductState, Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_smul]
  congr 1
  funext q
  simp [prodMSBFlippedBits, inputState]

private def prodSplitEquiv (n t : ℕ) :
    (Fin (n + n) → BitString t) ≃ (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)) where
  toFun X :=
    (fun i => dyadicBitEquivZMod t (X (Fin.castAdd n i)),
     fun i => dyadicBitEquivZMod t (X (Fin.natAdd n i)))
  invFun p k :=
    if hk : k.val < n then (dyadicBitEquivZMod t).symm (p.1 ⟨k.val, hk⟩)
    else (dyadicBitEquivZMod t).symm (p.2 ⟨k.val - n, by omega⟩)
  left_inv X := by
    funext k
    dsimp only
    split_ifs with hk
    · have : Fin.castAdd n ⟨k.val, hk⟩ = k := Fin.ext rfl
      rw [this, Equiv.symm_apply_apply]
    · have : Fin.natAdd n ⟨k.val - n, by omega⟩ = k := Fin.ext (by simp; omega)
      rw [this, Equiv.symm_apply_apply]
  right_inv p := by
    ext i <;> simp

private theorem partialProductState_end {n t W : ℕ} (ht : 1 ≤ t) (hW : (n + n) * t ≤ W)
    (T rZ : ℝ) :
    partialProductState n t W T rZ (n + n) = productGaussianInputState n t W T rZ := by
  let ZU : ℝ := Real.sqrt (gaussianRootMass (T ^ 2 / 2) t)
  let ZZ : ℝ := Real.sqrt (gaussianRootMass (rZ ^ 2 / 2) t)
  let c : ℝ := ZU ^ n * ZZ ^ n
  have hZpos (sSq : ℝ) : 0 < Real.sqrt (gaussianRootMass sSq t) :=
    Real.sqrt_pos.mpr
      (Cslib.GaussianTreeAngles.exactGaussianIntervalMass_pos _ (neg_lt_self (by positivity)))
  have hc : 0 < c := mul_pos (pow_pos (hZpos _) n) (pow_pos (hZpos _) n)
  let S : Qubits W :=
    ∑ p : (Fin n → ZMod (2 ^ t)) × (Fin n → ZMod (2 ^ t)),
      ((gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
        gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs) : ℝ) : ℂ) •
        ket (inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2))
  have hS : S = ((c : ℝ) : ℂ) • partialProductState n t W T rZ (n + n) := by
    dsimp only [S]
    rw [← (prodSplitEquiv n t).sum_comp, partialProductState, Finset.smul_sum]
    refine Finset.sum_congr rfl fun X _ => ?_
    have hprod : ∏ k : Fin (n + n), ampK n t T rZ k.val (X k) =
        (gaussianWeight T
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.castAdd n i))).valMinAbs) *
         gaussianWeight rZ
            (toVecℤ fun i => (dyadicBitEquivZMod t (X (Fin.natAdd n i))).valMinAbs)) /
          c := by
      rw [Fin.prod_univ_add]
      have hblock (s : ℝ) (Y : Fin n → BitString t) :
          ∏ i : Fin n, gauss1DAmp (s ^ 2 / 2) t (Y i) =
            gaussianWeight s (toVecℤ fun i => (dyadicBitEquivZMod t (Y i)).valMinAbs) /
              Real.sqrt (gaussianRootMass (s ^ 2 / 2) t) ^ n := by
        simp only [gauss1DAmp_half_sq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, gaussianWeight_toVecℤ, valMinAbs_dyadicBitEquivZMod_sq ht]
      simp only [ampK, Fin.val_castAdd, Fin.isLt, ↓reduceIte, Fin.val_natAdd,
        show ∀ i : Fin n, ¬ (n + i.val < n) by omega, hblock]
      simp only [c, ZU, ZZ]
      ring
    rw [smul_smul, ← Complex.ofReal_mul, hprod, mul_div_cancel₀ _ hc.ne']
    simp only [prodSplitEquiv, Equiv.coe_fn_mk]
    rw [inputState_encodeVecModPow2_dyadicBitEquivZMod X]
  have hnormS : ‖S‖ = c := by
    rw [hS, norm_smul, norm_partialProductState ht T rZ hW, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  change partialProductState n t W T rZ (n + n) = NormedSpace.normalize S
  rw [NormedSpace.normalize, hnormS, hS, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]

/-- **Exact tensor-product factorization of `productGaussianInputState`**: for `t ≥ 1` and
`(n + n) * t ≤ W`, `productGaussianInputState n t W T rZ` equals the `2n`-fold product
superposition of `truncatedGaussianState t (T² / 2) t` (first `n` blocks) and
`truncatedGaussianState t (rZ² / 2) t` (next `n` blocks), mapped from big-endian offset-binary
coordinates to LSB-first two's complement via `dyadicBitEquivZMod t`. -/
theorem productGaussianInputState_eq_tensor {n t W : ℕ} (ht : 1 ≤ t) (hW : (n + n) * t ≤ W)
    (T rZ : ℝ) :
    productGaussianInputState n t W T rZ =
      ∑ X : Fin (n + n) → BitString t,
        (∏ k : Fin (n + n),
          (truncatedGaussianState t (if k.val < n then T ^ 2 / 2 else rZ ^ 2 / 2) t).ofLp
            (X k)) •
          ket (inputState W
            (encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.castAdd n i))) ++
             encodeVecModPow2 (fun i : Fin n => dyadicBitEquivZMod t (X (Fin.natAdd n i))))) := by
  rw [← partialProductState_end ht hW T rZ, partialProductState]
  refine Finset.sum_congr rfl fun X _ => ?_
  have hprod : ((∏ k : Fin (n + n), ampK n t T rZ k.val (X k) : ℝ) : ℂ) =
      ∏ k : Fin (n + n),
        (truncatedGaussianState t (if k.val < n then T ^ 2 / 2 else rZ ^ 2 / 2) t).ofLp
          (X k) := by
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [truncatedGaussianState_ofLp_self, ampK]
  rw [hprod, inputState_encodeVecModPow2_dyadicBitEquivZMod X]

/-- At `t = 0`, `ZMod 1` is trivial and `productGaussianInputState n 0 W T rZ = |0⟩`. -/
theorem productGaussianInputState_zero_depth (n W : ℕ) (T rZ : ℝ) :
    productGaussianInputState n 0 W T rZ = ket (inputState W []) := by
  have : Subsingleton (ZMod (2 ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have huniq : ∀ p : (Fin n → ZMod (2 ^ 0)) × (Fin n → ZMod (2 ^ 0)), p = (0, 0) := fun p => by
    ext i <;> exact Subsingleton.elim _ _
  have hnil : ∀ u : Fin n → ZMod (2 ^ 0), encodeVecModPow2 u = [] := fun u =>
    List.eq_nil_of_length_eq_zero (by simp)
  have hsum :
      (∑ p : (Fin n → ZMod (2 ^ 0)) × (Fin n → ZMod (2 ^ 0)),
        ((gaussianWeight T (toVecℤ fun i => (p.1 i).valMinAbs) *
          gaussianWeight rZ (toVecℤ fun i => (p.2 i).valMinAbs) : ℝ) : ℂ) •
          ket (inputState W (encodeVecModPow2 p.1 ++ encodeVecModPow2 p.2))) =
        ((gaussianWeight T (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) *
          gaussianWeight rZ (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) : ℝ) : ℂ) •
          ket (inputState W []) := by
    rw [Finset.sum_eq_single (0, 0)]
    · rw [hnil, List.nil_append]
      rfl
    · intro p _ hp
      exact absurd (huniq p) hp
    · intro hmem
      exact absurd (Finset.mem_univ (0, 0)) hmem
  have hpos : 0 < gaussianWeight T (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) *
      gaussianWeight rZ (toVecℤ fun _ : Fin n => ((0 : ZMod (2 ^ 0))).valMinAbs) :=
    mul_pos (gaussianWeight_pos _ _) (gaussianWeight_pos _ _)
  unfold productGaussianInputState
  rw [hsum, NormedSpace.normalize, norm_smul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    norm_ket, mul_one, ← Complex.coe_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]

/-! ### 3. Shared-ancilla product preparation circuit and telescoping bound -/

/-- Wire map from a 1-D `w`-qubit circuit (`0 .. t - 1` data, `t .. w - 1` ancillas) to block
`k` of a `(n + n) * t + (w - t)` register, reversing data wires `q ↦ k * t + (t - 1 - q)` and
sharing ancilla wires at `dataW + (q - t)`. -/
@[expose] def blockWireMap (t dataW k q : ℕ) : ℕ :=
  if q < t then k * t + (t - 1 - q) else dataW + (q - t)

/-- Shared-ancilla `2n`-fold discrete Gaussian state-preparation circuit from 1-D dyadic
circuits `gatesU` (width `T² / 2`) and `gatesZ` (width `rZ² / 2`). For `t ≥ 1`, block
`k < n + n` runs the 1-D circuit plus an MSB `NOT` gate relabelled via `blockWireMap`, reusing
the single shared ancilla block `(n + n) * t ..`; for `t = 0`, returns `[]`. -/
@[expose] def productGaussianPrepCodes (n t : ℕ) (gatesU gatesZ : List DyadicGateCode) :
    List DyadicGateCode :=
  if t = 0 then []
  else
    (List.range (n + n)).flatMap fun k =>
      ((if k < n then gatesU else gatesZ) ++ [DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩]).map
        (DyadicGateCode.relabel (blockWireMap t ((n + n) * t) k))

private def blockWireEmb (n : ℕ) {t w W : ℕ} (hW : (n + n) * t + (w - t) ≤ W)
    {k : ℕ} (hk : k < n + n) : Fin w ↪ Fin W where
  toFun q := ⟨blockWireMap t ((n + n) * t) k q.val, by
    have hkt := mul_add_le_mul (t := t) hk
    dsimp only [blockWireMap]
    split_ifs <;> omega⟩
  inj' q₁ q₂ h := by
    have hval := congrArg Fin.val h
    have hkt := mul_add_le_mul (t := t) hk
    dsimp only [blockWireMap] at hval
    split_ifs at hval <;> exact Fin.ext (by omega)

private theorem blockWireMap_div {t dataW k q : ℕ} :
    (q < t → blockWireMap t dataW k q / t = k) ∧
      (t ≤ q → dataW / t ≤ blockWireMap t dataW k q / t) :=
  ⟨fun hq => by
      rw [blockWireMap, ite_eq_left hq]
      exact (blockRev_div_mod hq).1,
    fun hq => by
      rw [blockWireMap, ite_eq_right (not_lt.mpr hq)]
      exact Nat.div_le_div_right (Nat.le_add_right _ _)⟩

private theorem blockWireEmb_not_lt {n t w W k : ℕ} (ht : 0 < t)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (i : Fin w) :
    ¬ (blockWireEmb n hW hk i : ℕ) / t < k := by
  change ¬ blockWireMap t ((n + n) * t) k i.val / t < k
  by_cases hi : i.val < t
  · rw [blockWireMap_div.1 hi]
    exact lt_irrefl k
  · have hd := (Nat.mul_div_cancel (n + n) ht).symm.trans_le
      (blockWireMap_div (dataW := (n + n) * t) (k := k).2 (not_lt.mp hi))
    omega

/-- Every gate in `productGaussianPrepCodes n t gatesU gatesZ` is well formed on any register of
width `W` satisfying `(n + n) * t + (w - t) ≤ W` when `1 ≤ t` (and on any width `W` when `t = 0`),
provided `gatesU` and `gatesZ` are well formed on `w`. -/
theorem wellFormed_productGaussianPrepCodes {n t w W : ℕ}
    (hW : 1 ≤ t → (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w) :
    ∀ g ∈ productGaussianPrepCodes n t gatesU gatesZ, g.WellFormed W := by
  intro g hg
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [productGaussianPrepCodes] at hg
  · have hW' := hW ht
    rw [productGaussianPrepCodes, ite_eq_right ht.ne'] at hg
    obtain ⟨k, hk, hmap⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hmap
    have hk' := List.mem_range.mp hk
    rcases List.mem_append.mp hg₀ with h | h
    · have hwf₀ : g₀.WellFormed w := by
        split_ifs at h <;> first | exact hgatesU g₀ h | exact hgatesZ g₀ h
      exact hwf₀.relabel (blockWireEmb n hW' hk') _ (fun _ => rfl)
    · obtain rfl := List.mem_singleton.mp h
      have hkt := mul_add_le_mul (t := t) hk'
      refine ⟨by simp, List.nodup_singleton _, ?_⟩
      simp only [List.map_nil, List.mem_singleton, forall_eq, blockWireMap, ht, ↓reduceIte]
      omega

/-- `productGaussianPrepCodes` is computable in polynomial time whenever its dimension, bit width,
and 1-D circuit families are polynomial-time computable. -/
@[fun_prop]
theorem computableInPolyTime_productGaussianPrepCodes {γ : Type} {enc : γ ↪ List Bool}
    {n t : γ → ℕ} {gatesU gatesZ : γ → List DyadicGateCode}
    (hn : ComputableInPolyTime n enc encUnary) (ht : ComputableInPolyTime t enc encUnary)
    (hU : ComputableInPolyTime gatesU enc (encList encDyadicGateCode))
    (hZ : ComputableInPolyTime gatesZ enc (encList encDyadicGateCode)) :
    ComputableInPolyTime (fun x => productGaussianPrepCodes (n x) (t x) (gatesU x) (gatesZ x))
      enc (encList encDyadicGateCode) := by
  have hmap : ComputableInPolyTime
      (fun p : ((γ × ℕ) × DyadicGateCode) × ℕ =>
        blockWireMap (t p.1.1.1) ((n p.1.1.1 + n p.1.1.1) * t p.1.1.1) p.1.1.2 p.2)
      (encProd (encProd (encProd enc encUnary) encDyadicGateCode) encUnary) encUnary := by
    polytime [blockWireMap]
  have hgs : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (if p.2 < n p.1 then gatesU p.1 else gatesZ p.1) ++ [.base ⟨false, ⟨false, 0, []⟩⟩])
      (encProd enc encUnary) (encList encDyadicGateCode) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : γ × ℕ =>
        ((if p.2 < n p.1 then gatesU p.1 else gatesZ p.1) ++
          [DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩]).map
          (DyadicGateCode.relabel (blockWireMap (t p.1) ((n p.1 + n p.1) * t p.1) p.2)))
      (encProd enc encUnary) (encList encDyadicGateCode) :=
    ComputableInPolyTime.mapWithInput hgs
      (DyadicGateCode.computableInPolyTime_relabel hmap (by fun_prop))
  have hflat : ComputableInPolyTime
      (fun x => (List.range (n x + n x)).flatMap fun k =>
        ((if k < n x then gatesU x else gatesZ x) ++
          [DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩]).map
          (DyadicGateCode.relabel (blockWireMap (t x) ((n x + n x) * t x) k)))
      enc (encList encDyadicGateCode) :=
    ComputableInPolyTime.flatMapWithInput (by polytime) hstep
  polytime [productGaussianPrepCodes]

private theorem norm_sum_smul_embedState {ι : Type*} [Fintype ι] {w W : ℕ} (e : Fin w ↪ Fin W)
    (c : ι → ℂ) (pad : ι → (Fin W → Bool))
    (hdisj : ∀ p p', AgreeOff e (pad p) (pad p') → p = p') (δ : Qubits w) :
    ‖∑ p : ι, c p • embedState e (pad p) δ‖ = √(∑ p : ι, ‖c p‖ ^ 2) * ‖δ‖ := by
  have h := measureProb_sum_embedState e pad hdisj c (fun _ => δ) Finset.univ
  simp only [measureProb_univ, LinearIsometry.norm_map, ← Finset.sum_mul] at h
  have hsq := congrArg Real.sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsq

private theorem eval_not0_ket {w t : ℕ} (ht : 1 ≤ t) (hw : t ≤ w) (x : BitString t) :
    Circuit.eval (Circuit.ofDyadicCodes w [.base ⟨false, ⟨false, 0, []⟩⟩])
        (ket (inputState w (List.ofFn x))) =
      ket (inputState w (List.ofFn (flipMSB t x))) := by
  have h0w : 0 < w := lt_of_lt_of_le ht hw
  have hcls : GateCode.IsClassical w [⟨false, 0, []⟩] :=
    GateCode.IsClassical.cons.mpr
      ⟨⟨rfl, by simp, List.nodup_singleton 0, by simp [h0w]⟩, fun _ h => by simp at h⟩
  rw [show ([DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩] : List DyadicGateCode) =
      ([⟨false, 0, []⟩] : List GateCode).map (fun g => DyadicGateCode.base ⟨false, g⟩) from rfl,
    Circuit.ofDyadicCodes_map_gateCode, Circuit.eval_ofCodes_ket hcls]
  refine congrArg ket (funext fun j => ?_)
  simp only [GateCode.classicalRun_cons, GateCode.classicalRun_nil, GateCode.classicalStep,
    h0w, ↓reduceDIte, List.all_nil, Bool.xor_true, Function.update_apply, inputState, Fin.ext_iff]
  split_ifs with h0 <;> simp_all [flipMSB, show 0 < t from ht]

private theorem embedState_zero_partial {n t w W k : ℕ} (ht : 1 ≤ t)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (P : Fin k → BitString t) :
    ket (prodMSBFlippedBits W k P) =
      embedState (blockWireEmb n hW hk) (prodMSBFlippedBits W k P) (ket (inputState w [])) := by
  refine congrArg ket (funext fun q => ?_) |>.trans (embedState_ket ..).symm
  by_cases hq : ∃ i, blockWireEmb n hW hk i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb, prodMSBFlippedBits,
      dite_eq_right fun ⟨_, h⟩ => blockWireEmb_not_lt ht hW hk i h]
    rfl
  · exact (glue_of_not _ _ _ (forall_not_of_not_exists hq)).symm

private theorem glue_snoc_partial {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (P : Fin k → BitString t)
    (x : BitString t) :
    glue (blockWireEmb n hW hk) (inputState w (List.ofFn (flipMSB t x)))
        (prodMSBFlippedBits W k P) =
      prodMSBFlippedBits W (k + 1) (Fin.snoc P x) := by
  funext q
  by_cases hq : ∃ i, blockWireEmb n hW hk i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [glue_apply_emb, inputState, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hi : i.val < t
    · rw [dite_eq_left hi, Option.getD_some, prodMSBFlippedBits_at _ (Fin.last k) ⟨i.val, hi⟩ _
        (by simp [blockWireEmb, blockWireMap, hi]), Fin.snoc_last]
    · have hge := (Nat.mul_div_cancel (n + n) ht).symm.trans_le
        (blockWireMap_div (dataW := (n + n) * t) (k := k).2 (not_lt.mp hi))
      rw [dite_eq_right hi, Option.getD_none, prodMSBFlippedBits,
        dite_eq_right fun ⟨_, h⟩ => not_lt.mpr ((Nat.succ_le_of_lt hk).trans hge) h]
  · rw [glue_of_not _ _ _ (forall_not_of_not_exists hq)]
    have hmod := Nat.mod_lt q.val ht
    have hnotk : q.val / t ≠ k := fun hd => hq ⟨⟨t - 1 - q.val % t, by omega⟩, Fin.ext <| by
      simp only [blockWireEmb, Function.Embedding.coeFn_mk, blockWireMap,
        show t - 1 - q.val % t < t by omega, ↓reduceIte, ← hd]
      have := Nat.div_add_mod' q.val t
      omega⟩
    dsimp only [prodMSBFlippedBits]
    by_cases h1 : q.val / t < k
    · rw [dite_eq_left ⟨ht, h1⟩, dite_eq_left ⟨ht, Nat.lt_succ_of_lt h1⟩,
        show (⟨q.val / t, Nat.lt_succ_of_lt h1⟩ : Fin (k + 1)) = Fin.castSucc ⟨q.val / t, h1⟩ from
          rfl, Fin.snoc_castSucc]
    · rw [dite_eq_right fun h => h1 h.2, dite_eq_right fun h => h1 (by omega)]

private theorem prodMSBFlippedBits_disjointOff {n t w W k : ℕ} (ht : 1 ≤ t)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) {P₁ P₂ : Fin k → BitString t}
    (hagree : AgreeOff (blockWireEmb n hW hk)
      (prodMSBFlippedBits W k P₁) (prodMSBFlippedBits W k P₂)) : P₁ = P₂ := by
  funext j
  refine flipMSB_injective t (funext fun r => ?_)
  have h1 := mul_add_le_mul (t := t) j.isLt
  have h2 := Nat.mul_le_mul_right t hk.le
  let q : Fin W := ⟨j.val * t + (t - 1 - r.val), by omega⟩
  have hq := hagree q fun i hi => blockWireEmb_not_lt ht hW hk i <| by
    rw [hi, (blockRev_div_mod r.isLt).1]
    exact j.isLt
  simpa only [prodMSBFlippedBits_at _ j r q rfl] using hq

private theorem step_productGaussianPrep_le {n t w W k : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) (hk : k < n + n) (gs : List DyadicGateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed w) (T rZ ε : ℝ)
    (herr : ‖(Circuit.ofDyadicCodes w gs).run (inputState w []) -
        truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t‖ ≤ ε) :
    ‖(Circuit.ofDyadicCodes W
        ((gs ++ [DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩]).map
          (DyadicGateCode.relabel (blockWireMap t ((n + n) * t) k)))).eval
        (partialProductState n t W T rZ k) -
        partialProductState n t W T rZ (k + 1)‖ ≤ ε := by
  let e := blockWireEmb n hW hk
  let not0 : DyadicGateCode := .base ⟨false, ⟨false, 0, []⟩⟩
  let c : (Fin k → BitString t) → ℂ := fun P => ((∏ j : Fin k, ampK n t T rZ j.val (P j) : ℝ) : ℂ)
  have hmap := Circuit.ofDyadicCodes_map_relabel e (blockWireMap t ((n + n) * t) k) (fun _ => rfl)
    (gs := gs ++ [not0]) fun g hg => (List.mem_append.mp hg).elim (hgs g) fun h =>
      List.mem_singleton.mp h ▸ ⟨by simp, List.nodup_singleton 0, by simp; omega⟩
  have hlhs : (Circuit.ofDyadicCodes W
      ((gs ++ [not0]).map (DyadicGateCode.relabel (blockWireMap t ((n + n) * t) k)))).eval
      (partialProductState n t W T rZ k) =
      ∑ P, c P • embedState e (prodMSBFlippedBits W k P)
        ((Circuit.ofDyadicCodes w [not0]).eval ((Circuit.ofDyadicCodes w gs).run
          (inputState w []))) := by
    rw [hmap, partialProductState, map_sum]
    exact Finset.sum_congr rfl fun P _ => by
      rw [map_smul, embedState_zero_partial ht hW hk P, Circuit.eval_mapWires_embedState,
        Circuit.ofDyadicCodes_append, Circuit.eval_append]
      rfl
  have hrhs : partialProductState n t W T rZ (k + 1) =
      ∑ P, c P • embedState e (prodMSBFlippedBits W k P)
        ((Circuit.ofDyadicCodes w [not0]).eval
          (truncatedGaussianState w (if k < n then T ^ 2 / 2 else rZ ^ 2 / 2) t)) := by
    rw [partialProductState, ← (Fin.snocEquiv (fun _ : Fin (k + 1) => BitString t)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [truncatedGaussianState, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fin.snocEquiv_apply, map_smul, map_smul, smul_smul, ← Complex.ofReal_mul,
      eval_not0_ket ht hw x, embedState_ket, glue_snoc_partial ht hw hW hk P x,
      Fin.prod_univ_castSucc]
    simp [ampK, gauss1DAmp]
  rw [hlhs, hrhs, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub, ← map_sub]
  rwa [norm_sum_smul_embedState e _ _ (fun _ _ => prodMSBFlippedBits_disjointOff ht hW hk),
    sum_norm_sq_partialAmp ht T rZ k, Real.sqrt_one, one_mul, Circuit.norm_eval]

private theorem prefix_productGaussianPrep_le {n t w W : ℕ} (ht : 1 ≤ t) (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w)
    {T rZ εU εZ : ℝ}
    (hU : ‖(Circuit.ofDyadicCodes w gatesU).run (inputState w []) -
        truncatedGaussianState w (T ^ 2 / 2) t‖ ≤ εU)
    (hZ : ‖(Circuit.ofDyadicCodes w gatesZ).run (inputState w []) -
        truncatedGaussianState w (rZ ^ 2 / 2) t‖ ≤ εZ)
    (m : ℕ) (hm : m ≤ n + n) :
    let stepFn := fun k =>
      ((if k < n then gatesU else gatesZ) ++ [DyadicGateCode.base ⟨false, ⟨false, 0, []⟩⟩]).map
        (DyadicGateCode.relabel (blockWireMap t ((n + n) * t) k))
    ‖(Circuit.ofDyadicCodes W ((List.range m).flatMap stepFn)).run (inputState W []) -
        partialProductState n t W T rZ m‖ ≤ ∑ k ∈ Finset.range m, if k < n then εU else εZ := by
  intro stepFn
  induction m with
  | zero => simp [Circuit.run, Circuit.ofDyadicCodes, partialProductState_zero]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Finset.sum_range_succ,
      Circuit.ofDyadicCodes_append, Circuit.run, Circuit.eval_append]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ((Circuit.ofDyadicCodes W (stepFn m)).eval
        ((Circuit.ofDyadicCodes W ((List.range m).flatMap stepFn)).run (inputState W [])))
      ((Circuit.ofDyadicCodes W (stepFn m)).eval (partialProductState n t W T rZ m))
      (partialProductState n t W T rZ (m + 1))
    rw [← map_sub, Circuit.norm_eval] at htri
    exact htri.trans <| add_le_add (ih (Nat.le_of_succ_le hm)) <|
      step_productGaussianPrep_le ht hw hW hm (if m < n then gatesU else gatesZ)
        (fun g hg => by split_ifs at hg <;> first | exact hgatesU g hg | exact hgatesZ g hg)
        T rZ (if m < n then εU else εZ) (by split_ifs <;> assumption)

/-- **Shared-ancilla `L²` preparation error bound (`≤ n * εU + n * εZ`)**: running
`productGaussianPrepCodes n t gatesU gatesZ` on `|0⟩` of width `W ≥ (n + n) * t + (w - t)`
approximates `productGaussianInputState n t W T rZ` within `n * εU + n * εZ` via unitary
telescoping across the `n + n` sequential blocks sharing one ancilla register (including `t = 0`,
where the circuit is empty). -/
theorem norm_productGaussianPrep_sub_le {n t w W : ℕ} (hw : t ≤ w)
    (hW : (n + n) * t + (w - t) ≤ W) {gatesU gatesZ : List DyadicGateCode}
    (hgatesU : ∀ g ∈ gatesU, g.WellFormed w) (hgatesZ : ∀ g ∈ gatesZ, g.WellFormed w)
    {T rZ εU εZ : ℝ}
    (hU : ‖(Circuit.ofDyadicCodes w gatesU).run (inputState w []) -
        truncatedGaussianState w (T ^ 2 / 2) t‖ ≤ εU)
    (hZ : ‖(Circuit.ofDyadicCodes w gatesZ).run (inputState w []) -
        truncatedGaussianState w (rZ ^ 2 / 2) t‖ ≤ εZ) :
    ‖(Circuit.ofDyadicCodes W (productGaussianPrepCodes n t gatesU gatesZ)).run (inputState W []) -
        productGaussianInputState n t W T rZ‖ ≤ (n : ℝ) * εU + (n : ℝ) * εZ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [productGaussianPrepCodes, ↓reduceIte, Circuit.ofDyadicCodes, List.filterMap_nil,
      Circuit.run, Circuit.eval_nil, productGaussianInputState_zero_depth, sub_self, norm_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hU))
      (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans hZ))
  · have hW' : (n + n) * t ≤ W := le_trans (Nat.le_add_right _ _) hW
    have hfin := prefix_productGaussianPrep_le ht hw hW hgatesU hgatesZ hU hZ (n + n) le_rfl
    have hsum : (∑ k ∈ Finset.range (n + n), if k < n then εU else εZ) =
        (n : ℝ) * εU + (n : ℝ) * εZ := by
      rw [Finset.sum_range_add,
        Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk),
        Finset.sum_congr rfl fun k _ => ite_eq_right (by omega : ¬ n + k < n)]
      simp
    rwa [productGaussianPrepCodes, ite_eq_right ht.ne', ← partialProductState_end ht hW' T rZ,
      ← hsum]

/-! ### 4. Uniform polynomial-time `2n`-fold discrete Gaussian preparation family -/

/-- Classical parameter record for `2n`-fold discrete Gaussian quantum state preparation:
unary lattice dimension `dim`, unary per-coordinate bit width `depth`, binary squared Gaussian
widths `sSqU = T² / 2` and `sSqZ = rZ² / 2`, unary tail cutoff `tail`, unary angle precision
`prec`, and unary quadrature budget `quadPoints`. -/
structure ProductGaussianPrepInstance where
  /-- Lattice dimension `n` (prepares `n + n` independent 1-D registers). -/
  dim : ℕ
  /-- Per-coordinate bit width `t` (binary-tree depth). -/
  depth : ℕ
  /-- Rational squared Gaussian width `T² / 2` for the `n` `u`-coordinates (binary). -/
  sSqU : ℚ
  /-- Rational squared Gaussian width `rZ² / 2` for the `n` `z`-coordinates (binary). -/
  sSqZ : ℚ
  /-- Unary tail-cutoff multiplier. -/
  tail : ℕ
  /-- Unary angle precision (`prec + 1` bits). -/
  prec : ℕ
  /-- Unary composite-midpoint quadrature budget. -/
  quadPoints : ℕ
  deriving @[expose] DecidableEq, Repr

/-- Framing encoding of `ProductGaussianPrepInstance`: unary `dim`, `depth`, `tail`, `prec`,
`quadPoints`; binary `sSqU`, `sSqZ`. -/
enc_structure encProductGaussianPrepInstance : ProductGaussianPrepInstance where
  dim : encUnary,
  depth : encUnary,
  sSqU : encRat,
  sSqZ : encRat,
  tail : encUnary,
  prec : encUnary,
  quadPoints : encUnary

/-- First-coordinate (`u`) 1-D `GaussianStatePrepInstance` projection. -/
@[expose] def ProductGaussianPrepInstance.instU (inst : ProductGaussianPrepInstance) :
    GaussianStatePrepInstance :=
  ⟨inst.sSqU, inst.tail, inst.prec, inst.quadPoints, inst.depth⟩

/-- Second-coordinate (`z`) 1-D `GaussianStatePrepInstance` projection. -/
@[expose] def ProductGaussianPrepInstance.instZ (inst : ProductGaussianPrepInstance) :
    GaussianStatePrepInstance :=
  ⟨inst.sSqZ, inst.tail, inst.prec, inst.quadPoints, inst.depth⟩

private theorem norm_run_pad {w₀ w t : ℕ} (ht : t ≤ w₀) (hw : w₀ ≤ w)
    {gs : List DyadicGateCode} (hgs : ∀ g ∈ gs, g.WellFormed w₀) (sSq : ℝ) :
    ‖(Circuit.ofDyadicCodes w gs).run (inputState w []) - truncatedGaussianState w sSq t‖ =
      ‖(Circuit.ofDyadicCodes w₀ gs).run (inputState w₀ []) -
        truncatedGaussianState w₀ sSq t‖ := by
  have h0 : 0 + w₀ ≤ w := by omega
  let e := blockEmb 0 h0
  have hmap : Circuit.ofDyadicCodes w gs = (Circuit.ofDyadicCodes w₀ gs).mapWires e := by
    have hm := Circuit.ofDyadicCodes_map_shift h0 hgs
    rwa [show DyadicGateCode.shift 0 = id from funext DyadicGateCode.shift_zero, List.map_id] at hm
  have hemb {l : List Bool} (hl : l.length ≤ w₀) :
      ket (inputState w l) = embedState e (inputState w []) (ket (inputState w₀ l)) := by
    rw [embedState_ket, glue_blockEmb_inputState h0 [] rfl, List.nil_append, ofFn_inputState hl,
      inputState_append_replicate_false]
  have hτ : truncatedGaussianState w sSq t =
      embedState e (inputState w []) (truncatedGaussianState w₀ sSq t) := by
    rw [truncatedGaussianState, truncatedGaussianState, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, ← hemb (by simp [ht])]
  rw [Circuit.run, hmap, hemb (by simp), hτ, Circuit.eval_mapWires_embedState, ← map_sub,
    LinearIsometry.norm_map]
  rfl

/-- Intermediate step toward `#1213` (`ROADMAP.md` line 45, Regev's quantum worst-case to
average-case LWE reduction, after `[Regev2009]`): uniform polynomial-time `2n`-fold discrete
Gaussian quantum state-preparation family over `DyadicGateCode`.

Matches the `(wPrep, prep)` interface of `Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep`
verbatim, preparing `productGaussianInputState inst.dim inst.depth (width inst) T rZ` within
`inst.dim * gaussianStatePrepError inst.instU + inst.dim * gaussianStatePrepError inst.instZ`
whenever `(inst.sSqU : ℝ) = T² / 2`, `(inst.sSqZ : ℝ) = rZ² / 2`, and both 1-D instances satisfy
`1 ≤ sSq`, `1 ≤ tail`, `1 ≤ quadPoints`. -/
theorem exists_productGaussianPrepFamily :
    ∃ (width : ProductGaussianPrepInstance → ℕ)
      (gates : ProductGaussianPrepInstance → List DyadicGateCode)
      (polyWidth polyGates : Polynomial ℕ),
      ComputableInPolyTime width encProductGaussianPrepInstance encUnary ∧
      ComputableInPolyTime gates encProductGaussianPrepInstance (encList encDyadicGateCode) ∧
      (∀ inst, (inst.dim + inst.dim) * inst.depth ≤ width inst) ∧
      (∀ inst, width inst ≤ polyWidth.eval (encProductGaussianPrepInstance inst).length) ∧
      (∀ inst, (gates inst).length ≤ polyGates.eval (encProductGaussianPrepInstance inst).length) ∧
      (∀ inst, ∀ g ∈ gates inst, g.WellFormed (width inst)) ∧
      (∀ inst (T rZ : ℝ),
        (inst.sSqU : ℝ) = T ^ 2 / 2 → (inst.sSqZ : ℝ) = rZ ^ 2 / 2 →
        1 ≤ inst.sSqU → 1 ≤ inst.sSqZ → 1 ≤ inst.tail → 1 ≤ inst.quadPoints →
        ‖(Circuit.ofDyadicCodes (width inst) (gates inst)).run (inputState (width inst) []) -
            productGaussianInputState inst.dim inst.depth (width inst) T rZ‖ ≤
          (inst.dim : ℝ) * gaussianStatePrepError inst.instU +
            (inst.dim : ℝ) * gaussianStatePrepError inst.instZ) := by
  obtain ⟨w₁, C₁, _, _, hw₁, hC₁, hdep₁, _, _, hwf₁, hacc₁⟩ := exists_gaussianStatePrepFamily
  let wShared : ProductGaussianPrepInstance → ℕ := fun inst =>
    max (w₁ inst.instU) (w₁ inst.instZ)
  let width : ProductGaussianPrepInstance → ℕ := fun inst =>
    (inst.dim + inst.dim) * inst.depth + (wShared inst - inst.depth)
  let gates : ProductGaussianPrepInstance → List DyadicGateCode := fun inst =>
    productGaussianPrepCodes inst.dim inst.depth (C₁ inst.instU) (C₁ inst.instZ)
  have hU_pt : ComputableInPolyTime ProductGaussianPrepInstance.instU
      encProductGaussianPrepInstance encGaussianStatePrepInstance := by
    polytime [ProductGaussianPrepInstance.instU]
  have hZ_pt : ComputableInPolyTime ProductGaussianPrepInstance.instZ
      encProductGaussianPrepInstance encGaussianStatePrepInstance := by
    polytime [ProductGaussianPrepInstance.instZ]
  have hwShared_pt : ComputableInPolyTime wShared encProductGaussianPrepInstance encUnary :=
    ComputableInPolyTime.unary_max' (hw₁.comp hU_pt) (hw₁.comp hZ_pt)
  have hwidth_pt : ComputableInPolyTime width encProductGaussianPrepInstance encUnary := by
    polytime [width]
  have hgates_pt : ComputableInPolyTime gates encProductGaussianPrepInstance
      (encList encDyadicGateCode) :=
    computableInPolyTime_productGaussianPrepCodes (by polytime) (by polytime)
      (hC₁.comp hU_pt) (hC₁.comp hZ_pt)
  obtain ⟨polyWidth, hpolyWidth⟩ := (ComputableInPolyTime.polyBounded hwidth_pt).exists_polynomial
  obtain ⟨polyGates, hpolyGates⟩ := (ComputableInPolyTime.polyBounded
    ((ComputableInPolyTime.length_list encDyadicGateCode).comp hgates_pt)).exists_polynomial
  have hdw (inst : ProductGaussianPrepInstance) : inst.depth ≤ wShared inst :=
    (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instU)).trans (le_max_left _ _)
  have hwU_le (inst : ProductGaussianPrepInstance) : w₁ inst.instU ≤ wShared inst :=
    le_max_left _ _
  have hwZ_le (inst : ProductGaussianPrepInstance) : w₁ inst.instZ ≤ wShared inst :=
    le_max_right _ _
  refine ⟨width, gates, polyWidth, polyGates, hwidth_pt, hgates_pt,
    fun _ => Nat.le_add_right _ _, hpolyWidth, hpolyGates, fun inst => ?_,
    fun inst T rZ hT hrZ hsU hsZ htail hquad => ?_⟩
  · exact wellFormed_productGaussianPrepCodes (fun _ => le_rfl)
      (fun g hg => (hwf₁ inst.instU g hg).mono (hwU_le inst))
      (fun g hg => (hwf₁ inst.instZ g hg).mono (hwZ_le inst))
  · rcases Nat.eq_zero_or_pos inst.depth with hd0 | hdpos
    · have hnil : gates inst = [] := by simp [gates, productGaussianPrepCodes, hd0]
      rw [hnil, Circuit.ofDyadicCodes, List.filterMap_nil, Circuit.run, Circuit.eval_nil,
        hd0, productGaussianInputState_zero_depth, sub_self, norm_zero]
      exact add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
    · have hU_pad := (norm_run_pad (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instU))
          (hwU_le inst) (hwf₁ inst.instU) (T ^ 2 / 2)).trans_le
          (hT ▸ hacc₁ inst.instU hsU htail hquad hdpos)
      have hZ_pad := (norm_run_pad (le_trans (Nat.le_add_right _ _) (hdep₁ inst.instZ))
          (hwZ_le inst) (hwf₁ inst.instZ) (rZ ^ 2 / 2)).trans_le
          (hrZ ▸ hacc₁ inst.instZ hsZ htail hquad hdpos)
      exact norm_productGaussianPrep_sub_le (hdw inst) le_rfl
        (fun g hg => (hwf₁ inst.instU g hg).mono (hwU_le inst))
        (fun g hg => (hwf₁ inst.instZ g hg).mono (hwZ_le inst))
        hU_pad hZ_pad

end Cslib.Quantum

end

/-! ### 5. Concrete witnesses and end-to-end Regev primal-step check -/

section Witnesses

open _root_.Matrix Cslib Cslib.Quantum Cslib.Crypto Cslib.Crypto.SIS.MR07 Cslib.Probability
open Turing.MultiTapeTM ProbabilityTheory
open LinearMap.BilinForm (dualSubmodule)
open ZLattice
open scoped Matrix.Norms.L2Operator Real

private example :
    let x : BitString 2 := ![false, false]
    dyadicInt 2 x = -2 ∧
      dyadicBitEquivZMod 2 x = (2 : ZMod 4) ∧
      ((dyadicBitEquivZMod 2 x).valMinAbs : ℝ) ^ 2 = (dyadicInt 2 x : ℝ) ^ 2 ∧
      gaussianWeight 5 (toVecℤ fun _ : Fin 1 => (dyadicBitEquivZMod 2 x).valMinAbs) =
        Real.exp (-Real.pi * (dyadicInt 2 x : ℝ) ^ 2 / 5 ^ 2) := by
  refine ⟨by decide, by rw [dyadicBitEquivZMod_apply]; decide,
    valMinAbs_dyadicBitEquivZMod_sq (by decide) _, ?_⟩
  rw [gaussianWeight, ← norm_sq_toVecℤ]
  simp only [Fin.sum_univ_one, valMinAbs_dyadicBitEquivZMod_sq (by decide : 1 ≤ 2)]

private example :
    let wU : List DyadicGateCode := [.rotY 0 1 2]
    let wZ : List DyadicGateCode := [.rotY 0 1 2]
    productGaussianPrepCodes 0 3 wU wZ = [] ∧
      productGaussianPrepCodes 2 0 wU wZ = [] := by
  decide

private theorem mat1_norm_le_one :
    let B₀ : Matrix (Fin 1) (Fin 1) ℤ := !![1]
    ‖matR B₀‖ ≤ 1 ∧ ‖(matR B₀)⁻¹‖ ≤ 1 ∧ (1 : ℝ) ≤ minimum (intLattice B₀) := by
  intro B₀
  have h1 : matR B₀ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B₀, matR]
  have hfrob : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_le_frobenius_norm _).trans ?_
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sqrt_le_left zero_le_one]
    norm_num [Fin.sum_univ_one]
  have hne : intLattice B₀ ≠ ⊥ := by
    refine (Submodule.ne_bot_iff _).mpr ⟨toVecℤ ![1], ?_, fun h0 => ?_⟩
    · refine (mem_intLattice_iff B₀ _).mpr ⟨![1], PiLp.ext fun i => ?_⟩
      fin_cases i
      simp [B₀]
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
      simp at this
  have hinv1 : ‖(matR B₀)⁻¹‖ ≤ 1 := by
    rw [h1, inv_one]
    exact hfrob
  refine ⟨h1 ▸ hfrob, hinv1, (le_minimum_iff hne).mpr fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := (mem_intLattice_iff B₀ v).mp hv
  have hBc : (B₀ *ᵥ c) 0 = c 0 := by simp [B₀, Matrix.mulVec, dotProduct]
  have hc0 : c 0 ≠ 0 := by
    intro h
    apply hv0
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [hBc, h]
  have h1c : (1 : ℝ) ≤ |(c 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
  have hle : |((B₀ *ᵥ c) 0 : ℝ)| ≤ ‖toVecℤ (B₀ *ᵥ c)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ (B₀ *ᵥ c)) 0
  exact h1c.trans (by simpa [hBc] using hle)

private theorem round1_bdd_isSolution {M t : ℕ} (hM : 0 < M) {Ru d : ℝ} (hd : 2 * d < 1)
    (hnoWrap : 2 * (M : ℝ) * (‖matR !![(1 : ℤ)]‖ * Ru + d) < ((2 ^ t : ℕ) : ℝ))
    (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ Ru) (hz : ‖toVecℤ z‖ ≤ (M : ℝ) * d) :
    BDD.IsSolution (intLattice !![(1 : ℤ)]) d
      (qftGridTarget M (2 ^ t) (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z))
      (toVecℤ fun i : Fin 1 =>
        ([1 * round ((qftGridTargetList M (2 ^ t)
          (affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z)).getD 0 0 / (1 : ℚ))]).getD i.val 0) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  obtain ⟨hval, hsol⟩ := bdd_isSolution_affineLatticeShift !![(1 : ℤ)] hM hnoWrap hu hz
  set y := affineLatticeShift !![(1 : ℤ)] M (2 ^ t) u z
  have hz_le : |(z 0 : ℝ)| ≤ ‖toVecℤ z‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (toVecℤ z) 0
  have hz0 : |(z 0 : ℝ)| ≤ (M : ℝ) * d := hz_le.trans hz
  have hq : (((qftGridTargetList M (2 ^ t) y).getD 0 0 / (1 : ℚ) : ℚ) : ℝ) - (u 0 : ℝ) =
      (z 0 : ℝ) / (M : ℝ) := by
    have hy0 : (y 0).valMinAbs = (M : ℤ) * u 0 + z 0 := by
      simpa [Matrix.mulVec, dotProduct] using hval 0
    simp only [qftGridTargetList, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      Nat.zero_lt_one, ↓reduceDIte, Option.getD_some, Fin.zero_eta, hy0, div_one]
    push_cast
    field_simp [hMR.ne']
    ring
  have hrnd : round ((qftGridTargetList M (2 ^ t) y).getD 0 0 / (1 : ℚ)) = u 0 := by
    rw [← Int.map_round (Rat.castHom ℝ) Rat.cast_strictMono, Rat.coe_castHom, round_eq_iff,
      Set.mem_Ico]
    have habs : |(z 0 : ℝ) / (M : ℝ)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hMR, div_lt_iff₀ hMR]
      nlinarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hq ▸ habs)
    exact ⟨by linarith, by linarith⟩
  have hvec : (toVecℤ fun i : Fin 1 => ([1 * u 0]).getD i.val 0) = toVecℤ (!![(1 : ℤ)] *ᵥ u) := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [Matrix.mulVec, dotProduct]
  rwa [hrnd, hvec]

private theorem gaussPrepErr_depth21_lt (sSq : ℚ) :
    gaussianStatePrepError ⟨sSq, 4, 30, 10 ^ 10, 21⟩ < 1 / 20 := by
  have hexp : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ 1 / 10 ^ 9 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have hge : (10 ^ 9 : ℝ) ≤ Real.exp 36 := by
      calc (10 ^ 9 : ℝ) ≤ (20 : ℝ) ^ 9 := by norm_num
        _ ≤ Real.exp 4 ^ 9 := pow_le_pow_left₀ (by norm_num) (by linarith) 9
        _ = Real.exp 36 := by
          rw [← Real.exp_natCast_mul]
          norm_num
    have hle : Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) ≤ Real.exp (-36) :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_gt_three])
    rw [one_div]
    exact hle.trans (Real.exp_neg 36 ▸ inv_anti₀ (by positivity) hge)
  refine (gaussianStatePrepError_le _).trans_lt ?_
  have hsqrt_lt : Real.sqrt (
      4 / (2 : ℝ) ^ (2 * 30) + 136 * Real.exp (-3 * Real.pi * (4 : ℝ) ^ 2 / 4) +
      80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ)) < 1 / 1040 := by
    refine (Real.sqrt_lt' (by norm_num)).mpr ?_
    have hnum : (4 : ℝ) / (2 : ℝ) ^ (2 * 30) + 136 * (1 / 10 ^ 9) +
        80 * ((4 : ℝ) + 2) / (2 : ℝ) ^ 30 + 320 * ((4 : ℝ) + 2) / (10 ^ 10 : ℝ) <
        (1 / 1040 : ℝ) ^ 2 := by norm_num
    linarith
  cast_linarith

private theorem stepBound1D_lt_tenth_witness (B : Matrix (Fin 1) (Fin 1) ℤ)
    (hB : ‖matR B‖ ≤ 1) (hinv : ‖(matR B)⁻¹‖ ≤ 1) :
    2 * qftTruncationExpBound B 64 (2 ^ 21) 2000 (1 / 8) 4000 (1 / 4) +
      qftDualSamplingExpBound B 64 (2 ^ 21) 2000 (1 / 8) 16 (1 / 1000) < 1 / 10 := by
  have hmx : max (1 / 8 : ℝ) (2000 * 1) = 2000 * 1 := by norm_num
  obtain ⟨htr, hds'⟩ := qftExpBounds_le_of_margin B (M := 64) (Q := 2 ^ 21) (T := 2000)
    (s := 1 / 8) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (bMax := 1) (invMax := 1)
    le_rfl hB hinv (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by
      rw [hmx]
      norm_num)
  have hsq : √((4 * (2 : ℝ) ^ 1 + 4 * (4 : ℝ) ^ 1) * (1 / 2 : ℝ) ^ 18) < 1 / 80 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlip : (1 / 8 : ℝ) ^ 2 * (2 * 16 * (1 * (1 / 1000 : ℝ)) + (1 * (1 / 1000 : ℝ)) ^ 2) ≤
      1 / 200 := by norm_num
  linarith only [htr, hds', hsq, hlip]

private theorem witness_prepAcc_one
    (wPrep₀ : ProductGaussianPrepInstance → ℕ)
    (prep₀ : ProductGaussianPrepInstance → List DyadicGateCode)
    (hprepSize₀ : ∀ inst, (inst.dim + inst.dim) * inst.depth ≤ wPrep₀ inst)
    (hprepAcc₀ : ∀ (inst : ProductGaussianPrepInstance) (T rZ : ℝ),
      (inst.sSqU : ℝ) = T ^ 2 / 2 → (inst.sSqZ : ℝ) = rZ ^ 2 / 2 →
      1 ≤ inst.sSqU → 1 ≤ inst.sSqZ → 1 ≤ inst.tail → 1 ≤ inst.quadPoints →
      ‖(Circuit.ofDyadicCodes (wPrep₀ inst) (prep₀ inst)).run (inputState (wPrep₀ inst) []) -
          productGaussianInputState inst.dim inst.depth (wPrep₀ inst) T rZ‖ ≤
        (inst.dim : ℝ) * gaussianStatePrepError inst.instU +
          (inst.dim : ℝ) * gaussianStatePrepError inst.instZ) :
    let p₀ : ProductGaussianPrepInstance := ⟨1, 21, 2000000, 32, 4, 30, 10 ^ 10⟩
    (1 + 1) * 21 ≤ wPrep₀ p₀ ∧
      ‖(Circuit.ofDyadicCodes (wPrep₀ p₀) (prep₀ p₀)).run (inputState (wPrep₀ p₀) []) -
          productGaussianInputState 1 21 (wPrep₀ p₀) 2000 8‖ ≤ 1 / 10 := by
  intro p₀
  have hacc := hprepAcc₀ p₀ 2000 8 (by norm_num [p₀]) (by norm_num [p₀])
    (by norm_num [p₀]) (by norm_num [p₀]) (by norm_num [p₀]) (by norm_num [p₀])
  have herr_prep : gaussianStatePrepError p₀.instU + gaussianStatePrepError p₀.instZ < 1 / 10 := by
    have hU_lt := gaussPrepErr_depth21_lt 2000000
    have hZ_lt := gaussPrepErr_depth21_lt 32
    dsimp only [p₀, ProductGaussianPrepInstance.instU, ProductGaussianPrepInstance.instZ]
    linarith
  have hsz : (1 + 1) * 21 ≤ wPrep₀ p₀ := hprepSize₀ p₀
  have hdim : p₀.dim = 1 := rfl
  have hdep : p₀.depth = 21 := rfl
  rw [hdim, hdep, Nat.cast_one, one_mul, one_mul] at hacc
  exact ⟨hsz, hacc.trans herr_prep.le⟩

/-- Non-vacuous end-to-end instantiation of
`Cslib.Crypto.exists_regevQuantumStepPrimalCodes_of_prep` using
`Cslib.Quantum.exists_productGaussianPrepFamily` on `B = !![-3]` (`det = -3`), achieving
`CloseTo` distance at most `1 / 5` from `|0⟩` to the primal discrete Gaussian. -/
private example :
    let B : Matrix (Fin 1) (Fin 1) ℤ := !![-3]
    let inst₀ : AffineShiftInstance := ⟨21, ((64 : ℕ) : ℤ), RowTable.ofMatrix B⟩
    ∃ (w : AffineShiftInstance → ℕ) (C : AffineShiftInstance → List DyadicGateCode),
      ComputableInPolyTime w encAffineShiftInstance encUnary ∧
      ComputableInPolyTime C encAffineShiftInstance (encList encDyadicGateCode) ∧
      (∀ inst, ∀ g ∈ C inst, g.WellFormed (w inst)) ∧
      CloseTo
        (measureOut ((Circuit.ofDyadicCodes (w inst₀) (C inst₀)).run (inputState (w inst₀) []))
          (Circuit.norm_run _ _)
          (fun y => qftPrimalDecode B 64 (2 ^ 21)
            (bitsEquivZModVec 21 1 (BitString.ofList (1 * 21) (List.ofFn y)))))
        (discreteGaussian (intLattice B) (12 * √2) (by positivity) 0)
        (ENNReal.ofReal (1 / 5)) := by
  intro B inst₀
  have hB : B.det ≠ 0 := by decide
  set B₀ := scaledDualBasis B
  have hadj : B₀ = !![(1 : ℤ)] :=
    (congrArg Matrix.transpose (Matrix.adjugate_fin_one B)).trans (by decide)
  let solve : AffineShiftInstance × List ℚ → List ℤ := fun p => [1 * round (p.2.getD 0 0 / 1)]
  have hsolve : ComputableInPolyTime solve (encBDDTargetQuery encAffineShiftInstance)
      (encList encIntBin) := by polytime [solve, encBDDTargetQuery]
  let pInst : AffineShiftInstance → ProductGaussianPrepInstance := fun a =>
    ⟨a.basis.numRows, a.bitWidth, 2000000, 32, 4, 30, 10 ^ 10⟩
  have hrows : ComputableInPolyTime (fun a : AffineShiftInstance => a.basis.numRows)
      encAffineShiftInstance encUnary :=
    Cslib.LinearAlgebra.IntTable.enc_numRows_polyTime (by polytime)
  have hpInst : ComputableInPolyTime pInst
      encAffineShiftInstance encProductGaussianPrepInstance := by
    polytime [pInst]
  obtain ⟨wPrep₀, prep₀, _, _, hwPrep₀, hprep₀, hprepSize₀, _, _, hprepWF₀, hprepAcc₀⟩ :=
    exists_productGaussianPrepFamily
  obtain ⟨w, C, hw, hC, _, hWF, hsem⟩ := exists_regevQuantumStepPrimalCodes_of_prep
    (enc := encAffineShiftInstance) (inst := id) (wPrep := fun a => wPrep₀ (pInst a))
    (prep := fun a => prep₀ (pInst a)) (by polytime) hsolve (hwPrep₀.comp hpInst)
    (hprep₀.comp hpInst) (fun a => hprepWF₀ (pInst a))
  obtain ⟨hnormB, hnormInv, hmin⟩ := mat1_norm_le_one
  rw [← hadj] at hnormB hnormInv hmin
  have hnw : 2 * ((64 : ℕ) : ℝ) * (‖matR B₀‖ * 4000 + 1 / 4) < ((2 ^ 21 : ℕ) : ℝ) := by
    cast_linarith
  have hM : (16 : ℝ) + ‖(matR B₀)⁻¹‖ * (1 / 1000) < ((64 : ℕ) : ℝ) / 2 := by cast_linarith
  have hd : 2 * (1 / 4 : ℝ) < minimum (intLattice B₀) := by cast_linarith
  have hsol (u z : Fin 1 → ℤ) (hu : ‖toVecℤ u‖ ≤ 4000)
      (hz : ‖toVecℤ z‖ ≤ ((64 : ℕ) : ℝ) * (1 / 4)) :
      BDD.IsSolution (intLattice B₀) (1 / 4)
        (qftGridTarget 64 (2 ^ 21) (affineLatticeShift B₀ 64 (2 ^ 21) u z))
        (toVecℤ fun i : Fin 1 => (solve (inst₀, qftGridTargetList 64 (2 ^ 21)
          (affineLatticeShift B₀ 64 (2 ^ 21) u z))).getD i.val 0) := by
    rw [hadj] at hnw ⊢
    exact round1_bdd_isSolution (by norm_num) (by norm_num) hnw u z hu hz
  have hlt := stepBound1D_lt_tenth_witness B₀ hnormB hnormInv
  have hs₀ : |(B.det : ℝ)| / (√2 * (12 * √2)) = 1 / 8 := by
    rw [show |(B.det : ℝ)| = 3 by norm_num [B],
      show √2 * (12 * √2) = 24 by nlinarith only [Real.sq_sqrt zero_le_two]]
    norm_num
  have hrZ : ((64 : ℕ) : ℝ) * (|(B.det : ℝ)| / (√2 * (12 * √2))) = 8 := by
    rw [hs₀]
    norm_num
  have hp₀ : pInst inst₀ = ⟨1, 21, 2000000, 32, 4, 30, 10 ^ 10⟩ := by
    simp [pInst, inst₀, RowTable.numRows_ofMatrix]
  obtain ⟨hsz, hacc'⟩ := witness_prepAcc_one wPrep₀ prep₀ hprepSize₀ hprepAcc₀
  rw [← hp₀] at hsz hacc'
  rw [← hrZ] at hacc'
  refine ⟨w, C, hw, hC, hWF, ?_⟩
  have hc := hsem inst₀ (n := 1) (t := 21) (M := 64) (B := B) rfl hB hsz (T := 2000)
    (s' := 12 * √2) (Ru := 4000) (d := 1 / 4) (R := 16) (δ := 1 / 1000) (ε_prep := 1 / 10)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) hd hnw (by norm_num) (by norm_num)
    (by norm_num) hM hsol hacc' (w inst₀) le_rfl
  rw [hs₀] at hc
  exact hc.mono (ENNReal.ofReal_le_ofReal (by linarith))

end Witnesses
