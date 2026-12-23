/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Foundations.Quantum.Fourier
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Exact polynomial-size Quantum Fourier Transform circuits over dyadic gates

This module is an intermediate step toward `#1213` (Regev's quantum lattice-reduction pipeline),
not a registered cited result. It constructs an `O(k²)` Quantum Fourier Transform circuit over
the unbounded-precision dyadic gate set `Cslib.Quantum.DyadicGateCode`
(`CslibFrontier/Computability/Circuit/Quantum/DyadicCode.lean`) on `k` qubits
(`Cslib.Quantum.qftCodes`) and proves that its decoded unitary equals `Cslib.Quantum.qft (2 ^ k)`
(`CslibFrontier/Foundations/Quantum/Fourier.lean`) on the nose under the canonical big-endian
binary equivalence `Cslib.Quantum.bitsEquivZMod k : (Fin k → Bool) ≃ ZMod (2 ^ k)` (after the
standard textbook QFT decomposition in `[NielsenChuang2010]` and `[deWolf2019]`).

The circuit runs `k` stages `j = 0, …, k - 1`, each applying a Hadamard gate on qubit `j` followed
by controlled dyadic phase rotations `R_d = diag(1, exp(2πi / 2^d))` controlled by qubits
`j + 1, …, k - 1` onto qubit `j`, and finishes with a `⌊k / 2⌋`-swap bit-reversal layer built from
3-CNOT swaps (`Cslib.Quantum.GateCode.swapWireCodes`). We also define the `n`-dimensional tensor
product QFT `Cslib.Quantum.qftNDCodes k n` as `n` parallel shifted copies of `qftCodes k` on
`n * k` qubits as a step toward `#1213` (after `[Regev2009]`).

**Scope.** `qftCodes` and `qftNDCodes` are exact circuits over the unbounded-precision dyadic gate
set `Cslib.Quantum.DyadicGateCode`, where controlled phase gates `ctrlPhase c t 1 d` are primitive
for arbitrary precision `d`. This module does not compile or approximate dyadic rotations into a
finite universal gate set (such as `{H, NOT, CNOT, Toffoli}` or `Clifford + T`); compiling dyadic
gates into a finite universal gate set is left to separate synthesis work, and this module is not a
registered cited result in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Quantum.bitsToNatBE`, `Cslib.Quantum.bitsEquivZMod`: canonical big-endian binary encoding
  `(Fin k → Bool) ≃ ZMod (2 ^ k)`.
* `Cslib.Quantum.bitsEquivZModVec`: blockwise equivalence
  `(Fin (n * k) → Bool) ≃ (Fin n → ZMod (2 ^ k))`.
* `Cslib.Quantum.qftCodes`: intermediate `O(k²)` QFT circuit on `k` qubits over `DyadicGateCode`.
* `Cslib.Quantum.qftNDCodes`: intermediate `n`-dimensional tensor QFT circuit on `n * k` qubits
  over `DyadicGateCode`.

## Main results

* `Cslib.Quantum.wellFormed_qftCodes`, `Cslib.Quantum.length_qftCodes_le`,
  `Cslib.Quantum.computableInPolyTime_qftCodes`: well-formedness, quadratic gate count, and
  polynomial-time uniformity of `qftCodes`.
* `Cslib.Quantum.qftCodes_matrix_eq_qft`: intermediate step toward `#1213` — exact unitary
  equality between `qftCodes k` over `DyadicGateCode` and `Cslib.Quantum.qft (2 ^ k)` under
  `bitsEquivZMod k`.
* `Cslib.Quantum.bitsEquivZModVec_symm_apply`, `Cslib.Quantum.wellFormed_qftNDCodes`,
  `Cslib.Quantum.computableInPolyTime_qftNDCodes`, `Cslib.Quantum.qftNDCodes_matrix_eq_exp`:
  big-endian block bit layout, well-formedness, uniformity, and exact unitary formula for the
  `n`-dimensional tensor QFT over `DyadicGateCode`.

## References

* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Turing.MultiTapeTM
open scoped Real

/-! ### Canonical binary equivalence `(Fin k → Bool) ≃ ZMod (2 ^ k)` -/

/-- Big-endian binary value `∑_{i < k} x_i · 2^(k - 1 - i)` (`x 0` is the most significant bit). -/
@[expose] def bitsToNatBE (k : ℕ) (x : Fin k → Bool) : ℕ :=
  ∑ i : Fin k, if x i then 2 ^ (k - 1 - i.val) else 0

private theorem bitsToNatBE_eq_equivFin_rev (k : ℕ) (x : Fin k → Bool) :
    bitsToNatBE k x = (BitString.equivFin k (x ∘ Fin.rev) : ℕ) := by
  rw [bitsToNatBE, BitString.val_equivFin_eq_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hrev : k - 1 - i.val = (Fin.rev i).val := by
    simp only [Fin.val_rev]
    omega
  cases hx : x i <;> simp [hrev, hx]

theorem bitsToNatBE_lt (k : ℕ) (x : Fin k → Bool) : bitsToNatBE k x < 2 ^ k := by
  rw [bitsToNatBE_eq_equivFin_rev]
  exact (BitString.equivFin k (x ∘ Fin.rev)).isLt

/-- Canonical big-endian binary equivalence `(Fin k → Bool) ≃ ZMod (2 ^ k)` mapping
`x ↦ ∑_{i < k} x_i · 2^(k - 1 - i) (mod 2^k)`. -/
def bitsEquivZMod (k : ℕ) : (Fin k → Bool) ≃ ZMod (2 ^ k) :=
  letI : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  ((Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (BitString.equivFin k)).trans
    (ZMod.finEquiv (2 ^ k)).toEquiv

@[simp] theorem bitsEquivZMod_val (k : ℕ) (x : Fin k → Bool) :
    (bitsEquivZMod k x).val = bitsToNatBE k x := by
  have hval {n : ℕ} [NeZero n] (a : Fin n) : ((ZMod.finEquiv n).toEquiv a).val = a.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ _ => rfl
  rw [bitsEquivZMod, Equiv.trans_apply, Equiv.trans_apply, hval, bitsToNatBE_eq_equivFin_rev]
  rfl

theorem bitsEquivZMod_apply (k : ℕ) (x : Fin k → Bool) :
    bitsEquivZMod k x = (bitsToNatBE k x : ZMod (2 ^ k)) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  rw [← bitsEquivZMod_val, ZMod.natCast_zmod_val]

/-! ### Textbook `O(k²)` Quantum Fourier Transform circuit -/

private def qftCtrlPhaseCodes (j r : ℕ) : List DyadicGateCode :=
  (List.range r).map fun offset => DyadicGateCode.ctrlPhase (j + 1 + offset) j 1 (offset + 2)

private def qftStageCodes (k j : ℕ) : List DyadicGateCode :=
  DyadicGateCode.base ⟨false, ⟨true, j, []⟩⟩ :: qftCtrlPhaseCodes j (k - (j + 1))

private def qftPrefixCodes (k s : ℕ) : List DyadicGateCode :=
  (List.range s).flatMap (qftStageCodes k)

private def qftPreSwapCodes (k : ℕ) : List DyadicGateCode :=
  qftPrefixCodes k k

private def bitReverseGateCodes (k : ℕ) : List GateCode :=
  (List.range (k / 2)).flatMap fun i => GateCode.swapWireCodes i (k - 1 - i)

private def bitReverseCodes (k : ℕ) : List DyadicGateCode :=
  (bitReverseGateCodes k).map fun g => DyadicGateCode.base ⟨false, g⟩

/-- Intermediate step toward `#1213`: the `O(k²)` **Quantum Fourier Transform circuit** on `k`
qubits over the unbounded-precision dyadic gate set `DyadicGateCode` (stages `j = 0, …, k - 1` of
Hadamard and controlled dyadic phase gates, followed by the 3-CNOT bit-reversal layer; does not
compile into a finite universal gate set). -/
def qftCodes (k : ℕ) : List DyadicGateCode :=
  qftPreSwapCodes k ++ bitReverseCodes k

/-! ### Well-formedness and gate-count bounds -/

private theorem wellFormed_qftCtrlPhaseCodes {k j r : ℕ} (hj : j < k) (hr : j + 1 + r ≤ k) :
    ∀ g ∈ qftCtrlPhaseCodes j r, g.WellFormed k := by
  intro g hg
  obtain ⟨offset, hoff, rfl⟩ := List.mem_map.mp hg
  have hlt := List.mem_range.mp hoff
  exact ⟨by omega, hj, by omega⟩

private theorem wellFormed_qftStageCodes {k j : ℕ} (hj : j < k) :
    ∀ g ∈ qftStageCodes k j, g.WellFormed k := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | htail
  · exact ⟨hj, rfl⟩
  · exact wellFormed_qftCtrlPhaseCodes hj (by omega) g htail

private theorem wellFormed_bitReverseCodes (k : ℕ) :
    ∀ g ∈ bitReverseCodes k, g.WellFormed k := by
  intro g hg
  obtain ⟨gc, hgc, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, hsw⟩ := List.mem_flatMap.mp hgc
  have hlt := List.mem_range.mp hi
  exact (GateCode.isClassical_swapWireCodes (width := k) (by omega) (by omega) (by omega) gc hsw).2

/-- Every gate in `qftCodes k` is well formed on `k` qubits. -/
theorem wellFormed_qftCodes (k : ℕ) : ∀ g ∈ qftCodes k, g.WellFormed k := by
  intro g hg
  rcases List.mem_append.mp hg with hpre | hrev
  · obtain ⟨j, hj, hstage⟩ := List.mem_flatMap.mp hpre
    exact wellFormed_qftStageCodes (List.mem_range.mp hj) g hstage
  · exact wellFormed_bitReverseCodes k g hrev

private theorem length_qftPrefixCodes_le {k s : ℕ} (hs : s ≤ k) :
    (qftPrefixCodes k s).length ≤ s * k := by
  induction s with
  | zero => simp [qftPrefixCodes]
  | succ s ih =>
    rw [qftPrefixCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append]
    have hstage : (qftStageCodes k s).length ≤ k := by
      simp only [qftStageCodes, qftCtrlPhaseCodes, List.length_cons, List.length_map,
        List.length_range]
      omega
    have hmul : (s + 1) * k = s * k + k := by ring
    have hprev := ih (by omega)
    change (qftPrefixCodes k s).length + (qftStageCodes k s).length ≤ (s + 1) * k
    omega

/-- Quadratic gate-count bound for `qftCodes k`: at most `k ^ 2 + 2 * k` gates (specifically
`≤ k^2` gates before bit reversal plus `3 * ⌊k / 2⌋` CNOTs for bit reversal). -/
theorem length_qftCodes_le (k : ℕ) : (qftCodes k).length ≤ k ^ 2 + 2 * k := by
  rw [qftCodes, List.length_append]
  have hpre : (qftPreSwapCodes k).length ≤ k * k := length_qftPrefixCodes_le le_rfl
  have hrev : (bitReverseCodes k).length = 3 * (k / 2) := by
    rw [bitReverseCodes, List.length_map, bitReverseGateCodes, List.length_flatMap]
    simp [Nat.mul_comm]
  have hsq : k ^ 2 = k * k := sq k
  omega

/-! ### Polynomial-time uniformity of `qftCodes` -/

/-- `qftCodes` is computable in polynomial time from `k` in unary. -/
@[fun_prop]
theorem computableInPolyTime_qftCodes :
    ComputableInPolyTime qftCodes encUnary (encList encDyadicGateCode) := by
  have hstage : ComputableInPolyTime (fun p : ℕ × ℕ => qftStageCodes p.1 p.2)
      (encProd encUnary encUnary) (encList encDyadicGateCode) := by
    polytime [qftStageCodes, qftCtrlPhaseCodes]
  have hhalf : ComputableInPolyTime (fun k : ℕ => List.range (k / 2))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_div_const 2)
  have hrev_eq (k : ℕ) : bitReverseCodes k =
      (List.range (k / 2)).flatMap fun i =>
        [DyadicGateCode.base ⟨false, ⟨false, i, [k - 1 - i]⟩⟩,
         DyadicGateCode.base ⟨false, ⟨false, k - 1 - i, [i]⟩⟩,
         DyadicGateCode.base ⟨false, ⟨false, i, [k - 1 - i]⟩⟩] := by
    simp [bitReverseCodes, bitReverseGateCodes, GateCode.swapWireCodes, List.map_flatMap]
  have hrev : ComputableInPolyTime bitReverseCodes encUnary (encList encDyadicGateCode) := by
    refine (ComputableInPolyTime.flatMapWithInput hhalf ?_).of_enc_eq fun k => by rw [hrev_eq]
    polytime
  have hpre : ComputableInPolyTime qftPreSwapCodes encUnary (encList encDyadicGateCode) := by
    polytime [qftPreSwapCodes, qftPrefixCodes]
  polytime [qftCodes]

/-! ### Exact unitary correctness of `qftCodes` -/

private theorem exp_two_pi_div_two :
    Complex.exp (2 * π * Complex.I / (2 : ℂ) ^ 1) = -1 := by
  rw [show 2 * (π : ℂ) * Complex.I / (2 : ℂ) ^ 1 = (π : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]

private theorem dyadicAngle_one_mul_I (d : ℕ) :
    Complex.I * (dyadicAngle 1 d : ℂ) = 2 * π * Complex.I / (2 : ℂ) ^ d := by
  simp only [dyadicAngle, Int.cast_one, mul_one, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

private theorem eval_qftCtrlPhaseCodes_ket {k r : ℕ} (j : Fin k) (hr : j.val + 1 + r ≤ k)
    (w : Fin k → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes k (qftCtrlPhaseCodes j.val r)) (ket w) =
      (∏ i ∈ Finset.Ioc j ⟨j.val + r, by omega⟩,
        if w j && w i then
          Complex.exp (2 * π * Complex.I / (2 : ℂ) ^ (i.val - j.val + 1))
        else 1) • ket w := by
  induction r with
  | zero => simp [qftCtrlPhaseCodes, Circuit.ofDyadicCodes]
  | succ r ih =>
    have hwf : DyadicGateCode.WellFormed k (.ctrlPhase (j.val + 1 + r) j.val 1 (r + 2)) :=
      ⟨by omega, j.isLt, by omega⟩
    have hins : Finset.Ioc j ⟨j.val + (r + 1), by omega⟩ =
        insert ⟨j.val + 1 + r, by omega⟩ (Finset.Ioc j ⟨j.val + r, by omega⟩) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert, Fin.lt_def, Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [qftCtrlPhaseCodes, List.range_succ, List.map_append, List.map_singleton,
      ← qftCtrlPhaseCodes, Circuit.ofDyadicCodes_append, Circuit.eval_append, ih (by omega),
      map_smul, Circuit.ofDyadicCodes_singleton hwf, Circuit.eval_cons, Circuit.eval_nil,
      DyadicGateCode.eval_toPlacedGate_ctrlPhase_ket hwf, smul_smul, hins,
      Finset.prod_insert (by simp [Fin.le_iff_val_le_val]), mul_comm]
    simp only [Fin.eta, dyadicAngle_one_mul_I, show j.val + 1 + r - j.val + 1 = r + 2 by omega,
      Bool.and_comm]

private theorem eval_qftStageCodes_ket {k : ℕ} (j : Fin k) (w : Fin k → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes k (qftStageCodes k j.val)) (ket w) =
      ∑ b : Bool, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ∏ i ∈ Finset.Ici j,
          if b && w i then
            Complex.exp (2 * π * Complex.I / (2 : ℂ) ^ (i.val - j.val + 1))
          else 1) • ket (Function.update w j b) := by
  have hH_wf : DyadicGateCode.WellFormed k (.base ⟨false, ⟨true, j.val, []⟩⟩) := ⟨j.isLt, rfl⟩
  have htop : Finset.Ioc j ⟨j.val + (k - (j.val + 1)), by omega⟩ = Finset.Ioi j := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_Ioi, Fin.le_iff_val_le_val]
    omega
  rw [qftStageCodes, Circuit.ofDyadicCodes_cons, Circuit.eval_append,
    Circuit.ofDyadicCodes_singleton hH_wf, Circuit.eval_cons, Circuit.eval_nil,
    GateCode.eval_toPlacedGate_hadamard_ket
      (DyadicGateCode.toPlacedGate?_eq_some_toPlacedGate hH_wf) j.isLt, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, eval_qftCtrlPhaseCodes_ket j (by omega), smul_smul, Fin.eta, htop,
    ← Finset.insert_Ioi, Finset.prod_insert (by simp), Function.update_self, mul_right_comm,
    mul_comm _ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ), Nat.sub_self, zero_add, exp_two_pi_div_two,
    Bool.and_comm (w j) b, Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_gt (Finset.mem_Ioi.mp hi))]]

/-- Adding the higher-order bits `i < j` of `x` shifts the phase by an integer multiple of `2πi`,
so stage `j`'s phase equals `exp(2πi · b · 2^j · bitsToNatBE k x / 2^k)`. -/
private theorem exp_stage_eq_bitsToNatBE {k : ℕ} (j : Fin k) (b : Bool) (x : Fin k → Bool) :
    (∏ i ∈ Finset.Ici j,
      if b && x i then
        Complex.exp (2 * π * Complex.I / (2 : ℂ) ^ (i.val - j.val + 1))
      else 1) =
    Complex.exp (2 * π * Complex.I *
      ((if b then (2 : ℂ) ^ j.val else 0) * (bitsToNatBE k x : ℂ)) / (2 : ℂ) ^ k) := by
  cases b
  · simp
  · rw [← Finset.univ_inter (Finset.Ici j), ← Finset.prod_ite_mem]
    simp only [Bool.true_and, ↓reduceIte, bitsToNatBE, Nat.cast_sum, Finset.mul_sum,
      Finset.sum_div, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases x i
    · simp
    · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, Finset.mem_Ici, Fin.le_iff_val_le_val]
      have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      by_cases hji : j.val ≤ i.val
      · rw [ite_eq_left hji]
        congr 1
        rw [div_eq_div_iff (pow_ne_zero _ two_ne_zero) h2k, ← pow_add,
          mul_assoc (2 * (π : ℂ) * Complex.I), ← pow_add]
        exact congrArg (2 * (π : ℂ) * Complex.I * (2 : ℂ) ^ ·) (by omega)
      · rw [ite_eq_right hji, mul_div_assoc (2 * (π : ℂ) * Complex.I),
          show (2 : ℂ) ^ j.val * (2 : ℂ) ^ (k - 1 - i.val) / (2 : ℂ) ^ k =
            ((2 ^ (j.val - 1 - i.val) : ℕ) : ℂ) by
            rw [div_eq_iff h2k, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_add]
            exact congrArg ((2 : ℂ) ^ ·) (by omega),
          mul_comm, Complex.exp_nat_mul_two_pi_mul_I]

private def patchBits {k s : ℕ} (y : Fin s → Bool) (x : Fin k → Bool) : Fin k → Bool :=
  fun i => if h : i.val < s then y ⟨i.val, h⟩ else x i

private theorem eval_qftPrefixCodes_ket {k s : ℕ} (hs : s ≤ k) (x : Fin k → Bool) :
    Circuit.eval (Circuit.ofDyadicCodes k (qftPrefixCodes k s)) (ket x) =
      ∑ y : Fin s → Bool, ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ s *
        Complex.exp (2 * π * Complex.I * ((BitString.equivFin s y : ℕ) : ℂ) *
          (bitsToNatBE k x : ℂ) / (2 : ℂ) ^ k)) • ket (patchBits y x) := by
  induction s with
  | zero =>
    simp [qftPrefixCodes, Circuit.ofDyadicCodes,
      show ∀ y : Fin 0 → Bool, patchBits y x = x from fun _ => funext fun i => by simp [patchBits]]
  | succ s ih =>
    rw [qftPrefixCodes, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      ← qftPrefixCodes, Circuit.ofDyadicCodes_append, Circuit.eval_append,
      ih (Nat.le_of_succ_le hs), map_sum]
    simp_rw [map_smul, eval_qftStageCodes_ket ⟨s, hs⟩, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (s + 1) => Bool)) _ _ fun ⟨b, y⟩ => ?_
    have hpatch : Function.update (patchBits y x) ⟨s, hs⟩ b = patchBits (Fin.snoc y b) x := by
      funext i
      simp only [Function.update_apply, patchBits, Fin.ext_iff, Fin.snoc, cast_eq]
      split_ifs <;> first | rfl | omega
    have hlsb : ((BitString.equivFin (s + 1) (Fin.snoc y b) : ℕ) : ℂ) =
        ((BitString.equivFin s y : ℕ) : ℂ) + if b then (2 : ℂ) ^ s else 0 := by
      rw [BitString.val_equivFin_succ, Fin.init_snoc, Fin.snoc_last]
      cases b <;> simp
    rw [Finset.prod_congr rfl fun i hi => by
        rw [show patchBits y x i = x i from
          dite_eq_right (Nat.not_lt.mpr (Fin.le_iff_val_le_val.mp (Finset.mem_Ici.mp hi)))],
      exp_stage_eq_bitsToNatBE ⟨s, hs⟩ b x, Fin.snocEquiv_apply, hpatch, hlsb, mul_mul_mul_comm,
      ← pow_succ, ← Complex.exp_add]
    congr 3
    ring

private theorem isClassical_bitReverseGateCodes (k : ℕ) :
    GateCode.IsClassical k (bitReverseGateCodes k) := by
  intro g hg
  obtain ⟨i, hi, hsw⟩ := List.mem_flatMap.mp hg
  have hlt := List.mem_range.mp hi
  exact GateCode.isClassical_swapWireCodes (width := k) (by omega) (by omega) (by omega) g hsw

private theorem classicalRun_bitReversePrefix {k r : ℕ} (hr : r ≤ k / 2) (x : Fin k → Bool)
    (q : ℕ) (hq : q < k) :
    readBit (GateCode.classicalRun
        ((List.range r).flatMap fun i => GateCode.swapWireCodes i (k - 1 - i)) x) q =
      if q < r ∨ k - r ≤ q then readBit x (k - 1 - q) else readBit x q := by
  induction r generalizing q with
  | zero => simp [show ¬(k ≤ q) by omega]
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
      GateCode.classicalRun_append]
    have hne : r ≠ k - 1 - r := by omega
    have hrk : r < k := by omega
    have hrrk : k - 1 - r < k := by omega
    by_cases hqr : q = r
    · subst hqr
      rw [GateCode.readBit_classicalRun_swapWireCodes hne hrk hrrk, ih (by omega) (k - 1 - q) hrrk]
      have hnot : ¬(k - 1 - q < q ∨ k - q ≤ k - 1 - q) := by omega
      rw [ite_eq_right hnot, ite_eq_left (Or.inl (Nat.lt_succ_self q))]
    · by_cases hqrr : q = k - 1 - r
      · subst hqrr
        rw [GateCode.readBit_classicalRun_swapWireCodes_right hne hrk hrrk, ih (by omega) r hrk]
        have hnot : ¬(r < r ∨ k - r ≤ r) := by omega
        have hback : k - 1 - (k - 1 - r) = r := by omega
        rw [ite_eq_right hnot, ite_eq_left (Or.inr (by omega)), hback]
      · rw [GateCode.readBit_classicalRun_swapWireCodes_of_ne hqr hqrr, ih (by omega) q hq]
        have hiff : (q < r ∨ k - r ≤ q) ↔ (q < r + 1 ∨ k - (r + 1) ≤ q) := by omega
        exact if_congr hiff rfl rfl

private theorem classicalRun_bitReverseGateCodes (k : ℕ) (x : Fin k → Bool) :
    GateCode.classicalRun (bitReverseGateCodes k) x = x ∘ Fin.rev := by
  funext q
  rw [← readBit_fin (GateCode.classicalRun (bitReverseGateCodes k) x), bitReverseGateCodes,
    classicalRun_bitReversePrefix le_rfl x q.val q.isLt]
  have hrev : (Fin.rev q).val = k - 1 - q.val := by
    simp only [Fin.val_rev]
    omega
  by_cases h : q.val < k / 2 ∨ k - k / 2 ≤ q.val
  · rw [ite_eq_left h, Function.comp_apply, ← readBit_fin x (Fin.rev q), hrev]
  · rw [ite_eq_right h, Function.comp_apply]
    have hmid : Fin.rev q = q := Fin.ext (by omega)
    rw [hmid, readBit_fin]

private theorem real_sqrt_pow_nat (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    Real.sqrt (a ^ m) = Real.sqrt a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha m), ih]

private theorem sqrt_two_inv_pow (k : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k = ((Real.sqrt ((2 : ℕ) ^ k) : ℝ) : ℂ)⁻¹ := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, inv_pow,
    ← real_sqrt_pow_nat 2 (by norm_num : (0 : ℝ) ≤ 2) k]
  norm_cast

/-- Intermediate step toward `#1213` (not a finite-gate-set cited result): on `k` qubits over the
unbounded-precision dyadic gate set `DyadicGateCode`, the decoded circuit unitary of `qftCodes k`
equals `Cslib.Quantum.qft (2 ^ k)` on the nose under `bitsEquivZMod k` (without compiling or
approximating into a finite universal gate set). -/
theorem qftCodes_matrix_eq_qft (k : ℕ) (y x : Fin k → Bool) :
    letI : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
    ((Circuit.ofDyadicCodes k (qftCodes k)).matrix : Matrix _ _ ℂ) y x =
      (Cslib.Quantum.qft (2 ^ k) : Matrix _ _ ℂ) (bitsEquivZMod k y) (bitsEquivZMod k x) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  rw [← Circuit.eval_ket_apply, qftCodes, Circuit.ofDyadicCodes_append, Circuit.eval_append,
    qftPreSwapCodes, eval_qftPrefixCodes_ket le_rfl, map_sum]
  have hp (z : Fin k → Bool) : patchBits z x = z := funext fun i => by simp [patchBits, i.isLt]
  have hrev (z : Fin k → Bool) : (y = z ∘ Fin.rev) ↔ (y ∘ Fin.rev = z) :=
    ⟨fun h => funext fun i => by simp [h], fun h => funext fun i => by simp [← h]⟩
  simp only [hp, map_smul, bitReverseCodes, Circuit.ofDyadicCodes_map_gateCode,
    Circuit.eval_ofCodes_ket (isClassical_bitReverseGateCodes k),
    classicalRun_bitReverseGateCodes, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, ket_apply, smul_eq_mul, hrev, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, ← bitsToNatBE_eq_equivFin_rev, sqrt_two_inv_pow, qft_apply_eq_exp,
    bitsEquivZMod_val, div_eq_mul_inv, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_comm _ _

/-! ### `n`-dimensional tensor QFT `qftNDCodes` -/

private def qftBlockEmb (k n : ℕ) (i : Fin n) : Fin k ↪ Fin (n * k) :=
  blockEmb (i.val * k) (by
    have hi : i.val + 1 ≤ n := i.isLt
    calc i.val * k + k = (i.val + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k hi)

private theorem qftBlockEmb_eq_finProdFinEquiv (k n : ℕ) (i : Fin n) (j : Fin k) :
    qftBlockEmb k n i j = finProdFinEquiv (i, j) :=
  Fin.ext (by simp [qftBlockEmb, Nat.mul_comm])

/-- Canonical equivalence `(Fin (n * k) → Bool) ≃ (Fin n → ZMod (2 ^ k))` splitting an
`(n * k)`-qubit register into `n` contiguous `k`-qubit blocks. -/
def bitsEquivZModVec (k n : ℕ) : (Fin (n * k) → Bool) ≃ (Fin n → ZMod (2 ^ k)) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
    (Equiv.piCongrRight fun _ => bitsEquivZMod k)

@[simp] theorem bitsEquivZModVec_apply (k n : ℕ) (x : Fin (n * k) → Bool) (i : Fin n) :
    bitsEquivZModVec k n x i =
      bitsEquivZMod k (x ∘ blockEmb (i.val * k) (by
        have hi : i.val + 1 ≤ n := i.isLt
        calc i.val * k + k = (i.val + 1) * k := by ring
          _ ≤ n * k := Nat.mul_le_mul_right k hi)) := by
  change bitsEquivZMod k (fun j => x (finProdFinEquiv (i, j))) = _
  congr 1
  funext j
  exact congrArg x (qftBlockEmb_eq_finProdFinEquiv k n i j).symm

private theorem bitsToNatBE_testBit {k m : ℕ} (hm : m < 2 ^ k) :
    bitsToNatBE k (fun j : Fin k => m.testBit (k - 1 - j)) = m := by
  have h := congrArg Fin.val ((BitString.equivFin k).apply_symm_apply ⟨m, hm⟩)
  rw [BitString.val_equivFin_eq_sum, Fin.val_mk] at h
  conv_rhs => rw [← h]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  simp only [Fin.revPerm_apply, BitString.equivFin_symm_apply, Fin.val_rev]
  rw [show k - (j.val + 1) = k - 1 - j.val by omega]
  by_cases hb : m.testBit (k - 1 - j.val) <;> simp [hb]

/-- Big-endian bit layout of `bitsEquivZModVec`: bit `q` of the `(n * k)`-qubit register is bit
`k - 1 - q % k` of coordinate `q / k`. -/
theorem bitsEquivZModVec_symm_apply {k n : ℕ} (v : Fin n → ZMod (2 ^ k)) (q : Fin (n * k)) :
    (bitsEquivZModVec k n).symm v q =
      (v ⟨q / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.isLt (Nat.mul_comm n k))⟩).val.testBit
        (k - 1 - q % k) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  suffices h : (bitsEquivZModVec k n).symm v = fun q : Fin (n * k) =>
      (v ⟨q / k, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq q.isLt (Nat.mul_comm n k))⟩).val.testBit
        (k - 1 - q % k) from congrFun h q
  rw [Equiv.symm_apply_eq]
  funext i
  rw [bitsEquivZModVec_apply]
  apply ZMod.val_injective
  rw [bitsEquivZMod_val]
  conv_lhs => rw [← bitsToNatBE_testBit (ZMod.val_lt (v i))]
  congr 1
  funext j
  have hk : 0 < k := j.pos
  have hdiv : (j.val + i.val * k) / k = i.val := by
    rw [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt j.isLt, zero_add]
  have hmod : (j.val + i.val * k) % k = j.val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [Function.comp_apply, blockEmb_apply_val]
  simp only [hdiv, hmod, Fin.eta]

/-- Intermediate step toward `#1213`: the `n`-dimensional tensor product QFT circuit on `n * k`
qubits over the unbounded-precision dyadic gate set `DyadicGateCode`, formed from `n` parallel
shifted copies of `qftCodes k` on contiguous `k`-qubit blocks (does not compile into a finite
universal gate set). -/
def qftNDCodes (k n : ℕ) : List DyadicGateCode :=
  (List.range n).flatMap fun i => (qftCodes k).map (.shift (i * k))

/-- Every gate in `qftNDCodes k n` is well formed on `n * k` qubits. -/
theorem wellFormed_qftNDCodes (k n : ℕ) : ∀ g ∈ qftNDCodes k n, g.WellFormed (n * k) := by
  intro g hg
  obtain ⟨i, hi, hmap⟩ := List.mem_flatMap.mp hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hmap
  have hle : i * k + k ≤ n * k := by
    have hi' : i + 1 ≤ n := List.mem_range.mp hi
    calc i * k + k = (i + 1) * k := by ring
      _ ≤ n * k := Nat.mul_le_mul_right k hi'
  exact (wellFormed_qftCodes k g₀ hg₀).shift hle

/-- Gate count of `qftNDCodes k n`. -/
theorem length_qftNDCodes (k n : ℕ) : (qftNDCodes k n).length = n * (qftCodes k).length := by
  rw [qftNDCodes, List.length_flatMap]
  simp only [List.length_map, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]

/-- `qftNDCodes` is computable in polynomial time from `(k, n)` in unary. -/
@[fun_prop]
theorem computableInPolyTime_qftNDCodes :
    ComputableInPolyTime (fun p : ℕ × ℕ => qftNDCodes p.1 p.2)
      (encProd encUnary encUnary) (encList encDyadicGateCode) := by
  polytime [qftNDCodes]

private theorem real_sqrt_two_pow (m : ℕ) :
    Real.sqrt ((2 : ℝ) ^ m) = (2 : ℝ) ^ ((m : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

private theorem pairwise_qftBlockEmb (k n : ℕ) :
    ((List.finRange n).map (qftBlockEmb k n)).Pairwise fun e e' => ∀ a b, e a ≠ e' b := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange n).imp_of_mem fun {i₁ i₂} _ _ hne a b hab => ?_
  rw [qftBlockEmb_eq_finProdFinEquiv, qftBlockEmb_eq_finProdFinEquiv] at hab
  exact hne (congrArg Prod.fst (finProdFinEquiv.injective hab))

private theorem mem_range_qftBlockEmb {k n : ℕ} (j : Fin (n * k)) :
    ∃ e ∈ (List.finRange n).map (qftBlockEmb k n), ∃ a, e a = j :=
  ⟨qftBlockEmb k n (finProdFinEquiv.symm j).1, List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩,
    (finProdFinEquiv.symm j).2, by
      rw [qftBlockEmb_eq_finProdFinEquiv, finProdFinEquiv.apply_symm_apply]⟩

/-- Intermediate step toward `#1213` (not a finite-gate-set cited result): on `n * k` qubits over
the unbounded-precision dyadic gate set `DyadicGateCode`, with `u = bitsEquivZModVec k n y` and
`v = bitsEquivZModVec k n x`, the decoded matrix entry `(y, x)` of `qftNDCodes k n` is
`exp(2πi (∑_i u_i v_i) / 2^k) / 2^(n * k / 2)` (without compiling or approximating into a finite
universal gate set). -/
theorem qftNDCodes_matrix_eq_exp (k n : ℕ) (y x : Fin (n * k) → Bool) :
    ((Circuit.ofDyadicCodes (n * k) (qftNDCodes k n)).matrix : Matrix _ _ ℂ) y x =
      Complex.exp (2 * π * Complex.I *
        (∑ i : Fin n,
          ((bitsEquivZModVec k n y i).val : ℂ) * ((bitsEquivZModVec k n x i).val : ℂ)) /
        (2 : ℂ) ^ k) / ((2 : ℝ) ^ ((n * k : ℝ) / 2) : ℝ) := by
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt (Nat.two_pow_pos k)⟩
  have hdec : Circuit.ofDyadicCodes (n * k) (qftNDCodes k n) =
      ((List.finRange n).map (qftBlockEmb k n)).flatMap
        (Circuit.mapWires · (Circuit.ofDyadicCodes k (qftCodes k))) := by
    rw [qftNDCodes, ← List.map_coe_finRange_eq_range, List.flatMap_map,
      Circuit.ofDyadicCodes_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun i _ => Circuit.ofDyadicCodes_map_shift _ (wellFormed_qftCodes k)
  have hcover : ∀ j : Fin (n * k),
      (∀ e ∈ (List.finRange n).map (qftBlockEmb k n), ∀ a, e a ≠ j) → y j = x j := fun j hj => by
    obtain ⟨e, he, a, rfl⟩ := mem_range_qftBlockEmb j
    exact absurd rfl (hj e he a)
  rw [hdec, Circuit.matrix_flatMap_mapWires _ _ (pairwise_qftBlockEmb k n), ite_eq_left hcover,
    List.map_map]
  have hprod : ((List.finRange n).map fun i : Fin n =>
        (Circuit.matrix (Circuit.ofDyadicCodes k (qftCodes k)) : Matrix _ _ ℂ)
          (y ∘ qftBlockEmb k n i) (x ∘ qftBlockEmb k n i)).prod =
      ∏ i : Fin n,
        (Complex.exp (2 * π * Complex.I *
          ((bitsEquivZModVec k n y i).val : ℂ) * ((bitsEquivZModVec k n x i).val : ℂ) /
          (2 : ℂ) ^ k) / (Real.sqrt ((2 : ℕ) ^ k) : ℝ)) := by
    rw [← List.prod_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [qftCodes_matrix_eq_qft, qft_apply_eq_exp, bitsEquivZModVec_apply, qftBlockEmb,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [show ((List.finRange n).map
      ((fun e : Fin k ↪ Fin (n * k) =>
        (Circuit.matrix (Circuit.ofDyadicCodes k (qftCodes k)) : Matrix _ _ ℂ)
          (y ∘ e) (x ∘ e)) ∘ qftBlockEmb k n)).prod = _ from hprod,
    Finset.prod_div_distrib, ← Complex.exp_sum, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hnum : (∑ i : Fin n,
      2 * (π : ℂ) * Complex.I * ((bitsEquivZModVec k n y i).val : ℂ) *
        ((bitsEquivZModVec k n x i).val : ℂ) / (2 : ℂ) ^ k) =
      2 * (π : ℂ) * Complex.I *
        (∑ i : Fin n,
          ((bitsEquivZModVec k n y i).val : ℂ) * ((bitsEquivZModVec k n x i).val : ℂ)) /
        (2 : ℂ) ^ k := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hden : ((Real.sqrt ((2 : ℕ) ^ k) : ℝ) : ℂ) ^ n =
      (((2 : ℝ) ^ ((n * k : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [Nat.cast_ofNat, ← real_sqrt_pow_nat ((2 : ℝ) ^ k) (by positivity) n,
      ← pow_mul, Nat.mul_comm k n, real_sqrt_two_pow]
    push_cast
    rfl
  rw [hnum, hden]

/-! ### Checked examples for `k = 1` and `k = 2` -/

private example : (∀ g ∈ qftCodes 1, g.WellFormed 1) ∧ (qftCodes 1).length = 1 :=
  ⟨wellFormed_qftCodes 1, rfl⟩

private example : (∀ g ∈ qftCodes 2, g.WellFormed 2) ∧ (qftCodes 2).length = 6 :=
  ⟨wellFormed_qftCodes 2, rfl⟩

private example :
    ((Circuit.ofDyadicCodes 2 (qftCodes 2)).matrix : Matrix _ _ ℂ)
      ![false, true] ![false, true] = Complex.I / 2 := by
  rw [qftCodes_matrix_eq_qft, qft_apply_eq_exp, bitsEquivZMod_val]
  have h1 : bitsToNatBE 2 ![false, true] = 1 := by decide
  rw [h1]
  have harg : 2 * (π : ℂ) * Complex.I * ((1 : ℕ) : ℂ) * ((1 : ℕ) : ℂ) / ((2 ^ 2 : ℕ) : ℂ) =
      (π / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  have hsqrt : (Real.sqrt ((2 ^ 2 : ℕ) : ℝ) : ℂ) = 2 := by
    have : Real.sqrt ((2 ^ 2 : ℕ) : ℝ) = 2 := by
      rw [show ((2 ^ 2 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)
    exact_mod_cast this
  rw [harg, Complex.exp_pi_div_two_mul_I, hsqrt]

end Cslib.Quantum
