/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Registers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Quantum.Fourier
import Mathlib.Tactic.Ring

/-!
# Roots of unity, embedded `p`-point QFT gate, and shifted `p`-cat states

This module defines the primitive `p`-th roots of unity (`Cslib.Quantum.pRoot`), their geometric
orthogonality (`Cslib.Quantum.sum_pRoot_mul`), the `p`-point Quantum Fourier Transform gate
embedded in `Nat.clog 2 p` qubits (`Cslib.Quantum.pQftGate`), and the shifted `p`-cat and `p`-GHZ
states (`Cslib.Quantum.shiftedCatState`, `Cslib.Quantum.pGHzState`) together with their unit-norm
and cyclic shift-invariance properties.

## Main definitions

* `Cslib.Quantum.pRoot`: primitive `p`-th root of unity `exp(2πi k / p)`.
* `Cslib.Quantum.pQftGate`: `p`-point QFT gate embedded in `Nat.clog 2 p` qubits.
* `Cslib.Quantum.shiftedCatState`, `Cslib.Quantum.pGHzState`: shifted `p`-cat and `p`-GHZ states on
  `n * Nat.clog 2 p` qubits.

## Main results

* `Cslib.Quantum.sum_pRoot_mul`: character orthogonality of `p`-th roots of unity.
* `Cslib.Quantum.pQftGate_apply`: exact matrix-entry formula for `pQftGate`.
* `Cslib.Quantum.norm_shiftedCatState`, `Cslib.Quantum.norm_pGHzState`: unit norm of shifted
  `p`-cat and `p`-GHZ states.
* `Cslib.Quantum.shiftedCatState_shift`, `Cslib.Quantum.shiftedCatState_sub_shift`: cyclic shift
  invariance of shifted `p`-cat states.
-/

public section

namespace Cslib.Quantum

open Finset Matrix

/-! ### Primitive `p`-th roots of unity and orthogonality -/

/-- Primitive `p`-th root-of-unity phase `exp(2πi k / p)`. -/
@[expose] noncomputable def pRoot (p : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (p : ℂ))

@[simp] theorem pRoot_zero (p : ℕ) : pRoot p 0 = 1 := by
  simp only [pRoot, Int.cast_zero, mul_zero, zero_div, Complex.exp_zero]

theorem pRoot_add (p : ℕ) (a b : ℤ) : pRoot p (a + b) = pRoot p a * pRoot p b := by
  unfold pRoot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem star_pRoot (p : ℕ) (a : ℤ) : star (pRoot p a) = pRoot p (-a) := by
  unfold pRoot
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast,
    map_natCast, Int.cast_neg]
  ring

theorem norm_pRoot (p : ℕ) (a : ℤ) : ‖pRoot p a‖ = 1 := by
  unfold pRoot
  have h : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (p : ℂ) =
      (((2 * Real.pi * (a : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem pRoot_mul_self (p : ℕ) (hp : 0 < p) (m : ℤ) : pRoot p ((p : ℤ) * m) = 1 := by
  unfold pRoot
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((p : ℤ) * m : ℤ) : ℂ) / (p : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hpC]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

theorem pRoot_mod (p : ℕ) (hp : 0 < p) (k : ℕ) : pRoot p ((k % p : ℕ) : ℤ) = pRoot p (k : ℤ) := by
  have hk : (k : ℤ) = (p : ℤ) * (k / p : ℕ) + (k % p : ℕ) := by
    exact_mod_cast (Nat.div_add_mod k p).symm
  conv_rhs => rw [hk, pRoot_add, pRoot_mul_self p hp, one_mul]

/-- Orthogonality of `p`-th roots of unity via geometric series. -/
theorem sum_pRoot_mul (p : ℕ) (hp : 0 < p) (d : ℤ) :
    ∑ c : Fin p, pRoot p (d * (c.val : ℤ)) = if (p : ℤ) ∣ d then (p : ℂ) else 0 := by
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have hterm (c : Fin p) : pRoot p ((p : ℤ) * m * (c.val : ℤ)) = 1 := by
      rw [mul_assoc]
      exact pRoot_mul_self p hp _
    simp only [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · let r : ℂ := pRoot p d
    have hr_ne : r ≠ 1 := fun hr1 => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hr1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv : (d : ℂ) / (p : ℂ) = (m : ℂ) :=
        mul_left_cancel₀ h2piI (by linear_combination hm)
      have hcd : (d : ℂ) = ((p : ℤ) * m : ℤ) := by
        push_cast
        exact ((div_eq_iff hpC).mp hdiv).trans (mul_comm _ _)
      exact hd ⟨m, Int.cast_injective hcd⟩
    have hpow (c : ℕ) : pRoot p (d * (c : ℤ)) = r ^ c := by
      unfold r pRoot
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [Fin.sum_univ_eq_sum_range (fun c => pRoot p (d * (c : ℤ))),
      sum_congr rfl fun c _ => hpow c]
    have hmul := geom_sum_mul r p
    rw [← hpow p, mul_comm d, pRoot_mul_self p hp d, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr_ne)

/-! ### Embedded `p`-point QFT gate -/

/-- Embed a `p × p` unitary matrix on `ZMod p` onto computational basis states `< p` inside a
`k`-qubit gate, acting as the identity on states `≥ p`. -/
private noncomputable def gateOfSubBlock {k p : ℕ} [NeZero p] (hp : p ≤ 2 ^ k)
    (U : Matrix.unitaryGroup (ZMod p) ℂ) : Gate k :=
  let e : (Fin k → Bool) ≃ ZMod p ⊕ {v : Fin k → Bool // ¬ bitsToNat v < p} :=
    { toFun := fun v =>
        if h : bitsToNat v < p then Sum.inl (bitsToNat v : ZMod p) else Sum.inr ⟨v, h⟩
      invFun := Sum.elim (fun c => natToBits k c.val) Subtype.val
      left_inv := fun v => by
        dsimp only
        split_ifs with h
        · simp [ZMod.val_natCast_of_lt h, natToBits_bitsToNat]
        · rfl
      right_inv := by
        rintro (c | ⟨v, hv⟩)
        · have hc : bitsToNat (natToBits k c.val) = c.val :=
            bitsToNat_natToBits (lt_of_lt_of_le c.val_lt hp)
          simp [hc, c.val_lt]
        · simp [hv] }
  let B : Matrix (ZMod p ⊕ {v : Fin k → Bool // ¬ bitsToNat v < p})
      (ZMod p ⊕ {v : Fin k → Bool // ¬ bitsToNat v < p}) ℂ :=
    Matrix.fromBlocks (U : Matrix (ZMod p) (ZMod p) ℂ) 0 0 1
  have hB : B ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    dsimp only [B]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, ← Matrix.star_eq_conjTranspose, star_one,
      Matrix.mem_unitaryGroup_iff.mp U.property, Matrix.fromBlocks_one]
  ⟨B.submatrix e e, Matrix.submatrix_equiv_mem_unitary.mpr hB⟩

/-- The `p`-point Quantum Fourier Transform gate embedded in `Nat.clog 2 p` qubits: acts as the
exact `p`-point QFT on computational basis states `< p` and as the identity on states `≥ p`. -/
noncomputable def pQftGate (p : ℕ) (hp : 2 ≤ p) : Gate (Nat.clog 2 p) :=
  letI : NeZero p := ⟨by omega⟩
  gateOfSubBlock (Nat.le_pow_clog (by omega : 1 < 2) p) (qft p)

theorem pQftGate_apply (p : ℕ) (hp : 2 ≤ p) (y x : Fin (Nat.clog 2 p) → Bool) :
    (pQftGate p hp : Matrix (Fin (Nat.clog 2 p) → Bool) (Fin (Nat.clog 2 p) → Bool) ℂ) y x =
      if bitsToNat y < p ∧ bitsToNat x < p then
        ((Real.sqrt p : ℂ)⁻¹) * pRoot p ((bitsToNat y * bitsToNat x : ℕ) : ℤ)
      else if y = x then 1 else 0 := by
  let : NeZero p := ⟨by omega⟩
  dsimp only [pQftGate, gateOfSubBlock, Matrix.submatrix_apply, Equiv.coe_fn_mk]
  by_cases hy : bitsToNat y < p <;> by_cases hx : bitsToNat x < p
  · simp only [hy, hx, ↓reduceDIte, and_self, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
      qft_apply_eq_exp, ZMod.val_natCast_of_lt hy, ZMod.val_natCast_of_lt hx, pRoot]
    rw [div_eq_mul_inv, mul_comm]
    congr 2
    push_cast
    ring
  · have hne : y ≠ x := fun h => hx (h ▸ hy)
    simp only [hy, hx, ↓reduceDIte, and_false, ↓reduceIte, hne, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
  · have hne : y ≠ x := fun h => hy (h ▸ hx)
    simp only [hy, hx, ↓reduceDIte, false_and, ↓reduceIte, hne, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
  · simp only [hy, hx, ↓reduceDIte, and_self, ↓reduceIte, Matrix.fromBlocks_apply₂₂,
      Matrix.one_apply, Subtype.mk.injEq]

/-! ### Shifted `p`-cat state and `p`-GHZ state -/

/-- The shifted `p`-cat state on `n` registers of `Nat.clog 2 p` qubits:
`(1 / √p) ∑_{a : Fin p} |a + s_0 (mod p), …, a + s_{n-1} (mod p)⟩`. -/
@[expose] noncomputable def shiftedCatState (p n : ℕ) (s : Fin n → Fin p) :
    Qubits (n * Nat.clog 2 p) :=
  ((Real.sqrt p : ℂ)⁻¹) •
    ∑ a : Fin p, ket (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p)

/-- The canonical `p`-GHZ state on `n` registers of `Nat.clog 2 p` qubits (`s = 0`). -/
@[expose] noncomputable def pGHzState (p n : ℕ) (hp : 2 ≤ p) : Qubits (n * Nat.clog 2 p) :=
  shiftedCatState p n (fun _ => ⟨0, by omega⟩)

/-- Helper: distinct values of `a : Fin p` yield distinct basis strings when `1 ≤ n`. -/
private theorem shiftedCatBasis_injective {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (s : Fin n → Fin p) :
    Function.Injective (fun a : Fin p =>
      encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p) := by
  let : NeZero p := ⟨by omega⟩
  intro a₁ a₂ h
  have h0 := congrArg (fun z => decodeRegs z ⟨0, hn⟩) h
  have hlt (a : Fin p) (i : Fin n) : (a.val + (s i).val) % p < 2 ^ Nat.clog 2 p :=
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.le_pow_clog (by omega) p)
  rw [decodeRegs_encodeRegs _ (hlt a₁), decodeRegs_encodeRegs _ (hlt a₂)] at h0
  exact add_right_cancel (Fin.ext (by simpa only [Fin.val_add] using h0) :
    a₁ + s ⟨0, hn⟩ = a₂ + s ⟨0, hn⟩)

theorem norm_shiftedCatState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) (s : Fin n → Fin p) :
    ‖shiftedCatState p n s‖ = 1 := by
  have horth : Orthonormal ℂ (fun a : Fin p =>
      ket (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p)) :=
    EuclideanSpace.orthonormal_single.comp _ (shiftedCatBasis_injective hp hn s)
  have hsum_sq : ‖∑ a : Fin p,
      ket (encodeRegs n (Nat.clog 2 p) fun i => (a.val + (s i).val) % p)‖ ^ 2 = (p : ℝ) := by
    have hinner := horth.inner_sum (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ)) Finset.univ
    simp only [one_smul, map_one, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, inner_self_eq_norm_sq_to_K] at hinner
    simpa only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      Complex.ofReal_inj] using hinner
  have hsq : ‖shiftedCatState p n s‖ ^ 2 = 1 := by
    rw [shiftedCatState, norm_smul, mul_pow, hsum_sq, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  nlinarith [norm_nonneg (shiftedCatState p n s)]

theorem norm_pGHzState (p n : ℕ) (hp : 2 ≤ p) (hn : 1 ≤ n) :
    ‖pGHzState p n hp‖ = 1 :=
  norm_shiftedCatState p n hp hn _

/-- Cyclic shift invariance of `shiftedCatState`: shifting all offsets `s i` by `+c (mod p)` leaves
the state unchanged. -/
theorem shiftedCatState_shift (p n : ℕ) (hp : 2 ≤ p) (s : Fin n → Fin p) (c : Fin p) :
    shiftedCatState p n (fun i => ⟨((s i).val + c.val) % p, Nat.mod_lt _ (by omega)⟩) =
      shiftedCatState p n s := by
  let : NeZero p := ⟨by omega⟩
  unfold shiftedCatState
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun a => ?_
  congr 2
  funext i
  change (a.val + ((s i).val + c.val) % p) % p = ((a + c).val + (s i).val) % p
  rw [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1
  omega

/-- Subtracting a constant offset `c` modulo `p` from every coordinate leaves `shiftedCatState`
unchanged (normalizing `s` to `0` on any monochromatic subset `{i | s i = c}`). -/
theorem shiftedCatState_sub_shift (p n : ℕ) (hp : 2 ≤ p) (s : Fin n → Fin p) (c : Fin p) :
    shiftedCatState p n (fun i => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩) =
      shiftedCatState p n s := by
  let : NeZero p := ⟨by omega⟩
  rw [← shiftedCatState_shift p n hp
    (fun i => ⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩) c]
  congr 1
  funext i
  have hc := c.isLt
  have hsub : (⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = s i - c :=
    Fin.ext <| by
      dsimp only
      rw [Fin.val_sub]
      congr 1
      omega
  have hadd : (⟨((s i).val + p - c.val) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) + c = s i := by
    rw [hsub, sub_add_cancel]
  exact Fin.ext (by simpa only [Fin.val_add] using congrArg Fin.val hadd)

end Cslib.Quantum
