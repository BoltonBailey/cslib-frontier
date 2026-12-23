/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.DyadicCode
public import CslibFrontier.Computability.Circuit.Quantum.Synthesis.RealRotation.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.PolyTime.FixedPointExp
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive approximate real-rotation synthesis over Hadamard and Toffoli gates

This module instantiates the two-reflection circuit family
`Cslib.Quantum.Synthesis.ctrlRealRotCodes` (re-exported from
`CslibFrontier.Computability.Circuit.Quantum.Synthesis.RealRotation.Basic`) with computable
round-count selection over the native finite gate set `Cslib.Quantum.GateCode`
(`{H, NOT, CNOT, Toffoli}`). It yields single-qubit and multi-controlled real plane rotations
`rotY (2 * α)` (`[[cos α, -sin α], [sin α, cos α]]`) with zero global phase,
`4 * k + |ctrls| + 2` clean ancillas, `O((k + 1) * 2 ^ k + |ctrls|)` gates, and `ℓ²` error at most
`14 / 2 ^ k` (hence `O((1 / ε) log (1 / ε) + |ctrls|)` gates and `poly(1 / ε)` classical generation
time), following the Grover-reflection route of [Shi][Shi2003], §4.2 (see also [Grover][Grover1996])
and supporting uniform quantum-circuit synthesis for Regev's quantum lattice reduction
([Regev][Regev2009]).

## Parameter selection

For `γ = Real.arcsin (1 / 2 ^ k)`, Jordan's inequality and `Real.sin_ge_sub_cube` give
`0 ≤ γ - 2 ^ (-k) ≤ 2 ^ (-3k)`, so no `arcsin` evaluation is needed. Reusing
`Cslib.FixedPointExp.piApprox` and binary reduction of `num : ℤ` modulo `2 ^ logDen` selects
`rStar = piApprox k / 4 ≤ 2 ^ k` and `r < 2 * 2 ^ k` for `dyadicAngle num logDen`, yielding `ℓ²`
error at most `14 / 2 ^ k` for all `k : ℕ` (including `k = 0`) and `ComputableInPolyTime`
generation from unary `2 ^ k` (or unary `invEps` at `k = Nat.clog 2 invEps + 4`), binary `num`
(`encIntBin`), and unary `logDen` and wire indices.

## Scope

This module gives `poly(1 / ε)`-gate, `O(log (1 / ε) + |ctrls|)`-ancilla synthesis of real
rotations (not ancilla-free `polylog(1 / ε)` Solovay–Kitaev synthesis). Compiling full
`Cslib.Quantum.DyadicGateCode` circuits through `Cslib.Quantum.realEncode` is outside this module's
scope, and this module is not registered in `CslibFrontierResults/`.

## Main definitions

* `Cslib.Quantum.Synthesis.dyadicRealRotCodes`: computable gate codes for `dyadicAngle num logDen`.

## Main results

* `Cslib.Quantum.Synthesis.wellFormed_dyadicRealRotCodes`,
  `Cslib.Quantum.Synthesis.mem_qubits_dyadicRealRotCodes`,
  `Cslib.Quantum.Synthesis.length_dyadicRealRotCodes_le`,
  `Cslib.Quantum.Synthesis.length_dyadicRealRotCodes_invEps_le`: well-formedness, wire footprint,
  and explicit `O((k + 1) * 2 ^ k + |ctrls|)` and `O(invEps * log invEps + |ctrls|)` gate counts.
* `Cslib.Quantum.Synthesis.eval_dyadicRealRotCodes_eq_self_of_inactive`,
  `Cslib.Quantum.Synthesis.eval_dyadicRealRotCodes_of_dvd`: exact identity on inactive control
  branches and on full-turn dyadic angles (`2 ^ logDen ∣ num`).
* `Cslib.Quantum.Synthesis.norm_eval_dyadicRealRotCodes_sub_le`,
  `Cslib.Quantum.Synthesis.norm_eval_dyadicRealRotCodes_invEps_sub_le`: explicit `14 / 2 ^ k` and
  `ε`-accuracy `ℓ²` error bounds.
* `Cslib.Quantum.Synthesis.exists_ctrlRealRotCodes_approx`: `ε > 0` round-count existence for
  arbitrary real angles `α : ℝ`.
* `Cslib.Quantum.Synthesis.computableInPolyTime_dyadicRealRotCodes`,
  `Cslib.Quantum.Synthesis.computableInPolyTime_dyadicRealRotCodes_invEps`: native multi-tape
  Turing machine polynomial-time uniformity certificates.

## References

* [Y. Shi, *Both Toffoli and Controlled-NOT need little help to do universal quantum
  computation*][Shi2003], §4.2 (arXiv:quant-ph/0205115v2)
* [L. K. Grover, *A fast quantum mechanical algorithm for database search*][Grover1996]
* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009]
-/

namespace Cslib.Quantum.Synthesis

open GateCode Turing.MultiTapeTM

public section

variable {W : ℕ}

/-! ### 1. Computable dyadic parameter selection and `ε`-accuracy bounds -/

private theorem rotY_two_mul_add_int_mul_two_pi (α : ℝ) (n : ℤ) :
    rotY (2 * (α + (n : ℝ) * (2 * Real.pi))) = rotY (2 * α) := by
  apply Subtype.ext
  ext y x
  simp only [rotY_apply, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
    Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private theorem inv_two_pow_le_half {k : ℕ} (hk : 1 ≤ k) : 1 / (2 : ℝ) ^ k ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num)
    (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)

private theorem arcsin_inv_two_pow_sub_bounds (k : ℕ) :
    0 ≤ Real.arcsin (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k ∧
      Real.arcsin (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k ≤ (1 / (2 : ℝ) ^ k) ^ 3 := by
  set t : ℝ := 1 / (2 : ℝ) ^ k
  set γ : ℝ := Real.arcsin t
  have ht0 : 0 ≤ t := by positivity
  have hγ0 : 0 ≤ γ := Real.arcsin_nonneg.mpr ht0
  have hsin : Real.sin γ = t :=
    Real.sin_arcsin (by linarith) (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  refine ⟨by linarith [Real.sin_le hγ0], ?_⟩
  have hjord : 2 / Real.pi * γ ≤ t := hsin ▸ Real.mul_le_sin hγ0 (Real.arcsin_le_pi_div_two t)
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hjord
  have hγ_le : γ ≤ (3.15 / 2) * t := by nlinarith [Real.pi_lt_d2]
  have hcube : γ ^ 3 ≤ ((3.15 / 2) * t) ^ 3 := pow_le_pow_left₀ hγ0 hγ_le 3
  have hsub : γ - γ ^ 3 / 6 ≤ t := hsin ▸ Real.sin_ge_sub_cube hγ0
  nlinarith [show 0 ≤ t ^ 3 by positivity]

private def groverQuarterRounds (k : ℕ) : ℕ := FixedPointExp.piApprox k / 4

private def dyadicRotRounds (k : ℕ) (num : ℤ) (logDen : ℕ) : ℕ :=
  (num % ((2 ^ logDen : ℕ) : ℤ)).toNat * FixedPointExp.piApprox k / 2 ^ (logDen + 1)

/-- Computable `{H, NOT, CNOT, Toffoli}` gate-code circuit approximating the `ctrls`-controlled
dyadic real rotation `rotY (2 * dyadicAngle num logDen)` on qubit `q` to `ℓ²` error at most
`14 / 2 ^ k`, using `realRotAncillas ctrls.length k` clean ancillas starting at `base`. -/
def dyadicRealRotCodes (ctrls : List ℕ) (q base k : ℕ) (num : ℤ) (logDen : ℕ) : List GateCode :=
  ctrlRealRotCodes ctrls q base k (dyadicRotRounds k num logDen) (groverQuarterRounds k)

private theorem abs_piApprox_sub_le (k : ℕ) :
    |(FixedPointExp.piApprox k : ℝ) - (2 : ℝ) ^ k * Real.pi| ≤ 1 := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h := FixedPointExp.abs_piApprox_div_sub_pi_le k
  rw [_root_.zpow_neg, zpow_natCast, ← one_div] at h
  have hmul : |(FixedPointExp.piApprox k : ℝ) - (2 : ℝ) ^ k * Real.pi| =
      (2 : ℝ) ^ k * |(FixedPointExp.piApprox k : ℝ) / (2 : ℝ) ^ k - Real.pi| := by
    rw [← abs_of_pos h2, ← abs_mul, abs_of_pos h2, mul_sub, mul_div_cancel₀ _ h2.ne']
  rw [hmul]
  exact (mul_le_mul_of_nonneg_left h h2.le).trans_eq (mul_one_div_cancel h2.ne')

private theorem groverQuarterRounds_le (k : ℕ) : groverQuarterRounds k ≤ 2 ^ k := by
  have := FixedPointExp.piApprox_le_four_mul k
  simp only [groverQuarterRounds]
  omega

private theorem dyadicRotRounds_lt (k : ℕ) (num : ℤ) (logDen : ℕ) :
    dyadicRotRounds k num logDen < 2 * 2 ^ k := by
  have hrem : (num % ((2 ^ logDen : ℕ) : ℤ)).toNat < 2 ^ logDen := by
    have := Int.emod_lt_of_pos num
      (by exact_mod_cast Nat.two_pow_pos logDen : (0 : ℤ) < ((2 ^ logDen : ℕ) : ℤ))
    omega
  refine Nat.div_lt_of_lt_mul ?_
  calc (num % ((2 ^ logDen : ℕ) : ℤ)).toNat * FixedPointExp.piApprox k
      ≤ (num % ((2 ^ logDen : ℕ) : ℤ)).toNat * (4 * 2 ^ k) :=
        Nat.mul_le_mul_left _ (FixedPointExp.piApprox_le_four_mul k)
    _ < 2 ^ logDen * (4 * 2 ^ k) := Nat.mul_lt_mul_of_pos_right hrem (by positivity)
    _ = 2 ^ (logDen + 1) * (2 * 2 ^ k) := by
        rw [pow_succ]
        ring

private theorem grover_drift_bounds {k : ℕ} (hk : 1 ≤ k) {m c : ℝ} (hm0 : 0 ≤ m)
    (hm : m ≤ c * (2 : ℝ) ^ k) :
    0 ≤ m * (Real.arcsin (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k) ∧
      m * (Real.arcsin (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k) ≤ (c / 2) * (1 / (2 : ℝ) ^ k) := by
  set t : ℝ := 1 / (2 : ℝ) ^ k
  obtain ⟨hlo, hhi⟩ := arcsin_inv_two_pow_sub_bounds k
  have ht_pos : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := mul_one_div_cancel (by positivity)
  have hc0 : 0 ≤ c := by nlinarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
  refine ⟨mul_nonneg hm0 hlo, ?_⟩
  calc m * (Real.arcsin t - t)
      ≤ (c * (2 : ℝ) ^ k) * t ^ 3 := mul_le_mul hm hhi hlo (by positivity)
    _ = c * ((2 : ℝ) ^ k * t) * t * t := by ring
    _ = c * t * t := by rw [h2t, mul_one]
    _ ≤ (c / 2) * t :=
        (mul_le_mul_of_nonneg_left (inv_two_pow_le_half hk) (mul_nonneg hc0 ht_pos.le)).trans_eq
          (by ring)

private theorem abs_groverQuarterRounds_err {k : ℕ} (hk : 1 ≤ k) :
    |2 * (groverQuarterRounds k : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ k) - Real.pi / 2| ≤
      2 / (2 : ℝ) ^ k := by
  set t : ℝ := 1 / (2 : ℝ) ^ k
  set P : ℕ := FixedPointExp.piApprox k
  set rs : ℕ := groverQuarterRounds k
  have ht_pos : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := mul_one_div_cancel (by positivity)
  have hrs_le : (rs : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast groverQuarterRounds_le k
  obtain ⟨hd_lo, hd_hi⟩ := grover_drift_bounds hk (m := 2 * (rs : ℝ)) (c := 2)
    (by positivity) (by linarith)
  have hlo : (P : ℝ) ≤ 4 * (rs : ℝ) + 3 := by
    exact_mod_cast (by
      simp only [rs, groverQuarterRounds, P]
      omega : P ≤ 4 * rs + 3)
  have hhi : 4 * (rs : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (by
      simp only [rs, groverQuarterRounds, P]
      omega : 4 * rs ≤ P)
  obtain ⟨hP_lo, hP_hi⟩ := abs_le.mp (abs_piApprox_sub_le k)
  have hsplit : 2 * (rs : ℝ) * Real.arcsin t - Real.pi / 2 =
      2 * (rs : ℝ) * (Real.arcsin t - t) +
        (t / 2) * (4 * (rs : ℝ) - (2 : ℝ) ^ k * Real.pi) := by
    rw [show Real.pi / 2 = ((2 : ℝ) ^ k * t) * (Real.pi / 2) by rw [h2t, one_mul]]
    ring
  rw [hsplit, show (2 : ℝ) / (2 : ℝ) ^ k = 2 * t by simp [t, div_eq_mul_inv], abs_le]
  constructor <;> nlinarith

private theorem abs_dyadicRotRounds_err {k : ℕ} (hk : 1 ≤ k) (num : ℤ) (logDen : ℕ) :
    |4 * (dyadicRotRounds k num logDen : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ k) -
      dyadicAngle (num % ((2 ^ logDen : ℕ) : ℤ)) logDen| ≤ 6 / (2 : ℝ) ^ k := by
  set t : ℝ := 1 / (2 : ℝ) ^ k
  set rem : ℕ := (num % ((2 ^ logDen : ℕ) : ℤ)).toNat
  set P : ℕ := FixedPointExp.piApprox k
  set D : ℕ := 2 ^ (logDen + 1)
  set r : ℕ := dyadicRotRounds k num logDen
  have ht_pos : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := mul_one_div_cancel (by positivity)
  have hD0 : (0 : ℝ) < (D : ℝ) := by positivity
  have hrem_cast : ((num % ((2 ^ logDen : ℕ) : ℤ) : ℤ) : ℝ) = (rem : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg
      (Int.emod_nonneg num (by exact_mod_cast (Nat.two_pow_pos logDen).ne'))).symm
  have hfrac : (rem : ℝ) / (D : ℝ) ≤ 1 / 2 := by
    have hlt := Int.emod_lt_of_pos num
      (by exact_mod_cast Nat.two_pow_pos logDen : (0 : ℤ) < ((2 ^ logDen : ℕ) : ℤ))
    have h2 : (2 * rem : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (by
        simp only [D, pow_succ]
        omega : 2 * rem ≤ D)
    rw [div_le_div_iff₀ hD0 (by norm_num)]
    linarith
  obtain ⟨hdiv_lo, hdiv_hi⟩ := FixedPointExp.cast_div_bounds (rem * P) D
  rw [Nat.cast_mul] at hdiv_lo hdiv_hi
  change (r : ℝ) ≤ (rem : ℝ) * (P : ℝ) / (D : ℝ) at hdiv_lo
  change (rem : ℝ) * (P : ℝ) / (D : ℝ) < (r : ℝ) + 1 at hdiv_hi
  have hP_err : |(rem : ℝ) * (P : ℝ) / (D : ℝ) -
      (rem : ℝ) * ((2 : ℝ) ^ k * Real.pi) / (D : ℝ)| ≤ 1 / 2 := by
    rw [← sub_div, ← mul_sub, mul_div_right_comm, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul hfrac (abs_piApprox_sub_le k) (abs_nonneg _) (by norm_num)).trans_eq
      (mul_one _)
  obtain ⟨hPe_lo, hPe_hi⟩ := abs_le.mp hP_err
  have hr_le : (r : ℝ) ≤ 2 * (2 : ℝ) ^ k := by exact_mod_cast (dyadicRotRounds_lt k num logDen).le
  obtain ⟨hd_lo, hd_hi⟩ := grover_drift_bounds hk (m := 4 * (r : ℝ)) (c := 8)
    (by positivity) (by linarith)
  have hα : dyadicAngle (num % ((2 ^ logDen : ℕ) : ℤ)) logDen =
      4 * t * ((rem : ℝ) * ((2 : ℝ) ^ k * Real.pi) / (D : ℝ)) := by
    rw [dyadicAngle, hrem_cast, show (D : ℝ) = (2 : ℝ) ^ logDen * 2 by simp [D, pow_succ],
      show 4 * t * ((rem : ℝ) * ((2 : ℝ) ^ k * Real.pi) / ((2 : ℝ) ^ logDen * 2)) =
        ((2 : ℝ) ^ k * t) * (2 * Real.pi * (rem : ℝ) / (2 : ℝ) ^ logDen) by ring, h2t, one_mul]
  rw [hα, show 4 * (r : ℝ) * Real.arcsin t -
      4 * t * ((rem : ℝ) * ((2 : ℝ) ^ k * Real.pi) / (D : ℝ)) =
      4 * (r : ℝ) * (Real.arcsin t - t) +
        4 * t * ((r : ℝ) - (rem : ℝ) * ((2 : ℝ) ^ k * Real.pi) / (D : ℝ)) by ring,
    show (6 : ℝ) / (2 : ℝ) ^ k = 6 * t by simp [t, div_eq_mul_inv], abs_le]
  constructor <;> nlinarith

/-- Every gate emitted by `dyadicRealRotCodes` is well formed on `W` qubits. -/
theorem wellFormed_dyadicRealRotCodes {ctrls : List ℕ} {q base k : ℕ} (num : ℤ) (logDen : ℕ)
    (hq : q < base) (hctrls : ∀ c ∈ ctrls, c < base)
    (hW : base + realRotAncillas ctrls.length k ≤ W) :
    ∀ g ∈ dyadicRealRotCodes ctrls q base k num logDen, g.WellFormed W :=
  wellFormed_ctrlRealRotCodes _ _ hq hctrls hW

/-- Every wire touched by `dyadicRealRotCodes` lies in `ctrls`, `{q}`, or the ancilla block
`[base, base + realRotAncillas ctrls.length k)`. -/
theorem mem_qubits_dyadicRealRotCodes {ctrls : List ℕ} {q base k : ℕ} {num : ℤ} {logDen : ℕ}
    {g : GateCode} (hg : g ∈ dyadicRealRotCodes ctrls q base k num logDen) {u : ℕ}
    (hu : u ∈ g.qubits) :
    u ∈ ctrls ∨ u = q ∨ (base ≤ u ∧ u < base + realRotAncillas ctrls.length k) :=
  mem_qubits_ctrlRealRotCodes hg hu

/-- Explicit `O((k + 1) * 2 ^ k + |ctrls|)` gate-count bound for `dyadicRealRotCodes`. -/
theorem length_dyadicRealRotCodes_le (ctrls : List ℕ) (q base k : ℕ) (num : ℤ) (logDen : ℕ) :
    (dyadicRealRotCodes ctrls q base k num logDen).length ≤
      132 * (k + 1) * 2 ^ k + 12 * ctrls.length := by
  have hr := dyadicRotRounds_lt k num logDen
  have hrs := groverQuarterRounds_le k
  exact (length_ctrlRealRotCodes_le ctrls q base k _ _).trans (by nlinarith)

/-- Explicit `O(invEps * log invEps + |ctrls|)` gate-count bound for `dyadicRealRotCodes` at
precision `k = Nat.clog 2 invEps + 4`. -/
theorem length_dyadicRealRotCodes_invEps_le (ctrls : List ℕ) (q base : ℕ) {invEps : ℕ}
    (hN : 0 < invEps) (num : ℤ) (logDen : ℕ) :
    (dyadicRealRotCodes ctrls q base (Nat.clog 2 invEps + 4) num logDen).length ≤
      4224 * (Nat.clog 2 invEps + 5) * invEps + 12 * ctrls.length := by
  have hpow : 2 ^ Nat.clog 2 invEps ≤ 2 * invEps := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with h1 | hgt
    · simp [← h1]
    · have hlt : 2 ^ (Nat.clog 2 invEps - 1) < invEps := Nat.pow_pred_clog_lt_self 2 hgt
      have : 2 ^ Nat.clog 2 invEps = 2 * 2 ^ (Nat.clog 2 invEps - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.clog_pos one_lt_two hgt), pow_succ']
      omega
  have hpow4 : 2 ^ (Nat.clog 2 invEps + 4) ≤ 32 * invEps := by
    rw [pow_add]
    norm_num
    omega
  exact (length_dyadicRealRotCodes_le ctrls q base (Nat.clog 2 invEps + 4) num logDen).trans
    (by nlinarith)

/-- `dyadicRealRotCodes` acts as the exact identity on inactive control branches whenever the
scratch ancillas are zero. -/
theorem eval_dyadicRealRotCodes_eq_self_of_inactive {ctrls : List ℕ} {q base k : ℕ}
    (num : ℤ) (logDen : ℕ) (hq_mem : q ∉ ctrls) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    {ψ : Qubits W}
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → ctrls.all (readBit y) = false ∧
      ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    Circuit.eval (Circuit.ofCodes W (dyadicRealRotCodes ctrls q base k num logDen)) ψ = ψ :=
  eval_ctrlRealRotCodes_eq_self_of_inactive _ _ hq_mem hq hctrls hW hψ

/-- `dyadicRealRotCodes` acts as the exact identity for every full-turn dyadic angle
(`2 ^ logDen ∣ num`, in particular `num = 0`) whenever the scratch ancillas are zero (for
arbitrary `ctrls`, which may repeat wires or contain `q`). -/
theorem eval_dyadicRealRotCodes_of_dvd {ctrls : List ℕ} {q base k : ℕ} {num : ℤ} {logDen : ℕ}
    (hdvd : ((2 ^ logDen : ℕ) : ℤ) ∣ num) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    {ψ : Qubits W}
    (hψ : ∀ y, ψ.ofLp y ≠ 0 →
      ∀ i, base + 2 * k ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    Circuit.eval (Circuit.ofCodes W (dyadicRealRotCodes ctrls q base k num logDen)) ψ = ψ := by
  have hr0 : dyadicRotRounds k num logDen = 0 := by
    rw [dyadicRotRounds, Int.emod_eq_zero_of_dvd hdvd]
    simp
  rw [dyadicRealRotCodes, hr0]
  exact eval_ctrlRealRotCodes_zero _ hq hctrls hW hψ

/-- **Explicit `14 / 2 ^ k` error bound for `dyadicRealRotCodes`**: on any `W`-qubit state `ψ`
whose ancilla block `[base, base + realRotAncillas ctrls.length k)` is zero, `dyadicRealRotCodes`
approximates `ctrlRotY ctrls q (2 * dyadicAngle num logDen)` within `(14 / 2 ^ k) * ‖ψ‖` in `ℓ²`
norm, for all `k : ℕ`, `num : ℤ`, and `logDen : ℕ`. -/
theorem norm_eval_dyadicRealRotCodes_sub_le {ctrls : List ℕ} {q base k : ℕ}
    (num : ℤ) (logDen : ℕ) (hq_mem : q ∉ ctrls) (hq : q < base)
    (hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
    (ψ : Qubits W)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 →
      ∀ i, base ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) :
    ‖Circuit.eval (Circuit.ofCodes W (dyadicRealRotCodes ctrls q base k num logDen)) ψ -
        ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
          (2 * dyadicAngle num logDen) ψ‖ ≤ (14 / (2 : ℝ) ^ k) * ‖ψ‖ := by
  let qf : Fin W := ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · calc _ ≤ ‖Circuit.eval (Circuit.ofCodes W (dyadicRealRotCodes ctrls q base 0 num logDen)) ψ‖ +
          ‖ctrlRotY ctrls qf (2 * dyadicAngle num logDen) ψ‖ := norm_sub_le _ _
      _ = 2 * ‖ψ‖ := by rw [Circuit.norm_eval, norm_ctrlRotY hq_mem, two_mul]
      _ ≤ (14 / (2 : ℝ) ^ 0) * ‖ψ‖ := by
        norm_num
        linarith [norm_nonneg ψ]
  · set M : ℤ := ((2 ^ logDen : ℕ) : ℤ)
    have hper : dyadicAngle num logDen =
        dyadicAngle (num % M) logDen + ((num / M : ℤ) : ℝ) * (2 * Real.pi) := by
      have hdm : (num : ℝ) = ((num % M : ℤ) : ℝ) + (2 : ℝ) ^ logDen * ((num / M : ℤ) : ℝ) := by
        simpa [M] using congrArg (Int.cast (R := ℝ)) (Int.emod_add_mul_ediv num M).symm
      have h2ne : (2 : ℝ) ^ logDen ≠ 0 := by positivity
      simp only [dyadicAngle, hdm]
      field_simp
    have hrot : ctrlRotY ctrls qf (2 * dyadicAngle num logDen) =
        ctrlRotY ctrls qf (2 * dyadicAngle (num % M) logDen) := by
      dsimp only [ctrlRotY]
      rw [hper, rotY_two_mul_add_int_mul_two_pi]
    rw [hrot]
    refine (norm_eval_ctrlRealRotCodes_sub_le _ _ (dyadicAngle (num % M) logDen)
      hq_mem hq hctrls hW ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ))
    have h1 := abs_groverQuarterRounds_err hk
    have h2 : |4 * (dyadicRotRounds k num logDen : ℝ) * Real.arcsin (1 / (2 : ℝ) ^ k) -
        dyadicAngle (num % M) logDen| ≤ 6 / (2 : ℝ) ^ k := abs_dyadicRotRounds_err hk num logDen
    linarith [show 4 * (2 / (2 : ℝ) ^ k) + 6 / (2 : ℝ) ^ k = 14 / (2 : ℝ) ^ k by ring]

private theorem fourteen_div_two_pow_clog_le {invEps : ℕ} {ε : ℝ} (hN : 1 ≤ (invEps : ℝ) * ε) :
    14 / (2 : ℝ) ^ (Nat.clog 2 invEps + 4) ≤ ε := by
  have hNpos : (0 : ℝ) < (invEps : ℝ) := by
    rcases Nat.eq_zero_or_pos invEps with rfl | h
    · norm_num at hN
    · exact Nat.cast_pos.mpr h
  have hεpos : 0 < ε := by nlinarith
  have hclog : (invEps : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 invEps := by
    exact_mod_cast Nat.le_pow_clog one_lt_two invEps
  rw [div_le_iff₀ (by positivity), pow_add]
  norm_num
  nlinarith

/-- **`ε`-accuracy bound for `dyadicRealRotCodes`**: whenever `1 ≤ invEps * ε` (for instance
`ε = 1 / invEps` with `0 < invEps`, or `invEps = ⌈1 / ε⌉₊` for any `0 < ε`), choosing
`k = Nat.clog 2 invEps + 4` gives `ℓ²` error at most `ε * ‖ψ‖`. -/
theorem norm_eval_dyadicRealRotCodes_invEps_sub_le {ctrls : List ℕ} {q base invEps : ℕ}
    {ε : ℝ} (hN : 1 ≤ (invEps : ℝ) * ε) (num : ℤ) (logDen : ℕ)
    (hq_mem : q ∉ ctrls) (hq : q < base) (hctrls : ∀ c ∈ ctrls, c < base)
    (hW : base + realRotAncillas ctrls.length (Nat.clog 2 invEps + 4) ≤ W) (ψ : Qubits W)
    (hψ : ∀ y, ψ.ofLp y ≠ 0 → ∀ i, base ≤ i →
      i < base + realRotAncillas ctrls.length (Nat.clog 2 invEps + 4) → readBit y i = false) :
    ‖Circuit.eval (Circuit.ofCodes W
        (dyadicRealRotCodes ctrls q base (Nat.clog 2 invEps + 4) num logDen)) ψ -
      ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩
        (2 * dyadicAngle num logDen) ψ‖ ≤ ε * ‖ψ‖ :=
  (norm_eval_dyadicRealRotCodes_sub_le num logDen hq_mem hq hctrls hW ψ hψ).trans
    (mul_le_mul_of_nonneg_right (fourteen_div_two_pow_clog_le hN) (norm_nonneg ψ))

/-- **Arbitrary real-angle `ε`-approximation**: for every `α : ℝ` and `ε > 0`, at precision
`k = Nat.clog 2 ⌈1 / ε⌉₊ + 4` there exist round counts `r < 2 * 2 ^ k` and `rStar ≤ 2 ^ k`
(independent of the register width, wires, controls, and input state) such that `ctrlRealRotCodes`
approximates `ctrlRotY ctrls q (2 * α)` within `ε * ‖ψ‖` on every ancilla-zero state `ψ`. -/
theorem exists_ctrlRealRotCodes_approx (α : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let k := Nat.clog 2 ⌈1 / ε⌉₊ + 4
    ∃ r rStar : ℕ, r < 2 * 2 ^ k ∧ rStar ≤ 2 ^ k ∧
      ∀ {W : ℕ} {ctrls : List ℕ} {q base : ℕ}
        (_hq_mem : q ∉ ctrls) (hq : q < base)
        (_hctrls : ∀ c ∈ ctrls, c < base) (hW : base + realRotAncillas ctrls.length k ≤ W)
        (ψ : Qubits W),
        (∀ y, ψ.ofLp y ≠ 0 →
          ∀ i, base ≤ i → i < base + realRotAncillas ctrls.length k → readBit y i = false) →
        ‖Circuit.eval (Circuit.ofCodes W (ctrlRealRotCodes ctrls q base k r rStar)) ψ -
          ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩ (2 * α) ψ‖ ≤
          ε * ‖ψ‖ := by
  intro k
  have hk : 1 ≤ k := by omega
  set n : ℤ := ⌊α / (2 * Real.pi)⌋
  set α₀ : ℝ := α - (n : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hα₀_nn : 0 ≤ α₀ := by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (α / (2 * Real.pi)))]
  have hα₀_lt : α₀ < 2 * Real.pi := by
    linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (α / (2 * Real.pi)))]
  set t : ℝ := 1 / (2 : ℝ) ^ k
  set γ : ℝ := Real.arcsin (1 / (2 : ℝ) ^ k)
  obtain ⟨hγ_lo, hγ_hi⟩ := arcsin_inv_two_pow_sub_bounds k
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 2 := inv_two_pow_le_half hk
  have hγ_pos : 0 < γ := by linarith
  set r : ℕ := ⌊α₀ / (4 * γ)⌋₊
  have hr1 : (r : ℝ) * (4 * γ) ≤ α₀ :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hr2 : α₀ < ((r : ℝ) + 1) * (4 * γ) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hr_lt : r < 2 * 2 ^ k := by
    have h2t : (2 : ℝ) ^ k * t = 1 := mul_one_div_cancel (by positivity)
    have h3 : (r : ℝ) < 2 * (2 : ℝ) ^ k := by nlinarith [Real.pi_lt_four]
    exact_mod_cast h3
  refine ⟨r, groverQuarterRounds k, hr_lt, groverQuarterRounds_le k, ?_⟩
  intro W ctrls q base hq_mem hq hctrls hW ψ hψ
  have hrot : ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩ (2 * α) =
      ctrlRotY ctrls ⟨q, lt_of_lt_of_le hq ((Nat.le_add_right _ _).trans hW)⟩ (2 * α₀) := by
    dsimp only [ctrlRotY]
    rw [show α = α₀ + (n : ℝ) * (2 * Real.pi) by ring, rotY_two_mul_add_int_mul_two_pi]
  rw [hrot]
  refine (norm_eval_ctrlRealRotCodes_sub_le r (groverQuarterRounds k) α₀
    hq_mem hq hctrls hW ψ hψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ψ))
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ (1 / 4) * t := by nlinarith [show t ^ 3 = t ^ 2 * t by ring]
  have hr_err : |4 * (r : ℝ) * γ - α₀| ≤ 5 * t := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrs_err := abs_groverQuarterRounds_err hk
  have h14 := fourteen_div_two_pow_clog_le
    (show 1 ≤ (⌈1 / ε⌉₊ : ℝ) * ε from (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε)))
  have ht_eq (c : ℝ) : c / (2 : ℝ) ^ k = c * t := by simp [t, div_eq_mul_inv]
  rw [ht_eq 2] at hrs_err
  rw [ht_eq 14] at h14
  change 4 * |2 * (groverQuarterRounds k : ℝ) * γ - Real.pi / 2| + |4 * (r : ℝ) * γ - α₀| ≤ ε
  linarith

/-! ### 2. Polynomial-time uniformity -/

/-- `dyadicRealRotCodes` is computable in polynomial time when `2 ^ k` (the inverse-error scale),
`ctrls`, `q`, `base`, and `logDen` are computed in unary and `num` is computed in binary
(`encIntBin`). -/
theorem computableInPolyTime_dyadicRealRotCodes {γ : Type} {enc : γ ↪ List Bool}
    {ctrls : γ → List ℕ} {q base k : γ → ℕ} {num : γ → ℤ} {logDen : γ → ℕ}
    (hctrls : ComputableInPolyTime ctrls enc (encList encUnary))
    (hq : ComputableInPolyTime q enc encUnary) (hbase : ComputableInPolyTime base enc encUnary)
    (hpow : ComputableInPolyTime (fun a => 2 ^ k a) enc encUnary)
    (hnum : ComputableInPolyTime num enc encIntBin)
    (hlogDen : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime
      (fun a => dyadicRealRotCodes (ctrls a) (q a) (base a) (k a) (num a) (logDen a))
      enc (encList encGateCode) := by
  have hk : ComputableInPolyTime k enc encUnary :=
    (ComputableInPolyTime.unary_log_two.comp hpow).of_enc_eq fun a =>
      congrArg encUnary (Nat.log_pow one_lt_two (k a)).symm
  have hpi := FixedPointExp.computableInPolyTime_piApprox.comp hk
  have hrs : ComputableInPolyTime (fun a => groverQuarterRounds (k a)) enc encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_div' hpi (ComputableInPolyTime.const 4))
      hpow (fun _ => groverQuarterRounds_le _)
  have hrem := ComputableInPolyTime.intBin_emodNat' hnum
    (ComputableInPolyTime.binary_two_pow.comp hlogDen)
  have hden : ComputableInPolyTime (fun a => 2 ^ (logDen a + 1)) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by polytime)
  have hr : ComputableInPolyTime (fun a => dyadicRotRounds (k a) (num a) (logDen a))
      enc encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded
      (ComputableInPolyTime.binary_div' (by polytime) hden)
      (bound := fun a => 2 * 2 ^ k a) (by polytime) (fun _ => (dyadicRotRounds_lt _ _ _).le)
  exact computableInPolyTime_ctrlRealRotCodes hctrls hq hbase hk hr hrs

/-- **Uniform `poly(1 / ε)` generation**: `dyadicRealRotCodes` at precision
`k = Nat.clog 2 invEps + 4` is computable in polynomial time from unary `invEps`, `ctrls`, `q`,
`base`, `logDen`, and binary `num` (`encIntBin`). -/
theorem computableInPolyTime_dyadicRealRotCodes_invEps {γ : Type} {enc : γ ↪ List Bool}
    {ctrls : γ → List ℕ} {q base invEps : γ → ℕ} {num : γ → ℤ} {logDen : γ → ℕ}
    (hctrls : ComputableInPolyTime ctrls enc (encList encUnary))
    (hq : ComputableInPolyTime q enc encUnary) (hbase : ComputableInPolyTime base enc encUnary)
    (hinvEps : ComputableInPolyTime invEps enc encUnary)
    (hnum : ComputableInPolyTime num enc encIntBin)
    (hlogDen : ComputableInPolyTime logDen enc encUnary) :
    ComputableInPolyTime
      (fun a => dyadicRealRotCodes (ctrls a) (q a) (base a)
        (Nat.clog 2 (invEps a) + 4) (num a) (logDen a))
      enc (encList encGateCode) := by
  have hc := ComputableInPolyTime.unary_pow_clog_const hinvEps 2 2
  have hpow : ComputableInPolyTime (fun a => 2 ^ (Nat.clog 2 (invEps a) + 4)) enc encUnary :=
    (ComputableInPolyTime.unary_mul' hc (ComputableInPolyTime.const 16)).of_enc_eq
      fun _ => by simp [pow_add]
  exact computableInPolyTime_dyadicRealRotCodes hctrls hq hbase hpow hnum hlogDen

end

/-! ### 3. Checked inline witnesses -/

section Witnesses

private theorem readBit_of_ket_inputState {W : ℕ} {xs : List Bool} {y : Fin W → Bool} {i : ℕ}
    (hy : (ket (inputState W xs)).ofLp y ≠ 0) (hi : xs.length ≤ i) : readBit y i = false := by
  have hyeq : y = inputState W xs := by
    by_contra hne
    exact hy (by simp [hne])
  exact hyeq ▸ readBit_inputState_of_le hi

/-- Single-qubit non-Clifford `rotY (π / 4)` (`α = π / 8 = dyadicAngle 1 4`) at `k = 8` on `35`
qubits, plus the `k = 0` boundary well-formedness check. -/
private example :
    let gs := dyadicRealRotCodes [] 0 1 8 1 4
    let ψ : Qubits 35 := ket (inputState 35 [])
    (∀ g ∈ gs, g.WellFormed 35) ∧ gs.length ≤ 304128 ∧
      ‖Circuit.eval (Circuit.ofCodes 35 gs) ψ -
        unitaryEquiv (place (wire1 (0 : Fin 35)) (rotY (Real.pi / 4))) ψ‖ < 1 / 10 ∧
      (∀ g ∈ dyadicRealRotCodes [] 0 1 0 1 4, g.WellFormed 3) := by
  refine ⟨wellFormed_dyadicRealRotCodes 1 4 (by omega) (by simp) (by decide),
    (length_dyadicRealRotCodes_le [] 0 1 8 1 4).trans (by norm_num), ?_,
    wellFormed_dyadicRealRotCodes 1 4 (by omega) (by simp) (by decide)⟩
  have h := norm_eval_dyadicRealRotCodes_sub_le (W := 35) (ctrls := []) (q := 0) (base := 1)
    (k := 8) 1 4 (by simp) (by omega) (by simp) (by decide)
    (ket (inputState 35 [])) (fun _ hy _ _ _ => readBit_of_ket_inputState hy (by simp))
  have hang : 2 * dyadicAngle 1 4 = Real.pi / 4 := by
    simp only [dyadicAngle, Int.cast_one]
    ring
  rw [ctrlRotY_nil, hang, norm_ket, mul_one] at h
  exact lt_of_le_of_lt h (by norm_num)

/-- One-controlled negative dyadic rotation (`α = -π / 4`) at `invEps = 10` (`37` qubits): matches
`Gate.controlled (rotY (-π / 2))` within `1 / 10` on `|1 0 0…0⟩` and is exact identity on
`|0 1 0…0⟩`. -/
private example :
    let gs := dyadicRealRotCodes [0] 1 2 (Nat.clog 2 10 + 4) (-1) 3
    let ψ₁ : Qubits 37 := ket (inputState 37 [true, false])
    let ψ₀ : Qubits 37 := ket (inputState 37 [false, true])
    (∀ g ∈ gs, g.WellFormed 37) ∧ gs.length ≤ 380172 ∧
      ‖Circuit.eval (Circuit.ofCodes 37 gs) ψ₁ -
        unitaryEquiv (place (wire2 (0 : Fin 37) 1 (by decide))
          (Gate.controlled (rotY (-(Real.pi / 2))))) ψ₁‖ ≤ 1 / 10 ∧
      Circuit.eval (Circuit.ofCodes 37 gs) ψ₀ = ψ₀ := by
  have hk : Nat.clog 2 10 = 4 := by decide
  have hW : 2 + realRotAncillas ([0] : List ℕ).length (Nat.clog 2 10 + 4) ≤ 37 := by
    rw [hk]
    decide
  refine ⟨wellFormed_dyadicRealRotCodes (-1) 3 (by omega) (by simp) hW, ?_, ?_, ?_⟩
  · refine (length_dyadicRealRotCodes_invEps_le [0] 1 2 (by omega : 0 < 10) (-1) 3).trans ?_
    rw [hk]
    norm_num
  · have h := norm_eval_dyadicRealRotCodes_invEps_sub_le (W := 37) (ctrls := [0]) (q := 1)
      (base := 2) (invEps := 10) (ε := 1 / 10) (by norm_num) (-1) 3
      (by simp) (by omega) (by simp) hW
      (ket (inputState 37 [true, false])) (fun _ hy _ h1 _ =>
        readBit_of_ket_inputState hy (by simpa using h1))
    have hang : 2 * dyadicAngle (-1) 3 = -(Real.pi / 2) := by
      simp only [dyadicAngle, Int.cast_neg, Int.cast_one]
      ring
    have hcs : ctrlRotY [0] (⟨1, by omega⟩ : Fin 37) (-(Real.pi / 2))
        (ket (inputState 37 [true, false])) =
        unitaryEquiv (place (wire2 (0 : Fin 37) 1 (by decide))
          (Gate.controlled (rotY (-(Real.pi / 2))))) (ket (inputState 37 [true, false])) :=
      ctrlRotY_singleton (c := (0 : Fin 37)) (q := (1 : Fin 37)) (by decide) _ _
    rw [hang, hcs, norm_ket, mul_one] at h
    exact h
  · exact eval_dyadicRealRotCodes_eq_self_of_inactive (-1) 3
      (by simp) (by omega) (by simp) hW fun y hy => by
        have hy' : y = inputState 37 [false, true] := by
          by_contra hne
          exact hy (by simp [hne])
        exact ⟨by simp [hy', readBit_inputState], fun i h1 _ => readBit_of_ket_inputState hy (by
          simp only [List.length_cons, List.length_nil]
          omega)⟩

/-- Two-controlled dyadic rotation (`ctrls = [0, 1]`, `q = 2`, `39` qubits): active error `< 1/10`,
inactive `|1 0 1 0…0⟩` exact identity, and full-turn `num = 0, 16` exact identity. -/
private example :
    let gs := dyadicRealRotCodes [0, 1] 2 3 8 3 4
    let ψ₁₁ : Qubits 39 := ket (inputState 39 [true, true, false])
    let ψ₁₀ : Qubits 39 := ket (inputState 39 [true, false, true])
    (∀ g ∈ gs, g.WellFormed 39) ∧
      ‖Circuit.eval (Circuit.ofCodes 39 gs) ψ₁₁ -
        ctrlRotY [0, 1] (2 : Fin 39) (2 * dyadicAngle 3 4) ψ₁₁‖ < 1 / 10 ∧
      Circuit.eval (Circuit.ofCodes 39 gs) ψ₁₀ = ψ₁₀ ∧
      Circuit.eval (Circuit.ofCodes 39 (dyadicRealRotCodes [0, 1] 2 3 8 0 4)) ψ₁₁ = ψ₁₁ ∧
      Circuit.eval (Circuit.ofCodes 39 (dyadicRealRotCodes [0, 1] 2 3 8 16 4)) ψ₁₁ = ψ₁₁ := by
  have hqm : (2 : ℕ) ∉ ([0, 1] : List ℕ) := by decide
  have hc : ∀ c ∈ ([0, 1] : List ℕ), c < 3 := by decide
  have hW : 3 + realRotAncillas ([0, 1] : List ℕ).length 8 ≤ 39 := by decide
  have hz (xs : List Bool) (hxs : xs.length ≤ 3) (y : Fin 39 → Bool)
      (hy : (ket (inputState 39 xs)).ofLp y ≠ 0) (i : ℕ) (hi : 3 ≤ i) : readBit y i = false :=
    readBit_of_ket_inputState hy (hxs.trans hi)
  refine ⟨wellFormed_dyadicRealRotCodes 3 4 (by omega) hc hW, ?_, ?_,
    eval_dyadicRealRotCodes_of_dvd (dvd_zero _) (by omega) hc hW
      (fun y hy i h1 _ => hz _ (by simp) y hy i (by omega)),
    eval_dyadicRealRotCodes_of_dvd (by decide) (by omega) hc hW
      (fun y hy i h1 _ => hz _ (by simp) y hy i (by omega))⟩
  · have h := norm_eval_dyadicRealRotCodes_sub_le 3 4 hqm (by omega) hc hW
      (ket (inputState 39 [true, true, false])) (fun y hy i h1 _ => hz _ (by simp) y hy i h1)
    rw [norm_ket, mul_one] at h
    exact lt_of_le_of_lt h (by norm_num)
  · exact eval_dyadicRealRotCodes_eq_self_of_inactive 3 4 hqm (by omega) hc hW fun y hy => by
      have hy' : y = inputState 39 [true, false, true] := by
        by_contra hne
        exact hy (by simp [hne])
      exact ⟨by simp [hy', readBit_inputState], fun i h1 _ => hz _ (by simp) y hy i (by omega)⟩

/-- Non-dyadic angle `α = π / 3` at `ε = 1 / 10` and unconditional unary-`invEps` polynomial-time
uniformity of the two-controlled dyadic rotation family. -/
private example :
    (∃ r rStar : ℕ, r < 512 ∧ rStar ≤ 256 ∧
      ‖Circuit.eval (Circuit.ofCodes 35 (ctrlRealRotCodes [] 0 1 8 r rStar))
          (ket (inputState 35 [])) -
        unitaryEquiv (place (wire1 (0 : Fin 35)) (rotY (2 * (Real.pi / 3))))
          (ket (inputState 35 []))‖ ≤ 1 / 10) ∧
    ComputableInPolyTime
      (fun invEps : ℕ => dyadicRealRotCodes [0, 1] 2 3 (Nat.clog 2 invEps + 4) 1 4)
      encUnary (encList encGateCode) := by
  refine ⟨?_, computableInPolyTime_dyadicRealRotCodes_invEps
    (ComputableInPolyTime.const [0, 1]) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 3) ComputableInPolyTime.id'
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 4)⟩
  obtain ⟨r, rStar, hr, hrs, hbound⟩ :=
    exists_ctrlRealRotCodes_approx (Real.pi / 3) (ε := 1 / 10) (by norm_num)
  have hk : Nat.clog 2 ⌈(1 : ℝ) / (1 / 10)⌉₊ + 4 = 8 := by
    norm_num
    decide
  rw [hk] at hr hrs hbound
  refine ⟨r, rStar, by omega, by omega, ?_⟩
  have h := hbound (W := 35) (ctrls := []) (q := 0) (base := 1)
    (by simp) (by omega) (by simp) (by decide)
    (ket (inputState 35 [])) (fun _ hy _ _ _ => readBit_of_ket_inputState hy (by simp))
  simpa [ctrlRotY_nil, norm_ket] using h

end Witnesses

end Cslib.Quantum.Synthesis
