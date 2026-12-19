/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.EnergyBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Energy non-robustness of the stabilizer 2-Rényi entropy `M₂`

Stabilizer 2-Rényi purity `Ξ₂` and entropy `M₂ = -log₂ Ξ₂` ([LeoneOlivieroHamma2022]), universal
`O(log(1 / ε))` upper bound on `M₂` for low-energy states of any frustration-free check
Hamiltonian, and the explicit separation witness `psiK` against stabilizer nullity.

## Main definitions

* `Cslib.Quantum.stabilizerRenyi2Xi`, `Cslib.Quantum.stabilizerRenyi2`, `Cslib.Quantum.psiK`

## Main results

* `Cslib.Quantum.stabilizerRenyi2_energy_nonRobust`, `Cslib.Quantum.psiK_nullity_vs_renyi2`

## References

* [L. Leone, S. F. E. Oliviero, and A. Hamma, *Stabilizer Rényi entropy*][LeoneOlivieroHamma2022]
-/

public section

namespace Cslib.Quantum

open Matrix Finset BitString
open scoped ComplexOrder

/-- The stabilizer 2-Rényi purity `Ξ₂(|ψ⟩) = 2^{-N} ∑_{P ∈ 𝒫_N} (Re ⟨ψ | P | ψ⟩)⁴`
(Leone-Oliviero-Hamma 2022). -/
@[expose] noncomputable def stabilizerRenyi2Xi {N : ℕ} (ψ : Qubits N) : ℝ :=
  (2 : ℝ) ^ (-(N : ℤ)) *
    ∑ p : PauliVec N, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4

/-- The stabilizer 2-Rényi entropy `M₂(|ψ⟩) = -log₂ Ξ₂(|ψ⟩)`. -/
@[expose] noncomputable def stabilizerRenyi2 {N : ℕ} (ψ : Qubits N) : ℝ :=
  -Real.logb 2 (stabilizerRenyi2Xi ψ)

private lemma inner_hermPauliOp_Z {N : ℕ} (ψ : Qubits N) (b : Fin N → ZMod 2) :
    (inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re =
      ∑ y : Fin N → Bool, signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2 := by
  rw [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [RCLike.inner_apply', ← Complex.star_def]
  change (star (ψ.ofLp y) * (hermPauliOp (0, b) *ᵥ ψ.ofLp) y).re = _
  rw [StabilizerNullity.hermPauliOp_snd_mulVec, RCLike.star_def, mul_left_comm,
    mul_comm (starRingEnd ℂ (ψ.ofLp y)), Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma stabilizerRenyi2Xi_ge_basis_overlap_pow_four {N : ℕ} (ψ : Qubits N)
    (x : Fin N → Bool) :
    (‖ψ.ofLp x‖ ^ 2) ^ 4 ≤ stabilizerRenyi2Xi ψ := by
  let a : (Fin N → ZMod 2) → ℝ := fun b =>
    signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x) *
      (inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re
  have hsum : ∑ b : Fin N → ZMod 2, a b = (2 : ℝ) ^ N * ‖ψ.ofLp x‖ ^ 2 := by
    rw [Fintype.sum_equiv (toZModSpace (Fin N)).symm.toEquiv _
      (fun b => signVal (b ⬝ᵥ x) * ∑ y, signVal (b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2)
      (fun b => by simp only [a, inner_hermPauliOp_Z, LinearEquiv.coe_toEquiv])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner (y : Fin N → Bool) :
        (∑ b : Fin N → Bool, signVal (b ⬝ᵥ x) * (signVal (b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2)) =
        if y = x then (2 : ℝ) ^ N * ‖ψ.ofLp x‖ ^ 2 else 0 := by
      rw [show (∑ b : Fin N → Bool, signVal (b ⬝ᵥ x) * (signVal (b ⬝ᵥ y) * ‖ψ.ofLp y‖ ^ 2)) =
          (∑ b : Fin N → Bool, signVal (b ⬝ᵥ x) * signVal (b ⬝ᵥ y)) * ‖ψ.ofLp y‖ ^ 2 by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => (mul_assoc _ _ _).symm]
      have horth := sum_signVal_dotProduct_mul_signVal_dotProduct x y
      simp only [dotProduct_comm x, dotProduct_comm y] at horth
      rw [horth]
      by_cases hxy : y = x <;> simp [hxy, Ne.symm]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcard : ((Finset.univ : Finset (Fin N → ZMod 2)).card : ℝ) = (2 : ℝ) ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_cast
  have hcs (f : (Fin N → ZMod 2) → ℝ) : (∑ b, f b) ^ 2 ≤ (2 : ℝ) ^ N * ∑ b, (f b) ^ 2 := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N → ZMod 2)) (fun _ => (1 : ℝ)) f
  have hpow4 : (‖ψ.ofLp x‖ ^ 2) ^ 4 ≤ (2 : ℝ) ^ (-(N : ℤ)) * ∑ b, (a b) ^ 4 := by
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h2 : (∑ b, (a b) ^ 2) ^ 2 ≤ (2 : ℝ) ^ N * ∑ b, (a b) ^ 4 := by
      convert hcs (fun b => (a b) ^ 2) using 2
      exact Finset.sum_congr rfl fun b _ => by ring
    have hsq := pow_le_pow_left₀ (sq_nonneg _) (hcs a) 2
    rw [← pow_mul, show 2 * 2 = 4 from rfl, mul_pow, hsum, mul_pow] at hsq
    rw [_root_.zpow_neg, zpow_natCast, ← div_eq_inv_mul, le_div_iff₀' h2N]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ((2 : ℝ) ^ N)), pow_pos h2N 3]
  have hsub : (∑ b, (a b) ^ 4) ≤
      ∑ p : PauliVec N, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp p *ᵥ ψ.ofLp))).re) ^ 4 := by
    have ha4 (b : Fin N → ZMod 2) :
        (a b) ^ 4 = ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (0, b) *ᵥ ψ.ofLp))).re) ^ 4 := by
      dsimp only [a]
      rw [mul_pow, show (signVal ((toZModSpace (Fin N)).symm b ⬝ᵥ x)) ^ 4 = 1 by
        cases (toZModSpace (Fin N)).symm b ⬝ᵥ x <;> norm_num [signVal], one_mul]
    simp_rw [ha4]
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun c : Fin N → ZMod 2 =>
        ∑ b, ((inner ℂ ψ (WithLp.toLp 2 (hermPauliOp (c, b) *ᵥ ψ.ofLp))).re) ^ 4)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ 0)
  exact hpow4.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

private lemma checkHamiltonian_energy_of_linearComb {n m : ℕ} (H : CheckHamiltonian n m)
    {φ ψ : Qubits n} (hgs : ∀ j : Fin m, H.checks j *ᵥ φ.ofLp = φ.ofLp) (a b : ℝ) :
    H.energy (pureState ((a : ℂ) • φ + (b : ℂ) • ψ)) = b ^ 2 * H.energy (pureState ψ) := by
  have hop_phi : H.operator *ᵥ φ.ofLp = 0 := by
    rw [CheckHamiltonian.operator, Matrix.smul_mulVec, Matrix.sum_mulVec]
    simp [Matrix.smul_mulVec, Matrix.sub_mulVec, hgs]
  have hop_H : H.operator.IsHermitian := by
    rw [IsHermitian, CheckHamiltonian.operator, conjTranspose_smul, conjTranspose_sum]
    simp [conjTranspose_smul, conjTranspose_sub, (H.isHermitian _).eq]
  have hcross : star φ.ofLp ⬝ᵥ (H.operator *ᵥ ψ.ofLp) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← hop_H.eq, ← Matrix.star_mulVec, hop_phi,
      star_zero, zero_dotProduct]
  have hvec :
      H.operator *ᵥ ((a : ℂ) • φ + (b : ℂ) • ψ).ofLp = (b : ℂ) • (H.operator *ᵥ ψ.ofLp) := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hop_phi, smul_zero, zero_add]
  rw [CheckHamiltonian.energy, CheckHamiltonian.energy, trace_mul_pureState, trace_mul_pureState,
    hvec, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, star_add, star_smul, star_smul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, add_dotProduct, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hcross, smul_zero, smul_zero, zero_add,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma normalized_comb_ket_props {n m : ℕ} (H : CheckHamiltonian n m)
    {φ : Qubits n} {x₀ : Fin n → Bool} {a b r : ℝ}
    (hφ : ‖φ‖ = 1) (hgs : ∀ j : Fin m, H.checks j *ᵥ φ.ofLp = φ.ofLp)
    (hx : φ.ofLp x₀ = (r : ℂ)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hnorm : a ^ 2 + b ^ 2 = 1) :
    let raw : Qubits n := (a : ℂ) • φ + (b : ℂ) • ket x₀
    let ψ : Qubits n := ((‖raw‖⁻¹ : ℝ) : ℂ) • raw
    ‖raw‖ ^ 2 = 1 + 2 * a * b * r ∧
    0 < ‖raw‖ ∧
    ‖ψ‖ = 1 ∧
    H.energy (pureState ψ) = (‖raw‖ ^ 2)⁻¹ * b ^ 2 * H.energy (pureState (ket x₀)) ∧
    ‖ψ.ofLp x₀‖ ^ 2 = (‖raw‖ ^ 2)⁻¹ * (a * r + b) ^ 2 := by
  intro raw ψ
  have hraw_sq : ‖raw‖ ^ 2 = 1 + 2 * a * b * r := by
    have hna := @norm_add_sq ℂ _ _ _ _ ((a : ℂ) • φ) ((b : ℂ) • ket x₀)
    have hφk : inner ℂ φ (ket x₀) = (r : ℂ) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single x₀ (fun _ _ hz => by simp [ket_apply, hz])
        (fun hm => absurd (Finset.mem_univ x₀) hm), RCLike.inner_apply', ← Complex.star_def,
        ket_apply, ite_eq_left rfl, mul_one, hx, Complex.star_def, Complex.conj_ofReal]
    have hinner : (inner ℂ ((a : ℂ) • φ) ((b : ℂ) • ket x₀)).re = a * b * r := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, hφk, ← Complex.ofReal_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, hφ, mul_one,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hb, norm_ket, mul_one,
      RCLike.re_eq_complex_re, hinner] at hna
    change ‖((a : ℂ) • φ + (b : ℂ) • ket x₀)‖ ^ 2 = _
    linarith
  have hraw_pos : 0 < ‖raw‖ := by nlinarith [norm_nonneg raw, mul_nonneg (mul_nonneg ha hb) hr]
  have hψ_norm : ‖ψ‖ = 1 := by
    simpa only [ψ, Complex.coe_smul, RCLike.ofReal_real_eq_id, id_eq] using
      norm_smul_inv_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hraw_pos.ne')
  have hE : H.energy (pureState ψ) = (‖raw‖ ^ 2)⁻¹ * b ^ 2 * H.energy (pureState (ket x₀)) := by
    have hlin : ψ = ((‖raw‖⁻¹ * a : ℝ) : ℂ) • φ + ((‖raw‖⁻¹ * b : ℝ) : ℂ) • ket x₀ := by
      dsimp only [ψ, raw]
      rw [smul_add, smul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_mul]
    rw [hlin, checkHamiltonian_energy_of_linearComb H hgs, mul_pow, inv_pow]
  have hov : ‖ψ.ofLp x₀‖ ^ 2 = (‖raw‖ ^ 2)⁻¹ * (a * r + b) ^ 2 := by
    have hval : ψ.ofLp x₀ = ((‖raw‖⁻¹ * (a * r + b) : ℝ) : ℂ) := by
      simp [ψ, raw, hx, ket_apply, mul_add]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
  exact ⟨hraw_sq, hraw_pos, hψ_norm, hE, hov⟩

/-- **Energy Non-Robustness of `M₂` (universal bound):**
Every frustration-free check Hamiltonian `H : CheckHamiltonian n m` and every `ε ∈ (0, 1]`
admits a unit state `ψ` of energy `≤ ε` with `(ε / 2)⁴ ≤ stabilizerRenyi2Xi ψ` and
`stabilizerRenyi2 ψ ≤ 4 log₂(1 / ε) + 4`. -/
theorem stabilizerRenyi2_energy_nonRobust {n m : ℕ} (H : CheckHamiltonian n m)
    (hFF : H.IsFrustrationFree) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ ψ : Qubits n, ‖ψ‖ = 1 ∧ H.energy (pureState ψ) ≤ ε ∧
      (ε / 2) ^ 4 ≤ stabilizerRenyi2Xi ψ ∧
      stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 (1 / ε) + 4 := by
  rcases hFF with ⟨ψ_gs, hgs_norm, hgs_eig⟩
  let x₀ : Fin n → Bool := fun _ => false
  let c₀ : ℂ := ψ_gs.ofLp x₀
  let phase : ℂ := if c₀ = 0 then 1 else star c₀ / (‖c₀‖ : ℂ)
  let φ : Qubits n := phase • ψ_gs
  have hφ_norm : ‖φ‖ = 1 := by
    rw [norm_smul, hgs_norm, mul_one]
    by_cases hc : c₀ = 0 <;> simp [phase, hc]
  have hφ_x0 : φ.ofLp x₀ = (‖c₀‖ : ℂ) := by
    by_cases hc : c₀ = 0
    · simp [φ, phase, c₀, hc]
    · change (if c₀ = 0 then (1 : ℂ) else star c₀ / (‖c₀‖ : ℂ)) * c₀ = (‖c₀‖ : ℂ)
      rw [ite_eq_right hc, div_mul_eq_mul_div, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
        mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hc)]
  have hγ_le : ‖c₀‖ ≤ 1 := by
    have h1 := Finset.single_le_sum (f := fun z : Fin n → Bool => ‖ψ_gs.ofLp z‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ x₀)
    rw [← EuclideanSpace.norm_sq_eq, hgs_norm, one_pow] at h1
    nlinarith [norm_nonneg c₀]
  set α : ℝ := Real.sqrt (1 - ε)
  set β : ℝ := Real.sqrt ε
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hε0.le]
    ring
  obtain ⟨hraw_sq, _, hψ_norm, hψ_E, hψ_ov⟩ := normalized_comb_ket_props H hφ_norm
    (fun j => by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hgs_eig j]) hφ_x0
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg c₀) hαβ
  set raw : Qubits n := (α : ℂ) • φ + (β : ℂ) • ket x₀
  set ψ : Qubits n := ((‖raw‖⁻¹ : ℝ) : ℂ) • raw
  have hZ_ge1 : 1 ≤ ‖raw‖ ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - ε)) (Real.sqrt_nonneg ε), norm_nonneg c₀]
  have hZ_le2 : ‖raw‖ ^ 2 ≤ 2 := by nlinarith [sq_nonneg (α - β), norm_nonneg c₀]
  have hψ_energy : H.energy (pureState ψ) ≤ ε := by
    rw [hψ_E, Real.sq_sqrt hε0.le]
    have hE_le1 := H.energy_le_one (isDensityMatrix_pureState (norm_ket x₀))
    have hinv_le1 : (‖raw‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ_ge1
    nlinarith [mul_le_mul_of_nonneg_left hE_le1 (by positivity : 0 ≤ (‖raw‖ ^ 2)⁻¹ * ε)]
  have hoverlap : ε / 2 ≤ ‖ψ.ofLp x₀‖ ^ 2 := by
    rw [hψ_ov]
    have hge_b : ε ≤ (α * ‖c₀‖ + β) ^ 2 := by
      nlinarith [Real.sq_sqrt hε0.le, mul_nonneg (Real.sqrt_nonneg (1 - ε)) (norm_nonneg c₀),
        Real.sqrt_nonneg ε]
    nlinarith [inv_anti₀ (by linarith) hZ_le2]
  have hXi_ge : (ε / 2) ^ 4 ≤ stabilizerRenyi2Xi ψ :=
    (pow_le_pow_left₀ (by positivity) hoverlap 4).trans
      (stabilizerRenyi2Xi_ge_basis_overlap_pow_four ψ x₀)
  have hM2_le : stabilizerRenyi2 ψ ≤ 4 * Real.logb 2 (1 / ε) + 4 := by
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hXi_ge
    rw [Real.logb_pow, Nat.cast_ofNat, Real.logb_div hε0.ne' two_ne_zero,
      Real.logb_self_eq_one (by norm_num), ← neg_neg (Real.logb 2 ε), ← zero_sub (Real.logb 2 ε),
      ← Real.logb_one (b := 2), ← Real.logb_div one_ne_zero hε0.ne'] at hlog
    unfold stabilizerRenyi2
    linarith
  exact ⟨ψ, hψ_norm, hψ_energy, hXi_ge, hM2_le⟩

/-! ### Explicit separation witness `psiK` -/

private noncomputable def psiKRaw (K : ℕ) : Qubits K :=
  ((12 / 13 : ℝ) : ℂ) • magicProductState K + ((5 / 13 : ℝ) : ℂ) • ket (fun _ => false)

/-- Explicit normalized separation state `psiK K ∝ (12 / 13) |T⟩^{⊗K} + (5 / 13) |0^K⟩`. -/
@[expose] noncomputable def psiK (K : ℕ) : Qubits K :=
  let raw : Qubits K :=
    ((12 / 13 : ℝ) : ℂ) • magicProductState K + ((5 / 13 : ℝ) : ℂ) • ket (fun _ => false)
  ((‖raw‖⁻¹ : ℝ) : ℂ) • raw

private lemma magicProductState_entry_zero (K : ℕ) :
    (magicProductState K).ofLp (fun _ => false) = ((((Real.sqrt 2)⁻¹ : ℝ) ^ K : ℝ) : ℂ) := by
  simp [magicProductState]

private lemma psiKRaw_entry_zero (K : ℕ) :
    (psiKRaw K).ofLp (fun _ => false) =
      (((12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13 : ℝ) : ℂ) := by
  simp [psiKRaw, magicProductState_entry_zero, ket_apply]

private lemma psiKRaw_norm_entry_of_ne_zero {K : ℕ} {z : Fin K → Bool}
    (hz : z ≠ fun _ => false) :
    ‖(psiKRaw K).ofLp z‖ = (12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by
  simp [psiKRaw, ket_apply, hz, StabilizerNullity.norm_magicProductState_entry]

private lemma hermPauliOp_mulVec_zero {K : ℕ} (p : PauliVec K) (v : (Fin K → Bool) → ℂ) :
    (hermPauliOp p *ᵥ v) (fun _ => false) =
      Complex.I ^ yCount p *
        (signVal ((toZModSpace (Fin K)).symm p.2 ⬝ᵥ (toZModSpace (Fin K)).symm p.1) : ℂ) *
        v ((toZModSpace (Fin K)).symm p.1) := by
  let bx := (toZModSpace (Fin K)).symm p.1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single bx]
  · rw [hermPauliOp, ← pauliString, Matrix.smul_apply, pauliString_apply, smul_eq_mul,
      show (fun _ => false) + bx = bx from zero_add _, ite_eq_left rfl, mul_assoc]
  · intro z _ hz
    rw [hermPauliOp, ← pauliString, Matrix.smul_apply, pauliString_apply, smul_eq_mul,
      show (fun _ => false) + bx = bx from zero_add _, ite_eq_right hz, mul_zero, zero_mul]
  · exact fun hm => absurd (Finset.mem_univ _) hm

private lemma magicLocalHamiltonian_energy_ket_zero {K : ℕ} (hK : 1 ≤ K) :
    (magicLocalHamiltonian K).energy (pureState (ket (fun _ => false))) = 1 / 2 := by
  set x₀ : Fin K → Bool := fun _ => false
  rw [CheckHamiltonian.energy_eq_avg_checkDefect]
  have htr0 (i : Fin K) (p : PauliVec K) (hp1 : p.1 i = 1) :
      (hermPauliOp p * pureState (ket x₀)).trace = 0 := by
    rw [trace_mul_pureState, dotProduct, Finset.sum_eq_single x₀
      (fun y _ hy => by simp [ket_apply, hy]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, one_mul]
    rw [hermPauliOp_mulVec_zero, ket_apply, ite_eq_right (fun h => by
      have hi := congrFun h i
      rw [toZModSpace_symm_apply, hp1] at hi
      exact Bool.noConfusion hi), mul_zero]
  have hdef (i : Fin K) : checkDefect ((magicLocalHamiltonian K).checks i) (pureState (ket x₀)) =
      1 / 2 := by
    rw [checkDefect_eq (isDensityMatrix_pureState (norm_ket x₀)), magicLocalHamiltonian]
    simp [Matrix.add_mul, htr0 i (Pi.single i 1, 0) (Pi.single_eq_same i 1),
      htr0 i (Pi.single i 1, Pi.single i 1) (Pi.single_eq_same i 1)]
  simp only [hdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (by omega : K ≠ 0)]

private lemma stabilizerSubspace_psiK_eq_bot {K : ℕ}
    (hpsiK_norm : ‖psiK K‖ = 1) (hraw_pos : 0 < ‖psiKRaw K‖) :
    stabilizerSubspace (psiK K) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro p hp
  by_contra hp0
  rcases (mem_stabilizerSubspace_iff (norm_ne_zero_iff.mp (hpsiK_norm ▸ one_ne_zero)) p).mp
    hp with ⟨sp, hsp⟩
  let bx : Fin K → Bool := (toZModSpace (Fin K)).symm p.1
  let bz : Fin K → Bool := (toZModSpace (Fin K)).symm p.2
  have hraw_eig :
      hermPauliOp p *ᵥ (psiKRaw K).ofLp = (if sp then (-1 : ℂ) else 1) • (psiKRaw K).ofLp := by
    have hc : (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast inv_ne_zero hraw_pos.ne'
    change hermPauliOp p *ᵥ (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K).ofLp =
      (if sp then (-1 : ℂ) else 1) • (((‖psiKRaw K‖⁻¹ : ℝ) : ℂ) • psiKRaw K).ofLp at hsp
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_comm] at hsp
    exact (smul_right_inj hc).mp hsp
  have hr_pos : 0 < ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by positivity
  by_cases hp1 : p.1 = 0
  · obtain ⟨r, hr⟩ : ∃ r : Fin K, p.2 r = 1 := by
      by_contra hall
      exact hp0 (Prod.ext hp1 (funext fun r =>
        (ZMod.eq_zero_or_one (p.2 r)).resolve_right fun h => hall ⟨r, h⟩))
    have hmul_eval (z : Fin K → Bool) :
        (hermPauliOp p *ᵥ (psiKRaw K).ofLp) z = (signVal (bz ⬝ᵥ z) : ℂ) * (psiKRaw K).ofLp z := by
      rw [show p = (0, p.2) from Prod.ext hp1 rfl, StabilizerNullity.hermPauliOp_snd_mulVec]
    have hc1 : (1 : ℂ) = if sp then -1 else 1 :=
      mul_right_cancel₀ (b := (psiKRaw K).ofLp (fun _ => false)) (by
        rw [psiKRaw_entry_zero]
        exact Complex.ofReal_ne_zero.mpr (by nlinarith)) (by
        simpa only [hmul_eval, show bz ⬝ᵥ (fun _ => false) = false from dotProduct_zero _,
          signVal_false, Complex.ofReal_one, Pi.smul_apply, smul_eq_mul] using
          congrFun hraw_eig (fun _ => false))
    let er : Fin K → Bool := Pi.single r true
    have her_ne : (psiKRaw K).ofLp er ≠ 0 := norm_ne_zero_iff.mp (by
      rw [psiKRaw_norm_entry_of_ne_zero fun h => by simpa [er] using congrFun h r]
      positivity)
    have hbzr : bz r = true := by
      rw [show bz r = bitEquiv (p.2 r) from toZModSpace_symm_apply p.2 r, hr]
      rfl
    have hcm1 : (-1 : ℂ) = if sp then -1 else 1 := mul_right_cancel₀ her_ne (by
      simpa only [hmul_eval, er, dotProduct_single, Bool.mul_eq_and, Bool.and_true, hbzr,
        signVal_true, Complex.ofReal_neg, Complex.ofReal_one, Pi.smul_apply, smul_eq_mul] using
        congrFun hraw_eig er)
    norm_num [hc1.symm] at hcm1
  · have ha_ne : bx ≠ fun _ => false := fun h =>
      hp1 ((toZModSpace (Fin K)).symm.injective (h.trans (map_zero _).symm))
    have h0 := congrArg norm (congrFun hraw_eig (fun _ => false))
    rw [hermPauliOp_mulVec_zero, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, show ‖signVal (bz ⬝ᵥ bx)‖ = 1 by cases bz ⬝ᵥ bx <;> simp [signVal],
      one_mul, psiKRaw_norm_entry_of_ne_zero ha_ne] at h0
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul,
      show ‖if sp then (-1 : ℂ) else 1‖ = 1 by cases sp <;> simp, one_mul, psiKRaw_entry_zero,
      Complex.norm_real, Real.norm_of_nonneg (by positivity :
        0 ≤ (12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13)] at h0
    linarith

/-- **Explicit Separation Between Stabilizer Nullity and `M₂`:**
For all `K : ℕ`, the unit state `psiK K` achieves energy `< 1 / 10` on `magicLocalHamiltonian K`,
maximal linear stabilizer nullity `stabilizerNullity (psiK K) = K`, and constant 2-Rényi purity
`1 / 40000 < stabilizerRenyi2Xi (psiK K)` (`stabilizerRenyi2 (psiK K) < 16`). -/
theorem psiK_nullity_vs_renyi2 {K : ℕ} :
    ‖psiK K‖ = 1 ∧
    (magicLocalHamiltonian K).energy (pureState (psiK K)) < 1 / 10 ∧
    stabilizerNullity (psiK K) = K ∧
    (1 / 40000 : ℝ) < stabilizerRenyi2Xi (psiK K) ∧
    stabilizerRenyi2 (psiK K) < 16 := by
  have hr_pos : 0 < ((Real.sqrt 2)⁻¹ : ℝ) ^ K := by positivity
  have hr_le1 : ((Real.sqrt 2)⁻¹ : ℝ) ^ K ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ ((Real.le_sqrt zero_le_one zero_le_two).2 (by norm_num)))
  obtain ⟨hraw_sq, hraw_pos, hpsiK_norm, hE_eq, hov_eq⟩ :=
    normalized_comb_ket_props (magicLocalHamiltonian K) (StabilizerNullity.norm_magicProductState K)
      (StabilizerNullity.magicLocalHamiltonian_fixes_magicProductState K)
      (magicProductState_entry_zero K) (by norm_num : (0 : ℝ) ≤ 12 / 13)
      (by norm_num : (0 : ℝ) ≤ 5 / 13) hr_pos.le (by norm_num)
  set raw := ((12 / 13 : ℝ) : ℂ) • magicProductState K + ((5 / 13 : ℝ) : ℂ) • ket (fun _ => false)
  have hZ_gt1 : 1 < ‖raw‖ ^ 2 := by nlinarith
  have hZ_lt2 : ‖raw‖ ^ 2 < 2 := by nlinarith
  have hE_lt : (magicLocalHamiltonian K).energy (pureState (psiK K)) < 1 / 10 := by
    have hE_ket : (magicLocalHamiltonian K).energy (pureState (ket (fun _ => false))) ≤ 1 / 2 := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · simp [CheckHamiltonian.energy_eq_avg_checkDefect]
      · exact (magicLocalHamiltonian_energy_ket_zero hK).le
    change (magicLocalHamiltonian K).energy (pureState (((‖raw‖⁻¹ : ℝ) : ℂ) • raw)) < 1 / 10
    rw [hE_eq]
    nlinarith [inv_lt_one_of_one_lt₀ hZ_gt1, mul_le_mul_of_nonneg_left hE_ket
      (by positivity : 0 ≤ (‖raw‖ ^ 2)⁻¹ * (5 / 13 : ℝ) ^ 2)]
  have hXi_gt : (1 / 40000 : ℝ) < stabilizerRenyi2Xi (psiK K) := by
    have hov : (25 / 338 : ℝ) < ‖(psiK K).ofLp (fun _ => false)‖ ^ 2 := by
      change (25 / 338 : ℝ) < ‖(((‖raw‖⁻¹ : ℝ) : ℂ) • raw).ofLp (fun _ => false)‖ ^ 2
      rw [hov_eq]
      have hsq : (5 / 13 : ℝ) ^ 2 <
          ((12 / 13 : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) ^ K + 5 / 13) ^ 2 := by nlinarith
      nlinarith [inv_strictAnti₀ (by linarith) hZ_lt2, hsq]
    exact ((by norm_num : (1 / 40000 : ℝ) < (25 / 338 : ℝ) ^ 4).trans
      (pow_lt_pow_left₀ hov (by norm_num) (by norm_num))).trans_le
      (stabilizerRenyi2Xi_ge_basis_overlap_pow_four (psiK K) (fun _ => false))
  have hM2_lt : stabilizerRenyi2 (psiK K) < 16 := by
    have hpow : (2 : ℝ) ^ (-16 : ℝ) < stabilizerRenyi2Xi (psiK K) := by
      rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      exact lt_trans (by norm_num) hXi_gt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_rpow two_pos (by norm_num)] at hlog
    unfold stabilizerRenyi2
    linarith
  exact ⟨hpsiK_norm, hE_lt, by
    rw [stabilizerNullity, stabilizerSubspace_psiK_eq_bot hpsiK_norm hraw_pos, finrank_bot,
      Nat.sub_zero], hXi_gt, hM2_lt⟩

end Cslib.Quantum
