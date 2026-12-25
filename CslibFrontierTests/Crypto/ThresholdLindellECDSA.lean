/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA
import CslibFrontier.Crypto.Protocols.Threshold.LindellECDSA.Word
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Lindell '17 Two-Party ECDSA Building Blocks

Concrete executable and theorem-level non-vacuity witnesses and negative boundary tests for
`Cslib.Crypto.Protocols.Threshold.LindellECDSA`:

* **Concrete non-vacuity witness (`q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140`, `G = ZMod 7`)**:
  instantiates `lindell2PSign_correct`, `lindell_party1_session_view_stat_sim_le` (`≤ 1 / 20`),
  `lindell_modulus_sizing_bound` (`σ = 4`), and `lindell_malformed_c3_verify_eq_decide`
  separating `x₁_lo = 2 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`).
* **Pointwise 2-to-1 `rx` fiber witnesses**: instantiates `lindell_malformed_c3_verify_eq_decide`
  on both the non-injective `rxSquare a = a ^ 2` over `ZMod 7` and a wraparound/infinity-colliding
  map `rxWrap` with a 4-to-1 fiber elsewhere and `rxWrap 0 = rxWrap 3`.
* **Semi-honest Corrupt-Party-2 hybrid witness**: exercises `lindellParty2RealView`,
  `lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid` at `q = 7, N = 1189`.
* **Negative boundaries**:
  - Violating `B_ρ * q + q ^ 2 ≤ N` (`B_ρ = 200` with `ρ = 180`) causes wraparound modulo `1189` so
    `lindell2PSign` disagrees with `ecdsaSign` and fails `ecdsaVerify`.
  - Degenerate zero-coordinate signatures `(0, s)` and `(r, 0)`, point-at-infinity recovery `X = 0`
    even when `rx 0 = 1 ≠ 0`, and unvalidated public key `Q = 0` are rejected by `ecdsaVerify`.
  - Wraparound collision on `q = 5, N = 77` (modeling `E(𝔽_7)` of prime order `5`): when the
    pointwise 2-to-1 fiber condition fails, `ecdsaVerify` returns `true ≠ decide (3 < 2)`.
* **Word-level Schnorr-group witness (`(p, q, g) = (23, 11, 2)`, `N = 59 * 61 = 3599`,
  `B_ρ = 300`, `n = 6`)**: exercises concrete executable word signing (`q = 5, N = 11 * 13 = 143`,
  `lindellWordParty1Finish` on `lindellWordScaleAddC3`, and `s = 0` rejection),
  `LindellWordSchedule schnorrGroups`, `lindellWordParty1Finish_mem_support_lindellWordParty2Msg`,
  `closeTo_lindellWordParty1RealView_simView`, `isPPTOn_lindellWordParty1SimView`,
  `computableInPolyTime_ecdsaWordSign`, and universal plus concrete negative boundary checks for
  zero/out-of-range scalars, `B_ρ = 0`, `pk = []`, `encNat 1`, `cKey = encNat 0`,
  `c₃ ∈ {encNat 0, encNat 1}`, `vTilde = 0`, and trailing-`false` framing separation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ThresholdLindellECDSA

open Cslib Cslib.Crypto Cslib.Crypto.Paillier Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Threshold Cslib.Probability
open scoped Cslib.Probability.PMF ENNReal

private theorem prime_7 : Nat.Prime 7 := by decide
private theorem prime_29 : Nat.Prime 29 := by decide
private theorem prime_41 : Nat.Prime 41 := by decide

private theorem totient_1189 : (1189 : ℕ).totient = 1120 := by
  have h : (1189 : ℕ) = 29 * 41 := by norm_num
  rw [h, Nat.totient_mul ((Nat.coprime_primes prime_29 prime_41).mpr (by decide)),
    Nat.totient_prime prime_29, Nat.totient_prime prime_41]

private theorem coprime_1189_totient : (1189 : ℕ).Coprime (1189 : ℕ).totient := by
  rw [totient_1189]
  decide

section Concrete

local instance : Fact (Nat.Prime 7) := ⟨prime_7⟩

private theorem ecdsaSign_snd_ne_zero_zmod7 (rx : ZMod 7 → ZMod 7) (x k : (ZMod 7)ˣ)
    (m' : ZMod 7) (hnum : m' + rx ((k : ZMod 7) • (1 : ZMod 7)) * (x : ZMod 7) ≠ 0) :
    (ecdsaSign (1 : ZMod 7) rx x k m').2 ≠ 0 := by
  intro h0
  have hmul : (k : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx x k m').2 = 0 := by
    rw [h0, mul_zero]
  rw [ecdsaSign] at hmul
  dsimp only at hmul
  rw [mul_inv_cancel_left₀ (Units.ne_zero k)] at hmul
  simpa only [mul_assoc] using hnum hmul

private theorem k1_mul_inv_k1k2_zmod7 (k₁ k₂ : (ZMod 7)ˣ) :
    (k₁ : ZMod 7) * ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7)⁻¹ = (k₂ : ZMod 7)⁻¹ := by
  rw [Units.val_mul, mul_inv, mul_inv_cancel_left₀ (Units.ne_zero k₁)]

private theorem two_mul_k1_ecdsaSign_ne_1189 (rx : ZMod 7 → ZMod 7) (x₁ x₂ k₁ : (ZMod 7)ˣ)
    (h : 2 * (5 : ZMod 7) * (2 + rx (((k₁ * Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) :
      ZMod 7) • (1 : ZMod 7)) * ((x₁ * x₂ : (ZMod 7)ˣ) : ZMod 7)) ≠ (1189 : ZMod 7)) :
    2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) rx (x₁ * x₂)
      (k₁ * Units.mk0 (3 : ZMod 7) (by decide)) 2).2 ≠ (1189 : ZMod 7) := by
  rw [mul_assoc, ecdsaSign]
  dsimp only
  rw [← mul_assoc (k₁ : ZMod 7), k1_mul_inv_k1k2_zmod7,
    show ((Units.mk0 (3 : ZMod 7) (by decide) : (ZMod 7)ˣ) : ZMod 7)⁻¹ = 5 from
      inv_eq_of_mul_eq_one_right (by decide)]
  simpa only [mul_assoc] using h

/-- Concrete non-vacuity witness at `q = 7`, `N = 29 * 41 = 1189`, `B_ρ = 140` over `G = ZMod 7`
(`g = 1`, `rx = id`), certifying correctness, full-session Corrupt-Party-1 statistical simulation
(`≤ 1 / 20`), modulus sizing (`σ = 4`), and active 1-bit selective-failure separation at `τ = 4`. -/
theorem witness_lindell_q7_N1189 :
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (lindell2PSign 1189 (B_ρ := 140) (1 : ZMod 7) id c_key_lo x₂ k₁ k₂ 2
        ⟨50, by omega⟩ 1) = true) ∧
    (dist (lindellParty1RealView 1189 140 (1 : ZMod 7) id c_key_lo x₁_lo k₁ 2)
      (lindellParty1SimView 1189 140 (1 : ZMod 7) id x₁_lo k₁ 2) ≤ (1 : ℝ) / 20) ∧
    (7 ^ 2 * 2 ^ 4 + 7 ^ 2 ≤ 1189) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hguard : 140 * 7 + 7 ^ 2 ≤ 1189 := by norm_num
  have hcop : (1189 : ℕ).Coprime (1189 : ℕ).totient := coprime_1189_totient
  have hndvd : ¬ (7 : ℕ) ∣ 1189 := by decide
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      id (a • (1 : ZMod 7)) = id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    intro a _ hab
    exact Or.inl (by simpa only [id_eq, smul_eq_mul, mul_one] using hab)
  have hsig_eq := lindell2PSign_eq_ecdsaSign (B_ρ := 140) hcop hguard
    (1 : ZMod 7) id hc_lo x₂ k₁ k₂ 2 ⟨50, by omega⟩ 1
  have hr_ne : (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 id (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) * (ecdsaSign (1 : ZMod 7) id (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠
      (1189 : ZMod 7) := two_mul_k1_ecdsaSign_ne_1189 id x₁_hi x₂ k₁ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lindell2PSign_correct hcop hguard (1 : ZMod 7) (by decide) id hc_lo x₂ k₁ k₂ 2
      ⟨50, by omega⟩ 1 (hsig_eq ▸ hr_ne) (hsig_eq ▸ hs_lo_ne)
  · exact (lindell_party1_session_view_stat_sim_le 1189 140 (1 : ZMod 7) id hcop hguard hc_lo k₁
      2).trans_eq (by norm_num)
  · exact @lindell_modulus_sizing_bound 7 1189 140 4 ⟨by norm_num⟩ hguard (by norm_num)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) id hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne hs_lo_ne
      (by simpa [mul_assoc] using hne_neg_lo)).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide hcop hndvd (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) id hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne hs_hi_ne
      (by simpa [mul_assoc] using hne_neg_hi)).trans (by decide)

/-- Non-injective 2-to-1 projection `a ↦ a ^ 2` on `ZMod 7`: it satisfies
`rxSquare ((-a) • 1) = rxSquare (a • 1)` (matching unreduced affine `x`-coordinate negation
symmetry, without the `p > q` wraparound collisions of `x mod q`) while separating `x₁_lo = 2 < 4`
(`true`) from `x₁_hi = 5 ≥ 4` (`false`) under `lindell_malformed_c3_verify_eq_decide`. -/
theorem witness_lindell_ec_rxSquare_q7_N1189 :
    let rxSquare : ZMod 7 → ZMod 7 := fun a => a ^ 2
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := rxSquare (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (¬ Function.Injective fun a : ZMod 7 => rxSquare (a • (1 : ZMod 7))) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) rxSquare (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro rxSquare x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      rxSquare (a • (1 : ZMod 7)) = rxSquare (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    intro a _ hab
    simpa [rxSquare, sq_eq_sq_iff_eq_or_eq_neg] using hab
  have hr_ne : (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 rxSquare (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxSquare (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxSquare x₁_hi x₂ k₁ (by decide)
  refine ⟨fun hinj => absurd (hinj (a₁ := (1 : ZMod 7)) (a₂ := (6 : ZMod 7)) (by decide))
    (by decide), ?_, ?_⟩
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxSquare hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_lo_ne hne_neg_lo).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxSquare hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_hi_ne hne_neg_hi).trans (by decide)

/-- Positive witness for the weakened pointwise nonzero-scalar fiber hypothesis of
`lindell_malformed_c3_verify_eq_decide`: `rxWrap` has BOTH a 4-to-1 fiber (`{1, 2, 5, 6} ↦ 1`)
AND an infinity collision (`rxWrap 0 = rxWrap 3 = 2`), so global 2-to-1 symmetry fails, yet at
session nonce `k₁ * k₂ = 3` (`r = 2`) the nonzero-scalar fiber `{3, 4}` is 2-to-1 and verification
still separates `x₁_lo = 1 < 4` (`true`) from `x₁_hi = 5 ≥ 4` (`false`). -/
theorem witness_lindell_pointwise_fiber_q7_N1189 :
    let rxWrap : ZMod 7 → ZMod 7 := fun a =>
      if a = 0 then 2 else if a = 2 ∨ a = 5 then 1 else a ^ 2
    let x₁_lo : (ZMod 7)ˣ := Units.mk0 (1 : ZMod 7) (by decide)
    let x₁_hi : (ZMod 7)ˣ := Units.mk0 (5 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (1 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key_lo : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_lo : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let c_key_hi : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁_hi : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let r : ZMod 7 := rxWrap (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))
    (¬ ∀ a b : ZMod 7, rxWrap (a • (1 : ZMod 7)) = rxWrap (b • (1 : ZMod 7)) →
      a = b ∨ a = -b) ∧
    (ecdsaVerify (1 : ZMod 7) rxWrap (lindellJointPublicKey (1 : ZMod 7) x₁_lo x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_lo
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = true) ∧
    (ecdsaVerify (1 : ZMod 7) rxWrap (lindellJointPublicKey (1 : ZMod 7) x₁_hi x₂) 2
      (r, lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁
        (lindellMaliciousC3 1189 7 c_key_hi
          (lindellMtilde k₂ 2) (lindellVtilde k₂ x₂ r) 4 1)) = false) := by
  intro rxWrap x₁_lo x₁_hi x₂ k₁ k₂ c_key_lo c_key_hi r
  have hc_lo : c_key_lo ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_lo : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hc_hi : c_key_hi ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁_hi : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hsym : ∀ a : ZMod 7, a ≠ 0 →
      rxWrap (a • (1 : ZMod 7)) = rxWrap (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7)) →
        a = ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) ∨ a = -((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) := by
    decide
  have hr_ne : (ecdsaSign (1 : ZMod 7) rxWrap (x₁_lo * x₂) (k₁ * k₂) 2).1 ≠ 0 := by decide
  have hs_lo_ne := ecdsaSign_snd_ne_zero_zmod7 rxWrap (x₁_lo * x₂) (k₁ * k₂) 2 (by decide)
  have hs_hi_ne := ecdsaSign_snd_ne_zero_zmod7 rxWrap (x₁_hi * x₂) (k₁ * k₂) 2 (by decide)
  have hne_neg_lo : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxWrap (x₁_lo * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxWrap x₁_lo x₂ k₁ (by decide)
  have hne_neg_hi : 2 * (k₁ : ZMod 7) *
      (ecdsaSign (1 : ZMod 7) rxWrap (x₁_hi * x₂) (k₁ * k₂) 2).2 ≠ (1189 : ZMod 7) :=
    two_mul_k1_ecdsaSign_ne_1189 rxWrap x₁_hi x₂ k₁ (by decide)
  refine ⟨fun h => absurd (h 1 2 (by decide)) (by decide), ?_, ?_⟩
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxWrap hc_lo x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_lo_ne hne_neg_lo).trans (by decide)
  · exact (lindell_malformed_c3_verify_eq_decide coprime_1189_totient (by decide) (by norm_num)
      (by decide) (by decide) (1 : ZMod 7) (by decide) rxWrap hc_hi x₂ k₁ k₂ 2 1 hsym hr_ne
      hs_hi_ne hne_neg_hi).trans (by decide)

/-- Concrete non-vacuity witness for semi-honest Section 3B (`lindellParty2RealView`,
`lindellParty2HybridView`, and `eval_lindellParty2RealView_eq_hybrid`) at `q = 7, N = 1189`: the
real and Schnorr-HVZK hybrid view laws coincide, and any view in the hybrid support preserves
`v.state.pk = x₂ • v.state.pk1`. -/
theorem witness_lindell_party2_q7_N1189 :
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let ι : ZMod 7 ↪ ZMod 7 := Function.Embedding.refl (ZMod 7)
    ProbComp.eval (lindellParty2RealView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) =
        ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2) ∧
      ∀ v ∈ (ProbComp.eval (lindellParty2HybridView 1189 ι (1 : ZMod 7) id x₂ k₂ 2)).support,
        v.state.pk = (x₂ : ZMod 7) • v.state.pk1 := by
  intro x₂ k₂ ι
  refine ⟨eval_lindellParty2RealView_eq_hybrid 1189 ι (1 : ZMod 7) id x₂ k₂ 2, fun v hv => ?_⟩
  simp only [lindellParty2HybridView, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ (Units.ne_zero x₂), one_smul]

/-- **Negative boundary (guard violation causes wraparound corruption)**: setting `B_ρ = 200` at
`q = 7`, `N = 1189` violates `B_ρ * q + q ^ 2 ≤ N` (`200 * 7 + 49 = 1449 > 1189`), and at `ρ = 180`
the plaintext `180 * 7 + m̃ + ṽ * x₁ ≥ 1260` wraps around modulo `1189`, causing `lindell2PSign`
to differ from `ecdsaSign` and fail `ecdsaVerify`. -/
theorem boundary_guard_violation_corrupts_sig :
    let x₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let x₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let k₁ : (ZMod 7)ˣ := Units.mk0 (2 : ZMod 7) (by decide)
    let k₂ : (ZMod 7)ˣ := Units.mk0 (3 : ZMod 7) (by decide)
    let c_key : (ZMod (1189 ^ 2))ˣ :=
      oneAddPowHom 1189 (.ofAdd ((x₁ : ZMod 7).val : ZMod 1189)) * powSelfHom 1189 1
    let sig_mal := lindell2PSign 1189 (B_ρ := 200) (1 : ZMod 7) id c_key x₂ k₁ k₂ 2
      ⟨180, by omega⟩ 1
    sig_mal ≠ ecdsaSign (1 : ZMod 7) id (x₁ * x₂) (k₁ * k₂) 2 ∧
      ecdsaVerify (1 : ZMod 7) id (lindellJointPublicKey (1 : ZMod 7) x₁ x₂) 2 sig_mal = false := by
  intro x₁ x₂ k₁ k₂ c_key sig_mal
  have hc : c_key ∈
      (ProbComp.eval (paillierEncrypt 1189 ((x₁ : ZMod 7).val : ZMod 1189))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec : paillierDecrypt 1189 (1189 : ℕ).totient
      (lindellParty2Msg 1189 7 200 c_key x₂ k₂
        (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) 2 ⟨180, by omega⟩ 1) =
      ((180 * 7 + lindellMtilde k₂ 2 +
        lindellVtilde k₂ x₂ (id (((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) • (1 : ZMod 7))) *
          (x₁ : ZMod 7).val : ℕ) : ZMod 1189) :=
    paillierDecrypt_lindellEvalC3 coprime_1189_totient 7 (x₁ : ZMod 7).val _ _ 180 hc 1
  have hk2_inv : ((k₂ : ZMod 7)⁻¹) = 5 := inv_eq_of_mul_eq_one_right (by decide)
  have hk1_inv : ((k₁ : ZMod 7)⁻¹) = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have hs_val : sig_mal.2 = 1 := by
    change lindellParty1Finish 1189 7 (1189 : ℕ).totient k₁ _ = (1 : ZMod 7)
    unfold lindellParty1Finish
    rw [hdec, lindellMtilde, lindellVtilde, hk2_inv, hk1_inv]
    decide
  have hr_val : sig_mal.1 = 6 := by decide
  constructor
  · intro heq
    have hmul := congrArg (fun p : ZMod 7 × ZMod 7 => ((k₁ * k₂ : (ZMod 7)ˣ) : ZMod 7) * p.2) heq
    rw [hs_val, ecdsaSign] at hmul
    dsimp only [id_eq, smul_eq_mul] at hmul
    rw [mul_one, mul_inv_cancel_left₀ (Units.ne_zero (k₁ * k₂))] at hmul
    revert hmul
    decide
  · rw [Bool.eq_false_iff, ne_eq, ecdsaVerify_eq_true_iff]
    rintro ⟨_, _, _, _, hrx⟩
    rw [ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey, hr_val, hs_val] at hrx
    simp only [inv_one, id_eq, smul_eq_mul] at hrx
    revert hrx
    decide

/-- **Negative boundary (degenerate zero coordinates fail verification)**: `ecdsaVerify` rejects
any pair with `r = 0` or `s = 0`. -/
theorem boundary_zero_sig_rejected :
    let Q : ZMod 7 := 6
    ecdsaVerify (1 : ZMod 7) id Q 2 (0, 1) = false ∧
      ecdsaVerify (1 : ZMod 7) id Q 2 (1, 0) = false := by
  decide

/-- **Negative boundary (point at infinity and zero public key rejected)**: even when
`rx 0 = 1 ≠ 0`, `ecdsaVerify` rejects `X = ecdsaRecoverNoncePoint g Q m' sig = 0` (both on honest
`Q = 2, m' = 5` and on `Q = 0, m' = 0`), and rejects unvalidated `Q = 0` even when `X = 1 ≠ 0`. -/
theorem boundary_infinity_and_zero_pk_rejected :
    let rxInf : ZMod 7 → ZMod 7 := fun a => if a = 0 then 1 else a
    ecdsaRecoverNoncePoint (q := 7) (1 : ZMod 7) 2 5 (1, 1) = 0 ∧
    ecdsaVerify (1 : ZMod 7) rxInf 2 5 (1, 1) = false ∧
    ecdsaVerify (1 : ZMod 7) rxInf 0 0 (1, 1) = false ∧
    ecdsaVerify (1 : ZMod 7) rxInf 0 1 (1, 1) = false := by
  simp only [ecdsaVerify, ecdsaRecoverNoncePoint, inv_one]
  decide

/-- **Negative boundary (wraparound collision breaks selective-failure characterization)**: on
`q = 5`, `N = 7 * 11 = 77` with `rxWrap a := if a = 0 then 0 else 1` (modeling `E(𝔽_7)` of prime
order `5` where all 4 nonzero points satisfy `x mod 5 = 1`), all non-fiber hypotheses of
`lindell_malformed_c3_verify_eq_decide` hold at `τ = 2, x₁ = 3, x₂ = k₁ = k₂ = 1, m' = 1`, yet the
forged `s_mal = 2` recovers `R' = 2 ≠ 0` with `rxWrap R' = 1 = r`, so `ecdsaVerify` returns
`true ≠ decide (3 < 2)`. -/
theorem boundary_wraparound_breaks_selective_failure_q5_N77 :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let rxWrap : ZMod 5 → ZMod 5 := fun a => if a = 0 then 0 else 1
    let x₁ : (ZMod 5)ˣ := Units.mk0 (3 : ZMod 5) (by decide)
    let c_key : (ZMod (77 ^ 2))ˣ :=
      oneAddPowHom 77 (.ofAdd ((x₁ : ZMod 5).val : ZMod 77)) * powSelfHom 77 1
    let r : ZMod 5 := rxWrap (((1 * 1 : (ZMod 5)ˣ) : ZMod 5) • (1 : ZMod 5))
    let c₃_mal := lindellMaliciousC3 77 5 c_key (lindellMtilde (1 : (ZMod 5)ˣ) 1)
      (lindellVtilde (1 : (ZMod 5)ˣ) 1 r) 2 1
    let s_mal := lindellParty1Finish 77 5 (77 : ℕ).totient (1 : (ZMod 5)ˣ) c₃_mal
    (77 : ℕ).Coprime (77 : ℕ).totient ∧ ¬ (5 : ℕ) ∣ 77 ∧ 2 * 5 ^ 2 ≤ 77 ∧
    ecdsaVerify (1 : ZMod 5) rxWrap (lindellJointPublicKey (1 : ZMod 5) x₁ 1) 1 (r, s_mal) =
      true ∧
    decide ((x₁ : ZMod 5).val < 2) = false := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro rxWrap x₁ c_key r c₃_mal s_mal
  have htot : (77 : ℕ).totient = 60 := by
    have h77 : (77 : ℕ) = 7 * 11 := by norm_num
    rw [h77, Nat.totient_mul ((Nat.coprime_primes (by decide) (by decide)).mpr (by decide)),
      Nat.totient_prime (by decide), Nat.totient_prime (by decide)]
  have hcop : (77 : ℕ).Coprime (77 : ℕ).totient := by rw [htot]; decide
  have hc : c_key ∈ (ProbComp.eval (paillierEncrypt 77 ((x₁ : ZMod 5).val : ZMod 77))).support :=
    mem_support_paillierEncrypt.2 ⟨1, rfl⟩
  have hdec := paillierDecrypt_lindellEvalC3 hcop 5 (x₁ : ZMod 5).val
    (lindellMaliciousOffset 77 5 (lindellMtilde (1 : (ZMod 5)ˣ) 1)
      (lindellVtilde (1 : (ZMod 5)ˣ) 1 r) 2)
    (lindellVtilde (1 : (ZMod 5)ˣ) 1 r + 5) 0 hc 1
  have hs : s_mal = 2 := by
    dsimp only [s_mal, c₃_mal, lindellParty1Finish, lindellMaliciousC3]
    rw [hdec]
    simp only [lindellMtilde, lindellVtilde, lindellMaliciousOffset, Units.val_one, inv_one]
    decide
  refine ⟨hcop, by decide, by norm_num, ?_, by decide⟩
  have h2inv : ((2 : ZMod 5)⁻¹) = 3 := inv_eq_of_mul_eq_one_right (by decide)
  rw [hs, ecdsaVerify_eq_true_iff, ecdsaRecoverNoncePoint, lindellJointPublicKey, ecdsaPublicKey,
    h2inv]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end Concrete

section WordConcrete

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete Schnorr-group description `(p, q, g) = (23, 11, 2)` of prime order `q = 11`. -/
private def schnorr23 : SchnorrGroup.Desc where
  modulus := 23
  order := 11
  generatorResidue := 2
  prime_modulus := by decide
  prime_order := by decide
  one_lt_generator := by decide
  generator_lt := by decide
  generator_pow := by decide

/-- Concrete balanced Paillier modulus `N = 59 * 61 = 3599` (both primes have `size = 6`). -/
private def balMod3599 : BalancedModulus.Desc :=
  ⟨(59, 61), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Concrete polynomial-time `LindellWordSchedule` over `schnorrGroups` at `(23, 11, 2)` with
`B_ρ = 300`, `m' = 2`, `x_corrupt = 3`, `k_corrupt = 4`. -/
private def testWordSchedule : LindellWordSchedule schnorrGroups where
  groupDesc _ := schnorr23
  rxWord _ w := ofBits w
  blindingBound _ := 300
  msg _ := 2
  corruptKeyShare _ := 3
  corruptNonceShare _ := 4
  blindingBound_pos _ := by decide
  corruptKeyShare_ne_zero _ := by decide
  corruptNonceShare_ne_zero _ := by decide
  computableInPolyTime_groupDesc := by realize_ppt
  computableInPolyTime_rxWord := by realize_ppt
  computableInPolyTime_blindingBound := by realize_ppt
  computableInPolyTime_msg := by realize_ppt
  computableInPolyTime_corruptKeyShare := by realize_ppt
  computableInPolyTime_corruptNonceShare := by realize_ppt

/-- Concrete executable check: at `q = 5, N = 11 * 13 = 143, ρ = 12` (`20 * 5 + 5 ^ 2 = 125 ≤ 143`),
the validated `Option` word pipeline (`lindellWordMtilde`, `lindellWordVtilde`,
`lindellWordScaleAddC3`, `lindellWordParty1Finish`) recovers the exact nonzero `s`-coordinate of
`ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 2` (`some 3`), while rejecting the degenerate `s = 0`
message `m' = 1` (`1 + 4 * 1 ≡ 0 [MOD 5]`) with `none` on both sides. -/
theorem witness_lindell_word_exec_q5_N143 :
    let pk := encNat 143
    let sk := encProd encNat encNat (143, 10 * 12)
    let cKey := encNat (Paillier.ciphertext 143 2 1)
    let run (m' : ℕ) :=
      (lindellWordMtilde 5 4 m').bind fun mT =>
        (lindellWordVtilde 5 4 3 4).bind fun vT =>
          let ctShift := encNat (Paillier.ciphertext 143 (12 * 5 + mT) 1)
          (lindellWordScaleAddC3 pk cKey ctShift vT).bind (lindellWordParty1Finish sk 5 3)
    Paillier.validCiphertext 143 cKey = true ∧
    run 2 = some 3 ∧
    run 2 = (ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 2).map Prod.snd ∧
    run 1 = none ∧
    ecdsaWordSign 5 (2 * 3 % 5) (3 * 4 % 5) 4 1 = none := by
  decide

/-- Concrete word-level non-vacuity witness on `schnorrGroups` `(23, 11, 2)` and `N = 59 * 61 =
3599` (`B_ρ = 300`, `n = 6`): instantiates
`lindellWordParty1Finish_mem_support_lindellWordParty2Msg`, `closeTo_lindellWordParty2Msg_simC3`
(including at `B_ρ = 0`), `closeTo_lindellWordParty1RealView_simView`,
`isPPTOn_lindellWordParty1SimView`, and `computableInPolyTime_ecdsaWordSign` across the nonempty
`Paillier.encrypt` support. -/
theorem witness_lindell_word_schnorr23_N3599 :
    (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support.Nonempty ∧
    (∀ cKey ∈ (ProbComp.eval (Paillier.encrypt 6 (encNat balMod3599.modulus) 3)).support,
      (∀ c₃Opt ∈ (ProbComp.eval (lindellWordParty2Msg 6 (encNat balMod3599.modulus) 11 300 cKey
          5 8 7 2)).support,
        c₃Opt.isSome = true ∧
        c₃Opt.bind (lindellWordParty1Finish
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) 11 4) =
          (ecdsaWordSign 11 (3 * 5 % 11) (4 * 8 % 11) 7 2).map Prod.snd) ∧
      CloseTo
        (ProbComp.eval (lindellWordParty2Msg 6 (encNat balMod3599.modulus) 11 0 cKey 5 8 7 2))
        (ProbComp.eval (lindellWordParty1SimC3 6 (encNat balMod3599.modulus) 11 0 4
          (((Units.mk0 (4 : ZMod 11) (by decide) * Units.mk0 8 (by decide) : (ZMod 11)ˣ) :
              ZMod 11)⁻¹ *
            (2 + 7 * ((Units.mk0 (3 : ZMod 11) (by decide) * Units.mk0 5 (by decide) :
              (ZMod 11)ˣ) : ZMod 11))).val))
        ((11 : ℝ≥0∞) / 0 + 12 / 2 ^ 6) ∧
      CloseTo
        (ProbComp.eval (lindellWordParty1RealView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        (ProbComp.eval (lindellWordParty1SimView schnorrGroups testWordSchedule 6
          (encNat balMod3599.modulus)
          (encProd encNat encNat (balMod3599.modulus, balMod3599.totient)) cKey))
        ((11 : ℝ≥0∞) / 300 + 16 / 2 ^ 6)) ∧
    IsPPTOn (encProd encUnary (encProd encBits (encProd encBits encBits)))
      encLindellParty1WordView
      (fun ⟨n, pk, sk, cK⟩ => lindellWordParty1SimView schnorrGroups testWordSchedule n pk sk cK) ∧
    ComputableInPolyTime (fun n : ℕ =>
      ecdsaWordSign (schnorrGroups.order (testWordSchedule.groupDesc n)) 4 10 7 2)
      encUnary (encOption (encProd encNat encNat)) := by
  have hguard : 300 * 11 + 11 ^ 2 ≤ balMod3599.modulus := by decide
  have hsize : 6 ≤ balMod3599.p.size ∧ 6 ≤ balMod3599.q.size := by decide
  let x₁ : (ZMod 11)ˣ := Units.mk0 3 (by decide)
  let k₁ : (ZMod 11)ˣ := Units.mk0 4 (by decide)
  let x₂ : (ZMod 11)ˣ := Units.mk0 5 (by decide)
  let k₂ : (ZMod 11)ˣ := Units.mk0 8 (by decide)
  have hx₁ : (x₁ : ZMod 11).val = 3 := rfl
  have hk₁ : (k₁ : ZMod 11).val = 4 := rfl
  have hx₂ : (x₂ : ZMod 11).val = 5 := rfl
  have hk₂ : (k₂ : ZMod 11).val = 8 := rfl
  have hr : (7 : ZMod 11).val = 7 := rfl
  have hm : (2 : ZMod 11).val = 2 := rfl
  have hrne : (7 : ZMod 11) ≠ 0 := by decide
  refine ⟨PMF.support_nonempty _, fun cKey hcKey => ⟨?_, ?_, ?_⟩,
    isPPTOn_lindellWordParty1SimView schnorrGroups testWordSchedule,
    computableInPolyTime_ecdsaWordSign testWordSchedule.computableInPolyTime_groupDesc
      (.const 4) (.const 10) (.const 7) (.const 2)⟩
  · intro c₃Opt hc₃
    rw [← hx₁] at hcKey
    rw [← hx₂, ← hk₂, ← hr, ← hm] at hc₃
    have hfin := lindellWordParty1Finish_mem_support_lindellWordParty2Msg balMod3599 6 300 hguard
      x₁ k₁ x₂ k₂ (7 : ZMod 11) (2 : ZMod 11) hcKey hc₃
    rw [hk₁] at hfin
    refine ⟨hfin.1.trans (decide_eq_true hrne), hfin.2.trans ?_⟩
    have hecdsa := ecdsaWordSign_eq (x₁ * x₂) (k₁ * k₂) (7 : ZMod 11) (2 : ZMod 11)
    have hmulx : ((x₁ * x₂ : (ZMod 11)ˣ) : ZMod 11).val = 3 * 5 % 11 := rfl
    have hmulk : ((k₁ * k₂ : (ZMod 11)ˣ) : ZMod 11).val = 4 * 8 % 11 := rfl
    rw [hmulx, hmulk, hr, hm] at hecdsa
    rw [hecdsa]
    split_ifs <;> rfl
  · rw [← hx₁] at hcKey
    have hc0 := closeTo_lindellWordParty2Msg_simC3 balMod3599 6 0 hsize x₁ k₁ x₂ k₂ (7 : ZMod 11)
      (2 : ZMod 11) hrne hcKey
    dsimp only at hc0
    simpa only [hx₂, hk₂, hr, hm, hk₁, Nat.cast_zero, Nat.cast_ofNat] using hc0
  · have h3 : testWordSchedule.corruptKeyShare 6 %
        schnorrGroups.order (testWordSchedule.groupDesc 6) = 3 := rfl
    rw [← h3] at hcKey
    exact closeTo_lindellWordParty1RealView_simView schnorrGroups testWordSchedule 6 balMod3599
      hsize hguard hcKey

/-- **Negative boundary (zero nonces/shares/r and degenerate `s = 0` rejected universally)**:
`lindellWordMtilde`, `lindellWordVtilde`, `lindellWordParty2Msg`, `lindellWordParty1Finish`, and
`ecdsaWordSign` universally reject zero nonces/shares/`r`, `B_ρ = 0`, and `s = 0` outcomes. -/
theorem boundary_word_zero_nonces_and_zero_sig_rejected
    (n q B_ρ x x₂ k k₂ r m' : ℕ) (pk sk cKey c₃ : List Bool) :
    lindellWordMtilde q 0 m' = none ∧
    lindellWordVtilde q 0 x₂ r = none ∧
    lindellWordVtilde q k₂ 0 r = none ∧
    lindellWordVtilde q k₂ x₂ 0 = none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ 0 r m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey 0 k₂ r m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ cKey x₂ k₂ 0 m') = PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q 0 cKey x₂ k₂ r m') = PMF.pure none ∧
    lindellWordParty1Finish sk q 0 c₃ = none ∧
    ecdsaWordSign q x 0 r m' = none ∧
    ecdsaWordSign q 0 k r m' = none ∧
    ecdsaWordSign q x k 0 m' = none ∧
    ecdsaWordSign 5 2 3 4 2 = none := by
  refine ⟨by simp [lindellWordMtilde], by simp [lindellWordVtilde],
    by simp [lindellWordVtilde], by simp [lindellWordVtilde],
    by simp [lindellWordParty2Msg, lindellWordMtilde], ?_, ?_, ?_,
    by simp [lindellWordParty1Finish],
    by simp [ecdsaWordSign], by simp [ecdsaWordSign], by simp [ecdsaWordSign], by decide⟩
  · unfold lindellWordParty2Msg lindellWordVtilde
    cases lindellWordMtilde q k₂ r <;> simp
  · unfold lindellWordParty2Msg lindellWordVtilde
    cases lindellWordMtilde q k₂ m' <;> simp
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;> simp

/-- **Negative boundary (degenerate `pk`/`sk`, zero/trivial ciphertexts, and trailing-`false`
framing rejected universally)**: `lindellWordScaleAddC3`, `lindellWordParty2Msg`, and
`lindellWordParty1Finish` reject `pk = []`, `pk = encNat 1`, `cKey = encNat 0`, `vTilde = 0`,
`c₃ ∈ {encNat 0, encNat 1}`, and non-canonical trailing `false` bits. -/
theorem boundary_word_paillier_framing_and_trivial_ct_rejected
    (n q B_ρ x₂ k₂ r m' k₁ vTilde : ℕ) (pk sk cKey ctShift : List Bool) :
    lindellWordScaleAddC3 [] cKey ctShift vTilde = none ∧
    lindellWordScaleAddC3 (encNat 1) cKey ctShift vTilde = none ∧
    lindellWordScaleAddC3 pk (encNat 0) ctShift vTilde = none ∧
    lindellWordScaleAddC3 pk cKey ctShift 0 = none ∧
    lindellWordParty1Finish sk q k₁ (encNat 0) = none ∧
    lindellWordParty1Finish sk q k₁ (encNat 1) = none ∧
    ProbComp.eval (lindellWordParty2Msg n (pk ++ [false]) q B_ρ cKey x₂ k₂ r m') =
      PMF.pure none ∧
    ProbComp.eval (lindellWordParty2Msg n pk q B_ρ (cKey ++ [false]) x₂ k₂ r m') =
      PMF.pure none := by
  have htrail : ∀ w : List Bool, (encNat (ofBits (w ++ [false])) == w ++ [false]) = false :=
    fun w => beq_eq_false_iff_ne.mpr fun h => by
      have hof : ofBits (w ++ [false]) = ofBits w := by
        rw [ofBits, List.foldr_append]
        rfl
      have hlen := congrArg List.length h
      have hle := length_encNat_ofBits_le w
      rw [hof, List.length_append, List.length_singleton] at hlen
      omega
  have hv1 : ∀ ct, Paillier.validCiphertext 1 ct = false := fun ct => by
    rw [Bool.eq_false_iff, ne_eq, Paillier.validCiphertext_eq_true_iff]
    omega
  refine ⟨by simp [lindellWordScaleAddC3, Paillier.validCiphertext, show ofBits [] = 0 from rfl],
    ?_, ?_, by simp [lindellWordScaleAddC3], ?_, ?_, ?_, ?_⟩
  · dsimp only [lindellWordScaleAddC3]
    rw [ofBits_encNat, hv1]
    rfl
  · have hv0 : Paillier.validCiphertext (ofBits pk) (encNat 0) = false := rfl
    dsimp only [lindellWordScaleAddC3]
    rw [hv0]
    simp
  · have hdec0 : Paillier.decrypt sk (encNat 0) = none := by
      rw [Paillier.decrypt_eq_none_iff, ofBits_encNat, Nat.coprime_zero_left]
      omega
    rw [lindellWordParty1Finish, hdec0]
    split_ifs <;> rfl
  · unfold lindellWordParty1Finish
    split_ifs with hk
    · dsimp only [Paillier.decrypt, Paillier.decryptNat]
      rw [ofBits_encNat]
      split_ifs with h1 h2
      · have hN2 : ofBits (undelimit sk) ^ 2 ≠ 0 := by
          have := h2.1
          positivity
        have h1lt : 1 < ofBits (undelimit sk) ^ 2 := one_lt_pow₀ h2.1 two_ne_zero
        simp [powMod_of_ne_zero hN2, Nat.mod_eq_of_lt h1lt, show ofBits [] = 0 from rfl]
      · rfl
      · rfl
    · rfl
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;>
      simp only [htrail, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · unfold lindellWordParty2Msg
    cases lindellWordMtilde q k₂ m' <;> cases lindellWordVtilde q k₂ x₂ r <;>
      simp only [Paillier.validCiphertext, htrail, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

/-- **Negative boundary (concrete canonical vs trailing-`false` separation)**: on `N = 143, q = 5`,
appending trailing `false` bits to `pk` or `cKey` changes `lindellWordParty2Msg` from a valid
ciphertext distribution (supported on `some _`) to deterministic `PMF.pure none`. -/
theorem boundary_word_trailing_false_separation_q5_N143 :
    let pk := encNat 143
    let cKey := encNat (Paillier.ciphertext 143 2 1)
    ProbComp.eval (lindellWordParty2Msg 4 (pk ++ [false]) 5 20 cKey 3 4 4 1) ≠
      ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) ∧
    ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 (cKey ++ [false]) 3 4 4 1) ≠
      ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) := by
  intro pk cKey
  have hvalid : ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1) ≠ PMF.pure none := by
    intro heq
    have hm : lindellWordMtilde 5 4 1 = some 4 := by decide
    have hv : lindellWordVtilde 5 4 3 4 = some 3 := by decide
    have hok : ((encNat (ofBits pk) == pk) && Paillier.validCiphertext (ofBits pk) cKey &&
        decide (0 < 20)) = true := by decide
    have hmem : none ∈ (ProbComp.eval (lindellWordParty2Msg 4 pk 5 20 cKey 3 4 4 1)).support := by
      rw [heq]
      simp
    dsimp only [lindellWordParty2Msg] at hmem
    rw [hm, hv, hok] at hmem
    simp only [↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨ρ, _, ctShift, hct, hnone⟩ := hmem
    obtain ⟨r₃, hr₃, rfl⟩ := Paillier.exists_of_mem_support_encrypt
      (by simpa only [pk] using hct)
    have hct_valid : Paillier.validCiphertext 143 (encNat (Paillier.ciphertext 143 (ρ * 5 + 4) r₃))
        = true :=
      Paillier.validCiphertext_encNat (by decide) (Paillier.ciphertext_lt (by decide) _ _)
        (Paillier.coprime_ciphertext hr₃)
    have hpk1 : (encNat (ofBits pk) == pk) = true := by decide
    have hcK1 : Paillier.validCiphertext (ofBits pk) cKey = true := by decide
    have hct1 : Paillier.validCiphertext (ofBits pk)
        (encNat (Paillier.ciphertext 143 (ρ * 5 + 4) r₃)) = true := by
      simpa only [show ofBits pk = 143 from by decide] using hct_valid
    dsimp only [lindellWordScaleAddC3] at hnone
    rw [hpk1, hcK1, hct1] at hnone
    simp at hnone
  have hrej := boundary_word_paillier_framing_and_trivial_ct_rejected 4 5 20 3 4 4 1 3 1 pk []
    cKey []
  exact ⟨hrej.2.2.2.2.2.2.1.symm ▸ hvalid.symm, hrej.2.2.2.2.2.2.2.symm ▸ hvalid.symm⟩

end WordConcrete

end CslibFrontierTests.ThresholdLindellECDSA
