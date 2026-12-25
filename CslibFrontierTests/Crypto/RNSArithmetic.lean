/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

meta import CslibFrontier.Crypto.Computational.RLWE.KeySwitch.RNSHybrid
import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Witnesses and Regression Tests for BEHZ '16 / HPS '19 RNS Arithmetic

External-module concrete witnesses for `CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`:

1. **Primary Scalar & Basis Witness** (`witness_rns_3_5_7_msk11_t2`): `B = [3, 5, 7]` (`Q = 105`),
   `m_sk = 11`, `t = 2`, jointly exercising `rnsRingEquiv`, BEHZ unsigned overflow (`α = 2 = k - 1`
   at `x = 4`), exact Shenoy–Kumaresan base conversion (unsigned and centered), HPS '19 exact &
   dyadic simple scaling + complex scaling `Q → P = 11`, and BGV RNS `ModDown` dropping `q_last = 7`
   from `105` onto `B' = [3, 5]`.
2. **Centered Overflow Sharpness Witness** (`witness_rns_centered_sharp_k4`): `B4 = [3, 5, 7, 11]`
   (`Q = 1155`), attaining `α = -2` at `x = (443 : ZMod 1155)` (`|α| = 2 = 4 / 2`), alongside
   `behz_exactBconvSK_centered_eq` at the sharp threshold `k = 4, m_sk = 5` (`2 * (4 / 2) < 5`).
3. **Polynomial & Ciphertext Decryption Tests**: concrete `d = 2` checks for `rnsPolyEquiv_phase`,
   `behz_exactBconvSKPoly_eq`, `hpsRNSBFVDecryptExact_eq_decrypt`,
   `hpsRNSBFVDecryptDyadic_correct`, `hps_complexScalingPoly_rns_eq_and_error`, and
   `bgvRNSModDownPoly_phase_error_le`.
4. **Materialized RNS-CRT Hybrid Key-Switching Compiled `#eval` Checks (`section RNSHybrid`)**:
   finite regression checks verifying functional agreement and non-vacuous phase bounds (`< 38` in
   `ZMod 77`) via `@[csimp]` on `d = 4, B = [7, 11]` across three single-shot calls
   (`rnsHybridKeySwitch`, `rnsHybridRelin`, `rnsHybridAutomorphKeySwitch`) and three `16`-step
   chains (`16`-step `rnsHybridAutomorphKeySwitch` with `g = 5`, `16`-step repeated
   multiplication, and `16`-step repeated squaring), with `P = 13` on the five noisy fixtures and
   `P = 1` on the exact repeated-squaring fixture `relSqN`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.RNSArithmetic

open Cslib Cslib.Crypto.RLWE

/-- Concrete 3-prime RNS basis `B = [3, 5, 7]` (`Q = 105`). -/
private def rnsBasis357 : RNSBasis 3 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 2-prime RNS basis `B' = [3, 5]` (`Q' = 15`), obtained from `[3, 5, 7]` by dropping
`q_last = 7`. -/
private def rnsBasis35 : RNSBasis 2 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 4-prime RNS basis `B4 = [3, 5, 7, 11]` (`Q = 1155`) witnessing sharpness of centered
overflow `|α| = 2 = 4 / 2`. -/
private def rnsBasis35711 : RNSBasis 4 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 11
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 4-prime RNS basis `B_sharp = [3, 7, 11, 13]` (`Q = 3003`) for testing
`behz_exactBconvSK_centered_eq` at the sharp threshold `k = 4, m_sk = 5`. -/
private def rnsBasis371113 : RNSBasis 4 where
  q := fun | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 7 | ⟨2, _⟩ => 11 | ⟨3, _⟩ => 13
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Concrete 2-prime RNS target basis `P = [11, 13]` (`Q'' = 143`, coprime to `[3, 5, 7]`) for
RNS-to-RNS complex scaling tests. -/
private def rnsBasis1113 : RNSBasis 2 where
  q := fun | ⟨0, _⟩ => 11 | ⟨1, _⟩ => 13
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private theorem invZMod_eq_of_mul {k : ℕ} (B : RNSBasis k) (i : Fin k) (u : ZMod (B.q i))
    (h : (B.cofactorNat i : ZMod (B.q i)) * u = 1) : B.invZMod i = u := by
  calc B.invZMod i = 1 * B.invZMod i := (one_mul _).symm
    _ = ((B.cofactorNat i : ZMod (B.q i)) * u) * B.invZMod i := by rw [h]
    _ = u * ((B.cofactorNat i : ZMod (B.q i)) * B.invZMod i) := by ring
    _ = u := by rw [B.cofactorNat_mul_invZMod i, mul_one]

private theorem witness_rns357_sum :
    (∑ i : Fin 3, rnsCoeffUnsigned rnsBasis357 4 i *
      rnsBasis357.cofactor i) = (4 % (rnsBasis357.Q : ℤ)) + 2 * (rnsBasis357.Q : ℤ) := by
  have hQ : rnsBasis357.Q = 105 := by decide
  rw [Fin.sum_univ_three, hQ]
  have hc0 : rnsBasis357.cofactor 0 = 35 := by decide
  have hc1 : rnsBasis357.cofactor 1 = 21 := by decide
  have hc2 : rnsBasis357.cofactor 2 = 15 := by decide
  have hi0 : rnsBasis357.invZMod 0 = 2 :=
    invZMod_eq_of_mul rnsBasis357 0 2 (by
      rw [show rnsBasis357.cofactorNat 0 = 35 by decide]; decide)
  have hi1 : rnsBasis357.invZMod 1 = 1 :=
    invZMod_eq_of_mul rnsBasis357 1 1 (by
      rw [show rnsBasis357.cofactorNat 1 = 21 by decide]; decide)
  have hi2 : rnsBasis357.invZMod 2 = 1 :=
    invZMod_eq_of_mul rnsBasis357 2 1 (by
      rw [show rnsBasis357.cofactorNat 2 = 15 by decide]; decide)
  simp only [rnsCoeffUnsigned, RNSBasis.inv, hi0, hi1, hi2, hc0, hc1, hc2]
  decide

/-- Primary scalar & basis non-vacuity witness on `B = [3, 5, 7]` (`Q = 105`, `m_sk = 11`,
`t = 2`). -/
theorem witness_rns_3_5_7_msk11_t2 :
    rnsBasis357.Q = 105 ∧
    (rnsRingEquiv rnsBasis357).symm (rnsRingEquiv rnsBasis357 (4 : ZMod rnsBasis357.Q)) = 4 ∧
    (∑ i : Fin 3, rnsCoeffUnsigned rnsBasis357 4 i *
        rnsBasis357.cofactor i) = (4 % (rnsBasis357.Q : ℤ)) + 2 * (rnsBasis357.Q : ℤ) ∧
    (∀ p : ℕ, behzExactBconvSK rnsBasis357 11
      (fun i => ((4 : ℤ) : ZMod (rnsBasis357.q i))) ((4 : ℤ) : ZMod 11) p = ((4 : ℤ) : ZMod p)) ∧
    (∀ p : ℕ, behzExactBconvSKCentered rnsBasis357 11
      (fun i => ((-19 : ℤ) : ZMod (rnsBasis357.q i))) ((-19 : ℤ) : ZMod 11) p =
        ((-19 : ℤ) : ZMod p)) ∧
    (round (∑ i : Fin 3,
        (((2 : ℤ) * rnsCoeffUnsigned rnsBasis357 4 i : ℤ) : ℚ) / (rnsBasis357.qInt i : ℚ)) ≡
      round ((((2 : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) [ZMOD 2]) ∧
    (hpsSimpleScalingDyadic rnsBasis357 2 6 (rnsCoeffUnsigned rnsBasis357 4) ≡
      round ((((2 : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) [ZMOD 2]) ∧
    (hpsComplexScalingMod rnsBasis357 2 6 11
        (fun i => ((200 : ℤ) : ZMod (rnsBasis357.q i))) ((200 : ℤ) : ZMod 11) =
      (hpsComplexScalingInt rnsBasis357 2 6 200 : ZMod 11) ∧
      |(hpsComplexScalingInt rnsBasis357 2 6 200 : ℚ) -
          (((2 : ℤ) * 200 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)| ≤
        1 / 2 + (3 : ℚ) * 2 / (2 : ℚ) ^ 6) ∧
    (rnsBasis35.Q * 7 = 105 ∧
      (7 : ℤ) ∣ 37 + 2 * bgvRNSModDownDelta 2 7 (37 : ZMod 7) ∧
      bgvRNSModDownInt 2 7 37 ≡ 37 [ZMOD 2] ∧
      |(bgvRNSModDownInt 2 7 37 : ℚ) - (37 : ℚ) / (7 : ℕ)| ≤ (2 : ℚ) / 2 ∧
      ∀ i : Fin 2, bgvRNSModDown rnsBasis35 2 7
        (fun j => ((37 : ℤ) : ZMod (rnsBasis35.q j))) ((37 : ℤ) : ZMod 7) i =
        (bgvRNSModDownInt 2 7 37 : ZMod (rnsBasis35.q i))) := by
  have hQ : rnsBasis357.Q = 105 := by decide
  have hQ' : rnsBasis35.Q = 15 := by decide
  have hcop11 : Nat.Coprime rnsBasis357.Q 11 := by rw [hQ]; decide
  have hcop7 : Nat.Coprime rnsBasis35.Q 7 := by rw [hQ']; decide
  refine ⟨hQ, (rnsRingEquiv rnsBasis357).left_inv 4, witness_rns357_sum,
    behz_exactBconvSK_eq rnsBasis357 11 hcop11 (by decide) (by decide) (by rw [hQ]; decide),
    behz_exactBconvSK_centered_eq rnsBasis357 11 hcop11 (by decide) (by rw [hQ]; decide),
    hps_simpleScaling_exact rnsBasis357 2 4 _ (rnsCoeffUnsigned_modEq rnsBasis357 4),
    hps_simpleScaling_dyadic rnsBasis357 2 6 (ε := (1 : ℚ) / 8) 4 _
      (rnsCoeffUnsigned_modEq rnsBasis357 4) (by norm_num) ?_,
    ⟨hps_complexScaling_mod_eq rnsBasis357 2 6 11 hcop11 200,
      hps_complexScaling_error rnsBasis357 2 6 200⟩,
    ⟨by rw [hQ'], bgvRNSModDown_dvd 2 7 (by decide) 37,
      bgvRNSModDown_modEq_of_one 2 7 (by decide) 37,
      bgvRNSModDown_error_le 2 7 (by decide) (by decide) 37,
      bgvRNSModDown_eq_cast rnsBasis35 2 7 hcop7 (by decide) 37⟩⟩
  have hround : round (((((2 : ℕ) : ℤ) * 4 : ℤ) : ℚ) / (rnsBasis357.Q : ℕ)) = 0 := by
    rw [hQ, round_eq_zero_iff, Set.mem_Ico]; constructor <;> norm_num
  rw [hround, hQ]; norm_num

/-- Sharpness witness for `fastBconv_overflow_centered` at `k = 4`, `B4 = [3, 5, 7, 11]`
(`Q = 1155`): at `x = (443 : ZMod 1155)`, centered CRT reconstruction attains `α = -2`, meeting
`|α| = 2 = 4 / 2` with equality; also verifies `behz_exactBconvSK_centered_eq` at `k = 4, m_sk = 5`
on `[3, 7, 11, 13]` (`2 * (4 / 2) < 5`). -/
theorem witness_rns_centered_sharp_k4 :
    rnsBasis35711.Q = 1155 ∧
    (let x : ZMod rnsBasis35711.Q := ((443 : ℤ) : ZMod rnsBasis35711.Q)
    let c := rnsCoeffCentered rnsBasis35711 (rnsRingEquiv rnsBasis35711 x)
    (∑ i : Fin 4, c i * rnsBasis35711.cofactor i) = x.valMinAbs + (-2) * (rnsBasis35711.Q : ℤ) ∧
    |(-2 : ℤ)| = (4 / 2 : ℕ)) ∧
    (∀ p : ℕ, behzExactBconvSKCentered rnsBasis371113 5
      (fun i => ((-17 : ℤ) : ZMod (rnsBasis371113.q i))) ((-17 : ℤ) : ZMod 5) p =
        ((-17 : ℤ) : ZMod p)) := by
  have hQ : rnsBasis35711.Q = 1155 := by decide
  have hQ' : rnsBasis371113.Q = 3003 := by decide
  have : NeZero rnsBasis35711.Q := ⟨rnsBasis35711.Q_ne_zero⟩
  refine ⟨hQ, ⟨?_, by decide⟩, behz_exactBconvSK_centered_eq rnsBasis371113 5
    (by rw [hQ']; decide) (by decide) (by rw [hQ']; decide)⟩
  have hvma : ((443 : ℤ) : ZMod rnsBasis35711.Q).valMinAbs = 443 :=
    (ZMod.valMinAbs_spec _ 443).mpr ⟨rfl, by rw [hQ]; constructor <;> norm_num⟩
  have hres : rnsRingEquiv rnsBasis35711 ((443 : ℤ) : ZMod rnsBasis35711.Q) =
      fun i => ((443 : ℤ) : ZMod (rnsBasis35711.q i)) := by
    funext i; exact rnsRingEquiv_intCast rnsBasis35711 443 i
  have hi0 : rnsBasis35711.invZMod 0 = 1 :=
    invZMod_eq_of_mul rnsBasis35711 0 1 (by
      rw [show rnsBasis35711.cofactorNat 0 = 385 by decide]; decide)
  have hi1 : rnsBasis35711.invZMod 1 = 1 :=
    invZMod_eq_of_mul rnsBasis35711 1 1 (by
      rw [show rnsBasis35711.cofactorNat 1 = 231 by decide]; decide)
  have hi2 : rnsBasis35711.invZMod 2 = 2 :=
    invZMod_eq_of_mul rnsBasis35711 2 2 (by
      rw [show rnsBasis35711.cofactorNat 2 = 165 by decide]; decide)
  have hi3 : rnsBasis35711.invZMod 3 = 2 :=
    invZMod_eq_of_mul rnsBasis35711 3 2 (by
      rw [show rnsBasis35711.cofactorNat 3 = 105 by decide]; decide)
  have hc0 : rnsBasis35711.cofactor 0 = 385 := by decide
  have hc1 : rnsBasis35711.cofactor 1 = 231 := by decide
  have hc2 : rnsBasis35711.cofactor 2 = 165 := by decide
  have hc3 : rnsBasis35711.cofactor 3 = 105 := by decide
  rw [hvma, hres, hQ, Fin.sum_univ_four]
  simp only [rnsCoeffCentered, hi0, hi1, hi2, hi3, hc0, hc1, hc2, hc3]
  decide

/-- Concrete `d = 2` polynomial RNS BFV decryption and BEHZ base-conversion witness on
`B = [3, 5, 7]` (`Q = 105, t = 2, m_sk = 11, prec = 6`). -/
theorem witness_poly_rns_bfv_decryption :
    let m : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 0]
    let s : Negacyclic (ZMod rnsBasis357.Q) 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Negacyclic (ZMod rnsBasis357.Q) 2 := Negacyclic.ofCoeffs ![13, 29]
    let v : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![2, -1]
    let phase : Negacyclic (ZMod rnsBasis357.Q) 2 :=
      castPoly ((BFV.delta rnsBasis357.Q 2 : ℤ) • BFV.plainLift m + v)
    let ct : Ciphertext 2 rnsBasis357.Q := ⟨a, phase + a * s⟩
    (rnsPolyEquiv rnsBasis357 2 (ct.phase s) 0 =
      Ciphertext.phase (rnsPolyEquiv rnsBasis357 2 s 0)
        ⟨rnsPolyEquiv rnsBasis357 2 ct.mask 0, rnsPolyEquiv rnsBasis357 2 ct.body 0⟩) ∧
    (hpsRNSBFVDecryptExact rnsBasis357 2 (rnsPolyEquiv rnsBasis357 2 (ct.phase s)) =
        BFV.decrypt 2 s ct) ∧
    (hpsRNSBFVDecryptDyadic rnsBasis357 2 6 (rnsPolyEquiv rnsBasis357 2 (ct.phase s)) = m) ∧
    (behzExactBconvSKPoly rnsBasis357 11
        (fun i => castPoly (q := rnsBasis357.q i) (Negacyclic.ofCoeffs ![4, 99]))
        (castPoly (q := 11) (Negacyclic.ofCoeffs ![4, 99])) 13 =
      castPoly (q := 13) (Negacyclic.ofCoeffs ![4, 99])) := by
  intro m s a v phase ct
  have hQ : rnsBasis357.Q = 105 := by decide
  have hcop11 : Nat.Coprime rnsBasis357.Q 11 := by rw [hQ]; decide
  have hph : ct.phase s = castPoly ((BFV.delta rnsBasis357.Q 2 : ℤ) • BFV.plainLift m + v) := by
    simp [ct, Ciphertext.phase, phase]
  refine ⟨rnsPolyEquiv_phase rnsBasis357 s ct 0,
    hpsRNSBFVDecryptExact_eq_decrypt rnsBasis357 2 s ct, ?_, ?_⟩
  · refine hpsRNSBFVDecryptDyadic_correct rnsBasis357 2 6 (ε := (1 : ℚ) / 8)
      (by norm_num) s ct m v hph fun j => ?_
    fin_cases j <;> simp [v, hQ] <;> norm_num
  · refine behz_exactBconvSKPoly_eq rnsBasis357 11 hcop11 (by decide)
      (Negacyclic.ofCoeffs ![4, 99]) ?_ ?_ 13 <;> intro j <;> fin_cases j <;> simp <;> omega

/-- Concrete `d = 2` polynomial BGV RNS `ModDown` (`q_last = 7` dropped onto `B' = [3, 5]`) and
RNS-to-RNS complex scaling witness. -/
theorem witness_poly_rns_moddown_and_scaling :
    let a : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![37, -19]
    let b : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![41, 25]
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a' := bgvRNSModDownPolyInt 2 7 a
    let b' := bgvRNSModDownPolyInt 2 7 b
    (bgvRNSModDownPoly rnsBasis35 2 7 (fun i => castPoly (q := rnsBasis35.q i) a) (castPoly a) =
      rnsPolyEquiv rnsBasis35 2 (castPoly (q := rnsBasis35.Q) a')) ∧
    (∀ j : Fin 2, (7 : ℤ) * (b' - a' * s).coeffs j ≡ (b - a * s).coeffs j [ZMOD 2]) ∧
    (∀ j : Fin 2,
      |((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (7 : ℕ)| ≤
        ((2 : ℚ) / 2) * (1 + ∑ l : Fin 2, |(s.coeffs l : ℚ)|)) ∧
    (hpsComplexScalingPolyRNS rnsBasis357 rnsBasis1113 2 6
        (fun i => castPoly (q := rnsBasis357.q i) a)
        (fun l => castPoly (q := rnsBasis1113.q l) a) =
      rnsPolyEquiv rnsBasis1113 2
        (castPoly (q := rnsBasis1113.Q) (hpsComplexScalingPolyInt rnsBasis357 2 6 a))) := by
  intro a b s a' b'
  have hQ : rnsBasis357.Q = 105 := by decide
  have hQ' : rnsBasis35.Q = 15 := by decide
  have hQ'' : rnsBasis1113.Q = 143 := by decide
  have hcop7 : Nat.Coprime rnsBasis35.Q 7 := by rw [hQ']; decide
  have hcop143 : Nat.Coprime rnsBasis357.Q rnsBasis1113.Q := by rw [hQ, hQ'']; decide
  have hmd := bgvRNSModDownPoly_phase_error_le rnsBasis35 2 7 (by decide) hcop7 (by decide) a b s
  have hsc := hps_complexScalingPoly_rns_eq_and_error rnsBasis357 rnsBasis1113 2 6 hcop143 a
  exact ⟨hmd.1, hmd.2.2.1, hmd.2.2.2, hsc.1⟩

section RNSHybrid

private meta def rnsBasis711 : RNSBasis 2 where
  q := ![7, 11]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

private meta def runMaterializedRNSHybrid (steps : ℕ) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  let B := rnsBasis711
  let hg : Odd 5 := by decide
  let s₁ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 1]
  let s₂ : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
  let e : Fin 2 → Negacyclic ℤ 4 := fun _ => Negacyclic.ofCoeffs ![1, -1, 1, 0]
  let ak : Fin 2 → Negacyclic (ZMod (B.Q * 13)) 4 :=
    ![Negacyclic.ofCoeffs ![3, 5, 7, 11], Negacyclic.ofCoeffs ![2, 4, 6, 8]]
  let mkKSK (t : ℕ) (s_in : Negacyclic ℤ 4) (err : Fin 2 → Negacyclic ℤ 4) :
      KeySwitchKey 4 (B.Q * 13) 2 := ⟨fun j =>
    ⟨ak j, ak j * castPoly s₂ +
      ((13 * B.cofactorNat j : ℕ) : ZMod (B.Q * 13)) • castPoly s_in +
      (t : ZMod (B.Q * 13)) • castPoly (err j)⟩⟩
  let ct₁ : Ciphertext 4 B.Q :=
    ⟨Negacyclic.ofCoeffs ![13, 29, 41, 53], Negacyclic.ofCoeffs ![7, 19, 31, 61]⟩
  let ct₂ : Ciphertext 4 B.Q :=
    ⟨Negacyclic.ofCoeffs ![5, 17, 23, 37], Negacyclic.ofCoeffs ![11, 21, 43, 59]⟩
  let aUnit : Negacyclic (ZMod B.Q) 4 := Negacyclic.ofCoeffs ![5, 17, 23, 37]
  let ctUnit : Ciphertext 4 B.Q := ⟨aUnit, aUnit * castPoly s₂ + 1⟩
  let errLe (diff : Negacyclic (ZMod B.Q) 4) (bd : ℤ) : Bool :=
    (List.finRange 4).all fun i => decide (|(diff.coeffs i).valMinAbs| ≤ bd)
  let sw2 := rnsHybridKeySwitch B 2 13 (mkKSK 2 s₁ e) ct₁
  let rel := rnsHybridRelin B 2 13 (mkKSK 2 (s₂ ^ 2) e) (tensorMul ct₁ ct₂)
  let autk1 := mkKSK 1 (galoisAutomorph 5 hg s₂) e
  let rlk1 := mkKSK 1 (s₂ ^ 2) e
  let rlkExact : KeySwitchKey 4 (B.Q * 1) 2 := ⟨fun j =>
    let a : Negacyclic (ZMod (B.Q * 1)) 4 :=
      if j.val = 0 then Negacyclic.ofCoeffs ![3, 5, 7, 11] else Negacyclic.ofCoeffs ![2, 4, 6, 8]
    ⟨a, a * castPoly s₂ + ((1 * B.cofactorNat j : ℕ) : ZMod (B.Q * 1)) • castPoly (s₂ ^ 2)⟩⟩
  let rot1 := rnsHybridAutomorphKeySwitch B 1 13 5 hg autk1 ct₁
  let rotN := Fin.foldl steps (fun c _ => rnsHybridAutomorphKeySwitch B 1 13 5 hg autk1 c) ct₁
  let relMulN := Fin.foldl steps (fun c _ => rnsHybridRelin B 1 13 rlk1 (tensorMul c ctUnit)) ct₁
  -- Exact repeated squaring (`P = 1`, zero key-switch error).
  let relSqN :=
    Fin.foldl steps (fun c _ => rnsHybridRelin B 1 1 rlkExact (tensorMul c c)) ctUnit
  (errLe (sw2.phase (castPoly s₂) - ct₁.phase (castPoly s₁)) 8,
    errLe (rel.phase (castPoly s₂) - (tensorMul ct₁ ct₂).phase (castPoly s₂)) 8,
    errLe (rot1.phase (castPoly s₂) - galoisAutomorph 5 hg (ct₁.phase (castPoly s₂))) 4,
    errLe (rotN.phase (castPoly s₂) - ct₁.phase (castPoly s₂)) 4,
    errLe (relMulN.phase (castPoly s₂) - ct₁.phase (castPoly s₂)) 4,
    decide (relSqN.phase (castPoly s₂) = 1))

/-- info: (true, true, true, true, true, true) -/
#guard_msgs in
#eval runMaterializedRNSHybrid 16

end RNSHybrid

end CslibFrontierTests.Crypto.RNSArithmetic
