/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic

import CslibFrontier.Tactic.LinarithCast

/-!
# Pure-RNS BFV encryption, multiplication and decryption

BFV ciphertexts modulo `Q = ∏ i, q_i` stored as one `Ciphertext d (B.q i)` per modulus of an
`RNSBasis` `B`, with every homomorphic operation computed limb by limb from residues only. The
algorithms follow the full-RNS variants of the Fan–Vercauteren scheme ([FanVercauteren2012]):
centered fast base extension and Shenoy–Kumaresan back-conversion ([BajardEynardHasanZucca2017])
and dyadic complex scaling with dyadic decryption ([HaleviPolyakovShoup2019]), all taken from
`CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`.

Multiplication extends both input ciphertexts from `B` to an auxiliary basis `B'` and a redundant
modulus `m_sk` (`rnsExtend`), tensors limbwise in every modulus, scales by `t / Q` with
`hpsComplexScalingPolyRNS` / `hpsComplexScalingMod`, and converts the result back to `B` exactly
(`rnsScaleRound`). Relinearization decomposes the quadratic component into its centered CRT digits
`[c₂ · Q_i⁻¹]_{q_i}` and multiplies them with a key encrypting `Q_i · s²` in every limb
(`rnsRelin`).

## Scope

Correctness is proved against `CslibFrontier.Crypto.Computational.RLWE.BFV`: the fast base
extension of a ciphertext is its centered lift plus an overflow `Q • α` with `|α| ≤ k / 2`, so the
unscaled integer tensor of CRT lifts equals the centered-lift integer tensor plus `Q • M`, and the
scaled triple `Z` equals `tensorMulInt` plus `t • M` plus the dyadic rounding gap `δ`.
Hence `rnsTensorMul_phase_and_noise_le` reuses `tensorMul_phase_and_noise_le` and
`roundError_quad_bound`, adding the overflow noise
`d · (k / 2) · (1 + d B_s) · (2 (Q mod t)(t - 1) + t (B₁ + B₂))` and the dyadic rounding noise
`(1 + k t / 2^prec)(1 + d B_s + d² B_s²)`. Compared with
`CslibFrontier.Crypto.Computational.RLWE.BFV`, which multiplies modulo a single `q` through
`centerLiftPoly` and relinearizes with unsigned base-`2^b` digits, and with
`CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic`, which provides the scalar and polynomial
CRT, base conversion and scaling primitives on their own, this module assembles a ciphertext-level
pipeline in which no operation reconstructs an element of `ZMod Q`. Back-conversion is the exact
centered Shenoy–Kumaresan conversion (it needs `2 * (k' / 2) < m_sk` and an auxiliary modulus
`B'.Q` above the scaled tensor), relinearization uses the RNS digits without a special modulus
(noise proportional to `∑ i, q_i / 2`), and the bounds are deterministic worst-case `ℓ_∞` bounds:
no sampling, NTT or security statement. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.rnsEncrypt`: limbwise encryption with the global scale `B.Q / t`.
* `Cslib.Crypto.RLWE.BFV.rnsExtend`: centered fast base extension of an RNS ciphertext.
* `Cslib.Crypto.RLWE.BFV.rnsScaleRound`: dyadic `t / Q` scaling into `B'` and `m_sk` followed by
  exact back-conversion to `B`.
* `Cslib.Crypto.RLWE.BFV.rnsTensorMul`, `Cslib.Crypto.RLWE.BFV.rnsTensorNoiseBound`: pure-RNS
  tensor multiplication and its noise bound.
* `Cslib.Crypto.RLWE.BFV.IsRNSRelinKey`, `Cslib.Crypto.RLWE.BFV.rnsRelin`,
  `Cslib.Crypto.RLWE.BFV.rnsMul`: RNS relinearization keys, relinearization and multiplication.
* `Cslib.Crypto.RLWE.BFV.rnsDecrypt`: dyadic decryption from the limb phases.

## Main results

* `Cslib.Crypto.RLWE.BFV.rnsTensorMul_phase_and_noise_le`: every limb of the RNS tensor has phase
  `Δ • (m₁ * m₂) + v` with `|v| ≤ rnsTensorNoiseBound`.
* `Cslib.Crypto.RLWE.BFV.rnsRelin_phase_and_noise_le`,
  `Cslib.Crypto.RLWE.BFV.rnsMul_phase_and_noise_le`: relinearization and multiplication phases.
* `Cslib.Crypto.RLWE.BFV.rnsDecrypt_eq`, `Cslib.Crypto.RLWE.BFV.rnsDecrypt_rnsEncrypt`,
  `Cslib.Crypto.RLWE.BFV.rnsDecrypt_rnsMul`: decryption correctness.

## References

Background references only.

* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019.
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto.RLWE Finset

variable {k k' d : ℕ}

/-! ### Pure-RNS operations -/

/-- Limbwise BFV encryption of `m` under the RNS secret `s` with masks `a` and integer noise `v`;
every limb uses the global scale `Δ = B.Q / t`. -/
@[expose] def rnsEncrypt (t : ℕ) (B : RNSBasis k) (s a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) : ∀ i : Fin k, Ciphertext d (B.q i) :=
  fun i => ⟨a i, a i * s i + castPoly ((delta B.Q t : ℤ) • plainLift m + v)⟩

/-- Centered fast base extension (`fastBconvCentered`) of both components of an RNS ciphertext to
the modulus `p`. -/
@[expose] def rnsExtend (B : RNSBasis k) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) (p : ℕ) :
    Ciphertext d p :=
  ⟨Negacyclic.ofCoeffs fun j => fastBconvCentered B (fun i => (rct i).mask.coeffs j) p,
    Negacyclic.ofCoeffs fun j => fastBconvCentered B (fun i => (rct i).body.coeffs j) p⟩

/-- Scale-and-round of one quadratic component given its residues in `B`, `B'` and modulo `m_sk`:
dyadic complex scaling by `t / B.Q` into `B'` and `m_sk`, then exact centered Shenoy–Kumaresan
conversion from `B'` (with redundant modulus `m_sk`) back to `B`. -/
@[expose] def rnsScaleRound (B : RNSBasis k) (B' : RNSBasis k') (m_sk t prec : ℕ)
    (rQ : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rP : ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d) (rsk : Negacyclic (ZMod m_sk) d) :
    ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d :=
  let zP := hpsComplexScalingPolyRNS B B' t prec rQ rP
  fun i => Negacyclic.ofCoeffs fun j =>
    behzExactBconvSKCentered B' m_sk (fun l => (zP l).coeffs j)
      (hpsComplexScalingMod B t prec m_sk (fun l => (rQ l).coeffs j) (rsk.coeffs j)) (B.q i)

/-- Pure-RNS BFV tensor multiplication: limbwise tensor products in `B`, in `B'` and modulo
`m_sk` (after `rnsExtend`), followed by `rnsScaleRound` on each component. -/
@[expose] def rnsTensorMul (B : RNSBasis k) (B' : RNSBasis k') (m_sk t prec : ℕ)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d :=
  let qQ : ∀ i : Fin k, QuadCiphertext (ZMod (B.q i)) d := fun i =>
    RLWE.tensorMul (rct₁ i) (rct₂ i)
  let qP : ∀ l : Fin k', QuadCiphertext (ZMod (B'.q l)) d := fun l =>
    RLWE.tensorMul (rnsExtend B rct₁ (B'.q l)) (rnsExtend B rct₂ (B'.q l))
  let qsk := RLWE.tensorMul (rnsExtend B rct₁ m_sk) (rnsExtend B rct₂ m_sk)
  fun i =>
    ⟨rnsScaleRound B B' m_sk t prec (fun l => (qQ l).c0) (fun l => (qP l).c0) qsk.c0 i,
      rnsScaleRound B B' m_sk t prec (fun l => (qQ l).c1) (fun l => (qP l).c1) qsk.c1 i,
      rnsScaleRound B B' m_sk t prec (fun l => (qQ l).c2) (fun l => (qP l).c2) qsk.c2 i⟩

/-- Noise bound of `rnsTensorMul`: the BFV tensor bound `tensorNoiseBound` at modulus `Q`, the
fast-base-extension overflow term, and the dyadic scale-and-round term. -/
@[expose] def rnsTensorNoiseBound (d t k Q prec B_s B₁ B₂ : ℕ) : ℚ :=
  tensorNoiseBound d t Q B_s B₁ B₂ +
    ((d * (k / 2 * (1 + d * B_s)) * (2 * (Q % t) * (t - 1) + t * (B₁ + B₂)) : ℕ) : ℚ) +
    (((1 + k * t / 2 ^ prec) * (1 + d * B_s + d ^ 2 * B_s ^ 2) : ℕ) : ℚ)

/-- An RNS relinearization key: in every limb `j`, the `i`-th key ciphertext has phase
`Q_i • s_j² + e_i`, where `Q_i = B.cofactor i`. -/
@[expose] def IsRNSRelinKey (B : RNSBasis k) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d) : Prop :=
  ∀ i j, (rlk i j).phase (s j) = B.cofactor i • s j ^ 2 + castPoly (e i)

/-- Pure-RNS relinearization: the centered CRT digits `u_i = [c₂ · Q_i⁻¹]_{q_i}` of the quadratic
component, computed from its residues, multiply the key ciphertexts in every limb. -/
@[expose] def rnsRelin (B : RNSBasis k) (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) : ∀ j : Fin k, Ciphertext d (B.q j) :=
  let u : Fin k → Negacyclic ℤ d := fun i => Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i
  fun j => ⟨-(qct j).c1 + ∑ i, castPoly (u i) * (rlk i j).mask,
    (qct j).c0 + ∑ i, castPoly (u i) * (rlk i j).body⟩

/-- Pure-RNS BFV multiplication: `rnsTensorMul` followed by `rnsRelin`. -/
@[expose] def rnsMul (B : RNSBasis k) (B' : RNSBasis k') (m_sk t prec : ℕ)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ j : Fin k, Ciphertext d (B.q j) :=
  rnsRelin B rlk (rnsTensorMul B B' m_sk t prec rct₁ rct₂)

/-- Dyadic RNS decryption (`hpsRNSBFVDecryptDyadic`) of the limb phases under the RNS secret. -/
@[expose] def rnsDecrypt (B : RNSBasis k) (t prec : ℕ)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    Negacyclic (ZMod t) d :=
  hpsRNSBFVDecryptDyadic B t prec fun i => (rct i).phase (s i)

/-! ### CRT lifts -/

private theorem cast_sum_centered (B : RNSBasis k) (r : ∀ i : Fin k, ZMod (B.q i)) (j : Fin k) :
    ((∑ i, rnsCoeffCentered B r i * B.cofactor i : ℤ) : ZMod (B.q j)) = r j := by
  push_cast
  rw [sum_eq_single j (fun i _ hij => by
      rw [RNSBasis.cofactor_eq_natCast, Int.cast_natCast,
        (ZMod.natCast_eq_zero_iff _ _).mpr (B.q_dvd_cofactorNat hij.symm), mul_zero])
    (fun h => absurd (mem_univ j) h)]
  rw [rnsCoeffCentered, ZMod.coe_valMinAbs, RNSBasis.cofactor_eq_natCast, Int.cast_natCast,
    mul_assoc, mul_comm (B.invZMod j), B.cofactorNat_mul_invZMod j, mul_one]

/-- Integer CRT lift `∑ i, c_i^± Q_i` of an RNS polynomial, from centered CRT coefficients. -/
private def crtLift (B : RNSBasis k) (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun j => ∑ i, rnsCoeffCentered B (fun l => (r l).coeffs j) i * B.cofactor i

private theorem castPoly_crtLift (B : RNSBasis k) (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (i : Fin k) : castPoly (q := B.q i) (crtLift B r) = r i := by
  ext j
  simpa [crtLift] using cast_sum_centered B (fun l => (r l).coeffs j) i

private theorem rnsExtend_eq (B : RNSBasis k) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) (p : ℕ) :
    rnsExtend B rct p =
      ⟨castPoly (crtLift B fun i => (rct i).mask), castPoly (crtLift B fun i => (rct i).body)⟩ := by
  simp only [rnsExtend, Ciphertext.mk.injEq]
  constructor <;> ext j <;>
    simp [crtLift, fastBconvCentered, RNSBasis.cofactor_eq_natCast]

private theorem crtLift_eq (B : RNSBasis k) (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :
    ∃ α : Negacyclic ℤ d,
      crtLift B r = centerLiftPoly ((rnsPolyEquiv B d).symm r) + (B.Q : ℤ) • α ∧
      ∀ j, |α.coeffs j| ≤ (k / 2 : ℕ) := by
  have h (j : Fin d) : ∃ a : ℤ,
      (∑ i, rnsCoeffCentered B (fun l => (r l).coeffs j) i * B.cofactor i) =
        (((rnsPolyEquiv B d).symm r).coeffs j).valMinAbs + a * B.Q ∧ |a| ≤ (k / 2 : ℕ) := by
    obtain ⟨a, ha, -, hb⟩ := fastBconv_overflow_centered B (((rnsPolyEquiv B d).symm r).coeffs j)
    rw [show rnsRingEquiv B (((rnsPolyEquiv B d).symm r).coeffs j) = fun l => (r l).coeffs j from
      funext fun l => by rw [← rnsPolyEquiv_coeffs, RingEquiv.apply_symm_apply]] at ha
    exact ⟨a, ha, hb⟩
  choose α hα hαb using h
  refine ⟨Negacyclic.ofCoeffs α, ?_, hαb⟩
  ext j
  simp only [crtLift, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_centerLiftPoly, hα j]
  ring

/-! ### Integer form of the RNS tensor -/

/-- CRT reconstruction of an RNS ciphertext (used only in proofs). -/
private def toCt (B : RNSBasis k) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) : Ciphertext d B.Q :=
  ⟨(rnsPolyEquiv B d).symm fun i => (rct i).mask, (rnsPolyEquiv B d).symm fun i => (rct i).body⟩

private theorem crtLift_eq_toCt (B : RNSBasis k) (rct : ∀ i : Fin k, Ciphertext d (B.q i)) :
    ∃ αa αb : Negacyclic ℤ d,
      crtLift B (fun i => (rct i).mask) = centerLiftPoly (toCt B rct).mask + (B.Q : ℤ) • αa ∧
      crtLift B (fun i => (rct i).body) = centerLiftPoly (toCt B rct).body + (B.Q : ℤ) • αb ∧
      (∀ j, |αa.coeffs j| ≤ (k / 2 : ℕ)) ∧ ∀ j, |αb.coeffs j| ≤ (k / 2 : ℕ) := by
  obtain ⟨αa, ha, hαa⟩ := crtLift_eq B fun i => (rct i).mask
  obtain ⟨αb, hb, hαb⟩ := crtLift_eq B fun i => (rct i).body
  exact ⟨αa, αb, ha, hb, hαa, hαb⟩

private theorem rnsPolyEquiv_castPoly (B : RNSBasis k) (x : Negacyclic ℤ d) (i : Fin k) :
    rnsPolyEquiv B d (castPoly x) i = castPoly x := by
  ext j
  simp

private theorem phase_toCt {B : RNSBasis k} {rct : ∀ i : Fin k, Ciphertext d (B.q i)}
    {s w : Negacyclic ℤ d} (h : ∀ i, (rct i).phase (castPoly s) = castPoly w) :
    (toCt B rct).phase (castPoly s) = castPoly w := by
  apply (rnsPolyEquiv B d).injective
  funext i
  rw [rnsPolyEquiv_phase, rnsPolyEquiv_castPoly, rnsPolyEquiv_castPoly, ← h i]
  simp only [toCt, RingEquiv.apply_symm_apply]

private theorem castPoly_Q_smul (B : RNSBasis k) (W : Negacyclic ℤ d) (i : Fin k) :
    castPoly (q := B.q i) ((B.Q : ℤ) • W) = 0 := by
  rw [← B.q_mul_cofactorNat i, Nat.cast_mul, mul_smul, castPoly_smul_self]

private theorem phase_map_castPoly {q : ℕ} (Z : QuadCiphertext ℤ d) (s : Negacyclic ℤ d) :
    (Z.map (castPoly (q := q))).phase (castPoly s) = castPoly (Z.phase s) := by
  simp [QuadCiphertext.phase, QuadCiphertext.map]

private theorem tensorMul_castPoly {p : ℕ} (a₁ b₁ a₂ b₂ : Negacyclic ℤ d) :
    RLWE.tensorMul (⟨castPoly a₁, castPoly b₁⟩ : Ciphertext d p) ⟨castPoly a₂, castPoly b₂⟩ =
      QuadCiphertext.map castPoly ⟨b₁ * b₂, -(a₁ * b₂ + a₂ * b₁), a₁ * a₂⟩ := by
  simp [RLWE.tensorMul, QuadCiphertext.map]

private theorem rnsScaleRound_castPoly {B : RNSBasis k} {B' : RNSBasis k'} {m_sk : ℕ}
    (t prec : ℕ) (hQP : Nat.Coprime B.Q B'.Q) (hQsk : Nat.Coprime B.Q m_sk)
    (hPsk : Nat.Coprime B'.Q m_sk) (hms : 2 * (k' / 2) < m_sk) (y : Negacyclic ℤ d)
    (hz : ∀ j, 2 * |(hpsComplexScalingPolyInt B t prec y).coeffs j| < (B'.Q : ℤ)) (i : Fin k) :
    rnsScaleRound B B' m_sk t prec (fun _ => castPoly y) (fun _ => castPoly y) (castPoly y) i =
      castPoly (hpsComplexScalingPolyInt B t prec y) := by
  ext j
  have h := behz_exactBconvSK_centered_eq B' m_sk hPsk hms (hz j) (B.q i)
  simp only [rnsScaleRound, (hps_complexScalingPoly_rns_eq_and_error B B' t prec hQP y).1]
  simpa [rnsRingEquiv_intCast, hps_complexScaling_mod_eq B t prec m_sk hQsk,
    hpsComplexScalingPolyInt] using h

private theorem four_abs_mul_le {a b : Negacyclic ℤ d} {A : ℕ} (ha : ∀ j, 2 * |a.coeffs j| ≤ A)
    (hb : ∀ j, 2 * |b.coeffs j| ≤ A) (j : Fin d) : 4 * |(a * b).coeffs j| ≤ (d * A ^ 2 : ℕ) := by
  have h2 {c : Negacyclic ℤ d} (hc : ∀ j, 2 * |c.coeffs j| ≤ A) (j : Fin d) :
      |((2 : ℤ) • c).coeffs j| ≤ A := by
    rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_two]
    exact hc j
  have h := abs_negacyclicMul_le (h2 ha) (h2 hb) j
  rw [← Negacyclic.coeffs_mul, smul_mul_smul_comm, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, abs_mul] at h
  rw [Negacyclic.coeffs_mul]
  push_cast
  norm_num at h
  nlinarith

private theorem two_abs_hps_lt {B : RNSBasis k} {B' : RNSBasis k'} {t prec : ℕ}
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q) {y : ℤ}
    (hy : 2 * |y| ≤ (d * ((k + 1) * B.Q) ^ 2 : ℕ)) :
    2 * |hpsComplexScalingInt B t prec y| < (B'.Q : ℤ) := by
  have hQ : (0 : ℚ) < B.Q := by exact_mod_cast B.Q_pos
  have h2p : (0 : ℚ) < 2 ^ prec := by positivity
  have he := hps_complexScaling_error B t prec y
  have hw : 2 * |(((t : ℤ) * y : ℤ) : ℚ) / (B.Q : ℕ)| ≤ (t : ℚ) * (d * (k + 1) ^ 2 * B.Q) := by
    rw [abs_div, Nat.abs_cast, Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast,
      mul_div_assoc', div_le_iff₀ hQ]
    cast_nlinarith [hy, Nat.cast_nonneg (α := ℚ) t]
  have hPq : (2 : ℚ) ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q := by
    exact_mod_cast hP
  have hε : (2 : ℚ) ^ prec * ((k : ℚ) * t / 2 ^ prec) = k * t := by field_simp
  have hz : 2 * |(hpsComplexScalingInt B t prec y : ℚ)| < B'.Q := by
    have htri := abs_sub_abs_le_abs_sub (hpsComplexScalingInt B t prec y : ℚ)
      ((((t : ℤ) * y : ℤ) : ℚ) / (B.Q : ℕ))
    refine lt_of_mul_lt_mul_left ?_ h2p.le
    nlinarith
  exact_mod_cast hz

private theorem two_abs_scale_gap_le (B : RNSBasis k) (t prec : ℕ) (y M : ℤ) :
    2 * |hpsComplexScalingInt B t prec (y + B.Q * M) - t * M - round ((t : ℚ) / B.Q * y)| ≤
      (2 * (1 + k * t / 2 ^ prec) : ℕ) := by
  have hQ : (0 : ℚ) < B.Q := by exact_mod_cast B.Q_pos
  have he := abs_le.mp (hps_complexScaling_error B t prec (y + B.Q * M))
  have hr := abs_le.mp (abs_sub_round ((t : ℚ) / B.Q * y))
  have hsplit : (((t : ℤ) * (y + B.Q * M) : ℤ) : ℚ) / (B.Q : ℕ) = (t : ℚ) / B.Q * y + t * M := by
    push_cast
    field_simp
  have hdiv : (k : ℚ) * t / 2 ^ prec < (k * t / 2 ^ prec : ℕ) + 1 := by
    have h := Nat.lt_mul_div_succ (k * t) (Nat.two_pow_pos prec)
    rw [div_lt_iff₀ (by positivity)]
    exact_mod_cast (by linarith : k * t < (k * t / 2 ^ prec + 1) * 2 ^ prec)
  rw [hsplit] at he
  set δ := hpsComplexScalingInt B t prec (y + B.Q * M) - t * M - round ((t : ℚ) / B.Q * y)
    with hδ
  generalize k * t / 2 ^ prec = N at hdiv ⊢
  have hlt : ((|δ| : ℤ) : ℚ) < ((2 + N : ℤ) : ℚ) := by
    rw [Int.cast_abs, abs_lt, hδ]
    constructor <;> cast_linarith [he.1, he.2, hr.1, hr.2]
  have hlt' : |δ| < 2 + N := by exact_mod_cast hlt
  push_cast
  omega

private theorem two_abs_lift_le (B : RNSBasis k) (x : Negacyclic (ZMod B.Q) d)
    {α : Negacyclic ℤ d} (hα : ∀ j, |α.coeffs j| ≤ (k / 2 : ℕ)) (j : Fin d) :
    2 * |(centerLiftPoly x + (B.Q : ℤ) • α).coeffs j| ≤ ((k + 1) * B.Q : ℕ) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have h1 := abs_centerLiftPoly_le x j
  have hQ2 : (2 : ℤ) * ((B.Q / 2 : ℕ) : ℤ) ≤ B.Q := by exact_mod_cast Nat.mul_div_le B.Q 2
  have hk2 : (2 : ℤ) * ((k / 2 : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.mul_div_le k 2
  have hab := abs_add_le ((centerLiftPoly x).coeffs j) ((B.Q : ℤ) * α.coeffs j)
  rw [abs_mul, Nat.abs_cast] at hab
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  nlinarith [hα j, Int.natCast_nonneg B.Q]

private theorem two_abs_crtLift_le (B : RNSBasis k) (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (j : Fin d) : 2 * |(crtLift B r).coeffs j| ≤ ((k + 1) * B.Q : ℕ) := by
  obtain ⟨α, h, hα⟩ := crtLift_eq B r
  rw [h]
  exact two_abs_lift_le B _ hα j

private theorem two_abs_coeff_gap_le (B : RNSBasis k) (t prec : ℕ) (y M : Negacyclic ℤ d)
    (j : Fin d) :
    2 * |(hpsComplexScalingPolyInt B t prec (y + (B.Q : ℤ) • M) - (t : ℤ) • M -
      roundScalePoly t B.Q y).coeffs j| ≤ (2 * (1 + k * t / 2 ^ prec) : ℕ) := by
  have h := two_abs_scale_gap_le B t prec (y.coeffs j) (M.coeffs j)
  simp only [hpsComplexScalingPolyInt, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
    Negacyclic.coeffs_smul, coeffs_roundScalePoly, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact h

/-- The RNS tensor is the reduction of the integer scale-and-round of the tensor of the CRT lifts,
as long as the auxiliary basis `B'` is large enough for exact back-conversion. -/
private theorem rnsTensorMul_eq {B : RNSBasis k} {B' : RNSBasis k'} {m_sk t prec : ℕ}
    (hQP : Nat.Coprime B.Q B'.Q) (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk)
    (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) :
    ∃ Z : QuadCiphertext ℤ d, (∀ i, rnsTensorMul B B' m_sk t prec rct₁ rct₂ i = Z.map castPoly) ∧
      Z = ⟨hpsComplexScalingPolyInt B t prec
          ((crtLift B fun l => (rct₁ l).body) * crtLift B fun l => (rct₂ l).body),
        hpsComplexScalingPolyInt B t prec
          (-((crtLift B fun l => (rct₁ l).mask) * (crtLift B fun l => (rct₂ l).body) +
            (crtLift B fun l => (rct₂ l).mask) * crtLift B fun l => (rct₁ l).body)),
        hpsComplexScalingPolyInt B t prec
          ((crtLift B fun l => (rct₁ l).mask) * crtLift B fun l => (rct₂ l).mask)⟩ := by
  refine ⟨_, fun i => ?_, rfl⟩
  have hl := two_abs_crtLift_le (d := d) B
  have h4 (r₁ r₂ : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (j : Fin d) :=
    four_abs_mul_le (hl r₁) (hl r₂) j
  have hQ (l : Fin k) : RLWE.tensorMul (rct₁ l) (rct₂ l) = QuadCiphertext.map castPoly
      ⟨(crtLift B fun l => (rct₁ l).body) * crtLift B fun l => (rct₂ l).body,
        -((crtLift B fun l => (rct₁ l).mask) * (crtLift B fun l => (rct₂ l).body) +
          (crtLift B fun l => (rct₂ l).mask) * crtLift B fun l => (rct₁ l).body),
        (crtLift B fun l => (rct₁ l).mask) * crtLift B fun l => (rct₂ l).mask⟩ := by
    rw [← tensorMul_castPoly]
    simp only [castPoly_crtLift]
  simp only [rnsTensorMul, hQ, rnsExtend_eq, tensorMul_castPoly, QuadCiphertext.map]
  refine QuadCiphertext.ext ?_ ?_ ?_ <;> dsimp only <;>
    refine rnsScaleRound_castPoly t prec hQP hQsk hPsk hms _ (fun j => two_abs_hps_lt hP ?_) i
  · linarith [h4 (fun l => (rct₁ l).body) (fun l => (rct₂ l).body) j,
      abs_nonneg (((crtLift B fun l => (rct₁ l).body) * crtLift B fun l => (rct₂ l).body).coeffs j)]
  · simp only [Negacyclic.coeffs_neg, Negacyclic.coeffs_add, Pi.neg_apply, Pi.add_apply, abs_neg]
    linarith [h4 (fun l => (rct₁ l).mask) (fun l => (rct₂ l).body) j,
      h4 (fun l => (rct₂ l).mask) (fun l => (rct₁ l).body) j, abs_add_le
        (((crtLift B fun l => (rct₁ l).mask) * crtLift B fun l => (rct₂ l).body).coeffs j)
        (((crtLift B fun l => (rct₂ l).mask) * crtLift B fun l => (rct₁ l).body).coeffs j)]
  · linarith [h4 (fun l => (rct₁ l).mask) (fun l => (rct₂ l).mask) j,
      abs_nonneg (((crtLift B fun l => (rct₁ l).mask) * crtLift B fun l => (rct₂ l).mask).coeffs j)]

/-- The overflow `Q • α` of the fast base extension shifts the integer tensor by `Q • M`; modulo
`Q`, `t • M` contributes the phase `v_conv`. -/
private theorem tensor_lift_phase {Q t : ℕ} (s a₁ b₁ a₂ b₂ αa₁ αb₁ αa₂ αb₂ M₁ M₂ v₁ v₂ K₁ K₂ :
      Negacyclic ℤ d)
    (hK₁ : b₁ - a₁ * s = (delta Q t : ℤ) • M₁ + v₁ + (Q : ℤ) • K₁)
    (hK₂ : b₂ - a₂ * s = (delta Q t : ℤ) • M₂ + v₂ + (Q : ℤ) • K₂) :
    ∃ M : QuadCiphertext ℤ d,
      (b₁ + (Q : ℤ) • αb₁) * (b₂ + (Q : ℤ) • αb₂) = b₁ * b₂ + (Q : ℤ) • M.c0 ∧
      -((a₁ + (Q : ℤ) • αa₁) * (b₂ + (Q : ℤ) • αb₂) + (a₂ + (Q : ℤ) • αa₂) *
        (b₁ + (Q : ℤ) • αb₁)) = -(a₁ * b₂ + a₂ * b₁) + (Q : ℤ) • M.c1 ∧
      (a₁ + (Q : ℤ) • αa₁) * (a₂ + (Q : ℤ) • αa₂) = a₁ * a₂ + (Q : ℤ) • M.c2 ∧
      ∃ W : Negacyclic ℤ d, (t : ℤ) • M.phase s =
        -((Q % t : ℕ) : ℤ) • ((αb₁ - αa₁ * s) * M₂ + (αb₂ - αa₂ * s) * M₁) +
          (t : ℤ) • ((αb₁ - αa₁ * s) * v₂ + (αb₂ - αa₂ * s) * v₁) + (Q : ℤ) • W := by
  refine ⟨⟨αb₁ * (b₂ + (Q : ℤ) • αb₂) + b₁ * αb₂,
    -(αa₁ * (b₂ + (Q : ℤ) • αb₂) + a₁ * αb₂ + αa₂ * (b₁ + (Q : ℤ) • αb₁) + a₂ * αb₁),
    αa₁ * (a₂ + (Q : ℤ) • αa₂) + a₁ * αa₂⟩, by simp only [zsmul_eq_mul]; ring,
    by simp only [zsmul_eq_mul]; ring, by simp only [zsmul_eq_mul]; ring,
    (αb₁ - αa₁ * s) * M₂ + (αb₂ - αa₂ * s) * M₁ + (t : ℤ) • ((αb₁ - αa₁ * s) * K₂ +
      (αb₁ - αa₁ * s) * (αb₂ - αa₂ * s) + K₁ * (αb₂ - αa₂ * s)), ?_⟩
  have hQt : ((Q : ℤ) : Negacyclic ℤ d) =
      ((t : ℤ) : Negacyclic ℤ d) * ((delta Q t : ℤ) : Negacyclic ℤ d) +
        (((Q % t : ℕ) : ℤ) : Negacyclic ℤ d) := by
    rw [← Int.cast_mul, ← Int.cast_add]
    exact congrArg _ (by exact_mod_cast (Nat.div_add_mod Q t).symm)
  simp only [QuadCiphertext.phase, zsmul_eq_mul, Int.cast_neg] at hK₁ hK₂ ⊢
  linear_combination (((t : ℤ) : Negacyclic ℤ d) * (αb₁ - αa₁ * s)) * hK₂ +
    (((t : ℤ) : Negacyclic ℤ d) * (αb₂ - αa₂ * s)) * hK₁ -
    ((αb₁ - αa₁ * s) * M₂ + (αb₂ - αa₂ * s) * M₁) * hQt

private theorem abs_conv_noise_le {t B_s B₁ B₂ r : ℕ} [NeZero t]
    {s αa₁ αb₁ αa₂ αb₂ v₁ v₂ : Negacyclic ℤ d} (m₁ m₂ : Negacyclic (ZMod t) d)
    (hs : ∀ j, |s.coeffs j| ≤ B_s) (hαa₁ : ∀ j, |αa₁.coeffs j| ≤ (k / 2 : ℕ))
    (hαb₁ : ∀ j, |αb₁.coeffs j| ≤ (k / 2 : ℕ)) (hαa₂ : ∀ j, |αa₂.coeffs j| ≤ (k / 2 : ℕ))
    (hαb₂ : ∀ j, |αb₂.coeffs j| ≤ (k / 2 : ℕ)) (hv₁ : ∀ j, |v₁.coeffs j| ≤ B₁)
    (hv₂ : ∀ j, |v₂.coeffs j| ≤ B₂) (j : Fin d) :
    |(-(r : ℤ) • ((αb₁ - αa₁ * s) * plainLift m₂ + (αb₂ - αa₂ * s) * plainLift m₁) +
        (t : ℤ) • ((αb₁ - αa₁ * s) * v₂ + (αb₂ - αa₂ * s) * v₁)).coeffs j| ≤
      (d * (k / 2 * (1 + d * B_s)) * (2 * r * (t - 1) + t * (B₁ + B₂)) : ℕ) := by
  have hA {αa αb : Negacyclic ℤ d} (ha : ∀ j, |αa.coeffs j| ≤ (k / 2 : ℕ))
      (hb : ∀ j, |αb.coeffs j| ≤ (k / 2 : ℕ)) (j : Fin d) :
      |(αb - αa * s).coeffs j| ≤ (k / 2 * (1 + d * B_s) : ℕ) := by
    have h := abs_negacyclicMul_le ha hs j
    rw [← Negacyclic.coeffs_mul] at h
    simp only [Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith [abs_sub (αb.coeffs j) ((αa * s).coeffs j), hb j]
  have hmul {A x : Negacyclic ℤ d} {α β : ℕ} (hA : ∀ j, |A.coeffs j| ≤ α)
      (hx : ∀ j, |x.coeffs j| ≤ β) : |(A * x).coeffs j| ≤ (d * α * β : ℕ) := by
    simpa only [Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le hA hx j
  have h1 := hmul (hA hαa₁ hαb₁) (abs_plainLift_le m₂)
  have h2 := hmul (hA hαa₂ hαb₂) (abs_plainLift_le m₁)
  have h3 := hmul (hA hαa₁ hαb₁) hv₂
  have h4 := hmul (hA hαa₂ hαb₂) hv₁
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have htri := abs_add_le (-(r : ℤ) * (((αb₁ - αa₁ * s) * plainLift m₂).coeffs j +
    ((αb₂ - αa₂ * s) * plainLift m₁).coeffs j))
    ((t : ℤ) * (((αb₁ - αa₁ * s) * v₂).coeffs j + ((αb₂ - αa₂ * s) * v₁).coeffs j))
  rw [abs_mul, abs_mul, abs_neg, Nat.abs_cast, Nat.abs_cast] at htri
  push_cast at h1 h2 h3 h4 ⊢
  nlinarith [abs_add_le (((αb₁ - αa₁ * s) * plainLift m₂).coeffs j)
      (((αb₂ - αa₂ * s) * plainLift m₁).coeffs j),
    abs_add_le (((αb₁ - αa₁ * s) * v₂).coeffs j) (((αb₂ - αa₂ * s) * v₁).coeffs j),
    Int.natCast_nonneg r, Int.natCast_nonneg t]

/-! ### Correctness -/

private theorem exists_centered_phase {B : RNSBasis k} {t prec B_s B₁ B₂ : ℕ} [NeZero t]
    (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (target : Negacyclic ℤ d)
    (hbig : ¬ (2 * B₁ < B.Q ∧ 2 * B₂ < B.Q)) :
    ∃ v : Negacyclic ℤ d, (∀ i, r i = castPoly (target + v)) ∧
      ∀ j, |(v.coeffs j : ℚ)| ≤ rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  set w := (rnsPolyEquiv B d).symm fun i => r i - castPoly target
  refine ⟨centerLiftPoly w, fun i => ?_, fun j => ?_⟩
  · rw [map_add, ← rnsPolyEquiv_castPoly B (centerLiftPoly w), castPoly_centerLiftPoly,
      RingEquiv.apply_symm_apply, add_sub_cancel]
  · have hq : |(centerLiftPoly w).coeffs j| ≤
        (d * (t * ((d * B_s + 3) / 2) + (t - 1)) * (B₁ + B₂) : ℕ) :=
      (abs_centerLiftPoly_le w j).trans <| Int.ofNat_le.mpr <|
        (show B.Q / 2 ≤ B₁ + B₂ by omega).trans <| Nat.le_mul_of_pos_left (B₁ + B₂) <|
          Nat.mul_pos j.pos <| Nat.add_pos_left
            (Nat.mul_pos (NeZero.pos t) (show 0 < (d * B_s + 3) / 2 by omega)) (t - 1)
    simp only [← Int.cast_abs, rnsTensorNoiseBound, tensorNoiseBound, add_assoc]
    exact le_add_of_le_of_nonneg (by simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_add,
      Nat.cast_mul, Nat.cast_add] using (Int.cast_le (R := ℚ)).mpr hq) (by positivity)

/-- **Pure-RNS tensor multiplication.** Let `B'` and `m_sk` be coprime to `B.Q` and to each other,
with `2 * (k' / 2) < m_sk` and
`2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q`. If every limb of `rct₁`
and `rct₂` has phase `Δ • m_r + v_r` modulo its `q_i` under `s` with `‖s‖_∞ ≤ B_s` and
`‖v_r‖_∞ ≤ B_r`, then every limb of `rnsTensorMul` has quadratic phase
`Δ • (m₁ * m₂) + v` with `‖v‖_∞` at most `rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂`. -/
theorem rnsTensorMul_phase_and_noise_le {B : RNSBasis k} {B' : RNSBasis k'}
    {m_sk t prec B_s B₁ B₂ : ℕ} [NeZero t] (hQP : Nat.Coprime B.Q B'.Q)
    (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk) (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (s : Negacyclic ℤ d) (hs : ∀ j, |s.coeffs j| ≤ B_s)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ j, |v₁.coeffs j| ≤ B₁) (hv₂ : ∀ j, |v₂.coeffs j| ≤ B₂) :
    ∃ v : Negacyclic ℤ d,
      (∀ i, (rnsTensorMul B B' m_sk t prec rct₁ rct₂ i).phase (castPoly s) =
        castPoly ((delta B.Q t : ℤ) • plainLift (m₁ * m₂) + v)) ∧
      ∀ j, |(v.coeffs j : ℚ)| ≤ rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ := by
  obtain ⟨hB₁, hB₂⟩ | hB := em (2 * B₁ < B.Q ∧ 2 * B₂ < B.Q)
  swap
  · exact exists_centered_phase _ _ hB
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  obtain ⟨v_t, k_prod, hint, -, hvt⟩ := tensorMul_phase_and_noise_le s hs (toCt B rct₁)
    (toCt B rct₂) m₁ m₂ v₁ v₂ (phase_toCt hph₁) (phase_toCt hph₂) hv₁ hv₂ hB₁ hB₂
  obtain ⟨K₁, hK₁, -⟩ := phaseCarry_exists_and_bound s hs _ m₁ v₁ (phase_toCt hph₁) hv₁ hB₁
  obtain ⟨K₂, hK₂, -⟩ := phaseCarry_exists_and_bound s hs _ m₂ v₂ (phase_toCt hph₂) hv₂ hB₂
  obtain ⟨αa₁, αb₁, ha₁, hb₁, hαa₁, hαb₁⟩ := crtLift_eq_toCt B rct₁
  obtain ⟨αa₂, αb₂, ha₂, hb₂, hαa₂, hαb₂⟩ := crtLift_eq_toCt B rct₂
  obtain ⟨M, hM0, hM1, hM2, W, hW⟩ :=
    tensor_lift_phase s _ _ _ _ αa₁ αb₁ αa₂ αb₂ _ _ v₁ v₂ K₁ K₂ hK₁ hK₂
  obtain ⟨Z, hout, hZ⟩ := rnsTensorMul_eq hQP hQsk hPsk hms hP rct₁ rct₂
  rw [ha₁, hb₁, ha₂, hb₂, hM0, hM1, hM2] at hZ
  set c := tensorMulInt t B.Q (toCt B rct₁) (toCt B rct₂)
  let δ : QuadCiphertext ℤ d :=
    ⟨Z.c0 - (t : ℤ) • M.c0 - c.c0, Z.c1 - (t : ℤ) • M.c1 - c.c1, Z.c2 - (t : ℤ) • M.c2 - c.c2⟩
  set vc := -((B.Q % t : ℕ) : ℤ) • ((αb₁ - αa₁ * s) * plainLift m₂ +
      (αb₂ - αa₂ * s) * plainLift m₁) + (t : ℤ) • ((αb₁ - αa₁ * s) * v₂ + (αb₂ - αa₂ * s) * v₁)
    with hvc
  refine ⟨v_t + vc + δ.phase s, fun i => ?_, fun j => ?_⟩
  · rw [hout i, phase_map_castPoly]
    have hZ' : Z.phase s = c.phase s + (t : ℤ) • M.phase s + δ.phase s := by
      simp only [QuadCiphertext.phase, δ, zsmul_eq_mul]
      ring
    rw [hZ', hint, hW, show (delta B.Q t : ℤ) • plainLift (m₁ * m₂) + v_t + (B.Q : ℤ) • k_prod +
        (vc + (B.Q : ℤ) • W) + δ.phase s = (delta B.Q t : ℤ) • plainLift (m₁ * m₂) +
          (v_t + vc + δ.phase s) + (B.Q : ℤ) • (k_prod + W) by rw [smul_add]; abel,
      map_add _ _ ((B.Q : ℤ) • _), castPoly_Q_smul, add_zero]
  · have hδ : 2 * |(δ.phase s).coeffs j| ≤
        ((2 * (1 + k * t / 2 ^ prec) : ℕ) : ℤ) * (1 + d * B_s + d ^ 2 * B_s ^ 2) :=
      roundError_quad_bound s hs δ.c0 δ.c1 δ.c2
        (by simp only [δ, hZ]; exact two_abs_coeff_gap_le B t prec _ _)
        (by simp only [δ, hZ]; exact two_abs_coeff_gap_le B t prec _ _)
        (by simp only [δ, hZ]; exact two_abs_coeff_gap_le B t prec _ _) j
    have hc : |(vc.coeffs j : ℚ)| ≤
        ((d * (k / 2 * (1 + d * B_s)) * (2 * (B.Q % t) * (t - 1) + t * (B₁ + B₂)) : ℕ) : ℚ) := by
      have h' : |vc.coeffs j| ≤
          ((d * (k / 2 * (1 + d * B_s)) * (2 * (B.Q % t) * (t - 1) + t * (B₁ + B₂)) : ℕ) : ℤ) :=
        abs_conv_noise_le (r := B.Q % t) m₁ m₂ hs hαa₁ hαb₁ hαa₂ hαb₂ hv₁ hv₂ j
      have := (Int.cast_le (R := ℚ)).mpr h'
      rwa [Int.cast_abs, Int.cast_natCast] at this
    have hδq : |((δ.phase s).coeffs j : ℚ)| ≤
        (((1 + k * t / 2 ^ prec) * (1 + d * B_s + d ^ 2 * B_s ^ 2) : ℕ) : ℚ) := by
      have h2 : ((2 * (1 + k * t / 2 ^ prec) : ℕ) : ℤ) * (1 + d * B_s + d ^ 2 * B_s ^ 2) =
          2 * (((1 + k * t / 2 ^ prec) * (1 + d * B_s + d ^ 2 * B_s ^ 2) : ℕ) : ℤ) := by
        push_cast
        ring
      have := (Int.cast_le (R := ℚ)).mpr (by linarith : |(δ.phase s).coeffs j| ≤
        (((1 + k * t / 2 ^ prec) * (1 + d * B_s + d ^ 2 * B_s ^ 2) : ℕ) : ℤ))
      rwa [Int.cast_abs, Int.cast_natCast] at this
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
    unfold rnsTensorNoiseBound
    linarith [hvt j, abs_add_le ((v_t.coeffs j : ℚ) + (vc.coeffs j : ℚ)) ((δ.phase s).coeffs j),
      abs_add_le (v_t.coeffs j : ℚ) (vc.coeffs j : ℚ)]

/-- **Pure-RNS relinearization.** With an RNS relinearization key whose errors have
`‖e_i‖_∞ ≤ B_ksk`, every limb of `rnsRelin` has phase `c₀ + c₁ s + c₂ s² + e_ks` modulo its `q_j`,
for one integer `e_ks` with `‖e_ks‖_∞` at most `d * (∑ i, q_i / 2) * B_ksk`. -/
theorem rnsRelin_phase_and_noise_le {B : RNSBasis k} {B_ksk : ℕ}
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B s rlk e) (he : ∀ i r, |(e i).coeffs r| ≤ B_ksk)
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) :
    ∃ e_ks : Negacyclic ℤ d,
      (∀ j, (rnsRelin B rlk qct j).phase (s j) = (qct j).phase (s j) + castPoly e_ks) ∧
      ∀ r, |e_ks.coeffs r| ≤ (d * (∑ i, B.q i / 2) * B_ksk : ℕ) := by
  set u : Fin k → Negacyclic ℤ d := fun i => Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i with hu
  refine ⟨∑ i, u i * e i, fun j => ?_, fun r => ?_⟩
  · have hc2 : castPoly (q := B.q j) (∑ i, B.cofactor i • u i) = (qct j).c2 := by
      ext r
      rw [← cast_sum_centered B (fun l => (qct l).c2.coeffs r) j]
      simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sum,
        Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, u, mul_comm]
    have hterm (i : Fin k) : castPoly (u i) * (rlk i j).body =
        castPoly (u i) * (rlk i j).mask * s j +
          (castPoly (B.cofactor i • u i) * s j ^ 2 + castPoly (u i * e i)) := by
      have hb : (rlk i j).body = (rlk i j).mask * s j +
          (B.cofactor i • s j ^ 2 + castPoly (e i)) := by
        rw [← hrlk i j, Ciphertext.phase]
        ring
      rw [hb]
      simp only [map_mul, zsmul_eq_mul, map_intCast]
      ring
    simp only [rnsRelin, Ciphertext.phase, QuadCiphertext.phase]
    rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
      ← map_sum, ← map_sum, hc2]
    ring
  · rw [Negacyclic.coeffs_sum, Finset.sum_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine sum_le_sum fun i _ => ?_
    have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
    have hui (r : Fin d) : |(u i).coeffs r| ≤ (B.q i / 2 : ℕ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)
    have h := abs_negacyclicMul_le hui (he i) r
    rw [← Negacyclic.coeffs_mul] at h
    linarith

/-- **Pure-RNS multiplication.** Under the hypotheses of `rnsTensorMul_phase_and_noise_le` and an
RNS relinearization key with `‖e_i‖_∞ ≤ B_ksk`, every limb of `rnsMul` has phase
`Δ • (m₁ * m₂) + v` with `‖v‖_∞` at most
`rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ + d * (∑ i, q_i / 2) * B_ksk`. -/
theorem rnsMul_phase_and_noise_le {B : RNSBasis k} {B' : RNSBasis k'}
    {m_sk t prec B_s B₁ B₂ B_ksk : ℕ} [NeZero t] (hQP : Nat.Coprime B.Q B'.Q)
    (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk) (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (s : Negacyclic ℤ d) (hs : ∀ j, |s.coeffs j| ≤ B_s)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk e) (he : ∀ i r, |(e i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ j, |v₁.coeffs j| ≤ B₁) (hv₂ : ∀ j, |v₂.coeffs j| ≤ B₂) :
    ∃ v : Negacyclic ℤ d,
      (∀ i, (rnsMul B B' m_sk t prec rlk rct₁ rct₂ i).phase (castPoly s) =
        castPoly ((delta B.Q t : ℤ) • plainLift (m₁ * m₂) + v)) ∧
      ∀ j, |(v.coeffs j : ℚ)| ≤
        rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ + (d * (∑ i, B.q i / 2) * B_ksk : ℕ) := by
  obtain ⟨v, hv, hvb⟩ := rnsTensorMul_phase_and_noise_le hQP hQsk hPsk hms hP s hs rct₁ rct₂
    m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
  obtain ⟨e_ks, hks, hksb⟩ := rnsRelin_phase_and_noise_le (fun _ => castPoly s) rlk e hrlk he
    (rnsTensorMul B B' m_sk t prec rct₁ rct₂)
  refine ⟨v + e_ks, fun i => ?_, fun j => ?_⟩
  · rw [rnsMul, hks i, hv i, ← map_add, add_assoc]
  · have h := (Int.cast_le (R := ℚ)).mpr (hksb j)
    rw [Int.cast_abs, Int.cast_natCast] at h
    simp only [Negacyclic.coeffs_add, Pi.add_apply, Int.cast_add]
    linarith [abs_add_le (v.coeffs j : ℚ) (e_ks.coeffs j : ℚ), hvb j]

/-- **Dyadic RNS decryption correctness.** With `k * t / 2 ^ prec < ε`, if every limb of `rct` has
phase `Δ • m + v` modulo its `q_i` under `s` and
`2 * (t * |v_j| + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q` for every coefficient, then
`rnsDecrypt` returns `m`. -/
theorem rnsDecrypt_eq {B : RNSBasis k} {t prec : ℕ} [NeZero t] {ε : ℚ}
    (hprec : (k : ℚ) * t / 2 ^ prec < ε) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rct : ∀ i : Fin k, Ciphertext d (B.q i)) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ∀ i, (rct i).phase (s i) = castPoly ((delta B.Q t : ℤ) • plainLift m + v))
    (hnoise : ∀ j, 2 * ((t : ℚ) * |(v.coeffs j : ℚ)| + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q) :
    rnsDecrypt B t prec s rct = m := by
  rw [← hpsRNSBFVDecryptDyadic_correct B t prec hprec 0
    ⟨0, castPoly ((delta B.Q t : ℤ) • plainLift m + v)⟩ m v (by simp [Ciphertext.phase]) hnoise]
  unfold rnsDecrypt
  congr 1
  funext i
  rw [hph i]
  simp only [Ciphertext.phase, mul_zero, sub_zero, rnsPolyEquiv_castPoly]

/-- Fresh `rnsEncrypt` ciphertexts decrypt correctly under the noise budget of `rnsDecrypt_eq`. -/
theorem rnsDecrypt_rnsEncrypt {B : RNSBasis k} {t prec : ℕ} [NeZero t] {ε : ℚ}
    (hprec : (k : ℚ) * t / 2 ^ prec < ε) (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (a : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (v : Negacyclic ℤ d)
    (m : Negacyclic (ZMod t) d)
    (hnoise : ∀ j, 2 * ((t : ℚ) * |(v.coeffs j : ℚ)| + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q) :
    rnsDecrypt B t prec s (rnsEncrypt t B s a v m) = m :=
  rnsDecrypt_eq hprec s _ m v (fun i => by simp [rnsEncrypt, Ciphertext.phase]) hnoise

/-- **End-to-end pure-RNS multiplication and decryption.** Under the hypotheses of
`rnsMul_phase_and_noise_le`, `k * t / 2 ^ prec < ε` and the noise budget
`2 * (t * N + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q` for the multiplication bound `N`,
`rnsDecrypt` of `rnsMul` returns `m₁ * m₂`. -/
theorem rnsDecrypt_rnsMul {B : RNSBasis k} {B' : RNSBasis k'}
    {m_sk t prec B_s B₁ B₂ B_ksk : ℕ} [NeZero t] {ε : ℚ} (hQP : Nat.Coprime B.Q B'.Q)
    (hQsk : Nat.Coprime B.Q m_sk) (hPsk : Nat.Coprime B'.Q m_sk) (hms : 2 * (k' / 2) < m_sk)
    (hP : 2 ^ prec * (d * (k + 1) ^ 2 * t * B.Q + 1) + 2 * k * t < 2 ^ prec * B'.Q)
    (hprec : (k : ℚ) * t / 2 ^ prec < ε)
    (s : Negacyclic ℤ d) (hs : ∀ j, |s.coeffs j| ≤ B_s)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B (fun _ => castPoly s) rlk e) (he : ∀ i r, |(e i).coeffs r| ≤ B_ksk)
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) (m₁ m₂ : Negacyclic (ZMod t) d)
    (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ∀ i, (rct₁ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₁ + v₁))
    (hph₂ : ∀ i, (rct₂ i).phase (castPoly s) = castPoly ((delta B.Q t : ℤ) • plainLift m₂ + v₂))
    (hv₁ : ∀ j, |v₁.coeffs j| ≤ B₁) (hv₂ : ∀ j, |v₂.coeffs j| ≤ B₂)
    (hdec : 2 * ((t : ℚ) * (rnsTensorNoiseBound d t k B.Q prec B_s B₁ B₂ +
        (d * (∑ i, B.q i / 2) * B_ksk : ℕ)) + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * B.Q) :
    rnsDecrypt B t prec (fun _ => castPoly s) (rnsMul B B' m_sk t prec rlk rct₁ rct₂) =
      m₁ * m₂ := by
  obtain ⟨v, hv, hvb⟩ := rnsMul_phase_and_noise_le hQP hQsk hPsk hms hP s hs rlk e hrlk he
    rct₁ rct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂
  exact rnsDecrypt_eq hprec (fun _ => castPoly s) _ _ v hv fun j => by
    nlinarith [hvb j, Nat.cast_nonneg (α := ℚ) t]

/-! ### Witnesses -/

/-- The RNS basis `[5, 7]` (`Q = 35`). -/
private def basis57 : RNSBasis 2 where
  q := ![5, 7]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The RNS basis `[3, 5]` (`Q = 15`). -/
private def basis35 : RNSBasis 2 where
  q := ![3, 5]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Fast base extension is not reduction modulo the target: the residues of `13` over `[5, 7]`,
extended to the modulus `3`, give `-22 = 13 - 35` modulo `3` (overflow `α = -1`), not `13`. This
is the overflow that the `v_conv` term of `rnsTensorNoiseBound` accounts for. -/
private example :
    fastBconvCentered basis57 (fun i => ((13 : ℤ) : ZMod (basis57.q i))) 3 = ((-22 : ℤ) : ZMod 3) ∧
      ((-22 : ℤ) : ZMod 3) ≠ ((13 : ℤ) : ZMod 3) := by
  have c0 : basis57.cofactorNat 0 = 7 := by decide
  have c1 : basis57.cofactorNat 1 = 5 := by decide
  have h0 : basis57.invZMod 0 = 3 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [c0]; decide)
  have h1 : basis57.invZMod 1 = 3 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [c1]; decide)
  simp only [fastBconvCentered, rnsCoeffCentered, Fin.sum_univ_two, h0, h1, c0, c1]
  decide

/-- Exact back-conversion needs `2 * (k' / 2) < m_sk`: over `[3, 5]` with `m_sk = 2`, which
violates it, the centered Shenoy–Kumaresan conversion of `7` (where `2 * |7| < 15`) to the modulus
`7` returns `5` instead of `7 ≡ 0`. -/
private example : ¬ 2 * (2 / 2) < 2 ∧
    behzExactBconvSKCentered basis35 2 (fun i => ((7 : ℤ) : ZMod (basis35.q i)))
      ((7 : ℤ) : ZMod 2) 7 = 5 ∧ (5 : ZMod 7) ≠ ((7 : ℤ) : ZMod 7) := by
  have c0 : basis35.cofactorNat 0 = 5 := by decide
  have c1 : basis35.cofactorNat 1 = 3 := by decide
  have hQ : basis35.Q = 15 := by decide
  have h0 : basis35.invZMod 0 = 2 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [c0]; decide)
  have h1 : basis35.invZMod 1 = 2 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by rw [c1]; decide)
  have hi : ((15 : ℕ) : ZMod 2)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  simp only [behzExactBconvSKCentered, fastBconvCentered, rnsCoeffCentered, Fin.sum_univ_two, h0,
    h1, c0, c1, hQ, hi]
  decide

/-- The RNS basis `[101, 103]` (`Q = 10403`). -/
private def basisQ : RNSBasis 2 where
  q := ![101, 103]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The auxiliary RNS basis `[433, 439]` (`P = 190087`). -/
private def basisP : RNSBasis 2 where
  q := ![433, 439]
  hq i := by fin_cases i <;> decide
  hcop i j hij := by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Non-collapsed joint-satisfiability witness for `IsRNSRelinKey` and `rnsDecrypt_rnsMul` at
`d = 1`, `t = 2`, `B = [101, 103]` (`Q = 10403`), `B' = [433, 439]` (`P = 190087`), `m_sk = 3`,
`prec = 6`, `ε = 1 / 8`, `B_s = B₁ = B₂ = B_ksk = 1`, with nonzero `s = 1`, masks `1`,
`v₁ = v₂ = e = 1`, and `m₁ = m₂ = 1`. This establishes joint satisfiability by instantiating
`IsRNSRelinKey` and `rnsDecrypt_rnsMul`, not an independent evaluation (the two examples above
remain the independent `decide` checks). -/
private example :
    let s : Negacyclic ℤ 1 := 1
    let rlk : Fin 2 → ∀ j : Fin 2, Ciphertext 1 (basisQ.q j) := fun i j =>
      ⟨1, 1 + (basisQ.cofactor i • (castPoly s : Negacyclic (ZMod (basisQ.q j)) 1) ^ 2 +
        castPoly 1)⟩
    let rct := rnsEncrypt 2 basisQ (fun _ => castPoly s) (fun _ => 1) 1 1
    IsRNSRelinKey basisQ (fun _ => castPoly s) rlk (fun _ => 1) ∧
      rnsDecrypt basisQ 2 6 (fun _ => castPoly s) (rnsMul basisQ basisP 3 2 6 rlk rct rct) = 1 := by
  have hrlk : IsRNSRelinKey basisQ (fun _ => castPoly (1 : Negacyclic ℤ 1))
      (fun i j => ⟨1, 1 + (basisQ.cofactor i • (castPoly (1 : Negacyclic ℤ 1)) ^ 2 + castPoly 1)⟩)
      (fun _ => 1) := fun i j => by
    simp only [Ciphertext.phase, map_one, one_mul, add_sub_cancel_left]
  refine ⟨hrlk, ?_⟩
  have hQ : basisQ.Q = 10403 := by decide
  have hP : basisP.Q = 190087 := by decide
  have hsum : ∑ i, basisQ.q i / 2 = 101 := by decide
  have hone : ∀ j : Fin 1, |(1 : Negacyclic ℤ 1).coeffs j| ≤ (1 : ℕ) := fun j => by
    fin_cases j
    decide
  have hph (i : Fin 2) :
      (rnsEncrypt 2 basisQ (fun _ => castPoly (1 : Negacyclic ℤ 1)) (fun _ => 1) 1 1 i).phase
          (castPoly 1) = castPoly ((delta basisQ.Q 2 : ℤ) •
            plainLift (1 : Negacyclic (ZMod 2) 1) + 1) := by
    simp only [rnsEncrypt, Ciphertext.phase, add_sub_cancel_left]
  simpa only [mul_one] using rnsDecrypt_rnsMul (B := basisQ) (B' := basisP) (m_sk := 3) (t := 2)
    (prec := 6) (B_s := 1) (B₁ := 1) (B₂ := 1) (B_ksk := 1) (ε := 1 / 8)
    (by rw [hQ, hP]; decide) (by rw [hQ]; decide) (by rw [hP]; decide) (by decide)
    (by rw [hQ, hP]; norm_num) (by norm_num) 1 hone _ (fun _ => 1) hrlk (fun _ => hone)
    _ _ 1 1 1 1 hph hph hone hone
    (by rw [hQ, hsum]; norm_num [rnsTensorNoiseBound, tensorNoiseBound])

end Cslib.Crypto.RLWE.BFV
