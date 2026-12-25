/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.BGV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Native
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Ring-LWE public-key encryption

Public-key encryption over the Ring-LWE ring `R_q = Negacyclic (ZMod q) d`
([LyubashevskyPeikertRegev2010]) shared by BFV ([FanVercauteren2012]), CKKS (both with `η = 1`) and
BGV ([BrakerskiGentryVaikuntanathan2014], `η = t`): the key is `pk = (a, a * s + η • e)` and a
plaintext polynomial `m_q` is encrypted as `(pk.mask * u + η • e₀, pk.body * u + η • e₁ + m_q)`.
Security is proved in two hops through the hidden-bit key-replacement distinguisher
`Encryption.keyDistinguisher` of `Encryption.advantage_publicKeyGame_le`: the honest key is replaced
by a uniform one (statistically for the sampled mask, then by one-sample Module-LWE on `(s, e)`
scaled by `η`), and a uniform key together with an encryption of zero is replaced by an independent
uniform key and ciphertext (two-sample Module-LWE on `(u, (e₀, e₁))` scaled by `η`), after which the
challenge ciphertext is independent of the challenge bit. Since `Family.encrypt` reads every message
word totally as `d` residues modulo `q`, every challenge pair is admissible: the scheme satisfies
the unrestricted `Encryption.INDCPAOf`, from which `Encryption.INDCPAOn` for a polynomial-time
admissibility predicate follows by `Encryption.INDCPAOf.indcpaOn`.

## Scope

Single-key public-key encryption without evaluation keys: `keyGenDet η s a e` is a BGV-style
encryption of zero (`BGV.encryptMod η s a e 0`), while relinearization, rotation and bootstrapping
keys, and their circular-security assumptions, stay in the scheme modules. Compare
`CslibFrontier/Crypto/Computational/SIS/ModuleEncryption.lean`, which covers rank-`k` module PKE for
Boolean messages at the law level (`publicKey_indistinguishable_of_decisionModuleLWE`). The nearest
chosen-message result is `Cslib.Crypto.MLKEM.indCPA_kpkeIdealCoins_of_decisionModuleLWEWith`:
`Encryption.INDCPAOn` for K-PKE from `DecisionModuleLWEWith` at module rank `k`, with the
centered-binomial laws and bit messages which that scheme fixes; here the notion is the unrestricted
`Encryption.INDCPAOf`, which implies every polynomial-time-admissible `Encryption.INDCPAOn`, the
rank is one, the plaintext is a polynomial modulo `q` and the noise is scaled by `η`. The secret,
ephemeral and error samplers of a `Family` are arbitrary caller-supplied `ProbComp` programs,
matching the arbitrary laws of `DecisionModuleLWEWith`; the encryption-error samplers `sampleE0` and
`sampleE1` may differ, and the two-sample error law `Family.encErrorLaw` is i.i.d. when they agree.
The mask `a` is sampled by the scheme with `ProbComp.sampleModNat`, so every positive modulus is
supported. Uniform strict PPT realizability is required only where it is used: the key samplers for
`Family.isPPTOn_keyGen`, and the encryption samplers for `Family.isPPTOn_encrypt` and the security
theorem. No word-level decryption is defined here: correctness is stated for
`encryptDet ∘ keyGenDet` on bounded integer inputs and connects to `Family` via the joint key law
`Family.eval_keyGen` and `Family.eval_encrypt`. Security uses two instances of the standard decision
Module-LWE assumption (rank one, with one and with two samples) and needs `η` invertible modulo `q`;
no new assumption is introduced. The references are background only; no `register_result` entry is
claimed.

## Main definitions

* `keyGenDet`, `encryptDet`, `pkNoiseBound`: deterministic algebra and the encryption noise bound
  (residue-list decoding reuses `Cslib.Crypto.decodePolyResidues` from
  `CslibFrontier/Crypto/Computational/SIS/Native.lean`).
* `Cslib.Crypto.RLWE.PublicKey.mulAddRes` (interface lemma `mulAddRes_eq`),
  `Cslib.Crypto.RLWE.PublicKey.ctWord` (interface lemma `ctWord_eq`): residue-list multiply-add and
  single-ciphertext word encoding helpers.
* `Cslib.Crypto.RLWE.PublicKey.coeffResidues_eq_polyResidues`,
  `Cslib.Crypto.RLWE.PublicKey.decode_encodeCiphertext`: residue-list and ciphertext-word
  conversion interface lemmas.
* `Family`, `Family.samplePKWord` (interface lemma `Family.eval_samplePKWord`),
  `Family.idealPKWord`, `Family.keyGen`, `Family.encrypt`: conditional public-key draw (and its
  uniform-mask ideal law) and the word-level scheme.
* `Family.rankOneLaw`, `Family.secretLaw`, `Family.pkErrorLaw`, `Family.ephemLaw`,
  `Family.encErrorLaw`: the Module-LWE secret and error laws induced by the samplers.

## Main results

* `phase_encryptDet_keyGenDet`, `abs_pkNoise_le`, `bfv_decrypt_encryptDet`,
  `bgv_decrypt_encryptDet`: phase, noise and BFV/BGV decryption correctness of fresh encryptions.
* `Family.isPPTOn_samplePKWord`, `Family.isPPTOn_keyGen`, `Family.isPPTOn_encrypt`,
  `Family.eval_keyGen`, `Family.eval_encrypt`: efficiency, and the word scheme computes `keyGenDet`
  (jointly with the secret key) and `encryptDet`.
* `Family.closeTo_samplePKWord`: statistical distance at most `1 / 2 ^ κ` between
  `samplePKWord κ s` and `idealPKWord κ s`.
* `Cslib.Crypto.RLWE.PublicKey.Family.uniformPK_advantage_negligible`,
  `Family.indCPAOf_of_decisionModuleLWEWith`: uniform-public-key second hop and chosen-message
  security.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014 (ITCS
  2012; IACR ePrint 2011/277).
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM

/-! ### Deterministic algebra and decryption correctness -/

/-- Public key `(a, a * s + η • e_pk)` for secret `s`, uniform mask `a` and key error `e_pk`
(equals `BGV.encryptMod η s a e_pk 0`). -/
@[expose] def keyGenDet (η : ℕ) {d q : ℕ} (s a e_pk : Negacyclic (ZMod q) d) : Ciphertext d q :=
  ⟨a, a * s + (η : ZMod q) • e_pk⟩

/-- Encryption `(pk.mask * u + η • e₀, pk.body * u + η • e₁ + m_q)` of a plaintext polynomial `m_q`
under ephemeral secret `u` and errors `e₀, e₁`. -/
@[expose] def encryptDet (η : ℕ) {d q : ℕ} (pk : Ciphertext d q)
    (u e₀ e₁ m_q : Negacyclic (ZMod q) d) : Ciphertext d q :=
  ⟨pk.mask * u + (η : ZMod q) • e₀, pk.body * u + (η : ZMod q) • e₁ + m_q⟩

/-- Phase of an encryption under an arbitrary key. -/
theorem phase_encryptDet (η : ℕ) {d q : ℕ} (s : Negacyclic (ZMod q) d) (pk : Ciphertext d q)
    (u e₀ e₁ m_q : Negacyclic (ZMod q) d) :
    (encryptDet η pk u e₀ e₁ m_q).phase s =
      pk.phase s * u + (η : ZMod q) • (e₁ - e₀ * s) + m_q := by
  simp only [Ciphertext.phase, encryptDet, Algebra.smul_def]
  ring

/-- Phase of an encryption under an honestly generated key: `η • (e_pk * u + e₁ - e₀ * s) + m_q`. -/
theorem phase_encryptDet_keyGenDet (η : ℕ) {d q : ℕ}
    (s a e_pk u e₀ e₁ m_q : Negacyclic (ZMod q) d) :
    (encryptDet η (keyGenDet η s a e_pk) u e₀ e₁ m_q).phase s =
      (η : ZMod q) • (e_pk * u + e₁ - e₀ * s) + m_q := by
  rw [phase_encryptDet]
  simp only [Ciphertext.phase, keyGenDet, Algebra.smul_def]
  ring

/-- `ℓ_∞` bound `d * B_e * B_u + B_e' + d * B_e' * B_s` on the encryption noise
`e_pk * u + e₁ - e₀ * s`. -/
@[expose] def pkNoiseBound (d B_s B_e B_u B_e' : ℕ) : ℕ := d * B_e * B_u + B_e' + d * B_e' * B_s

/-- The encryption noise `e_pk * u + e₁ - e₀ * s` of integer polynomials is bounded by
`pkNoiseBound`. -/
theorem abs_pkNoise_le {d B_s B_e B_u B_e' : ℕ} {s e_pk u e₀ e₁ : Negacyclic ℤ d}
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e') (i : Fin d) :
    |(e_pk * u + e₁ - e₀ * s).coeffs i| ≤ pkNoiseBound d B_s B_e B_u B_e' := by
  have h₁ := abs_negacyclicMul_le he hu i
  have h₂ := abs_negacyclicMul_le he₀ hs i
  simp only [coeffs_sub, coeffs_add, coeffs_mul, Pi.sub_apply, Pi.add_apply] at h₁ h₂ ⊢
  have := abs_sub (negacyclicMul e_pk.coeffs u.coeffs i + e₁.coeffs i)
    (negacyclicMul e₀.coeffs s.coeffs i)
  have := abs_add_le (negacyclicMul e_pk.coeffs u.coeffs i) (e₁.coeffs i)
  push_cast [pkNoiseBound]
  linarith [he₁ i]

/-- **BFV public-key decryption correctness** (`η = 1`): an encryption of `Δ • plainLift m` under an
honest key decrypts to `m` whenever the integer secret and errors satisfy the noise budget
`2 * (t * pkNoiseBound + (q % t) * (t - 1)) < q`. -/
theorem bfv_decrypt_encryptDet {d t q B_s B_e B_u B_e' : ℕ} [NeZero t]
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e')
    (hq : 2 * (t * pkNoiseBound d B_s B_e B_u B_e' + (q % t) * (t - 1)) < q) :
    BFV.decrypt t (castPoly s)
      (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m))) = m :=
  BFV.decrypt_correct_of_nat_bound _ _ m (e_pk * u + e₁ - e₀ * s)
    (by
      rw [phase_encryptDet_keyGenDet, Nat.cast_one, one_smul, map_add, add_comm]
      simp)
    (abs_pkNoise_le hs he hu he₀ he₁) hq

/-- **BGV public-key decryption correctness** (`η = t`): an encryption of `centerLiftPoly m` under
an honest key decrypts to `m` whenever `2 * (t / 2 + t * pkNoiseBound) < q`. -/
theorem bgv_decrypt_encryptDet {d t q B_s B_e B_u B_e' : ℕ} [NeZero t]
    (s e_pk u e₀ e₁ : Negacyclic ℤ d) (a : Negacyclic (ZMod q) d) (m : Negacyclic (ZMod t) d)
    (hs : ∀ i, |s.coeffs i| ≤ B_s) (he : ∀ i, |e_pk.coeffs i| ≤ B_e)
    (hu : ∀ i, |u.coeffs i| ≤ B_u) (he₀ : ∀ i, |e₀.coeffs i| ≤ B_e')
    (he₁ : ∀ i, |e₁.coeffs i| ≤ B_e')
    (hq : 2 * (t / 2 + t * pkNoiseBound d B_s B_e B_u B_e') < q) :
    BGV.decrypt t (castPoly s)
      (encryptDet t (keyGenDet t (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
        (castPoly e₁) (castPoly (centerLiftPoly m))) = m := by
  have hv (i : Fin d) : 2 * |(centerLiftPoly m + (t : ℤ) • (e_pk * u + e₁ - e₀ * s)).coeffs i| <
      q := by
    have hm := abs_centerLiftPoly_le m i
    have hn := mul_le_mul_of_nonneg_left (abs_pkNoise_le hs he hu he₀ he₁ i)
      (Int.natCast_nonneg t)
    have htri := abs_add_le ((centerLiftPoly m).coeffs i)
      ((t : ℤ) * (e_pk * u + e₁ - e₀ * s).coeffs i)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] at htri
    simp only [coeffs_add, coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hq' : (2 : ℤ) * (((t / 2 : ℕ) : ℤ) + (t : ℤ) * (pkNoiseBound d B_s B_e B_u B_e' : ℤ)) <
        q := by exact_mod_cast hq
    linarith
  simpa only [castPoly_centerLiftPoly] using
    BGV.decrypt_correct (t := t) _ _ (centerLiftPoly m) (e_pk * u + e₁ - e₀ * s)
      (by
        rw [phase_encryptDet_keyGenDet, map_add, BGV.castPoly_smul_nat, add_comm]
        simp) hv

/-! ### Residue words -/

/-- `coeffResidues` coincides with `polyResidues` on the polynomial's coefficient vector. -/
theorem coeffResidues_eq_polyResidues {d q : ℕ} (p : Negacyclic (ZMod q) d) :
    coeffResidues p = polyResidues p.coeffs :=
  List.ext_getElem (by simp [coeffResidues, polyResidues]) fun i hi _ => by
    have hid : i < d := by simpa [coeffResidues] using hi
    simp [coeffResidues, polyResidues, flattenPolyVec, Fin.modNat, Nat.mod_eq_of_lt hid]

private theorem padResidues_eq_coeffResidues {d q : ℕ} (l : List ℕ) :
    padResidues d q l = coeffResidues (decodePolyResidues d q l) :=
  (padResidues_eq_polyResidues l).trans (coeffResidues_eq_polyResidues _).symm

/-- `a * u + c • e` on residue lists, reading `u` and `e` with `decodePolyResidues`. -/
@[expose] def mulAddRes (d q c : ℕ) (a u e : List ℕ) : List ℕ :=
  addResidues q (negacyclicMulResidues d q a (padResidues d q u))
    (scaleResidues q c (padResidues d q e))

/-- `mulAddRes` agrees with polynomial multiply-add on `polyResidues`. -/
theorem mulAddRes_eq {d q : ℕ} [NeZero q] (c : ℕ) (a : Negacyclic (ZMod q) d)
    (u e : List ℕ) :
    mulAddRes d q c (polyResidues a.coeffs) u e =
      polyResidues
        (a * decodePolyResidues d q u + (c : ZMod q) • decodePolyResidues d q e).coeffs := by
  rw [mulAddRes, padResidues_eq_polyResidues, padResidues_eq_polyResidues,
    scaleResidues_polyResidues]
  change addResidues q (negacyclicMulResidues d q (List.ofFn fun i => (a.coeffs i).val)
    (List.ofFn fun i => ((decodePolyResidues d q u).coeffs i).val)) _ = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  exact addResidues_polyResidues _ _

/-- The word of the ciphertext with mask residues `c₀` and body residues `c₁`. -/
@[expose] def ctWord (d q : ℕ) (c₀ c₁ : List ℕ) : List Bool := encodeRLWEBatchResidues d q [c₀] [c₁]

/-- `ctWord` on `polyResidues` equals `encodeCiphertext`. -/
theorem ctWord_eq {d q : ℕ} [NeZero q] (ct : Ciphertext d q) :
    ctWord d q (polyResidues ct.mask.coeffs) (polyResidues ct.body.coeffs) =
      encodeCiphertext ct :=
  encodeRLWEBatchResidues_polyResidues (fun _ : Fin 1 => ct)

/-- Decoding a single `encodeCiphertext` word recovers its mask and body `polyResidues`. -/
theorem decode_encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) :
    decodeRLWEBatchResidues 1 d (encodeCiphertext ct) =
      ([polyResidues ct.mask.coeffs], [polyResidues ct.body.coeffs]) :=
  decodeRLWEBatchResidues_encodeRLWEBatch (fun _ : Fin 1 => ct)

/-! ### Word-level scheme -/

/-- Parameter and sampler schedules of a Ring-LWE public-key encryption family. The samplers return
residue lists, read as polynomials by `decodePolyResidues`. -/
structure Family where
  /-- Ring degree `d κ`. -/
  d : ℕ → ℕ
  /-- Ciphertext modulus `q κ`. -/
  q : ℕ → ℕ
  /-- Noise scale `η κ`: `1` for BFV and CKKS, the plaintext modulus for BGV. -/
  η : ℕ → ℕ
  /-- The ciphertext modulus is positive. -/
  [neZero_q : ∀ κ, NeZero (q κ)]
  /-- Secret-key sampler. -/
  sampleS : ℕ → ProbComp (List ℕ)
  /-- Public-key error sampler. -/
  sampleEPk : ℕ → ProbComp (List ℕ)
  /-- Ephemeral-secret sampler. -/
  sampleU : ℕ → ProbComp (List ℕ)
  /-- Mask-error sampler. -/
  sampleE0 : ℕ → ProbComp (List ℕ)
  /-- Body-error sampler. -/
  sampleE1 : ℕ → ProbComp (List ℕ)

attribute [instance] Family.neZero_q

namespace Family

variable (F : Family)

/-- Sample a public-key word conditional on secret residues `s`: draws an approximately uniform
mask `a` from `κ + d + |q|` fair bits per coefficient and returns
`encodeCiphertext (keyGenDet η s a e)`. -/
noncomputable def samplePKWord (κ : ℕ) (s : List ℕ) : ProbComp (List Bool) := do
  let aL ← OracleComp.replicate (F.d κ)
    (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ))
  let e ← F.sampleEPk κ
  let a := padResidues (F.d κ) (F.q κ) aL
  return ctWord (F.d κ) (F.q κ) a (mulAddRes (F.d κ) (F.q κ) (F.η κ) a s e)

/-- Key generation: samples secret residues `s`, draws `pk ← F.samplePKWord κ s`, and returns
`(pk, encList encNat s)`. -/
noncomputable def keyGen (κ : ℕ) : ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let pk ← F.samplePKWord κ s
  return (pk, encList encNat s)

/-- Encryption of the plaintext polynomial with residue word `msg` under the public-key word
`pk`: `encodeCiphertext (encryptDet η pk u e₀ e₁ m)`. -/
noncomputable def encrypt (κ : ℕ) (pk msg : List Bool) : ProbComp (List Bool) := do
  let u ← F.sampleU κ
  let e₀ ← F.sampleE0 κ
  let e₁ ← F.sampleE1 κ
  let key := decodeRLWEBatchResidues 1 (F.d κ) pk
  return ctWord (F.d κ) (F.q κ) (mulAddRes (F.d κ) (F.q κ) (F.η κ) (key.1.headD []) u e₀)
    (addResidues (F.q κ) (mulAddRes (F.d κ) (F.q κ) (F.η κ) (key.2.headD []) u e₁)
      (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg)))

/-- `samplePKWord` is uniform strict PPT on `(1^κ, s)` when the degree (in unary), modulus and noise
scale (in binary) are polynomial-time and `sampleEPk` is uniform strict PPT. -/
theorem isPPTOn_samplePKWord {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits (fun p => F.samplePKWord p.1 p.2) := by
  have : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [samplePKWord, ctWord, mulAddRes]

/-- Key generation is uniform strict PPT when the degree (in unary), the modulus and the noise scale
(in binary) are polynomial-time and the key samplers are uniform strict PPT. -/
theorem isPPTOn_keyGen {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) F.keyGen := by
  have := isPPTOn_samplePKWord hd hq hη hEPk
  realize_ppt [keyGen]

/-- Encryption is uniform strict PPT on `(1^κ, pk, msg)` when the degree (in unary), the modulus
and the noise scale (in binary) are polynomial-time and the encryption samplers are uniform strict
PPT. -/
theorem isPPTOn_encrypt {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, pk, msg⟩ => F.encrypt κ pk msg) := by
  realize_ppt [encrypt, ctWord, mulAddRes]

/-- `samplePKWord κ s` returns the word of `keyGenDet` applied to the sampled mask and error with
`decodePolyResidues (F.d κ) (F.q κ) s`. -/
theorem eval_samplePKWord (κ : ℕ) (s : List ℕ) :
    ProbComp.eval (F.samplePKWord κ s) = do
      let aL ← ProbComp.eval (OracleComp.replicate (F.d κ)
        (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))
      let e ← ProbComp.eval (F.sampleEPk κ)
      return encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)) := by
  unfold samplePKWord
  simp only [pmf_norm]
  refine congrArg _ (funext fun aL => congrArg _ (funext fun e => ?_))
  rw [padResidues_eq_polyResidues, mulAddRes_eq, ← ctWord_eq]
  rfl

/-- Key generation returns the word of `keyGenDet` applied to the sampled polynomials, together
with the word of the secret residues `s`. -/
theorem eval_keyGen (κ : ℕ) :
    ProbComp.eval (F.keyGen κ) = do
      let aL ← ProbComp.eval (OracleComp.replicate (F.d κ)
        (ProbComp.sampleModNat (κ + F.d κ + (F.q κ).size) (F.q κ)))
      let s ← ProbComp.eval (F.sampleS κ)
      let e ← ProbComp.eval (F.sampleEPk κ)
      return (encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)),
        encList encNat s) := by
  unfold keyGen
  simp only [pmf_norm, eval_samplePKWord]
  pmf_swap

/-- Encryption under an encoded public key is `encryptDet` applied to the sampled polynomials. -/
theorem eval_encrypt (κ : ℕ) (pk : Ciphertext (F.d κ) (F.q κ)) (msg : List Bool) :
    ProbComp.eval (F.encrypt κ (encodeCiphertext pk) msg) = do
      let u ← ProbComp.eval (F.sampleU κ)
      let e₀ ← ProbComp.eval (F.sampleE0 κ)
      let e₁ ← ProbComp.eval (F.sampleE1 κ)
      return encodeCiphertext (encryptDet (F.η κ) pk (decodePolyResidues (F.d κ) (F.q κ) u)
        (decodePolyResidues (F.d κ) (F.q κ) e₀) (decodePolyResidues (F.d κ) (F.q κ) e₁)
        (decodePolyResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))) := by
  unfold encrypt
  simp only [pmf_norm, decode_encodeCiphertext, List.headD_cons, mulAddRes_eq,
    padResidues_eq_polyResidues, addResidues_polyResidues]
  refine congrArg _ (funext fun u => congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => ?_)))
  rw [← ctWord_eq]
  rfl

/-! ### Security -/

/-- Rank-one coefficient law of a residue-list sampler. -/
@[expose] noncomputable def rankOneLaw (F : Family) (sampler : ℕ → ProbComp (List ℕ)) (κ : ℕ) :
    PMF (Fin 1 → Fin (F.d κ) → ZMod (F.q κ)) :=
  (ProbComp.eval (sampler κ)).map fun l _ => (decodePolyResidues (F.d κ) (F.q κ) l).coeffs

/-- Law of the key secret `s` as a rank-one Module-LWE secret. -/
@[expose] noncomputable def secretLaw (F : Family) := F.rankOneLaw F.sampleS

/-- Law of the key error `e_pk` as a one-sample Module-LWE error. -/
@[expose] noncomputable def pkErrorLaw (F : Family) := F.rankOneLaw F.sampleEPk

/-- Law of the ephemeral secret `u` as a rank-one Module-LWE secret. -/
@[expose] noncomputable def ephemLaw (F : Family) := F.rankOneLaw F.sampleU

/-- Law of the independent encryption errors `(e₀, e₁)` as a two-sample Module-LWE error. -/
@[expose] noncomputable def encErrorLaw (F : Family) (κ : ℕ) :
    PMF (Fin 2 → Fin (F.d κ) → ZMod (F.q κ)) := do
  let e₀ ← ProbComp.eval (F.sampleE0 κ)
  let e₁ ← ProbComp.eval (F.sampleE1 κ)
  return ![(decodePolyResidues (F.d κ) (F.q κ) e₀).coeffs,
    (decodePolyResidues (F.d κ) (F.q κ) e₁).coeffs]

end Family

/-- Split a two-sample word `((a₀, y₀), (a₁, y₁))` into the framed pair of one-sample words
`((a₀, a₁), (y₀, y₁))`. -/
private def reframeTwoWord (d q : ℕ) (w : List Bool) : List Bool :=
  let key := decodeRLWEBatchResidues 2 d w
  encProd encBits encBits
    (ctWord d q (key.1.getD 0 []) (key.1.getD 1 []),
      ctWord d q (key.2.getD 0 []) (key.2.getD 1 []))

private theorem encodeSample_one {d q : ℕ}
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    ModuleLWE.encodeSample p = encodeCiphertext (pairToCtEquiv d q p) := by
  rw [encodeCiphertext, Equiv.symm_apply_apply]

private theorem reframeTwoWord_encodeSample {d q : ℕ} [NeZero q]
    (p : Matrix (Fin 2) (Fin 1) (Fin d → ZMod q) × (Fin 2 → Fin d → ZMod q)) :
    reframeTwoWord d q (ModuleLWE.encodeSample p) = encProd encBits encBits
      (encodeCiphertext ⟨ofCoeffs (p.1 0 0), ofCoeffs (p.1 1 0)⟩,
        encodeCiphertext ⟨ofCoeffs (p.2 0), ofCoeffs (p.2 1)⟩) := by
  have hw : ModuleLWE.encodeSample p = encodeRLWEBatch (rlweBatchEquivModuleLWE p) := by
    rw [encodeRLWEBatch, Equiv.symm_apply_apply]
  simp only [reframeTwoWord, hw, decodeRLWEBatchResidues_encodeRLWEBatch, List.ofFn_succ,
    List.ofFn_zero, List.getD_cons_zero, List.getD_cons_succ]
  rw [← ctWord_eq, ← ctWord_eq]
  rfl

private theorem uniformEnsemble_one (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ) :
    ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ =
      (PMF.uniformOfFintype (Negacyclic (ZMod (q κ)) (d κ) × Negacyclic (ZMod (q κ)) (d κ))).map
        fun p => encodeCiphertext ⟨p.1, p.2⟩ := by
  unfold ModuleLWE.uniformEnsemble
  relabel_uniform ((pairToCtEquiv (d κ) (q κ)).trans (ctEquivProd _ _))
  exact encodeSample_one _

namespace Family

variable (F : Family)

/-- Ideal public-key word law conditional on secret residues `s`, with an exactly uniform mask. -/
@[expose] noncomputable def idealPKWord (κ : ℕ) (s : List ℕ) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod (F.q κ)) (F.d κ))).bind fun a =>
    (ProbComp.eval (F.sampleEPk κ)).map fun e =>
      encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s) a
        (decodePolyResidues (F.d κ) (F.q κ) e))

/-- `samplePKWord κ s` is within statistical distance `1 / 2 ^ κ` of `idealPKWord κ s`. -/
theorem closeTo_samplePKWord (κ : ℕ) (s : List ℕ) :
    CloseTo (ProbComp.eval (F.samplePKWord κ s)) (F.idealPKWord κ s) (1 / 2 ^ κ) := by
  rw [eval_samplePKWord, idealPKWord]
  convert (ProbComp.closeTo_replicate_sampleModNat_add_size (F.d κ) κ (F.q κ)).symm.bind_left
    (fun aL => (ProbComp.eval (F.sampleEPk κ)).map fun e =>
      encodeCiphertext (keyGenDet (F.η κ) (decodePolyResidues (F.d κ) (F.q κ) s)
        (decodePolyResidues (F.d κ) (F.q κ) aL) (decodePolyResidues (F.d κ) (F.q κ) e)))
    using 1
  · simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  · simp only [PMF.bind_map, Function.comp_def]
    symm
    relabel_uniform Negacyclic.coeffsEquiv.symm
    rename_i v
    change ((ProbComp.eval (F.sampleEPk κ)).map fun e => encodeCiphertext (keyGenDet (F.η κ)
      (decodePolyResidues (F.d κ) (F.q κ) s) (decodePolyResidues (F.d κ) (F.q κ) (polyResidues v))
      (decodePolyResidues (F.d κ) (F.q κ) e))) = _
    rw [decodePolyResidues_polyResidues]
    rfl

/-- The key law with an exactly uniform mask: the ideal counterpart of `keyGen`. -/
private noncomputable def idealPk (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (F.sampleS κ)).bind (F.idealPKWord κ)

/-- With `η` invertible, the ideal key law is the scaled rank-one Module-LWE sample law. -/
private theorem idealPk_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.idealPk κ = (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw
      F.pkErrorLaw κ).map (scaleShiftWord (F.q κ) (F.η κ) []) := by
  let u := ZMod.unitOfCoprime (F.η κ) hcop
  rw [idealPk, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, secretLaw, pkErrorLaw, rankOneLaw,
    rankOneLaw]
  unfold idealPKWord
  simp only [pmf_norm, Function.comp_def, scaleShiftWord_nil_encodeSample]
  rw [PMF.bind_comm]
  symm
  trans (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))).bind fun A =>
      (ProbComp.eval (F.sampleS κ)).bind fun s => (ProbComp.eval (F.sampleEPk κ)).bind fun e =>
        PMF.pure (ModuleLWE.encodeSample
          ((F.η κ : ZMod (F.q κ)) • A,
            (F.η κ : ZMod (F.q κ)) • ModuleLWE.sample A
              (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
              (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs)))
  · pmf_swap
  relabel_uniform ((matPolyEquiv (F.d κ) (F.q κ)).trans (MulAction.toPerm u))
  refine congrArg _ (funext fun s => congrArg _ (funext fun e => congrArg PMF.pure ?_))
  rw [encodeSample_one]
  refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_)
  · simp only [pairToCtEquiv_apply, Matrix.smul_apply, Pi.smul_apply, Equiv.trans_apply,
      MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
    rfl
  · simp only [pairToCtEquiv_apply, Pi.smul_apply, keyGenDet, Equiv.trans_apply,
      MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
    change (F.η κ : ZMod (F.q κ)) • ofCoeffs (ModuleLWE.sample _ _ _ 0) = _
    rw [ofCoeffs_sample_one, smul_add, ← smul_mul_assoc]
    rfl

/-- **Hop one**: under rank-one one-sample `DecisionModuleLWEWith`, honest public keys are
indistinguishable from uniform one-sample words. -/
private theorem pk_indistinguishable {F : Family} (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat) (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw) :
    ComputationallyIndistinguishable (fun κ => (ProbComp.eval (F.keyGen κ)).map Prod.fst)
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q) := by
  have hstat : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (F.keyGen κ)).map Prod.fst) F.idealPk :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      change CloseTo ((ProbComp.eval (F.keyGen κ)).map Prod.fst) _ _
      unfold keyGen idealPk
      simp only [pmf_norm, PMF.map_bind, PMF.pure_map]
      exact (CloseTo.bind_right (ε := 1 / 2 ^ κ) _ fun s _ =>
        F.closeTo_samplePKWord κ s).mono (by simp)⟩
  have hmap := hpk.encoded.map (f := fun κ => scaleShiftWord (F.q κ) (F.η κ) [])
    (computableInPolyTime_scaleShiftWord hq hη (ComputableInPolyTime.const []))
  refine hstat.computationallyIndistinguishable.trans ?_
  convert hmap using 1
  · exact funext fun κ => F.idealPk_eq κ (hcop κ)
  · exact funext fun κ =>
      (uniformEnsemble_map_scaleShiftWord_nil (fun _ => 1) (fun _ => 1) F.d F.q F.η κ
        (hcop κ)).symm

end Family

/-- Two polynomials as a two-row vector of coefficient vectors. -/
private def vecTwoEquiv (d q : ℕ) :
    (Fin 2 → Fin d → ZMod q) ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
  (piFinTwoEquiv fun _ => Fin d → ZMod q).trans
    (Negacyclic.coeffsEquiv.symm.prodCongr Negacyclic.coeffsEquiv.symm)

/-- Two polynomials as a `2 × 1` module matrix. -/
private def matTwoEquiv (d q : ℕ) :
    Matrix (Fin 2) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d :=
  Matrix.of.symm.trans
    ((Equiv.arrowCongr (Equiv.refl (Fin 2)) (Equiv.funUnique (Fin 1) _)).trans (vecTwoEquiv d q))

namespace Family

variable (F : Family)

/-- A uniform public key paired with an encryption of zero under it. -/
private noncomputable def realCt (κ : ℕ) : PMF (List Bool) :=
  (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
    (ProbComp.eval (F.encrypt κ pk (encList encNat []))).map fun ct =>
      encProd encBits encBits (pk, ct)

/-- A uniform public key paired with an independent uniform ciphertext word. -/
private noncomputable def idealCt (κ : ℕ) : PMF (List Bool) :=
  (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun ct =>
      encProd encBits encBits (pk, ct)

/-- With `η` invertible, a uniform key with an encryption of zero is the scaled two-sample
Module-LWE law with secret `u` and errors `(e₀, e₁)`, reframed as `(pk, ct)`. -/
private theorem realCt_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.realCt κ = (ModuleLWE.realEnsemble (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw
      F.encErrorLaw κ).map fun w =>
        reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w) := by
  let u := ZMod.unitOfCoprime (F.η κ) hcop
  rw [realCt, uniformEnsemble_one, ModuleLWE.realEnsemble, ModuleLWE.sampleLaw, ephemLaw,
    encErrorLaw, rankOneLaw]
  simp only [pmf_norm, Function.comp_def, F.eval_encrypt, Decoder.decode_enc,
    decodePolyResidues_nil, scaleShiftWord_nil_encodeSample]
  symm
  trans (PMF.uniformOfFintype (Matrix (Fin 2) (Fin 1) (Fin (F.d κ) → ZMod (F.q κ)))).bind fun A =>
      (ProbComp.eval (F.sampleU κ)).bind fun u' =>
        (ProbComp.eval (F.sampleE0 κ)).bind fun e₀ =>
          (ProbComp.eval (F.sampleE1 κ)).bind fun e₁ =>
            PMF.pure (reframeTwoWord (F.d κ) (F.q κ) (ModuleLWE.encodeSample
              ((F.η κ : ZMod (F.q κ)) • A,
                (F.η κ : ZMod (F.q κ)) • ModuleLWE.sample A
                  (fun _ => (decodePolyResidues (F.d κ) (F.q κ) u').coeffs)
                  ![(decodePolyResidues (F.d κ) (F.q κ) e₀).coeffs,
                    (decodePolyResidues (F.d κ) (F.q κ) e₁).coeffs])))
  · pmf_swap
  relabel_uniform ((matTwoEquiv (F.d κ) (F.q κ)).trans
    ((MulAction.toPerm u).prodCongr (MulAction.toPerm u)))
  refine congrArg _ (funext fun u' =>
    congrArg _ (funext fun e₀ => congrArg _ (funext fun e₁ => congrArg PMF.pure ?_)))
  rw [reframeTwoWord_encodeSample]
  refine congrArg (encProd encBits encBits) (Prod.ext ?_ ?_)
  · refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_) <;>
      · simp only [Matrix.smul_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
          MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime]
        rfl
  · refine congrArg encodeCiphertext (Ciphertext.ext ?_ ?_) <;>
      · simp only [Pi.smul_apply, encryptDet, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
          MulAction.toPerm_apply, Units.smul_def, u, ZMod.coe_unitOfCoprime, add_zero]
        change (F.η κ : ZMod (F.q κ)) • ofCoeffs (ModuleLWE.sample _ _ _ _) = _
        rw [ofCoeffs_sample, smul_add, smul_mul_assoc]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl

/-- With `η` invertible, an independent uniform key and ciphertext are the scaled uniform
two-sample law, reframed as `(pk, ct)`. -/
private theorem idealCt_eq (κ : ℕ) (hcop : Nat.Coprime (F.η κ) (F.q κ)) :
    F.idealCt κ = (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 1) F.d F.q κ).map fun w =>
      reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w) := by
  change F.idealCt κ = (ModuleLWE.uniformEnsemble (fun _ => 2) (fun _ => 1) F.d F.q κ).map
    (reframeTwoWord (F.d κ) (F.q κ) ∘ scaleShiftWord (F.q κ) (F.η κ) [])
  rw [← PMF.map_comp, uniformEnsemble_map_scaleShiftWord_nil (fun _ => 2) (fun _ => 1) F.d F.q F.η
    κ hcop, idealCt, uniformEnsemble_one, ModuleLWE.uniformEnsemble, PMF.map_comp]
  let P := Negacyclic (ZMod (F.q κ)) (F.d κ) × Negacyclic (ZMod (F.q κ)) (F.d κ)
  have hL : (PMF.uniformOfFintype P).bind (fun p =>
      (PMF.uniformOfFintype P).map fun q' =>
        encProd encBits encBits (encodeCiphertext ⟨p.1, p.2⟩, encodeCiphertext ⟨q'.1, q'.2⟩)) =
      (PMF.uniformOfFintype (P × P)).map fun r =>
        encProd encBits encBits
          (encodeCiphertext ⟨r.1.1, r.1.2⟩, encodeCiphertext ⟨r.2.1, r.2.2⟩) := by
    rw [show PMF.uniformOfFintype (P × P) =
        (PMF.uniformOfFintype P).bind (fun a => (PMF.uniformOfFintype P).map fun b => (a, b)) from
      (Cslib.Probability.PMF.uniformOfFintype_prod P P).symm]
    simp only [pmf_norm]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def]
  rw [hL]
  symm
  relabel_uniform ((matTwoEquiv (F.d κ) (F.q κ)).prodCongr (vecTwoEquiv (F.d κ) (F.q κ)))
  exact reframeTwoWord_encodeSample _

end Family

/-! #### Hop two: the challenge ciphertext -/

/-- The public key and ciphertext words of a framed pair word. -/
private def splitWord (w : List Bool) : List Bool × List Bool :=
  (Decoder.pair Decoder.bits Decoder.bits).decode w

/-- The adversary run on a framed `(pk, ct)` word: it sees only `pk`. -/
private def hybridAdversary (adversary : Encryption.AdversaryOf (List Bool)) :
    Encryption.AdversaryOf (List Bool) where
  choose κ w := adversary.choose κ (splitWord w).1
  guess := adversary.guess

/-- Encryption that adds the message to the ciphertext word stored in a framed `(pk, ct)` word
via `Cslib.Crypto.RLWE.shiftWord`. -/
private noncomputable def hybridEncrypt (F : Family) (κ : ℕ) (w msg : List Bool) :
    ProbComp (List Bool) :=
  pure (shiftWord (F.q κ) (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))
    (splitWord w).2)

private theorem splitWord_encProd (pk ct : List Bool) :
    splitWord (encProd encBits encBits (pk, ct)) = (pk, ct) :=
  Decoder.decode_enc _ _

namespace Family

variable (F : Family)

private theorem encrypt_map_shiftWord (κ : ℕ) (pk : Ciphertext (F.d κ) (F.q κ)) (msg : List Bool) :
    (ProbComp.eval (F.encrypt κ (encodeCiphertext pk) (encList encNat []))).map
      (shiftWord (F.q κ) (padResidues (F.d κ) (F.q κ) ((Decoder.list Decoder.nat).decode msg))) =
        ProbComp.eval (F.encrypt κ (encodeCiphertext pk) msg) := by
  rw [F.eval_encrypt, F.eval_encrypt]
  simp only [Decoder.decode_enc, decodePolyResidues_nil, padResidues_eq_coeffResidues,
    encodeCiphertext, pmf_norm, shiftWord_encodeSample, shiftSample, Equiv.apply_symm_apply,
    shiftCt, encryptDet, add_zero]

/-- The hybrid experiment on a uniform key with an encryption of zero is the experiment on a
uniform key. -/
private theorem publicKeyGame_realCt (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool)
    (κ : ℕ) :
    Encryption.publicKeyGame (F.realCt κ) (hybridEncrypt F) (hybridAdversary adversary) bit κ =
      Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary bit κ := by
  simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, realCt, uniformEnsemble_one,
    pmf_norm, Function.comp_def, hybridAdversary, hybridEncrypt, splitWord_encProd, ↓reduceIte]
  refine congrArg _ (funext fun p => ?_)
  pmf_swap
  rename_i choice
  rw [← F.encrypt_map_shiftWord κ ⟨p.1, p.2⟩ (if bit then choice.msg₁ else choice.msg₀),
    PMF.bind_map]
  rfl

/-- The hybrid experiment on a uniform key with an independent uniform ciphertext does not depend
on the challenge bit. -/
private theorem publicKeyGame_idealCt (adversary : Encryption.AdversaryOf (List Bool)) (bit : Bool)
    (κ : ℕ) :
    Encryption.publicKeyGame (F.idealCt κ) (hybridEncrypt F) (hybridAdversary adversary) bit κ =
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun pk =>
        (ProbComp.eval (adversary.choose κ pk)).bind fun choice =>
          (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).bind fun ct =>
            ProbComp.eval (adversary.guess κ choice.state ct) := by
  simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, idealCt, pmf_norm,
    Function.comp_def, hybridAdversary, hybridEncrypt, splitWord_encProd, ↓reduceIte,
    padResidues_eq_coeffResidues]
  refine congrArg _ (funext fun pk => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun choice => ?_)
  conv_rhs =>
    rw [← uniformEnsemble_map_shiftWord F.d F.q κ (decodePolyResidues (F.d κ) (F.q κ)
      ((Decoder.list Decoder.nat).decode (if bit then choice.msg₁ else choice.msg₀)))]
  rw [PMF.bind_map]
  rfl

/-- **Hop two**: under rank-one two-sample `DecisionModuleLWEWith`, a uniform key with an
encryption of zero is indistinguishable from a uniform key with a uniform ciphertext. -/
private theorem ct_indistinguishable {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    ComputationallyIndistinguishable F.realCt F.idealCt := by
  have hsc := computableInPolyTime_scaleShiftWord hq hη (ComputableInPolyTime.const [])
  have hrf : ComputableInPolyTime (fun p : ℕ × List Bool => reframeTwoWord (F.d p.1) (F.q p.1) p.2)
      (encProd encUnary encBits) encBits := by realize_ppt [reframeTwoWord, ctWord]
  have hcomp : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        reframeTwoWord (F.d p.1) (F.q p.1) (scaleShiftWord (F.q p.1) (F.η p.1) [] p.2))
      (encProd encUnary encBits) encBits :=
    (hrf.comp ((ComputableInPolyTime.fst encUnary encBits).prod hsc)).of_enc_eq fun _ => rfl
  have hmap := henc.encoded.map
    (f := fun κ w => reframeTwoWord (F.d κ) (F.q κ) (scaleShiftWord (F.q κ) (F.η κ) [] w)) hcomp
  convert hmap using 1
  · exact funext fun κ => F.realCt_eq κ (hcop κ)
  · exact funext fun κ => F.idealCt_eq κ (hcop κ)

/-! #### Chosen-message security -/

/-- **Uniform-public-key chosen-message security (hop two)**: under rank-one two-sample
`DecisionModuleLWEWith` with `η` invertible modulo `q`, every uniform strict PPT adversary has
negligible advantage in `Encryption.publicKeyGame` when given a uniform one-sample public key. -/
theorem uniformPK_advantage_negligible {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw)
    (adversary : Encryption.AdversaryOf (List Bool))
    (hadversary : adversary.IsPPT encBits) :
    Negligible fun κ => Game.advantage
      (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary false κ)
      (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
        F.encrypt adversary true κ) := by
  have hencrypt' : IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, w, msg⟩ => (hybridEncrypt F) κ w msg) := by
    realize_ppt [hybridEncrypt, splitWord]
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, (splitWord p.2).1))
      (encProd encUnary encBits) (encProd encUnary encBits) := by
    realize_ppt [splitWord]
  have hadversary' : (hybridAdversary adversary).IsPPT encBits :=
    { choose := hadversary.choose.on.preprocess hprep
      guess := hadversary.guess }
  have h₂ := ct_indistinguishable hd hq hη hcop henc _
    (Encryption.isPPT_keyDistinguisher hencrypt' hadversary')
  have hle : ∀ κ, Game.advantage
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary false κ)
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary true κ) ≤
      2 * Game.advantage
        (distinguishingGame (F.realCt κ)
          (Encryption.keyDistinguisher (hybridEncrypt F) (hybridAdversary adversary) κ))
        (distinguishingGame (F.idealCt κ)
          (Encryption.keyDistinguisher (hybridEncrypt F) (hybridAdversary adversary) κ)) :=
    fun κ => by
    rw [← F.publicKeyGame_realCt adversary false κ, ← F.publicKeyGame_realCt adversary true κ]
    refine (Encryption.advantage_publicKeyGame_le _ (F.idealCt κ) _ _ κ).trans ?_
    rw [F.publicKeyGame_idealCt adversary false κ, F.publicKeyGame_idealCt adversary true κ,
      Game.advantage_self, add_zero]
  negligible using hle

/-- **Chosen-message security of Ring-LWE public-key encryption**: the word-level scheme is
`Encryption.INDCPAOf` (every challenge pair admissible, since `encrypt` reads every message word
totally) against uniform strict PPT adversaries, assuming polynomial-time parameters, uniform
strict PPT encryption samplers, `η` invertible modulo `q`, and the two standard decision Module-LWE
instances: rank one with one sample for the key `(s, e_pk)` and rank one with two samples for the
encryption randomness `(u, (e₀, e₁))`. The proof replaces the key by a uniform one-sample word,
then delegates to `Family.uniformPK_advantage_negligible`. `Encryption.INDCPAOn` for a
polynomial-time admissibility predicate follows by `Encryption.INDCPAOf.indcpaOn`. -/
theorem indCPAOf_of_decisionModuleLWEWith {F : Family}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits F.keyGen F.encrypt := by
  intro adversary hadversary
  have h₁ := pk_indistinguishable hq hη hcop hpk _
    (Encryption.isPPT_keyDistinguisher (isPPTOn_encrypt hd hq hη hU hE0 hE1) hadversary)
  have h₂ := uniformPK_advantage_negligible hd hq hη hcop henc adversary hadversary
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.game F.keyGen F.encrypt adversary false κ))
        (ProbComp.eval (Encryption.game F.keyGen F.encrypt adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (F.keyGen κ)).map Prod.fst)
          (Encryption.keyDistinguisher F.encrypt adversary κ))
        (distinguishingGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          (Encryption.keyDistinguisher F.encrypt adversary κ)) +
      Game.advantage
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary false κ)
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt adversary true κ) :=
    fun κ => by
    rw [Encryption.eval_game_eq_publicKeyGame, Encryption.eval_game_eq_publicKeyGame]
    exact Encryption.advantage_publicKeyGame_le _ _ F.encrypt adversary κ
  negligible using hle

end Family

/-! ### Witnesses -/

-- At `d = 2`, `q = 97`, `t = 3` with ternary secret and errors, the noise budgets of both
-- decryption theorems hold.
private example (s e_pk u e₀ e₁ : Negacyclic ℤ 2) (a : Negacyclic (ZMod 97) 2)
    (m : Negacyclic (ZMod 3) 2) (hs : ∀ i, |s.coeffs i| ≤ 1) (he : ∀ i, |e_pk.coeffs i| ≤ 1)
    (hu : ∀ i, |u.coeffs i| ≤ 1) (he₀ : ∀ i, |e₀.coeffs i| ≤ 1) (he₁ : ∀ i, |e₁.coeffs i| ≤ 1) :
    BFV.decrypt 3 (castPoly s)
        (encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly ((BFV.delta 97 3 : ℤ) • BFV.plainLift m))) = m ∧
      BGV.decrypt 3 (castPoly s)
        (encryptDet 3 (keyGenDet 3 (castPoly s) a (castPoly e_pk)) (castPoly u) (castPoly e₀)
          (castPoly e₁) (castPoly (centerLiftPoly m))) = m :=
  ⟨bfv_decrypt_encryptDet s e_pk u e₀ e₁ a m hs he hu he₀ he₁ (by norm_num [pkNoiseBound]),
    bgv_decrypt_encryptDet s e_pk u e₀ e₁ a m hs he hu he₀ he₁ (by norm_num [pkNoiseBound])⟩

-- A growing family with random binary samplers satisfies the efficiency hypotheses of
-- `Family.isPPTOn_keyGen`, `Family.isPPTOn_encrypt` and `Family.indCPAOf_of_decisionModuleLWEWith`,
-- and has `η` coprime to `q`.
private example :
    ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary ∧
      ComputableInPolyTime (fun κ => 2 * κ + 3) encUnary encNat ∧
      ComputableInPolyTime (fun _ => 1) encUnary encNat ∧
      IsPPTOn encUnary (encList encNat)
        (fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)) ∧
      ∀ κ, Nat.Coprime 1 (2 * κ + 3) := by
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  exact ⟨by realize_ppt, by realize_ppt, ComputableInPolyTime.const 1, by realize_ppt,
    fun _ => Nat.coprime_one_left _⟩

-- With `η = q = 2` the key error vanishes for every mask `a`, so the key satisfies
-- `keyGenDet 2 s a e = ⟨a, a * s⟩` and, for `d ≥ 1`, is not pseudorandom: the coprimality
-- hypothesis cannot be dropped.
private example {d : ℕ} (s a e : Negacyclic (ZMod 2) d) : keyGenDet 2 s a e = ⟨a, a * s⟩ := by
  simp [keyGenDet, show (2 : ZMod 2) = 0 from rfl]

end Cslib.Crypto.RLWE.PublicKey
