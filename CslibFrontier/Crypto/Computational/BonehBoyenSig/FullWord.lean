/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullAdaptive
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-level Full Boneh–Boyen signatures and adaptive game bridge

Word-level key generation, probabilistic signing, and pairing verification for Full Boneh-Boyen
short signatures over a bi-decodable pairing-group family `P : BiDecodablePairingGroupFamily`,
together with polynomial-time certificates, unconditional completeness, sound verification decoding,
adaptive strong (`FullSUFCMA`) and existential (`FullEUFCMA`) word-level forgery games against
uniform strict oracle-PPT forgers (`FullForger.IsPPT`), and the word-to-typed game bridge to
`Cslib.Crypto.BonehBoyenSig.fullSufCmaGame` (`FullAdaptive.lean`).

## Scope

* Signing (`fullSignWord`) samples a nonzero denominator `t ← P.G₀.sampleNonzeroExp n d` directly
  and solves `r = (t - (x + m)) * y⁻¹ mod q`, yielding unconditional completeness
  (`fullVerifyWord_fullSignWord`) and exact `1 / 2 ^ n` statistical closeness to `fullSignProb`.
* Verification (`fullVerifyWord`) validates `s.salt < P.G₀.order pk.desc`, canonical `G₀`
  membership (`P.isElem₀`) of `s.sigWord` and `pk.g₀Word`, non-identity
  `pk.g₀Word ≠ P.G₀.encode pk.desc 0`, canonical `G₁` subgroup membership (`P.isElem₁`) of
  `pk.uWord` and `pk.vWord`, and non-identity `pk.vWord ≠ P.G₁.encode pk.desc 0`, preventing
  identity-base forgery, torsion/non-subgroup public-key attacks, salt-modulus malleability, and
  non-canonical-word malleability in `FullSUFCMA`; messages are read modulo `P.G₀.order d`
  (matching `WeakCMA` in `Security.lean`).

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.FullPublicKeyWord`, `Cslib.Crypto.BonehBoyenSig.FullSecretKeyWord`,
  `Cslib.Crypto.BonehBoyenSig.FullSigWord`, `Cslib.Crypto.BonehBoyenSig.encFullPublicKeyWord`,
  `Cslib.Crypto.BonehBoyenSig.encFullSecretKeyWord`, `Cslib.Crypto.BonehBoyenSig.encFullSigWord`:
  word-level key and signature records with bit-string encodings.
* `Cslib.Crypto.BonehBoyenSig.fullKeyGenWord`, `Cslib.Crypto.BonehBoyenSig.fullSignWord`,
  `Cslib.Crypto.BonehBoyenSig.fullVerifyWord`: word-level Full Boneh–Boyen key generation, signing,
  and pairing verification.
* `Cslib.Crypto.BonehBoyenSig.FullForger`, `Cslib.Crypto.BonehBoyenSig.FullForger.IsPPT`,
  `Cslib.Crypto.BonehBoyenSig.fullSignWordOracle`,
  `Cslib.Crypto.BonehBoyenSig.fullSufCmaWordGameAt`,
  `Cslib.Crypto.BonehBoyenSig.fullSufCmaWordGame`, `Cslib.Crypto.BonehBoyenSig.fullEufCmaWordGame`,
  `Cslib.Crypto.BonehBoyenSig.FullSUFCMA`, `Cslib.Crypto.BonehBoyenSig.FullEUFCMA`: adaptive
  word-level signing oracle, forgery games, and security predicates.
* `Cslib.Crypto.BonehBoyenSig.natToUnit`, `Cslib.Crypto.BonehBoyenSig.sampleUnitsLaw`,
  `Cslib.Crypto.BonehBoyenSig.sampleExpLaw`, `Cslib.Crypto.BonehBoyenSig.toTypedFullForger`:
  fair-coin exponent/unit sampling laws and the typed view of a word-level adaptive forger.

## Main results

* `Cslib.Crypto.BonehBoyenSig.isPPTOn_fullKeyGenWord`,
  `Cslib.Crypto.BonehBoyenSig.isPPTOn_fullSignWord`,
  `Cslib.Crypto.BonehBoyenSig.computableInPolyTime_fullVerifyWord`: uniform polynomial-time
  certificates for the scheme.
* `Cslib.Crypto.BonehBoyenSig.fullVerifyWord_fullSignWord`: unconditional completeness.
* `Cslib.Crypto.BonehBoyenSig.modInv_mod_eq_inv`: modular inverse cast identity in `ZMod q` for
  prime `q`.
* `Cslib.Crypto.BonehBoyenSig.closeTo_uniform_sampleUnitsLaw`: `1 / 2 ^ n` statistical closeness of
  unit sampling to the ideal uniform law.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullEufCmaWordGame_le_sufCma`: strong unforgeability
  dominates existential unforgeability per forger.
* `Cslib.Crypto.BonehBoyenSig.isQueryBounded_toTypedFullForger`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaWordGameAt_le_typed`: word-to-typed
  adaptive `sEUF-CMA` game bridge.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (Attack Game 13.1, Section 13.1.1; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level Full Boneh–Boyen signature scheme -/

/-- Word-level Full Boneh–Boyen public key `(d, g₀', u, v)` where `g₀' = γ • g₀`, `u = x • g₁`,
and `v = y • g₁`. -/
structure FullPublicKeyWord (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Encoded re-randomized base generator `γ • g₀`. -/
  g₀Word : List Bool
  /-- Encoded first public key component `x • g₁`. -/
  uWord : List Bool
  /-- Encoded second public key component `y • g₁`. -/
  vWord : List Bool

/-- Bit-string encoding of `FullPublicKeyWord` as `(desc, g₀Word, uWord, vWord)`. -/
enc_structure encFullPublicKeyWord (P : PairingGroupFamily) : FullPublicKeyWord P where
  desc : P.G₀.encDesc, g₀Word : encBits, uWord : encBits, vWord : encBits

/-- Word-level Full Boneh–Boyen secret key `(d, γ, x, y)` storing scalar exponents in `ℕ`. -/
structure FullSecretKeyWord (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  desc : P.G₀.Desc
  /-- Nonzero base-randomization exponent `γ ∈ {1, …, q - 1}`. -/
  γNat : ℕ
  /-- First secret exponent `x ∈ {0, …, q - 1}`. -/
  xNat : ℕ
  /-- Nonzero second secret exponent `y ∈ {1, …, q - 1}`. -/
  yNat : ℕ

/-- Bit-string encoding of `FullSecretKeyWord` as `(desc, γNat, xNat, yNat)`. -/
enc_structure encFullSecretKeyWord (P : PairingGroupFamily) : FullSecretKeyWord P where
  desc : P.G₀.encDesc, γNat : encNat, xNat : encNat, yNat : encNat

/-- Word-level Full Boneh–Boyen signature `(σWord, salt)` pairing an encoded `G₀` element with a
binary natural-number salt. -/
structure FullSigWord where
  /-- Encoded signature group element `σ ∈ G₀`. -/
  sigWord : List Bool
  /-- Signature salt `r ∈ ℕ` (canonical signatures satisfy `r < q`). -/
  salt : ℕ
  deriving DecidableEq

/-- Bit-string encoding of `FullSigWord` as `(sigWord, salt)`. -/
enc_structure encFullSigWord : FullSigWord where
  sigWord : encBits, salt : encNat

/-- Sample a Full Boneh–Boyen word-level key pair `(pk, sk)` at security parameter `n` and group
descriptor `d`: draw `γ, y ∈ {1, …, q - 1}` and `x ∈ {0, …, q - 1}`. -/
@[expose] noncomputable def fullKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (FullPublicKeyWord P × FullSecretKeyWord P) := do
  let γ ← P.G₀.sampleNonzeroExp n d
  let x ← P.G₀.sampleExp n d
  let y ← P.G₀.sampleNonzeroExp n d
  return (⟨d, P.G₀.smul (d, γ, P.G₀.encode d (P.G₀.generator d)),
    P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)),
    P.G₁.smul (d, y, P.G₁.encode d (P.G₁.generator d))⟩, ⟨d, γ, x, y⟩)

/-- `fullKeyGenWord` is uniformly strict PPT in `(n, d)`. -/
theorem isPPTOn_fullKeyGenWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary P.G₀.encDesc)
      (encProd (encFullPublicKeyWord P) (encFullSecretKeyWord P))
      (fun input => fullKeyGenWord P input.1 input.2) := by
  realize_ppt [fullKeyGenWord]

/-- Probabilistic word-level Full Boneh–Boyen signing algorithm: draws a nonzero denominator
`t ← P.G₀.sampleNonzeroExp n sk.desc`, solves `r = (t - (x + m)) * y⁻¹ mod q`, and outputs
`⟨(t⁻¹ * γ) • g₀, r⟩`. -/
@[expose] noncomputable def fullSignWord (P : PairingGroupFamily) (n : ℕ)
    (sk : FullSecretKeyWord P) (m : ℕ) : ProbComp FullSigWord := do
  let t ← P.G₀.sampleNonzeroExp n sk.desc
  let q := P.G₀.order sk.desc
  let xm := (sk.xNat + m) % q
  let yInv := BinaryGcd.modInv (sk.yNat % q) q
  let r := ((t + (q - xm)) * yInv) % q
  let tInv := BinaryGcd.modInv (t % q) q
  let σWord := P.G₀.smul (sk.desc, (tInv * sk.γNat) % q,
    P.G₀.encode sk.desc (P.G₀.generator sk.desc))
  return ⟨σWord, r⟩

/-- `fullSignWord` is uniformly strict PPT in `(n, sk, m)`. -/
theorem isPPTOn_fullSignWord (P : PairingGroupFamily) :
    IsPPTOn (encProd encUnary (encProd (encFullSecretKeyWord P) encNat)) encFullSigWord
      (fun input => fullSignWord P input.1 input.2.1 input.2.2) := by
  realize_ppt [fullSignWord]

/-- Deterministic word-level Full Boneh-Boyen verification algorithm: checks `s.salt < q`,
canonical `G₀` membership of `s.sigWord` and `pk.g₀Word`, non-identity
`pk.g₀Word ≠ P.G₀.encode pk.desc 0`, canonical `G₁` subgroup membership of `pk.uWord` and
`pk.vWord`, non-identity `pk.vWord ≠ P.G₁.encode pk.desc 0`, and
`e(σ, u + m • g₁ + s.salt • v) = e(g₀', g₁)`. -/
@[expose] def fullVerifyWord (P : BiDecodablePairingGroupFamily)
    (pk : FullPublicKeyWord P.toPairingGroupFamily) (m : ℕ) (s : FullSigWord) : Bool :=
  decide (s.salt < P.G₀.order pk.desc) &&
    P.isElem₀ (pk.desc, s.sigWord) && P.isElem₀ (pk.desc, pk.g₀Word) &&
    (pk.g₀Word != P.G₀.encode pk.desc 0) &&
    P.isElem₁ (pk.desc, pk.uWord) && P.isElem₁ (pk.desc, pk.vWord) &&
    (pk.vWord != P.G₁.encode pk.desc 0) &&
    (P.pairEncoded (pk.desc, s.sigWord,
      P.G₁.add (pk.desc,
        P.G₁.add (pk.desc, pk.uWord,
          P.G₁.smul (pk.desc, m, P.G₁.encode pk.desc (P.G₁.generator pk.desc))),
        P.G₁.smul (pk.desc, s.salt, pk.vWord))) ==
      P.pairEncoded (pk.desc, pk.g₀Word, P.G₁.encode pk.desc (P.G₁.generator pk.desc)))

/-- `fullVerifyWord` is computable in plain polynomial time. -/
theorem computableInPolyTime_fullVerifyWord (P : BiDecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : (FullPublicKeyWord P.toPairingGroupFamily × ℕ) × FullSigWord =>
        fullVerifyWord P p.1.1 p.1.2 p.2)
      (encProd (encProd (encFullPublicKeyWord P.toPairingGroupFamily) encNat) encFullSigWord)
      encBool := by
  have _ := P.computableInPolyTime_pairEncoded
  realize_ppt [fullVerifyWord]

/-- For prime `q` and `(a : ZMod q) ≠ 0`, `BinaryGcd.modInv (a % q) q` casts to `(a : ZMod q)⁻¹`
in `ZMod q`. -/
theorem modInv_mod_eq_inv {q a : ℕ} (hq : q.Prime) (ha : (a : ZMod q) ≠ 0) :
    (BinaryGcd.modInv (a % q) q : ZMod q) = (a : ZMod q)⁻¹ := by
  have ha0 : a % q ≠ 0 := fun h0 =>
    ha ((ZMod.natCast_eq_zero_iff a q).mpr (Nat.dvd_of_mod_eq_zero h0))
  rw [BinaryGcd.natCast_modInv_eq_inv_of_prime hq (Nat.pos_of_ne_zero ha0) (Nat.mod_lt a hq.pos),
    ZMod.natCast_mod]

private theorem fullSignWordBody_eq_encode (P : PairingGroupFamily) (sk : FullSecretKeyWord P)
    (hy : (sk.yNat : ZMod (P.G₀.order sk.desc)) ≠ 0) (m t : ℕ)
    (ht : (t : ZMod (P.G₀.order sk.desc)) ≠ 0) :
    let q := P.G₀.order sk.desc
    let r : ZMod q := ((t : ZMod q) - ((sk.xNat : ZMod q) + (m : ZMod q))) * (sk.yNat : ZMod q)⁻¹
    (⟨P.G₀.smul (sk.desc, (BinaryGcd.modInv (t % q) q * sk.γNat) % q,
        P.G₀.encode sk.desc (P.G₀.generator sk.desc)),
      ((t + (q - (sk.xNat + m) % q)) * BinaryGcd.modInv (sk.yNat % q) q) % q⟩ : FullSigWord) =
      ⟨P.G₀.encode sk.desc
        ((fullSignVal ((sk.γNat : ZMod q) • P.G₀.generator sk.desc)
          (sk.xNat : ZMod q) (sk.yNat : ZMod q) (m : ZMod q) r).sig),
        r.val⟩ := by
  let q := P.G₀.order sk.desc
  have hq : q.Prime := P.G₀.prime_order sk.desc
  have hyInv := modInv_mod_eq_inv hq hy
  have htInv := modInv_mod_eq_inv hq ht
  have hrCast : ((((t + (q - (sk.xNat + m) % q)) * BinaryGcd.modInv (sk.yNat % q) q) % q : ℕ) :
      ZMod q) =
      ((t : ZMod q) - ((sk.xNat : ZMod q) + (m : ZMod q))) * (sk.yNat : ZMod q)⁻¹ := by
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_sub_mod_eq_neg,
      Nat.cast_add, hyInv, sub_eq_add_neg]
  have hden : (sk.xNat : ZMod q) + (m : ZMod q) +
      (sk.yNat : ZMod q) * (((t : ZMod q) - ((sk.xNat : ZMod q) + (m : ZMod q))) *
        (sk.yNat : ZMod q)⁻¹) = (t : ZMod q) := by
    field_simp [hy]
    ring
  dsimp only [fullSignVal]
  congr 1
  · rw [P.G₀.smul_encode, ZMod.natCast_mod, Nat.cast_mul, htInv, hden, smul_smul]
  · rw [← hrCast, ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos)]

/-- **Unconditional completeness of word-level Full Boneh-Boyen**: every signature emitted by
`fullSignWord` under a supported key pair from `fullKeyGenWord` passes `fullVerifyWord`. -/
theorem fullVerifyWord_fullSignWord (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {pk : FullPublicKeyWord P.toPairingGroupFamily}
    {sk : FullSecretKeyWord P.toPairingGroupFamily}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (fullKeyGenWord P.toPairingGroupFamily n d)).support)
    (m : ℕ) {s : FullSigWord}
    (hs : s ∈ (ProbComp.eval (fullSignWord P.toPairingGroupFamily n sk m)).support) :
    fullVerifyWord P pk m s = true := by
  supp_cases hkeys [fullKeyGenWord] with ⟨γ, hγ, x, -, y, hy, rfl, rfl⟩
  supp_cases hs [fullSignWord] with ⟨t, ht, rfl⟩
  have hγ0 : (γ : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hγ
  have hy0 : (y : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hy
  have ht0 : (t : ZMod (P.G₀.order d)) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
  have heq := fullSignWordBody_eq_encode P.toPairingGroupFamily ⟨d, γ, x, y⟩ hy0 m t ht0
  dsimp only at heq ⊢
  rw [heq]
  set r : ZMod (P.G₀.order d) :=
    ((t : ZMod (P.G₀.order d)) - ((x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)))) *
      (y : ZMod (P.G₀.order d))⁻¹
  have hden : (x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)) +
      (y : ZMod (P.G₀.order d)) * r ≠ 0 := by
    have hcalc : (x : ZMod (P.G₀.order d)) + (m : ZMod (P.G₀.order d)) +
        (y : ZMod (P.G₀.order d)) * r = (t : ZMod (P.G₀.order d)) := by
      dsimp only [r]
      field_simp [hy0]
      ring
    rwa [hcalc]
  simp only [fullVerifyWord, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
    P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.add_encode, P.pairEncoded_encode,
    ZMod.natCast_zmod_val, (P.GT.encode_injective d).eq_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨ZMod.val_lt r, P.toDecodableG₀.isElem_encode d _⟩,
    P.toDecodableG₀.isElem_encode d _⟩,
    fun h => hγ0 (P.G₀.smul_generator_injective d (by simpa using P.G₀.encode_injective d h))⟩,
    P.G₁Dec.isElem_encode d _⟩, P.G₁Dec.isElem_encode d _⟩,
    fun h => hy0 (P.G₁.toFamily.smul_generator_injective d
      (by simpa using P.G₁.encode_injective d h))⟩,
    fullVerify_fullSignVal (P.pair d)
      ((γ : ZMod (P.G₀.order d)) • P.G₀.generator d) (P.G₁.generator d) hden⟩

/-- **Sound decoding of `fullVerifyWord`**: whenever `fullVerifyWord` accepts a signature `s`
against a canonically encoded public key `pkT`, the salt is canonical (`s.salt < q`), `s.sigWord`
is a canonical `G₀` word, and the decoded signature passes typed `fullVerify`. -/
private theorem fullVerifyWord_implies_fullVerify (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pkT : FullPublicKey P.toPairingGroupFamily d) (m : ℕ) (s : FullSigWord)
    (hver : fullVerifyWord P
      ⟨d, P.G₀.encode d pkT.g₀', P.G₁.encode d pkT.u, P.G₁.encode d pkT.v⟩ m s = true) :
    s.salt < P.G₀.order d ∧ P.isElem₀ (d, s.sigWord) = true ∧
      fullVerify (P.pair d) pkT.g₀' (P.G₁.generator d) pkT.u pkT.v (m : ZMod (P.G₀.order d))
        ⟨(P.decode₀ d s.sigWord).getD 0, (s.salt : ZMod (P.G₀.order d))⟩ := by
  simp only [fullVerifyWord, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hver
  obtain ⟨⟨⟨⟨⟨⟨⟨hsaltLt, hσElem⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hpair⟩ := hver
  obtain ⟨σ0, hdec0, hσEq0⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem (d := d) hσElem
  let σ : P.G₀.Carrier d := σ0
  have hdec : P.decode₀ d s.sigWord = some σ := hdec0
  have hσEq : P.G₀.encode d σ = s.sigWord := hσEq0
  have hdecEq : (P.decode₀ d s.sigWord).getD 0 = σ := by rw [hdec]; rfl
  refine ⟨hsaltLt, hσElem, ?_⟩
  rw [hdecEq]
  change P.pair d σ (pkT.u + (m : ZMod (P.G₀.order d)) • P.G₁.generator d +
    (s.salt : ZMod (P.G₀.order d)) • pkT.v) = P.pair d pkT.g₀' (P.G₁.generator d)
  rw [← hσEq, P.G₁.smul_encode, P.G₁.add_encode, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hpair
  exact hpair

/-! ### Adaptive word-level `sEUF-CMA` and `EUF-CMA` games -/

/-- An adaptive word-level Full Boneh–Boyen forger receives `(n, pk)`, queries a signing oracle on
binary-encoded natural-number messages (`ofBits request.2`) receiving `encFullSigWord` replies, and
outputs a candidate forgery `(m*, s*)`. -/
abbrev FullForger (P : PairingGroupFamily) :=
  ℕ → FullPublicKeyWord P → FunctionOracleComp Unit (ℕ × FullSigWord)

/-- Uniform strict oracle-PPT predicate on adaptive Full Boneh–Boyen forgers. -/
@[expose] def FullForger.IsPPT {P : PairingGroupFamily} (A : FullForger P) : Prop :=
  IsOraclePPTOn (encProd encUnary (encFullPublicKeyWord P)) (encProd encNat encFullSigWord)
    (fun input => A input.1 input.2)

/-- Stateful word-level signing oracle for `fullSignWord`, logging `(ofBits req.2, sig)` in
order. -/
@[expose] noncomputable def fullSignWordOracle (P : PairingGroupFamily) (n : ℕ)
    (sk : FullSecretKeyWord P) (request : Unit × List Bool) :
    StateT (List (ℕ × FullSigWord)) ProbComp (List Bool) := fun log => do
  let m := ofBits request.2
  let sig ← fullSignWord P n sk m
  return (encFullSigWord sig, log ++ [(m, sig)])

/-- Fixed-descriptor adaptive **strong** existential unforgeability game (`fullSufCmaWordGameAt`):
generate `(pk, sk) ← fullKeyGenWord`, run `A` against `fullSignWordOracle`, and accept when
`(m*, s*)` passes `fullVerifyWord` and `((m* : ZMod q), s*)` was never logged. -/
@[expose] noncomputable def fullSufCmaWordGameAt (P : BiDecodablePairingGroupFamily)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) : Game := do
  let (pk, sk) ← ProbComp.eval (fullKeyGenWord P.toPairingGroupFamily n d)
  let ((mStar, sStar), log) ←
    ProbComp.eval (((A n pk).runState (fullSignWordOracle P.toPairingGroupFamily n sk)).run [])
  return decide (fullVerifyWord P pk mStar sStar = true ∧
    ∀ p ∈ log, (p.1 : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d)) ∨ p.2 ≠ sStar)

/-- Adaptive **strong** existential unforgeability game (`fullSufCmaWordGame`): draw `d ← setup n`
and run `fullSufCmaWordGameAt P A n d`. -/
@[expose] noncomputable def fullSufCmaWordGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  fullSufCmaWordGameAt P A n d

/-- Adaptive **existential** unforgeability game (`fullEufCmaWordGame`): as `fullSufCmaWordGame`,
requiring `(m* : ZMod q)` never to have been queried. -/
@[expose] noncomputable def fullEufCmaWordGame (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d ← setup n
  let (pk, sk) ← ProbComp.eval (fullKeyGenWord P.toPairingGroupFamily n d)
  let ((mStar, sStar), log) ←
    ProbComp.eval (((A n pk).runState (fullSignWordOracle P.toPairingGroupFamily n sk)).run [])
  return decide (fullVerifyWord P pk mStar sStar = true ∧
    ∀ p ∈ log, (p.1 : ZMod (P.G₀.order d)) ≠ (mStar : ZMod (P.G₀.order d)))

/-- Adaptive strong existential unforgeability (`FullSUFCMA`) for word-level Full Boneh-Boyen
signatures: every uniform strict oracle-PPT forger wins `fullSufCmaWordGame` with negligible
probability. -/
@[expose] def FullSUFCMA (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : FullForger P.toPairingGroupFamily, A.IsPPT →
    Negligible fun n => Game.succProbability (fullSufCmaWordGame P setup A n)

/-- Adaptive existential unforgeability (`FullEUFCMA`) for word-level Full Boneh-Boyen signatures:
every uniform strict oracle-PPT forger wins `fullEufCmaWordGame` with negligible probability. -/
@[expose] def FullEUFCMA (P : BiDecodablePairingGroupFamily) (setup : ℕ → PMF P.G₀.Desc) : Prop :=
  ∀ A : FullForger P.toPairingGroupFamily, A.IsPPT →
    Negligible fun n => Game.succProbability (fullEufCmaWordGame P setup A n)

/-- Every `EUF-CMA` forgery is also an `sEUF-CMA` forgery. -/
theorem succProbability_fullEufCmaWordGame_le_sufCma (P : BiDecodablePairingGroupFamily)
    (setup : ℕ → PMF P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) (n : ℕ) :
    Game.succProbability (fullEufCmaWordGame P setup A n) ≤
      Game.succProbability (fullSufCmaWordGame P setup A n) := by
  refine Game.succProbability_mono ?_
  unfold fullEufCmaWordGame fullSufCmaWordGame fullSufCmaWordGameAt
  simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ true fun d _ =>
    PMF.bind_apply_mono_on_support _ true fun ⟨pk, sk⟩ _ =>
      PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sStar⟩, log⟩ _ => ?_
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, fun p hp => Or.inl (h1.2 p hp)⟩ h2
  · exact zero_le
  · exact le_rfl

/-! ### Fair-coin sampling laws and word-to-typed game bridge -/

/-- Lift a natural number to `(ZMod q)ˣ`, sending nonzero residues to themselves and `0` to `1`. -/
@[expose] noncomputable def natToUnit (q : ℕ) [Fact q.Prime] (r : ℕ) : (ZMod q)ˣ :=
  if h : (r : ZMod q) = 0 then 1 else Units.mk0 (r : ZMod q) h

/-- Casting `natToUnit q r` back to `ZMod q` recovers `(r : ZMod q)` whenever `(r : ZMod q) ≠ 0`.
-/
theorem natToUnit_val_of_ne_zero {q : ℕ} [Fact q.Prime] {r : ℕ} (hr : (r : ZMod q) ≠ 0) :
    (natToUnit q r : ZMod q) = (r : ZMod q) := by
  simp [natToUnit, hr]

/-- Fair-coin sampled unit distribution on `(ZMod (P.G₀.order d))ˣ`. -/
@[expose] noncomputable def sampleUnitsLaw (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    PMF (ZMod (P.G₀.order d))ˣ :=
  (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map (natToUnit (P.G₀.order d))

/-- Fair-coin sampled scalar distribution on `ZMod (P.G₀.order d)`. -/
@[expose] noncomputable def sampleExpLaw (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    PMF (ZMod (P.G₀.order d)) :=
  (ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d))

/-- `sampleUnitsLaw P n d` is within statistical distance `1 / 2 ^ n` of uniform `(ZMod q)ˣ`. -/
theorem closeTo_uniform_sampleUnitsLaw (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    CloseTo (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ) (sampleUnitsLaw P n d)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have hbase := (P.G₀.closeTo_sampleNonzeroExp_units n d).symm
  let lift : ZMod q → (ZMod q)ˣ := fun z => if h : z = 0 then 1 else Units.mk0 z h
  have hmap := hbase.map lift
  have hlhs : ((PMF.uniformOfFintype (ZMod q)ˣ).map Units.val).map lift =
      PMF.uniformOfFintype (ZMod q)ˣ := by
    rw [PMF.map_comp]
    refine (congrArg (fun f => PMF.map f _) (funext fun u => ?_)).trans (PMF.map_id _)
    simp [lift, u.ne_zero]
  have hrhs : ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map
      (Nat.cast : ℕ → ZMod q)).map lift = sampleUnitsLaw P n d := by
    rw [PMF.map_comp]
    rfl
  rwa [hlhs, hrhs] at hmap

/-- **Statistical closeness of word-level signing**: `fullSignWord` is within `1 / 2 ^ n`
statistical distance of the encoded ideal signing distribution `fullSignProb`. -/
private theorem closeTo_fullSignWord_fullSignProb (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (y : (ZMod (P.G₀.order d))ˣ) (m : ℕ) :
    let q := P.G₀.order d
    let sk : FullSecretKeyWord P := ⟨d, (γ : ZMod q).val, x.val, (y : ZMod q).val⟩
    let encodeSig : FullSig (P.G₀.Carrier d) q → FullSigWord :=
      fun s => ⟨P.G₀.encode d s.sig, s.salt.val⟩
    CloseTo (ProbComp.eval (fullSignWord P n sk m))
      ((ProbComp.eval (fullSignProb ((γ : ZMod q) • P.G₀.generator d) x (y : ZMod q)
        (m : ZMod q) y.ne_zero)).map encodeSig)
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  let sk : FullSecretKeyWord P := ⟨d, (γ : ZMod q).val, x.val, (y : ZMod q).val⟩
  let encodeSig : FullSig (P.G₀.Carrier d) q → FullSigWord :=
    fun s => ⟨P.G₀.encode d s.sig, s.salt.val⟩
  let saltEquiv : (ZMod q)ˣ ≃ ValidSalt x (y : ZMod q) (m : ZMod q) :=
    { toFun := fun t => ⟨((t : ZMod q) - (x + (m : ZMod q))) * (y : ZMod q)⁻¹, by
        have hcalc : x + (m : ZMod q) +
            (y : ZMod q) * (((t : ZMod q) - (x + (m : ZMod q))) * (y : ZMod q)⁻¹) =
            (t : ZMod q) := by field_simp [y.ne_zero]; ring
        rw [hcalc]
        exact t.ne_zero⟩
      invFun := fun r => Units.mk0 (x + (m : ZMod q) + (y : ZMod q) * r.val) r.property
      left_inv := fun t => Units.ext (by simp only [Units.val_mk0]; field_simp [y.ne_zero]; ring)
      right_inv := fun r =>
        Subtype.ext (by simp only [Units.val_mk0]; field_simp [y.ne_zero]; ring) }
  let toWord : (ZMod q)ˣ → FullSigWord := fun t =>
    encodeSig (fullSignVal ((γ : ZMod q) • P.G₀.generator d) x (y : ZMod q) (m : ZMod q)
      (saltEquiv t).val)
  have hword : ProbComp.eval (fullSignWord P n sk m) = (sampleUnitsLaw P n d).map toWord := by
    rw [sampleUnitsLaw, PMF.map_comp, ← PMF.bind_pure_comp]
    simp only [fullSignWord, ProbComp.eval_bind, ProbComp.eval_pure]
    refine PMF.bind_congr_on_support _ _ _ fun t ht => ?_
    have ht0 : (t : ZMod q) ≠ 0 := P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht
    have hyCast : ((sk.yNat : ℕ) : ZMod q) = (y : ZMod q) := ZMod.natCast_zmod_val _
    have hxCast : ((sk.xNat : ℕ) : ZMod q) = x := ZMod.natCast_zmod_val _
    have hγCast : ((sk.γNat : ℕ) : ZMod q) = (γ : ZMod q) := ZMod.natCast_zmod_val _
    have heq := fullSignWordBody_eq_encode P sk (hyCast.symm ▸ y.ne_zero) m t ht0
    dsimp only at heq ⊢
    rw [heq]
    dsimp only [sk, Function.comp_apply, toWord, encodeSig, saltEquiv, Equiv.coe_fn_mk, fullSignVal]
    rw [hyCast, hxCast, hγCast, natToUnit_val_of_ne_zero ht0]
  have hprob : (ProbComp.eval (fullSignProb ((γ : ZMod q) • P.G₀.generator d) x (y : ZMod q)
      (m : ZMod q) y.ne_zero)).map encodeSig =
      (PMF.uniformOfFintype (ZMod q)ˣ).map toWord := by
    have : Nonempty (ValidSalt x (y : ZMod q) (m : ZMod q)) := nonempty_validSalt y.ne_zero
    simp only [fullSignProb, ProbComp.eval_uniform, pmf_norm]
    symm
    relabel_uniform saltEquiv with t
  dsimp only
  rw [hword, hprob]
  exact ((closeTo_uniform_sampleUnitsLaw P n d).symm).map toWord

/-- View a word-level adaptive forger `A : FullForger P` as a typed `Signature.Forger` at `(n, d)`.
-/
@[expose] noncomputable def toTypedFullForger (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (A : FullForger P.toPairingGroupFamily) :
    Signature.Forger (FullPublicKey P.toPairingGroupFamily d) (ZMod (P.G₀.order d))
      (FullSig (P.G₀.Carrier d) (P.G₀.order d)) := fun pk =>
  let pkWord : FullPublicKeyWord P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩
  (fun p : ℕ × FullSigWord =>
    ((p.1 : ZMod (P.G₀.order d)),
      ⟨(P.decode₀ d p.2.sigWord).getD 0, (p.2.salt : ZMod (P.G₀.order d))⟩)) <$>
    OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => ProbOracleComp.sample (ProbComp.unifFin k))
        (fun req : Unit × List Bool =>
          (fun s : FullSig (P.G₀.Carrier d) (P.G₀.order d) =>
            encFullSigWord ⟨P.G₀.encode d s.sig, s.salt.val⟩) <$>
            ProbOracleComp.query (ofBits req.2 : ZMod (P.G₀.order d))))
      (A n pkWord)

/-- `toTypedFullForger` preserves query bounds on canonical public keys. -/
theorem isQueryBounded_toTypedFullForger (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) {A : FullForger P.toPairingGroupFamily} {qₛ : ℕ}
    (hA : ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded qₛ)
    (pk : FullPublicKey P.toPairingGroupFamily d) :
    (toTypedFullForger P n d A pk).IsQueryBounded qₛ := by
  unfold toTypedFullForger
  dsimp only [ProbOracleComp.IsQueryBounded]
  rw [OracleComp.isCostBounded_map_iff]
  refine (hA pk).interpret fun q => ?_
  cases q with
  | inl k => exact ProbOracleComp.isCostBounded_sample _ _
  | inr req =>
    rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (Sum.inr (ofBits req.2 : ZMod (P.G₀.order d)))

private noncomputable def fullSufCmaRunAt (P : BiDecodablePairingGroupFamily)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (y : (ZMod (P.G₀.order d))ˣ) : Game :=
  let q := P.G₀.order d
  let pk : FullPublicKeyWord P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d ((γ : ZMod q) • P.G₀.generator d),
      P.G₁.encode d (x • P.G₁.generator d),
      P.G₁.encode d ((y : ZMod q) • P.G₁.generator d)⟩
  let sk : FullSecretKeyWord P.toPairingGroupFamily :=
    ⟨d, (γ : ZMod q).val, x.val, (y : ZMod q).val⟩
  (ProbComp.eval (((A n pk).runState
      (fullSignWordOracle P.toPairingGroupFamily n sk)).run [])).bind
    fun ⟨⟨mStar, sStar⟩, log⟩ =>
      PMF.pure (decide (fullVerifyWord P pk mStar sStar = true ∧
        ∀ p ∈ log, (p.1 : ZMod q) ≠ (mStar : ZMod q) ∨ p.2 ≠ sStar))

private theorem closeTo_fullSufCmaWordGameAt_idealKey (P : BiDecodablePairingGroupFamily)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    let q := P.G₀.order d
    CloseTo (fullSufCmaWordGameAt P A n d)
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun γ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun x =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun y => fullSufCmaRunAt P A n d γ x y)
      ((3 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  have : Fact q.Prime := ⟨P.G₀.prime_order d⟩
  have hrew :
      fullSufCmaWordGameAt P A n d =
      (sampleUnitsLaw P.toPairingGroupFamily n d).bind fun γ =>
        (sampleExpLaw P.toPairingGroupFamily n d).bind fun x =>
          (sampleUnitsLaw P.toPairingGroupFamily n d).bind fun y =>
            fullSufCmaRunAt P A n d γ x y := by
    simp only [fullSufCmaWordGameAt, fullKeyGenWord, sampleUnitsLaw, sampleExpLaw, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun γNat hγ =>
      PMF.bind_congr_on_support _ _ _ fun xNat hx =>
        PMF.bind_congr_on_support _ _ _ fun yNat hy => ?_
    have hγVal := natToUnit_val_of_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hγ)
    have hyVal := natToUnit_val_of_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d hy)
    dsimp only [fullSufCmaRunAt]
    rw [hγVal, hyVal,
      ZMod.val_natCast_of_lt (P.G₀.mem_support_sampleNonzeroExp n d hγ).2,
      ZMod.val_natCast_of_lt (P.G₀.lt_order_of_mem_support_sampleExp hx),
      ZMod.val_natCast_of_lt (P.G₀.mem_support_sampleNonzeroExp n d hy).2,
      P.G₀.smul_encode, P.G₁.smul_encode, P.G₁.smul_encode]
  dsimp only
  rw [hrew]
  have h1 := (closeTo_uniform_sampleUnitsLaw P.toPairingGroupFamily n d).symm
  have h2 := (P.G₀.closeTo_uniform_sampleExp n d).symm
  refine (h1.bind fun γ _ => h2.bind fun x _ =>
      h1.bind_left fun y => fullSufCmaRunAt P A n d γ x y).mono ?_
  rw [← ENNReal.coe_add, ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.mpr (by rw [← add_div, ← add_div]; norm_num)

private theorem fullSufCmaRunAt_le_typedAt (P : BiDecodablePairingGroupFamily)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (qₛ : ℕ)
    (γ : (ZMod (P.G₀.order d))ˣ) (x : ZMod (P.G₀.order d)) (y : (ZMod (P.G₀.order d))ˣ)
    (hA : (A n ⟨d, P.G₀.encode d ((γ : ZMod (P.G₀.order d)) • P.G₀.generator d),
      P.G₁.encode d (x • P.G₁.generator d),
      P.G₁.encode d ((y : ZMod (P.G₀.order d)) • P.G₁.generator d)⟩).IsQueryBounded qₛ) :
    let q := P.G₀.order d
    let pkT : FullPublicKey P.toPairingGroupFamily d :=
      ⟨(γ : ZMod q) • P.G₀.generator d, x • P.G₁.generator d, (y : ZMod q) • P.G₁.generator d⟩
    fullSufCmaRunAt P A n d γ x y true ≤
      ((ProbComp.eval ((toTypedFullForger P.toDecodablePairingGroupFamily n d A pkT).runLog
        fun m => fullSignProb pkT.g₀' x (y : ZMod q) m y.ne_zero)).bind
        fun ⟨out, log⟩ =>
          letI := Classical.propDecidable
          PMF.pure (decide (fullVerify (P.pair d) pkT.g₀' (P.G₁.generator d) pkT.u pkT.v
            out.1 out.2 ∧ out ∉ log))) true +
      (qₛ : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let q := P.G₀.order d
  set pkT : FullPublicKey P.toPairingGroupFamily d :=
    ⟨(γ : ZMod q) • P.G₀.generator d, x • P.G₁.generator d, (y : ZMod q) • P.G₁.generator d⟩
  set pkW : FullPublicKeyWord P.toPairingGroupFamily :=
    ⟨d, P.G₀.encode d pkT.g₀', P.G₁.encode d pkT.u, P.G₁.encode d pkT.v⟩
  let idealOracle (req : Unit × List Bool) (log : List (ℕ × FullSigWord)) :=
    ((ProbComp.eval (fullSignProb pkT.g₀' x (y : ZMod q) (ofBits req.2 : ZMod q) y.ne_zero)).map
      fun s => ⟨P.G₀.encode d s.sig, s.salt.val⟩).map
        fun sig => (encFullSigWord sig, log ++ [(ofBits req.2, sig)])
  refine (show fullSufCmaRunAt P A n d γ x y true ≤ _ from by
    simpa only [fullSufCmaRunAt, ProbOracleComp.eval_runState, PMF.toOuterMeasure_apply_singleton,
      PMF.map, Function.comp_def] using
      ((ProbOracleComp.closeTo_runWith_of_isQueryBounded
        (o₁ := fun req log => ProbComp.eval (fullSignWordOracle P.toPairingGroupFamily n
          ⟨d, (γ : ZMod q).val, x.val, (y : ZMod q).val⟩ req log)) (o₂ := idealOracle)
        (fun req log => by
          simpa [fullSignWordOracle, idealOracle] using
            (closeTo_fullSignWord_fullSignProb P.toPairingGroupFamily n d γ x y (ofBits req.2)).map
              fun sig => (encFullSigWord sig, log ++ [(ofBits req.2, sig)])) hA []).map fun z =>
        decide (fullVerifyWord P pkW z.1.1 z.1.2 = true ∧
          ∀ p ∈ z.2, (p.1 : ZMod q) ≠ (z.1.1 : ZMod q) ∨ p.2 ≠ z.1.2)) {true}).trans
    (add_le_add ?_ le_rfl)
  let decodeEntry (p : ℕ × FullSigWord) : ZMod q × FullSig (P.G₀.Carrier d) q :=
    ((p.1 : ZMod q), ⟨(P.decode₀ d p.2.sigWord).getD 0, (p.2.salt : ZMod q)⟩)
  rw [← show (ProbOracleComp.runWith idealOracle (A n pkW) []).map
        (fun z => (decodeEntry z.1, z.2.map decodeEntry)) =
      ProbComp.eval ((toTypedFullForger P.toDecodablePairingGroupFamily n d A pkT).runLog
        fun m => fullSignProb pkT.g₀' x (y : ZMod q) m y.ne_zero) from by
    rw [toTypedFullForger, ProbOracleComp.runLog, ProbOracleComp.eval_runState,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_interpret_sumHandler]
    refine (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map (Prod.map decodeEntry id))
      (ProbOracleComp.runWith_map_state idealOracle _ (List.map decodeEntry) (fun req log => by
        simp only [idealOracle, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, pmf_norm,
          List.map_append, List.map_singleton, decodeEntry, P.decode₀_encode, Option.getD_some,
          ZMod.natCast_zmod_val]
        rfl) (A n pkW) [])), PMF.bind_map]
  have hlogValid := ProbOracleComp.runWith_invariant idealOracle
    (fun log => ∀ p ∈ log, p.2.salt < q ∧ P.isElem₀ (d, p.2.sigWord) = true)
    (fun req log hinv a log' hm => by
      simp only [idealOracle, pmf_norm, PMF.mem_support_map_iff, Prod.mk.injEq] at hm
      obtain ⟨sigT, -, rfl, rfl⟩ := hm
      exact fun p hp => (List.mem_append.mp hp).elim (hinv p) fun h2 =>
        List.mem_singleton.mp h2 ▸ ⟨ZMod.val_lt sigT.salt, P.toDecodableG₀.isElem_encode d _⟩)
    (A n pkW) [] (by simp)
  refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, ⟨sw, ss⟩⟩, log⟩ hz => ?_
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, Function.comp_def]
  split_ifs with hW hT <;> try first | exact le_rfl | exact zero_le
  obtain ⟨hsaltLt, hσElem, hverT⟩ := fullVerifyWord_implies_fullVerify P d pkT mStar ⟨sw, ss⟩ hW.1
  have he (w) (hw : P.toDecodableG₀.isElem (d, w) = true) :
      P.G₀.encode d ((P.decode₀ d w).getD 0) = w :=
    (P.toDecodableG₀.encode_decode_getD d w (0 : P.G₀.Carrier d)).trans (by simp [hw])
  exact absurd ⟨hverT, fun hmem => (List.mem_map.mp hmem).elim fun ⟨pm, ⟨pw, ps⟩⟩ ⟨hpLog, hpEq⟩ =>
    (hW.2 _ hpLog).elim (fun h => h (congrArg Prod.fst hpEq)) fun hneS =>
      hneS (congrArg₂ FullSigWord.mk
        (by simpa only [Function.comp_apply, decodeEntry, he pw (hlogValid _ _ hz _ hpLog).2,
          he sw hσElem] using congrArg (P.G₀.encode d ∘ FullSig.sig ∘ Prod.snd) hpEq)
        (by simpa only [Function.comp_apply, decodeEntry,
          ZMod.val_natCast_of_lt (hlogValid _ _ hz _ hpLog).1, ZMod.val_natCast_of_lt hsaltLt]
          using congrArg (ZMod.val ∘ FullSig.salt ∘ Prod.snd) hpEq))⟩ hT

/-- **Word-to-typed adaptive `sEUF-CMA` game bridge** at a fixed descriptor `d`: the word-level
experiment's winning probability is at most `fullSufCmaGame P d (toTypedFullForger P n d A)` plus
`(qₛ + 3) / 2 ^ n` from fair-coin key and signing-salt sampling. -/
theorem succProbability_fullSufCmaWordGameAt_le_typed (P : BiDecodablePairingGroupFamily)
    (A : FullForger P.toPairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) (qₛ : ℕ)
    (hA : ∀ pk : FullPublicKey P.toPairingGroupFamily d,
      (A n ⟨d, P.G₀.encode d pk.g₀', P.G₁.encode d pk.u, P.G₁.encode d pk.v⟩).IsQueryBounded qₛ) :
    fullSufCmaWordGameAt P A n d true ≤
      (fullSufCmaGame P.toPairingGroupFamily d
          (toTypedFullForger P.toDecodablePairingGroupFamily n d A)) true +
        ((((qₛ + 3 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hkey := (closeTo_fullSufCmaWordGameAt_idealKey P A n d) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hkey
  refine hkey.trans ?_
  rw [fullSufCmaGame_eq]
  have hinner :
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun y =>
            fullSufCmaRunAt P A n d γ x y) true ≤
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun γ =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun y =>
            let pkT : FullPublicKey P.toPairingGroupFamily d :=
              ⟨(γ : ZMod (P.G₀.order d)) • P.G₀.generator d, x • P.G₁.generator d,
                (y : ZMod (P.G₀.order d)) • P.G₁.generator d⟩
            (ProbComp.eval ((toTypedFullForger P.toDecodablePairingGroupFamily n d A pkT).runLog
              fun m => fullSignProb pkT.g₀' x (y : ZMod (P.G₀.order d)) m y.ne_zero)).bind
              fun ⟨out, log⟩ =>
                letI := Classical.propDecidable
                PMF.pure (decide (fullVerify (P.pair d) pkT.g₀' (P.G₁.generator d) pkT.u pkT.v
                  out.1 out.2 ∧ out ∉ log))) true +
        (qₛ : ℝ≥0∞) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
    PMF.bind_apply_le_add_const_on_support _ true fun γ _ =>
      PMF.bind_apply_le_add_const_on_support _ true fun x _ =>
        PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
          fullSufCmaRunAt_le_typedAt P A n d qₛ γ x y (hA ⟨_, _, _⟩)
  refine (add_le_add hinner le_rfl).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.mpr (by rw [mul_one_div, ← add_div]; push_cast; rfl)

end Cslib.Crypto.BonehBoyenSig
