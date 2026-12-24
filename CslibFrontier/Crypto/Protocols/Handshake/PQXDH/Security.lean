/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.Basic
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Signal PQXDH Hybrid Security Reductions and Missing-Check Counterexamples

Fixed-parameter algebraic security formalization of Signal **PQXDH** over a `ZMod q`-module group
`G`, a post-quantum KEM (`Cslib.Crypto.KEM`), a digital signature scheme
(`Cslib.Crypto.Signature.Scheme`), an AEAD (`Cslib.Crypto.NonceCipher`), and an HKDF key combiner
`hkdfCombine : G → G → G → Option G → K_PQ → K` supporting both 3-DH (`useOPK = false`) and 4-DH
(`useOPK = true`) modes.

## Security guarantees proved

1. **Honest agreement (`pqxdh_honest_agreement`)**: under `pqKem.Correct`, `sig.Correct`, and
   `aead.Correct`, Alice and Bob agree on `(SK, AD, m₀)` in both 3-DH and 4-DH modes.
2. **Classical key-indistinguishability leg (`pqxdh_classical_keyInd_adv_le`)**: even when Bob's
   PQ secret key `skPQ`, both long-term identity private keys `(ikA, ikB)`, and the one-time
   prekey scalar `opkB` are exposed to the distinguisher, distinguishing real `SK` from uniform
   `$ᵗ K` reduces to DDH on `(ekA, spkB)` (`DH3`), Dual-PRF security of `hkdfCombine` keyed by
   `dh3`, and `(if useOPK then 10 else 8) * δ` exponent-sampling transfer.
3. **Post-quantum key-indistinguishability leg (`pqxdh_pq_keyInd_adv_le`)**: even when *all*
   classical Diffie–Hellman private scalars `(ikA, ekA, ikB, spkB, opkB)` are exposed to a
   quantum distinguisher, distinguishing real `SK` from uniform `$ᵗ K` reduces purely to
   `KEM.cpaExperiment` on `pqKem`, Dual-PRF security of `hkdfCombine` keyed by `ssPQ`, and
   exponent-sampling transfer (`8 * δ` without `OPK_B`, `10 * δ` with `OPK_B`).
4. **Best-of-both-worlds hybrid security (`pqxdh_hybrid_keyInd_adv_le`)**: for a passive hybrid
   distinguisher observing the full public prekey bundle and initial message, the distinguishing
   advantage is bounded by `min classicalBound pqBound` — secure whenever *either* the classical
   DH leg *or* the post-quantum KEM leg is secure.
5. **Active prekey-bundle authentication (`pqxdh_active_bundleAuth_adv_le`)**: any active server
   substituting `SPK_B' ≠ SPK_B` or `PQPK_B' ≠ PQPK_B` that passes Alice's signature check breaks
   `Signature.Scheme.eufCmaExperiment` (under domain separation and injectivity of `encodeSPKMsg`
   and `encodePQPKMsg`).

## Minimal defensive counterexamples

1. **Omitted SPK/PQPK signature check (`pqxdh_omitted_sigCheck_mitm_counterexample`)**: if Alice
   skips `pqxdhVerifyBundle`, an explicit active MITM attacker substituting its own
   `(spkM • g, pkM)` recovers Alice's exact `SK` whenever Bob's long-term identity scalar `ikB`
   is later compromised (or broken by a quantum adversary), achieving exact advantage
   `1 - (Fintype.card K)⁻¹` and destroying both Post-Quantum security and Forward Secrecy.
2. **Omitted `AD = Encode(IK_A) ∥ Encode(IK_B)` (`pqxdh_omitted_ad_misbinding_counterexample`)**:
   comparing `pqxdhInitiator`/`pqxdhResponder` on `S` vs `SConst := { S with encodeAD := fun _ _ =>
   ad₀ }` on an actual `PQXDHInitialMessage` re-attributed to `ikA₂ ≠ ikA₁` (under `spkB • (ikA₁ •
   g) = spkB • (ikA₂ • g)`, e.g. `spkB = 0` or low-order torsion): omitting `AD` causes
   `pqxdhResponder` to accept the misattributed message with plaintext `m₀`, whereas injective
   `encodeAD` with an AD-authenticating AEAD deterministically rejects (`= none`).

## Model scope

Reductions are concrete `ℝ≥0` bounds in the algebraic fixed-group model parameterized by a
fair-coin exponent sampler `sampleExp` (`CloseTo ($ᵗ ZMod q) sampleExp δ`); uniform
`(1^n, d)`-indexed strict-PPT and strict oracle-PPT efficiency certificates for every reduction
over `PrimeOrderGroupFamily` live in `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`.
This models single-session PQXDH initial key agreement (not multi-session Double Ratchet
continuation or key-server equivocation).

## References

* E. Kret and R. Schmidt, *The PQXDH Key Agreement Protocol*, Signal Specification, Revision 3
  (2023-05-24, last updated 2024-01-23), Sections 2.1-2.5 (pp. 3-7), Sections 3.1-3.4 (pp. 8-11),
  and Sections 4.1-4.13 (pp. 11-17; printed/PDF pagination coincides).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Sections 4.4,
  10.4, 13.1.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2.
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.PQXDH

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### 1. Algebraic PQXDH scheme, wire messages, and honest agreement -/

/-- Fixed-parameter algebraic Signal PQXDH protocol suite over a `ZMod q`-module group `G`,
post-quantum KEM `pqKem`, signature scheme `sig`, AEAD `aead`, and HKDF key combiner
`hkdfCombine`. -/
structure PQXDHScheme (G : Type) (q : ℕ)
    (PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type) where
  /-- Group generator `g`. -/
  g : G
  /-- Post-quantum KEM (`PQSPK_B` / `PQOPK_B`, e.g., ML-KEM-1024). -/
  pqKem : KEM PK_PQ SK_PQ CT_PQ K_PQ
  /-- Identity-key signature scheme signing `SPK_B` and `PQPK_B`. -/
  sig : Signature.Scheme PK_Sig SK_Sig Msg_Sig Sig
  /-- Initial-message AEAD cipher taking `(SK, plaintext, AD, nonce = 0)`. -/
  aead : NonceCipher K M AD CT ℕ
  /-- Associated-data encoder `AD = Encode(IK_A) ∥ Encode(IK_B)`. -/
  encodeAD : G → G → AD
  /-- Domain-separated signing message encoding for Bob's classical prekey `SPK_B`. -/
  encodeSPKMsg : G → Msg_Sig
  /-- Domain-separated signing message encoding for Bob's PQKEM prekey `PQPK_B`. -/
  encodePQPKMsg : PK_PQ → Msg_Sig
  /-- HKDF key combiner mapping `(DH1, DH2, DH3, DH4?, SS_PQ)` to `SK`. -/
  hkdfCombine : G → G → G → Option G → K_PQ → K

/-- Bob's published PQXDH prekey bundle. -/
structure PQXDHPrekeyBundle (G PK_PQ PK_Sig Sig : Type) where
  /-- Bob's classical identity public key `IK_B`. -/
  ikBPub : G
  /-- Bob's signature verification key bound to `IK_B`. -/
  ikBSigPub : PK_Sig
  /-- Bob's signed classical prekey `SPK_B`. -/
  spkBPub : G
  /-- Bob's signature on `SPK_B`. -/
  sigSPK : Sig
  /-- Optional classical one-time prekey `OPK_B`. -/
  opkBPub : Option G
  /-- Bob's signed post-quantum KEM public key (`PQSPK_B` or `PQOPK_B`). -/
  pqpkB : PK_PQ
  /-- Bob's signature on `PQPK_B`. -/
  sigPQPK : Sig

/-- Alice's initial PQXDH handshake message sent to Bob. -/
structure PQXDHInitialMessage (G CT_PQ CT : Type) where
  /-- Alice's classical identity public key `IK_A`. -/
  ikAPub : G
  /-- Alice's ephemeral public key `EK_A`. -/
  ekAPub : G
  /-- PQKEM encapsulation ciphertext `CT_PQ`. -/
  pqct : CT_PQ
  /-- Initial AEAD ciphertext encrypted under `(SK, AD, 0)`. -/
  initCiphertext : CT
  /-- Whether Bob's optional `OPK_B` was included in `SK`. -/
  usedOPK : Bool

/-- Completed PQXDH responder session output. -/
structure PQXDHSession (K AD M : Type) where
  /-- Derived shared secret key `SK`. -/
  sharedKey : K
  /-- Derived associated data `AD = Encode(IK_A) ∥ Encode(IK_B)`. -/
  associatedData : AD
  /-- Decrypted initial payload `m₀`. -/
  decryptedPayload : M

namespace PQXDHScheme

section Protocol

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [AddCommGroup G] [Module (ZMod q) G]
  (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)

/-- Verify both of Bob's prekey signatures (`sigSPK` on `SPK_B` and `sigPQPK` on `PQPK_B`). -/
@[expose] def pqxdhVerifyBundle (b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig) : Bool :=
  S.sig.verify b.ikBSigPub (S.encodeSPKMsg b.spkBPub) b.sigSPK &&
    S.sig.verify b.ikBSigPub (S.encodePQPKMsg b.pqpkB) b.sigPQPK

/-- Alice's probabilistic PQXDH initiation step: verifies Bob's bundle signatures, encapsulates
under `b.pqpkB`, computes `DH1..DH3 [∥ DH4]` and `SK = hkdfCombine ...`, forms
`AD = encodeAD IK_A IK_B`, and AEAD-encrypts `m₀`. -/
@[expose] def pqxdhInitiator (ikA ekA : ZMod q) (b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig)
    (m₀ : M) : ProbComp (Option (PQXDHInitialMessage G CT_PQ CT × K × AD)) := do
  if !S.pqxdhVerifyBundle b then
    return none
  let (pqct, ssPQ) ← S.pqKem.encaps b.pqpkB
  let ikAPub := ikA • S.g
  let ekAPub := ekA • S.g
  let dh1 := ikA • b.spkBPub
  let dh2 := ekA • b.ikBPub
  let dh3 := ekA • b.spkBPub
  let dh4 := b.opkBPub.map (ekA • ·)
  let sk := S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ
  let ad := S.encodeAD ikAPub b.ikBPub
  let ct := S.aead.encrypt sk m₀ ad 0
  return some (⟨ikAPub, ekAPub, pqct, ct, b.opkBPub.isSome⟩, sk, ad)

/-- Bob's deterministic PQXDH reception step: decapsulates `msg.pqct`, recomputes
`DH1..DH3 [∥ DH4]`, derives `SK` and `AD`, and AEAD-decrypts the initial ciphertext. -/
@[expose] def pqxdhResponder (ikB spkB : ZMod q) (opkB : Option (ZMod q)) (skPQ : SK_PQ)
    (msg : PQXDHInitialMessage G CT_PQ CT) : Option (PQXDHSession K AD M) := do
  let ssPQ ← S.pqKem.decaps skPQ msg.pqct
  let dh1 := spkB • msg.ikAPub
  let dh2 := ikB • msg.ekAPub
  let dh3 := spkB • msg.ekAPub
  let dh4 := opkB.map (· • msg.ekAPub)
  let sk := S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ
  let ad := S.encodeAD msg.ikAPub (ikB • S.g)
  let m₀ ← S.aead.decrypt sk msg.initCiphertext ad 0
  return ⟨sk, ad, m₀⟩

private theorem pqxdh_responder_of_initiator_support
    (hKEM : S.pqKem.Correct) (hSig : S.sig.Correct)
    (ikA₁ ikA₂ ekA ikB spkB : ZMod q) (opkB : Option (ZMod q)) (m₀ : M)
    (hColl : spkB • (ikA₁ • S.g) = spkB • (ikA₂ • S.g))
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support)
    {out : Option (PQXDHInitialMessage G CT_PQ CT × K × AD)}
    (hOut : out ∈ (ProbComp.eval (S.pqxdhInitiator ikA₁ ekA
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩ m₀)).support) :
    ∃ msg sk, out = some (msg, sk, S.encodeAD (ikA₁ • S.g) (ikB • S.g)) ∧
      msg.ikAPub = ikA₁ • S.g ∧
      S.pqxdhResponder ikB spkB opkB skPQ { msg with ikAPub := ikA₂ • S.g } =
        (S.aead.decrypt sk (S.aead.encrypt sk m₀ (S.encodeAD (ikA₁ • S.g) (ikB • S.g)) 0)
          (S.encodeAD (ikA₂ • S.g) (ikB • S.g)) 0).map
          fun m => ⟨sk, S.encodeAD (ikA₂ • S.g) (ikB • S.g), m⟩ := by
  have hv1 := hSig _ hSigK _ _ hSPK
  have hv2 := hSig _ hSigK _ _ hPQPK
  supp_cases hOut [pqxdhInitiator, pqxdhVerifyBundle, hv1, hv2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true] with ⟨⟨pqct, ssPQ⟩, hEnc, rfl⟩
  have hdh4 : (opkB.map (· • S.g)).map (ekA • ·) = opkB.map (· • (ekA • S.g)) := by
    cases opkB <;> simp [smul_smul, mul_comm]
  refine ⟨_, _, rfl, rfl, ?_⟩
  simp only [pqxdhResponder, Bind.bind, Option.bind, hKEM _ hPQ _ hEnc, ← hColl, hdh4,
    smul_smul, mul_comm spkB ikA₁, mul_comm ikB ekA, mul_comm spkB ekA]
  cases S.aead.decrypt _ _ _ 0 <;> rfl

/-- **Honest agreement for algebraic PQXDH**: under `pqKem.Correct`, `sig.Correct`, and
`aead.Correct`, for every key tuple (both with and without `OPK_B`), every supported execution of
`pqxdhInitiator` succeeds and `pqxdhResponder` recovers the exact same `(SK, AD, m₀)`. -/
theorem pqxdh_honest_agreement (hKEM : S.pqKem.Correct) (hSig : S.sig.Correct)
    (hAEAD : S.aead.Correct)
    (ikA ekA ikB spkB : ZMod q) (opkB : Option (ZMod q)) (m₀ : M)
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support)
    {out : Option (PQXDHInitialMessage G CT_PQ CT × K × AD)}
    (hOut : out ∈ (ProbComp.eval (S.pqxdhInitiator ikA ekA
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩ m₀)).support) :
    ∃ msg sk ad, out = some (msg, sk, ad) ∧
      S.pqxdhResponder ikB spkB opkB skPQ msg = some ⟨sk, ad, m₀⟩ := by
  obtain ⟨msg, sk, rfl, hik, hresp⟩ :=
    S.pqxdh_responder_of_initiator_support hKEM hSig ikA ikA ekA ikB spkB opkB m₀ rfl
      hPQ hSigK hSPK hPQPK hOut
  refine ⟨msg, sk, _, rfl, ?_⟩
  rw [← hik] at hresp
  rw [hresp, hAEAD, Option.map_some, hik]

end Protocol

/-! ### 2. Classical key-indistinguishability leg (`DH3` + Dual-PRF, PQ/identity keys exposed) -/

/-- View for the classical key-indistinguishability leg: exposes Bob's PQKEM secret key `skPQ`,
both long-term identity private keys `(ikA, ikB)`, and the optional `opkB` scalar (if used),
together with the public ephemeral/prekey values `(EK_A, SPK_B, PK_PQ, CT_PQ)` and challenge key
`SK`. -/
structure PQXDHClassicalView (G : Type) (q : ℕ) (PK_PQ SK_PQ CT_PQ K : Type) where
  /-- Exposed Alice long-term identity private scalar `ikA`. -/
  ikAPriv : ZMod q
  /-- Exposed Bob long-term identity private scalar `ikB`. -/
  ikBPriv : ZMod q
  /-- Exposed Bob optional one-time prekey private scalar `opkB`. -/
  opkBPriv : Option (ZMod q)
  /-- Exposed Bob post-quantum KEM keypair `(PK_PQ, SK_PQ)`. -/
  pkPQ : PK_PQ
  /-- Exposed Bob post-quantum KEM secret key `SK_PQ`. -/
  skPQ : SK_PQ
  /-- Alice's ephemeral public key `EK_A`. -/
  ekAPub : G
  /-- Bob's signed prekey public key `SPK_B`. -/
  spkBPub : G
  /-- PQKEM encapsulation ciphertext `CT_PQ`. -/
  pqct : CT_PQ
  /-- Challenge shared key `SK` (real or uniform `$ᵗ K`). -/
  challengeKey : K

/-- Classical-leg PQXDH key-indistinguishability distinguisher (given PQ + long-term secrets). -/
abbrev PQXDHClassicalAdversary (G : Type) (q : ℕ) (PK_PQ SK_PQ CT_PQ K : Type) :=
  PQXDHClassicalView G q PK_PQ SK_PQ CT_PQ K → Experiment

section HybridSecurity

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G]
  [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ]
  [Fintype K] [Nonempty K]
  (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)

/-- Helper sampling an optional one-time classical prekey scalar from `sampleExp` when
`useOPK = true`, or returning `none` when `useOPK = false`. -/
@[expose] def sampleOptScalar (sampleExp : ProbComp (ZMod q)) (useOPK : Bool) :
    ProbComp (Option (ZMod q)) :=
  if useOPK then Option.some <$> sampleExp else pure none

/-- Classical-leg Dual-PRF function view of `hkdfCombine`, keyed by `dh3 : G` with message
`(dh1, dh2, dh4, ssPQ)`. -/
@[expose] def pqxdhClassicalDualPRFFn : G → (G × G × Option G × K_PQ) → K :=
  fun dh3 ⟨dh1, dh2, dh4, ssPQ⟩ => S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ

/-- Post-quantum Dual-PRF function view of `hkdfCombine`, keyed by `ssPQ : K_PQ` with message
`(dh1, dh2, dh3, dh4)`. -/
@[expose] def pqxdhPQDualPRFFn : K_PQ → (G × G × G × Option G) → K :=
  fun ssPQ ⟨dh1, dh2, dh3, dh4⟩ => S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ

/-- Classical-leg PQXDH key-indistinguishability experiment (even with `skPQ, ikA, ikB, opkB`
leaked). -/
@[expose] noncomputable def pqxdhClassicalKeyIndExperiment (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, skPQ) ← S.pqKem.keyGen
  let (pqct, ssPQ) ← S.pqKem.encaps pkPQ
  let dh1 := (ikA * spkB) • S.g
  let dh2 := (ekA * ikB) • S.g
  let dh3 := (ekA * spkB) • S.g
  let dh4 := opkB.map fun o => (ekA * o) • S.g
  let key ← if ideal then $ᵗ K else pure (S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ)
  A ⟨ikA, ikB, opkB, pkPQ, skPQ, ekA • S.g, spkB • S.g, pqct, key⟩

/-- Explicit DDH reduction for the classical PQXDH leg, embedding `(X, Y, Z)` into
`(EK_A, SPK_B, DH3)` and computing `DH1 = ikA • Y`, `DH2 = ikB • X`, `DH4 = opkB.map (· • X)`. -/
@[expose] def pqxdhClassicalToDDH (sampleExp : ProbComp (ZMod q)) (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) (X Y Z : G) : Experiment := do
  let ikA ← sampleExp
  let ikB ← sampleExp
  let opkB ← sampleOptScalar sampleExp useOPK
  let (pkPQ, skPQ) ← S.pqKem.keyGen
  let (pqct, ssPQ) ← S.pqKem.encaps pkPQ
  let dh1 := ikA • Y
  let dh2 := ikB • X
  let dh4 := opkB.map (· • X)
  let key := S.hkdfCombine dh1 dh2 Z dh4 ssPQ
  A ⟨ikA, ikB, opkB, pkPQ, skPQ, X, Y, pqct, key⟩

/-- Explicit Dual-PRF reduction for the classical PQXDH leg on `pqxdhClassicalDualPRFFn` (keyed by
uniform `dh3 ∈ G`), making a single oracle query at `(DH1, DH2, DH4, ssPQ)`. -/
@[expose] def pqxdhClassicalToDualPRF (sampleExp : ProbComp (ZMod q)) (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) :
    ProbOracleComp (fun _ : G × G × Option G × K_PQ => K) Bool := do
  let ekA ← ProbOracleComp.sample sampleExp
  let spkB ← ProbOracleComp.sample sampleExp
  let ikA ← ProbOracleComp.sample sampleExp
  let ikB ← ProbOracleComp.sample sampleExp
  let opkB ← ProbOracleComp.sample (sampleOptScalar sampleExp useOPK)
  let (pkPQ, skPQ) ← ProbOracleComp.sample S.pqKem.keyGen
  let (pqct, ssPQ) ← ProbOracleComp.sample (S.pqKem.encaps pkPQ)
  let X := ekA • S.g
  let Y := spkB • S.g
  let key ← ProbOracleComp.query (ikA • Y, ikB • X, opkB.map (· • X), ssPQ)
  ProbOracleComp.sample (A ⟨ikA, ikB, opkB, pkPQ, skPQ, X, Y, pqct, key⟩)

private theorem closeTo_three_scalars {α : Type}
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (f : ZMod q → ZMod q → Option (ZMod q) → PMF α) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) useOPK)).bind fun c => f a b c)
      ((ProbComp.eval sampleExp).bind fun a =>
        (ProbComp.eval sampleExp).bind fun b =>
          (ProbComp.eval (sampleOptScalar sampleExp useOPK)).bind fun c => f a b c)
      (((if useOPK then (3 : ℝ≥0) else 2) * δ : ℝ≥0) : ENNReal) := by
  cases useOPK <;>
    simp only [sampleOptScalar, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map,
      ProbComp.eval_uniform]
  · simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun a _ => hExp.bind_left _
  · simpa only [show ((3 : ℝ≥0) * δ : ℝ≥0) = δ + (δ + δ) by ring, ENNReal.coe_add] using
      hExp.bind fun a _ => hExp.bind fun b _ => (hExp.map Option.some).bind_left _

private theorem closeTo_five_scalars {α : Type}
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (f : ZMod q → ZMod q → ZMod q → ZMod q → Option (ZMod q) → PMF α) :
    CloseTo
      ((PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          (PMF.uniformOfFintype (ZMod q)).bind fun c =>
            (PMF.uniformOfFintype (ZMod q)).bind fun d =>
              (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) useOPK)).bind fun e => f a b c d e)
      ((ProbComp.eval sampleExp).bind fun a =>
        (ProbComp.eval sampleExp).bind fun b =>
          (ProbComp.eval sampleExp).bind fun c =>
            (ProbComp.eval sampleExp).bind fun d =>
              (ProbComp.eval (sampleOptScalar sampleExp useOPK)).bind fun e => f a b c d e)
      (((if useOPK then (5 : ℝ≥0) else 4) * δ : ℝ≥0) : ENNReal) := by
  refine (hExp.bind fun a _ => hExp.bind fun b _ =>
    closeTo_three_scalars sampleExp hExp useOPK (f a b)).mono (le_of_eq ?_)
  cases useOPK <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add] <;>
    exact congrArg ENNReal.ofNNReal (by ring)

/-- Explicit concrete classical-leg advantage bound for `pqxdhClassicalKeyIndExperiment`. -/
noncomputable abbrev pqxdhClassicalBound
    (sampleExp : ProbComp (ZMod q)) (δ : ℝ≥0) (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) : ℝ≥0 :=
  ddhAdvantage q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A) +
  PRF.advantage S.pqxdhClassicalDualPRFFn (S.pqxdhClassicalToDualPRF sampleExp useOPK A) +
  (if useOPK then 10 else 8) * δ

omit [Nonempty K_PQ] in
/-- Concrete classical-leg reduction bound (`pqxdh_classical_keyInd_adv_le`, fixed-parameter
algebraic reduction lemma): even when `skPQ`, `ikA`, `ikB`, and `opkB` are all exposed,
distinguishing real `SK` from uniform `$ᵗ K` reduces to DDH on `(ekA, spkB)`, Dual-PRF security
of `hkdfCombine` keyed by `dh3`, and `(if useOPK then 10 else 8) * δ` exponent-sampling transfer.
Uniform `(1^n, d)` strict-PPT certificates for the reductions live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. -/
theorem pqxdh_classical_keyInd_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) :
    Experiment.advantage
      (S.pqxdhClassicalKeyIndExperiment useOPK A false)
      (S.pqxdhClassicalKeyIndExperiment useOPK A true) ≤
      S.pqxdhClassicalBound sampleExp δ useOPK A := by
  rw [Experiment.advantage, pqxdhClassicalBound]
  simp only [ddhAdvantage, PRF.advantage, Experiment.advantage]
  game_trans [
    ProbComp.eval (ddhRealExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)),
    ProbComp.eval (ddhRandomExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)),
    ProbComp.eval (PRF.realExperiment S.pqxdhClassicalDualPRFFn
      (S.pqxdhClassicalToDualPRF sampleExp useOPK A)),
    ProbComp.eval (PRF.idealExperiment (S.pqxdhClassicalToDualPRF sampleExp useOPK A))]
    using [_, le_rfl, _, le_rfl, _]
  · refine (Game.closeTo_iff_advantage_le (ε := (if useOPK then 3 else 2) * δ)).mp ?_
    simp only [pqxdhClassicalKeyIndExperiment, ddhRealExperiment, pqxdhClassicalToDDH,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_uniform, pmf_norm, smul_smul]
    pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod q))
    peel_binds ekA
    pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod q))
    peel_binds spkB
    simpa only [mul_comm _ ekA] using closeTo_three_scalars sampleExp hExp useOPK _
  · refine (Game.closeTo_iff_advantage_le (ε := 2 * δ)).mp ?_
    simp only [eval_ddhRandomExperiment, PRF.realExperiment, pqxdhClassicalToDualPRF,
      pqxdhClassicalDualPRFFn, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    simp_rw [fun a b : ZMod q => uniformOfFintype_bind_smul hg fun z =>
      ProbComp.eval (S.pqxdhClassicalToDDH sampleExp useOPK A (a • S.g) (b • S.g) z)]
    simp only [pqxdhClassicalToDDH, pmf_norm]
    peel_binds z
    simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun _ _ => hExp.bind_left _
  · refine (Game.closeTo_iff_advantage_le (ε := (if useOPK then 5 else 4) * δ)).mp
      (CloseTo.symm ?_)
    simp only [pqxdhClassicalKeyIndExperiment, PRF.eval_idealExperiment_eq_runWith_memoize,
      pqxdhClassicalToDualPRF, memoize, List.lookup, ↓reduceIte, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    pmf_hoist (occ := 4) (PMF.uniformOfFintype (ZMod q))
    pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod q))
    exact closeTo_five_scalars sampleExp hExp useOPK _
  · exact le_of_eq (by cases useOPK <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)

/-! ### 3. Post-quantum key-indistinguishability leg (`KEM-CPA` + Dual-PRF, all DH broken) -/

/-- View for the post-quantum key-indistinguishability leg: exposes *all* classical Diffie–Hellman
private scalars `(ikA, ekA, ikB, spkB, opkB)` (modeling a quantum adversary that breaks X25519
completely), together with `(PK_PQ, CT_PQ)` and challenge key `SK`. -/
structure PQXDHPQView (q : ℕ) (PK_PQ CT_PQ K : Type) where
  /-- Exposed Alice long-term identity private scalar `ikA`. -/
  ikAPriv : ZMod q
  /-- Exposed Alice ephemeral private scalar `ekA`. -/
  ekAPriv : ZMod q
  /-- Exposed Bob long-term identity private scalar `ikB`. -/
  ikBPriv : ZMod q
  /-- Exposed Bob signed prekey private scalar `spkB`. -/
  spkBPriv : ZMod q
  /-- Exposed Bob optional one-time prekey private scalar `opkB`. -/
  opkBPriv : Option (ZMod q)
  /-- Bob's PQKEM public key `PK_PQ`. -/
  pkPQ : PK_PQ
  /-- PQKEM encapsulation ciphertext `CT_PQ`. -/
  pqct : CT_PQ
  /-- Challenge shared key `SK` (real or uniform `$ᵗ K`). -/
  challengeKey : K

/-- Post-quantum-leg PQXDH key-indistinguishability distinguisher (given all classical scalars). -/
abbrev PQXDHPQAdversary (q : ℕ) (PK_PQ CT_PQ K : Type) :=
  PQXDHPQView q PK_PQ CT_PQ K → Experiment

/-- Post-quantum-leg PQXDH key-indistinguishability experiment (even with all classical DH scalars
`(ikA, ekA, ikB, spkB, opkB)` leaked). -/
@[expose] noncomputable def pqxdhPQKeyIndExperiment (useOPK : Bool)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, _) ← S.pqKem.keyGen
  let (pqct, ssPQ) ← S.pqKem.encaps pkPQ
  let dh1 := (ikA * spkB) • S.g
  let dh2 := (ekA * ikB) • S.g
  let dh3 := (ekA * spkB) • S.g
  let dh4 := opkB.map fun o => (ekA * o) • S.g
  let key ← if ideal then $ᵗ K else pure (S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ)
  A ⟨ikA, ekA, ikB, spkB, opkB, pkPQ, pqct, key⟩

/-- Explicit KEM IND-CPA reduction for the post-quantum PQXDH leg, embedding the KEM challenge
`⟨pkPQ, pqct, ssPQ⟩` directly into `hkdfCombine` while drawing classical scalars from
`sampleExp`. -/
@[expose] def pqxdhPQToKEMCPA (sampleExp : ProbComp (ZMod q)) (useOPK : Bool)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K) (ch : KEM.Challenge PK_PQ CT_PQ K_PQ) : Experiment := do
  let ikA ← sampleExp
  let ekA ← sampleExp
  let ikB ← sampleExp
  let spkB ← sampleExp
  let opkB ← sampleOptScalar sampleExp useOPK
  let dh1 := (ikA * spkB) • S.g
  let dh2 := (ekA * ikB) • S.g
  let dh3 := (ekA * spkB) • S.g
  let dh4 := opkB.map fun o => (ekA * o) • S.g
  let key := S.hkdfCombine dh1 dh2 dh3 dh4 ch.key
  A ⟨ikA, ekA, ikB, spkB, opkB, ch.pk, ch.ct, key⟩

/-- Explicit Dual-PRF reduction for the post-quantum PQXDH leg on `pqxdhPQDualPRFFn` (keyed by
uniform `ssPQ ∈ K_PQ`), making a single oracle query at `(DH1, DH2, DH3, DH4)`. -/
@[expose] def pqxdhPQToDualPRF (sampleExp : ProbComp (ZMod q)) (useOPK : Bool)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K) :
    ProbOracleComp (fun _ : G × G × G × Option G => K) Bool := do
  let (pkPQ, _) ← ProbOracleComp.sample S.pqKem.keyGen
  let (pqct, _) ← ProbOracleComp.sample (S.pqKem.encaps pkPQ)
  let ikA ← ProbOracleComp.sample sampleExp
  let ekA ← ProbOracleComp.sample sampleExp
  let ikB ← ProbOracleComp.sample sampleExp
  let spkB ← ProbOracleComp.sample sampleExp
  let opkB ← ProbOracleComp.sample (sampleOptScalar sampleExp useOPK)
  let dh1 := (ikA * spkB) • S.g
  let dh2 := (ekA * ikB) • S.g
  let dh3 := (ekA * spkB) • S.g
  let dh4 := opkB.map fun o => (ekA * o) • S.g
  let key ← ProbOracleComp.query (dh1, dh2, dh3, dh4)
  ProbOracleComp.sample (A ⟨ikA, ekA, ikB, spkB, opkB, pkPQ, pqct, key⟩)

omit [DecidableEq K_PQ] in
/-- Concrete post-quantum-leg reduction bound (`pqxdh_pq_keyInd_adv_le`, fixed-parameter algebraic
reduction lemma): even when *all* classical Diffie-Hellman private scalars
`(ikA, ekA, ikB, spkB, opkB)` are exposed, distinguishing real `SK` from uniform `$ᵗ K` reduces
purely to `KEM.cpaExperiment` on `pqKem`, Dual-PRF security of `hkdfCombine` keyed by `ssPQ`, and
`(if useOPK then 10 else 8) * δ` exponent-sampling transfer. Uniform `(1^n, d)` strict-PPT
certificates for the reductions live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. -/
theorem pqxdh_pq_keyInd_adv_le
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (A : PQXDHPQAdversary q PK_PQ CT_PQ K) :
    Experiment.advantage
      (S.pqxdhPQKeyIndExperiment useOPK A false)
      (S.pqxdhPQKeyIndExperiment useOPK A true) ≤
      Experiment.advantage
        (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) false)
        (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) true) +
      PRF.advantage S.pqxdhPQDualPRFFn (S.pqxdhPQToDualPRF sampleExp useOPK A) +
      (if useOPK then 10 else 8) * δ := by
  have hMid : ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ)
        (S.pqxdhPQToKEMCPA sampleExp useOPK A) true) =
      ProbComp.eval (PRF.realExperiment S.pqxdhPQDualPRFFn
        (S.pqxdhPQToDualPRF sampleExp useOPK A)) := by
    simp only [KEM.cpaExperiment, pqxdhPQToKEMCPA, PRF.realExperiment, pqxdhPQToDualPRF,
      pqxdhPQDualPRFFn, ↓reduceIte, ProbComp.eval_uniform, runWith_norm, pmf_norm]
    pmf_swap
  simp only [Experiment.advantage, PRF.advantage]
  game_trans [
    ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) false),
    ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) true),
    _,
    ProbComp.eval (PRF.idealExperiment (S.pqxdhPQToDualPRF sampleExp useOPK A))]
    using [_, le_rfl, hMid, le_rfl, _]
  · refine (Game.closeTo_iff_advantage_le (ε := (if useOPK then 5 else 4) * δ)).mp ?_
    simp only [pqxdhPQKeyIndExperiment, KEM.cpaExperiment, pqxdhPQToKEMCPA, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_uniform, pmf_norm]
    peel_binds pksk ctss
    exact closeTo_five_scalars sampleExp hExp useOPK _
  · refine (Game.closeTo_iff_advantage_le (ε := (if useOPK then 5 else 4) * δ)).mp
      (CloseTo.symm ?_)
    simp only [pqxdhPQKeyIndExperiment, PRF.eval_idealExperiment_eq_runWith_memoize,
      pqxdhPQToDualPRF, memoize, List.lookup, ↓reduceIte, ProbComp.eval_uniform,
      runWith_norm, pmf_norm]
    peel_binds pksk ctss
    exact closeTo_five_scalars sampleExp hExp useOPK _
  · exact le_of_eq (by cases useOPK <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring)

/-! ### 4. Best-of-both-worlds hybrid PQXDH key indistinguishability -/

/-- Passive hybrid eavesdropper view observing only the public prekey bundle, Alice's public keys,
the PQKEM ciphertext, and the challenge key `SK` (no private keys exposed). -/
structure PQXDHHybridView (G PK_PQ CT_PQ K : Type) where
  /-- Alice's long-term identity public key `IK_A`. -/
  ikAPub : G
  /-- Alice's ephemeral public key `EK_A`. -/
  ekAPub : G
  /-- Bob's long-term identity public key `IK_B`. -/
  ikBPub : G
  /-- Bob's signed prekey public key `SPK_B`. -/
  spkBPub : G
  /-- Bob's optional one-time prekey public key `OPK_B`. -/
  opkBPub : Option G
  /-- Bob's PQKEM public key `PK_PQ`. -/
  pkPQ : PK_PQ
  /-- PQKEM encapsulation ciphertext `CT_PQ`. -/
  pqct : CT_PQ
  /-- Challenge shared key `SK` (real or uniform `$ᵗ K`). -/
  challengeKey : K

/-- Passive hybrid PQXDH distinguisher. -/
abbrev PQXDHHybridAdversary (G PK_PQ CT_PQ K : Type) :=
  PQXDHHybridView G PK_PQ CT_PQ K → Experiment

/-- Standard passive hybrid PQXDH key-indistinguishability experiment. -/
@[expose] noncomputable def pqxdhHybridKeyIndExperiment (useOPK : Bool)
    (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, _) ← S.pqKem.keyGen
  let (pqct, ssPQ) ← S.pqKem.encaps pkPQ
  let dh1 := (ikA * spkB) • S.g
  let dh2 := (ekA * ikB) • S.g
  let dh3 := (ekA * spkB) • S.g
  let dh4 := opkB.map fun o => (ekA * o) • S.g
  let key ← if ideal then $ᵗ K else pure (S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ)
  A ⟨ikA • S.g, ekA • S.g, ikB • S.g, spkB • S.g, opkB.map (· • S.g), pkPQ, pqct, key⟩

/-- Lift a passive hybrid distinguisher `A` to a classical-leg distinguisher (dropping `skPQ` and
deriving public identity/OPK keys from their scalars). -/
@[expose] def pqxdhLiftToClassical (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) :
    PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K := fun v =>
  A ⟨v.ikAPriv • S.g, v.ekAPub, v.ikBPriv • S.g, v.spkBPub, v.opkBPriv.map (· • S.g),
    v.pkPQ, v.pqct, v.challengeKey⟩

/-- Lift a passive hybrid distinguisher `A` to a post-quantum-leg distinguisher (deriving public
classical keys from the exposed scalars). -/
@[expose] def pqxdhLiftToPQ (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) :
    PQXDHPQAdversary q PK_PQ CT_PQ K := fun v =>
  A ⟨v.ikAPriv • S.g, v.ekAPriv • S.g, v.ikBPriv • S.g, v.spkBPriv • S.g,
    v.opkBPriv.map (· • S.g), v.pkPQ, v.pqct, v.challengeKey⟩

/-- Concrete best-of-both-worlds hybrid reduction bound (`pqxdh_hybrid_keyInd_adv_le`,
fixed-parameter algebraic reduction lemma): for any passive distinguisher `A` against Signal PQXDH
(in either 3-DH or 4-DH mode), the distinguishing advantage is bounded by the *minimum* of the
classical (DDH + classical Dual-PRF) bound and the post-quantum (KEM-CPA + PQ Dual-PRF) bound.
Uniform `(1^n, d)` strict-PPT certificates for the reductions live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. -/
theorem pqxdh_hybrid_keyInd_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) :
    Experiment.advantage
      (S.pqxdhHybridKeyIndExperiment useOPK A false)
      (S.pqxdhHybridKeyIndExperiment useOPK A true) ≤
      min
        (ddhAdvantage q S.g (S.pqxdhClassicalToDDH sampleExp useOPK (S.pqxdhLiftToClassical A)) +
         PRF.advantage S.pqxdhClassicalDualPRFFn
           (S.pqxdhClassicalToDualPRF sampleExp useOPK (S.pqxdhLiftToClassical A)) +
         (if useOPK then 10 else 8) * δ)
        (Experiment.advantage
           (S.pqKem.cpaExperiment ($ᵗ K_PQ)
             (S.pqxdhPQToKEMCPA sampleExp useOPK (S.pqxdhLiftToPQ A)) false)
           (S.pqKem.cpaExperiment ($ᵗ K_PQ)
             (S.pqxdhPQToKEMCPA sampleExp useOPK (S.pqxdhLiftToPQ A)) true) +
         PRF.advantage S.pqxdhPQDualPRFFn
           (S.pqxdhPQToDualPRF sampleExp useOPK (S.pqxdhLiftToPQ A)) +
         (if useOPK then 10 else 8) * δ) :=
  le_min
    (S.pqxdh_classical_keyInd_adv_le hg sampleExp hExp useOPK (S.pqxdhLiftToClassical A))
    (S.pqxdh_pq_keyInd_adv_le sampleExp hExp useOPK (S.pqxdhLiftToPQ A))

end HybridSecurity

/-! ### 5. Active prekey-bundle authentication (`EUF-CMA` reduction) -/

/-- Active prekey-bundle tampering adversary: receives Bob's signature verification key and honest
signed prekeys `(pkSig, SPK_B, sigSPK, PQPK_B, sigPQPK)` and outputs a candidate tampered bundle
`(SPK_B', sigSPK', PQPK_B', sigPQPK')`. -/
abbrev PQXDHBundleAuthAdversary (G PK_PQ PK_Sig Sig : Type) :=
  PK_Sig → G → Sig → PK_PQ → Sig → ProbComp (G × Sig × PK_PQ × Sig)

section BundleAuth

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq PK_PQ] [DecidableEq Msg_Sig] [Inhabited Sig]
  (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)

/-- Active prekey-bundle authentication experiment: Bob publishes honestly signed
`(SPK_B, PQPK_B)`, and `A` wins iff its output `(SPK_B', sigSPK', PQPK_B', sigPQPK')` passes both
of Alice's signature checks while substituting `SPK_B' ≠ SPK_B` or `PQPK_B' ≠ PQPK_B`. -/
@[expose] noncomputable def pqxdhBundleAuthExperiment
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig) : Experiment := do
  let (pkSig, skSig) ← S.sig.keyGen
  let spkB ← $ᵗ ZMod q
  let spkBPub := spkB • S.g
  let (pqpkB, _) ← S.pqKem.keyGen
  let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg spkBPub)
  let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pqpkB)
  let (spk', sigSPK', pqpk', sigPQPK') ← A pkSig spkBPub sigSPK pqpkB sigPQPK
  return S.sig.verify pkSig (S.encodeSPKMsg spk') sigSPK' &&
    S.sig.verify pkSig (S.encodePQPKMsg pqpk') sigPQPK' &&
    (decide (spk' ≠ spkBPub) || decide (pqpk' ≠ pqpkB))

/-- Explicit EUF-CMA forger reducing active prekey-bundle tampering to `S.sig.eufCmaExperiment`. -/
@[expose] def pqxdhBundleAuthToEUFCMA (sampleExp : ProbComp (ZMod q))
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig) :
    Signature.Forger PK_Sig Msg_Sig Sig := fun pkSig => do
  let spkB ← ProbOracleComp.sample sampleExp
  let spkBPub := spkB • S.g
  let (pqpkB, _) ← ProbOracleComp.sample S.pqKem.keyGen
  let sigSPK ← ProbOracleComp.query (S.encodeSPKMsg spkBPub)
  let sigPQPK ← ProbOracleComp.query (S.encodePQPKMsg pqpkB)
  let (spk', sigSPK', pqpk', sigPQPK') ←
    ProbOracleComp.sample (A pkSig spkBPub sigSPK pqpkB sigPQPK)
  if spk' ≠ spkBPub then
    return (S.encodeSPKMsg spk', sigSPK')
  else
    return (S.encodePQPKMsg pqpk', sigPQPK')

/-- Concrete active prekey-bundle authentication reduction bound (`pqxdh_active_bundleAuth_adv_le`,
fixed-parameter algebraic reduction lemma): under domain separation
(`encodeSPKMsg x ≠ encodePQPKMsg y`) and injectivity of both message encoders, the probability that
an active server tricks Alice into accepting a substituted `SPK_B' ≠ SPK_B` or `PQPK_B' ≠ PQPK_B`
is bounded by `S.sig.eufCmaExperiment` plus `δ`. Uniform `(1^n, d)` strict oracle-PPT certificates
for the reduction live in `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. -/
theorem pqxdh_active_bundleAuth_adv_le
    (hDomSep : ∀ x y, S.encodeSPKMsg x ≠ S.encodePQPKMsg y)
    (hSPKInj : Function.Injective S.encodeSPKMsg)
    (hPQInj : Function.Injective S.encodePQPKMsg)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig) :
    Experiment.succProbability (S.pqxdhBundleAuthExperiment A) ≤
      Experiment.succProbability
        (S.sig.eufCmaExperiment (S.pqxdhBundleAuthToEUFCMA sampleExp A)) + δ := by
  refine le_trans (b := Experiment.succProbability
      (S.sig.eufCmaExperiment (S.pqxdhBundleAuthToEUFCMA ($ᵗ ZMod q) A))) ?_ ?_
  · simp only [Experiment.succProbability, pqxdhBundleAuthExperiment,
      Signature.Scheme.eufCmaExperiment, forgeExperiment, pqxdhBundleAuthToEUFCMA,
      ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbOracleComp.logOracle,
      Signer.ofSign_apply, ProbComp.eval_uniform, runWith_norm, pmf_norm, List.nil_append,
      List.singleton_append]
    refine Game.succProbability_bind_mono_on_support _ fun ⟨pkSig, _⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun spkB _ =>
        Game.succProbability_bind_mono_on_support _ fun ⟨pqpkB, _⟩ _ =>
          Game.succProbability_bind_mono_on_support _ fun _ _ =>
            Game.succProbability_bind_mono_on_support _ fun _ _ =>
              Game.succProbability_bind_mono_on_support _
                fun ⟨spk', sigSPK', pqpk', sigPQPK'⟩ _ => ?_
    cases h : (S.sig.verify pkSig (S.encodeSPKMsg spk') sigSPK' &&
      S.sig.verify pkSig (S.encodePQPKMsg pqpk') sigPQPK' &&
      (decide (spk' ≠ spkB • S.g) || decide (pqpk' ≠ pqpkB)))
    · simp [Game.succProbability]
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      split_ifs with h1
      · simp [Game.succProbability, freshMessage, h.1.1, hSPKInj.ne h1, hDomSep, runWith_norm,
          pmf_norm]
      · simp [Game.succProbability, freshMessage, h.1.2, hPQInj.ne (h.2.resolve_left h1),
          (hDomSep _ _).symm, runWith_norm, pmf_norm]
  · refine Game.succProbability_le_add_of_advantage_le (Game.closeTo_iff_advantage_le.mp ?_)
    simp only [Signature.Scheme.eufCmaExperiment, forgeExperiment, pqxdhBundleAuthToEUFCMA,
      ProbOracleComp.runLogWith, ProbOracleComp.eval_runState, ProbComp.eval_uniform, runWith_norm,
      pmf_norm]
    peel_binds _
    exact hExp.bind_left _

end BundleAuth

/-! ### 6. Defensive missing-check counterexamples -/

section Counterexamples

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype K] [Nonempty K] [DecidableEq K]
  (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)

/-- Active MITM adversary against a broken PQXDH initiator that omits `pqxdhVerifyBundle`:
`phase1` outputs substituted prekeys `(SPK_M, PQPK_M)` and state `st`, and `phase2` receives
`(st, IK_A, EK_A, CT_PQ, ikB, challengeKey)` (modeling later compromise or quantum recovery of
Bob's long-term classical scalar `ikB`) and outputs a distinguishing bit. -/
structure PQXDHUnverifiedMITMAdversary (G : Type) (q : ℕ) (PK_PQ CT_PQ K St : Type) where
  /-- Choose substituted prekeys `(SPK_M, PQPK_M)` and internal state `st`. -/
  phase1 : ProbComp (G × PK_PQ × St)
  /-- Given `(st, IK_A, EK_A, CT_PQ, ikB, challengeKey)`, guess real vs uniform `SK`. -/
  phase2 : St → G → G → CT_PQ → ZMod q → K → Experiment

/-- Broken PQXDH key-indistinguishability experiment where Alice omits Bob's signature checks on
`(SPK_B, PQPK_B)` and accepts the active attacker's substituted prekeys directly (3-DH mode,
with Bob's classical identity scalar `ikB` later compromised / recovered). -/
@[expose] noncomputable def pqxdhUnverifiedKeyIndExperiment {St : Type}
    (A : PQXDHUnverifiedMITMAdversary G q PK_PQ CT_PQ K St) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let (spkM, pqpkM, st) ← A.phase1
  let (pqct, ssPQ) ← S.pqKem.encaps pqpkM
  let dh1 := ikA • spkM
  let dh2 := ekA • (ikB • S.g)
  let dh3 := ekA • spkM
  let key ← if ideal then $ᵗ K else pure (S.hkdfCombine dh1 dh2 dh3 none ssPQ)
  A.phase2 st (ikA • S.g) (ekA • S.g) pqct ikB key

/-- Explicit active MITM phase-1 attacker against unverified PQXDH: fixes any chosen scalar `spkM`,
generates its own PQKEM keypair `(pkM, skM) ← pqKem.keyGen`, and substitutes `(spkM • g, pkM)`
for Bob's unsigned prekey bundle. -/
@[expose] def pqxdhUnverifiedMITMPhase1 (spkM : ZMod q) : ProbComp (G × PK_PQ × SK_PQ) := do
  let (pkM, skM) ← S.pqKem.keyGen
  return (spkM • S.g, pkM, skM)

/-- Explicit active MITM phase-2 distinguisher against unverified PQXDH: decapsulates `pqct` with
its own `skM`, recomputes `DH1 = spkM • IK_A`, `DH2 = ikB • EK_A`, `DH3 = spkM • EK_A`, derives
Alice's exact `SK`, and tests `challengeKey = SK`. -/
@[expose] def pqxdhUnverifiedMITMPhase2 (spkM : ZMod q)
    (skM : SK_PQ) (ikAPub ekAPub : G) (pqct : CT_PQ) (ikB : ZMod q) (challengeKey : K) :
    Experiment :=
  match S.pqKem.decaps skM pqct with
  | none => pure false
  | some ssPQ =>
    let skReal := S.hkdfCombine (spkM • ikAPub) (ikB • ekAPub) (spkM • ekAPub) none ssPQ
    pure (decide (challengeKey = skReal))

/-- Explicit active MITM adversary witnessing total loss of both Post-Quantum security and Forward
Secrecy when Bob's `(SPK_B, PQPK_B)` signature verification is omitted. -/
@[expose] def pqxdhUnverifiedMITMAdversary (spkM : ZMod q) :
    PQXDHUnverifiedMITMAdversary G q PK_PQ CT_PQ K SK_PQ where
  phase1 := S.pqxdhUnverifiedMITMPhase1 spkM
  phase2 := S.pqxdhUnverifiedMITMPhase2 spkM

/-- **Defensive Counterexample 1 (`pqxdh_omitted_sigCheck_mitm_counterexample`)**: if Alice omits
the signature check `pqxdhVerifyBundle` on Bob's prekey bundle `(SPK_B, PQPK_B)`, then for any
`spkM : ZMod q` and any correct `pqKem` (no matter how post-quantum secure `pqKem` is!), the
explicit active MITM adversary `pqxdhUnverifiedMITMAdversary spkM` recovers Alice's exact `SK`
with probability `1` and achieves exact distinguishing advantage `1 - (Fintype.card K)⁻¹`. -/
theorem pqxdh_omitted_sigCheck_mitm_counterexample (hKEM : S.pqKem.Correct) (spkM : ZMod q) :
    Experiment.advantage
      (S.pqxdhUnverifiedKeyIndExperiment (S.pqxdhUnverifiedMITMAdversary spkM) false)
      (S.pqxdhUnverifiedKeyIndExperiment (S.pqxdhUnverifiedMITMAdversary spkM) true) =
      1 - (Fintype.card K : ℝ≥0)⁻¹ := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hEval (ideal : Bool) :
      ProbComp.eval
        (S.pqxdhUnverifiedKeyIndExperiment (S.pqxdhUnverifiedMITMAdversary spkM) ideal) =
      if ideal then (PMF.uniformOfFintype K).map fun key => decide (key = k₀)
      else PMF.pure true := by
    simp only [pqxdhUnverifiedKeyIndExperiment, pqxdhUnverifiedMITMAdversary,
      pqxdhUnverifiedMITMPhase1, pqxdhUnverifiedMITMPhase2, ProbComp.eval_uniform, pmf_norm,
      smul_smul]
    have hconst {α : Type} (μ : PMF α) (f : α → PMF Bool) (c : PMF Bool)
        (h : ∀ a ∈ μ.support, f a = c) : μ.bind f = c :=
      (PMF.bind_congr_on_support μ f (fun _ => c) h).trans (PMF.bind_const μ c)
    refine hconst _ _ _ fun ikA _ => hconst _ _ _ fun ekA _ => hconst _ _ _ fun ikB _ =>
      hconst _ _ _ fun ⟨pkM, skM⟩ hK => hconst _ _ _ fun ⟨pqct, ssPQ⟩ hE => ?_
    rw [hKEM _ hK _ hE]
    simp only [mul_comm spkM ikA, mul_comm ikB ekA, mul_comm spkM ekA]
    cases ideal
    · simp [pmf_norm]
    · exact Probability.PMF.ext_bool (by simp [pmf_norm, PMF.uniformOfFintype_apply])
  rw [Experiment.advantage, hEval, hEval]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [Game.advantage_eq_tsub_of_le]
  · simp [Game.succProbability, PMF.uniformOfFintype_apply]
  · simpa only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one] using
      Game.succProbability_le_one _

omit [NeZero q] [Fintype K] [Nonempty K] [DecidableEq K] in
/-- **Defensive Counterexample 2 (`pqxdh_omitted_ad_misbinding_counterexample`)**: protocol-level
identity-misbinding separation directly on `pqxdhInitiator` and `pqxdhResponder`. Given honest
keys `(ikA₁, ikA₂, ekA, ikB, spkB, opkB)` with `ikA₁ • g ≠ ikA₂ • g` and
`spkB • (ikA₁ • g) = spkB • (ikA₂ • g)` (for example `spkB = 0` in any group, or Curve25519
cofactor-8 torsion `ikA₂ = ikA₁ + T`), an active attacker re-attributes Alice's
`PQXDHInitialMessage` from `ikA₁` to `ikA₂` (`{ msg with ikAPub := ikA₂ • S.g }`):
1. Under the broken scheme omitting AD (`SConst := { S with encodeAD := fun _ _ => ad₀ }`), every
   supported output of `SConst.pqxdhInitiator ikA₁ ekA bundle m₀` is **accepted** by
   `SConst.pqxdhResponder` when re-attributed to `ikA₂`, recovering `(sk, ad₀, m₀)`.
2. Under the real scheme `S` with injective `encodeAD` and an AD-authenticating AEAD, every
   supported output of `S.pqxdhInitiator ikA₁ ekA bundle m₀` is **deterministically rejected
   (`= none`)** by `S.pqxdhResponder` when re-attributed to `ikA₂`. -/
theorem pqxdh_omitted_ad_misbinding_counterexample (hKEM : S.pqKem.Correct) (hSig : S.sig.Correct)
    (hAEAD : S.aead.Correct)
    (hADCheck : ∀ k m ad₁ ad₂ n, ad₁ ≠ ad₂ →
      S.aead.decrypt k (S.aead.encrypt k m ad₁ n) ad₂ n = none)
    (hADInj : ∀ a₁ a₂ b, S.encodeAD a₁ b = S.encodeAD a₂ b → a₁ = a₂)
    (ikA₁ ikA₂ ekA ikB spkB : ZMod q) (opkB : Option (ZMod q)) (m₀ : M) (ad₀ : AD)
    (hNe : ikA₁ • S.g ≠ ikA₂ • S.g)
    (hColl : spkB • (ikA₁ • S.g) = spkB • (ikA₂ • S.g))
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support) :
    let bundle : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig :=
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
    let SConst : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT :=
      { S with encodeAD := fun _ _ => ad₀ }
    (∀ out ∈ (ProbComp.eval (SConst.pqxdhInitiator ikA₁ ekA bundle m₀)).support,
      ∃ msg sk, out = some (msg, sk, ad₀) ∧
        SConst.pqxdhResponder ikB spkB opkB skPQ { msg with ikAPub := ikA₂ • S.g } =
          some ⟨sk, ad₀, m₀⟩) ∧
    (∀ out ∈ (ProbComp.eval (S.pqxdhInitiator ikA₁ ekA bundle m₀)).support,
      ∃ msg sk ad, out = some (msg, sk, ad) ∧
        S.pqxdhResponder ikB spkB opkB skPQ { msg with ikAPub := ikA₂ • S.g } = none) := by
  refine ⟨fun out hOut => ?_, fun out hOut => ?_⟩
  · obtain ⟨msg, sk, rfl, _, hresp⟩ :=
      PQXDHScheme.pqxdh_responder_of_initiator_support { S with encodeAD := fun _ _ => ad₀ }
        hKEM hSig ikA₁ ikA₂ ekA ikB spkB opkB m₀ hColl hPQ hSigK hSPK hPQPK hOut
    refine ⟨msg, sk, rfl, ?_⟩
    rw [hresp, hAEAD, Option.map_some]
  · obtain ⟨msg, sk, rfl, _, hresp⟩ :=
      S.pqxdh_responder_of_initiator_support hKEM hSig ikA₁ ikA₂ ekA ikB spkB opkB m₀ hColl
        hPQ hSigK hSPK hPQPK hOut
    exact ⟨msg, sk, _, rfl, by
      rw [hresp, hADCheck _ m₀ _ _ 0 fun heq => hNe (hADInj _ _ _ heq), Option.map_none]⟩

end Counterexamples

end PQXDHScheme

end Cslib.Crypto.Protocols.Handshake.PQXDH
