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
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import Mathlib.Tactic.Ring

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
fair-coin exponent sampler `sampleExp` (`CloseTo ($ᵗ ZMod q) sampleExp δ`); strict-PPT /
strict oracle-PPT certificates for every reduction live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. This models single-session PQXDH
initial key agreement (not multi-session Double Ratchet continuation or key-server equivocation).

## References

* E. Kret and R. Ehren, *The PQXDH Key Agreement Protocol*, Signal Specification, Revision 3,
  January 2024 (locator not verified).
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
  have hv1 : S.sig.verify pkSig (S.encodeSPKMsg (spkB • S.g)) sigSPK = true :=
    hSig (pkSig, skSig) hSigK _ sigSPK hSPK
  have hv2 : S.sig.verify pkSig (S.encodePQPKMsg pkPQ) sigPQPK = true :=
    hSig (pkSig, skSig) hSigK _ sigPQPK hPQPK
  have hvb : S.pqxdhVerifyBundle
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩ = true := by
    simp [pqxdhVerifyBundle, hv1, hv2]
  simp only [pqxdhInitiator, hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
    Set.mem_iUnion, Set.mem_singleton_iff] at hOut
  obtain ⟨⟨pqct, ssPQ⟩, hEnc, rfl⟩ := hOut
  refine ⟨_, _, _, rfl, ?_⟩
  have hDec : S.pqKem.decaps skPQ pqct = some ssPQ := hKEM (pkPQ, skPQ) hPQ (pqct, ssPQ) hEnc
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hdh4 : (opkB.map (· • S.g)).map (ekA • ·) = opkB.map (· • (ekA • S.g)) := by
    cases opkB with
    | none => rfl
    | some o => simp only [Option.map_some, hcomm ekA o]
  dsimp only [pqxdhResponder]
  rw [hDec]
  dsimp only [Bind.bind, Option.bind]
  rw [hcomm ikA spkB, hcomm ekA ikB, hcomm ekA spkB, hdh4, hAEAD]
  rfl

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

private theorem closeTo_sampleOptScalar (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) :
    CloseTo (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) useOPK))
      (ProbComp.eval (sampleOptScalar sampleExp useOPK)) (if useOPK then δ else 0) := by
  cases useOPK with
  | false =>
    simp only [sampleOptScalar, Bool.false_eq_true, ↓reduceIte]
    exact CloseTo.refl _
  | true =>
    simp only [sampleOptScalar, ↓reduceIte, ProbComp.eval_map, ProbComp.eval_uniform]
    exact hExp.map Option.some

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
  cases useOPK
  · have h5 := hExp.bind fun a _ => hExp.bind fun b _ => hExp.bind fun c _ =>
      hExp.bind_left fun d =>
        (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) false)).bind fun e => f a b c d e
    have hcoef : ((δ : ENNReal) + ((δ : ENNReal) + ((δ : ENNReal) + (δ : ENNReal)))) =
        ((4 * δ : ℝ≥0) : ENNReal) := by
      repeat rw [← ENNReal.coe_add]
      congr 1; ring
    simpa only [Bool.false_eq_true, ↓reduceIte, sampleOptScalar, hcoef] using h5
  · have h5 := hExp.bind fun a _ => hExp.bind fun b _ => hExp.bind fun c _ =>
      hExp.bind fun d _ => (closeTo_sampleOptScalar sampleExp hExp true).bind_left fun e =>
        f a b c d e
    have hcoef : ((δ : ENNReal) + ((δ : ENNReal) + ((δ : ENNReal) +
        ((δ : ENNReal) + (δ : ENNReal))))) = ((5 * δ : ℝ≥0) : ENNReal) := by
      repeat rw [← ENNReal.coe_add]
      congr 1; ring
    simpa only [↓reduceIte, hcoef] using h5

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
  cases useOPK
  · have h3 := hExp.bind fun a _ => hExp.bind_left fun b =>
      (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) false)).bind fun c => f a b c
    have hcoef : ((δ : ENNReal) + (δ : ENNReal)) = ((2 * δ : ℝ≥0) : ENNReal) := by
      rw [← ENNReal.coe_add]; congr 1; ring
    simpa only [Bool.false_eq_true, ↓reduceIte, sampleOptScalar, hcoef] using h3
  · have h3 := hExp.bind fun a _ => hExp.bind fun b _ =>
      (closeTo_sampleOptScalar sampleExp hExp true).bind_left fun c => f a b c
    have hcoef : ((δ : ENNReal) + ((δ : ENNReal) + (δ : ENNReal))) =
        ((3 * δ : ℝ≥0) : ENNReal) := by
      repeat rw [← ENNReal.coe_add]
      congr 1; ring
    simpa only [↓reduceIte, hcoef] using h3

omit [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G] [DecidableEq G] [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ]
  [Fintype K] [Nonempty K] in
private theorem pmf_swap_kem_five_scalars {α : Type}
    (sampleExp : ProbComp (ZMod q)) (useOPK : Bool)
    (f : (PK_PQ × SK_PQ) → (CT_PQ × K_PQ) → ZMod q → ZMod q → ZMod q → ZMod q → Option (ZMod q) →
      PMF α) :
    ((ProbComp.eval S.pqKem.keyGen).bind fun pksk =>
      (ProbComp.eval (S.pqKem.encaps pksk.1)).bind fun ctss =>
        (ProbComp.eval sampleExp).bind fun ikA =>
          (ProbComp.eval sampleExp).bind fun ekA =>
            (ProbComp.eval sampleExp).bind fun ikB =>
              (ProbComp.eval sampleExp).bind fun spkB =>
                (ProbComp.eval (sampleOptScalar sampleExp useOPK)).bind fun opkB =>
                  f pksk ctss ikA ekA ikB spkB opkB) =
    ((ProbComp.eval sampleExp).bind fun ikA =>
      (ProbComp.eval sampleExp).bind fun ekA =>
        (ProbComp.eval sampleExp).bind fun ikB =>
          (ProbComp.eval sampleExp).bind fun spkB =>
            (ProbComp.eval (sampleOptScalar sampleExp useOPK)).bind fun opkB =>
              (ProbComp.eval S.pqKem.keyGen).bind fun pksk =>
                (ProbComp.eval (S.pqKem.encaps pksk.1)).bind fun ctss =>
                  f pksk ctss ikA ekA ikB spkB opkB) := by
  pmf_hoist (occ := 1) (ProbComp.eval sampleExp)
  refine congrArg _ (funext fun ikA => ?_)
  pmf_hoist (occ := 1) (ProbComp.eval sampleExp)
  refine congrArg _ (funext fun ekA => ?_)
  pmf_hoist (occ := 1) (ProbComp.eval sampleExp)
  refine congrArg _ (funext fun ikB => ?_)
  pmf_hoist (occ := 1) (ProbComp.eval sampleExp)
  refine congrArg _ (funext fun spkB => ?_)
  pmf_hoist (occ := 1) (ProbComp.eval (sampleOptScalar sampleExp useOPK))

/-- Explicit concrete classical-leg advantage bound for `pqxdhClassicalKeyIndExperiment`. -/
noncomputable abbrev pqxdhClassicalBound
    (sampleExp : ProbComp (ZMod q)) (δ : ℝ≥0) (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) : ℝ≥0 :=
  ddhAdvantage q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A) +
  PRF.advantage S.pqxdhClassicalDualPRFFn (S.pqxdhClassicalToDualPRF sampleExp useOPK A) +
  (if useOPK then 10 else 8) * δ

omit [Nonempty K_PQ] in
/-- **Headline Theorem (`pqxdh_classical_keyInd_adv_le`) — Classical PQXDH Key Indistinguishability
(Even Under Full PQKEM + Long-Term Identity Compromise)**: even when `skPQ`, `ikA`, `ikB`, and
`opkB` are all exposed, distinguishing real `SK` from uniform `$ᵗ K` reduces to DDH on
`(ekA, spkB)`, Dual-PRF security of `hkdfCombine` keyed by `dh3`, and
`(if useOPK then 10 else 8) * δ` exponent-sampling transfer. -/
theorem pqxdh_classical_keyInd_adv_le
    (hg : Function.Bijective fun c : ZMod q => c • S.g)
    (sampleExp : ProbComp (ZMod q)) {δ : ℝ≥0}
    (hExp : CloseTo (PMF.uniformOfFintype (ZMod q)) (ProbComp.eval sampleExp) δ)
    (useOPK : Bool) (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) :
    Experiment.advantage
      (S.pqxdhClassicalKeyIndExperiment useOPK A false)
      (S.pqxdhClassicalKeyIndExperiment useOPK A true) ≤
      S.pqxdhClassicalBound sampleExp δ useOPK A := by
  have h1 : Game.advantage
      (ProbComp.eval (S.pqxdhClassicalKeyIndExperiment useOPK A false))
      (ProbComp.eval (ddhRealExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A))) ≤
      (if useOPK then 3 else 2) * δ := by
    refine Game.closeTo_iff_advantage_le.mp ?_
    let body (ikA ikB : ZMod q) (opkB : Option (ZMod q)) : PMF Bool :=
      (PMF.uniformOfFintype (ZMod q)).bind fun ekA =>
        (PMF.uniformOfFintype (ZMod q)).bind fun spkB =>
          (ProbComp.eval S.pqKem.keyGen).bind fun ⟨pkPQ, skPQ⟩ =>
            (ProbComp.eval (S.pqKem.encaps pkPQ)).bind fun ⟨pqct, ssPQ⟩ =>
              ProbComp.eval (A ⟨ikA, ikB, opkB, pkPQ, skPQ, ekA • S.g, spkB • S.g, pqct,
                S.hkdfCombine (ikA • (spkB • S.g)) (ikB • (ekA • S.g)) ((ekA * spkB) • S.g)
                  (opkB.map (· • (ekA • S.g))) ssPQ⟩)
    have hL : ProbComp.eval (S.pqxdhClassicalKeyIndExperiment useOPK A false) =
        (PMF.uniformOfFintype (ZMod q)).bind fun ikA =>
          (PMF.uniformOfFintype (ZMod q)).bind fun ikB =>
            (ProbComp.eval (sampleOptScalar ($ᵗ ZMod q) useOPK)).bind (body ikA ikB) := by
      simp only [pqxdhClassicalKeyIndExperiment, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm, body]
      refine congrArg _ (funext fun ikA => ?_)
      rw [PMF.bind_comm]
      pmf_swap with ikB opkB ekA spkB pksk ctss
      have h4 : opkB.map (fun o => (ekA * o) • S.g) = opkB.map (· • (ekA • S.g)) := by
        cases opkB <;> simp [smul_smul, mul_comm]
      simp only [smul_smul, mul_comm, h4]
    have hR : ProbComp.eval (ddhRealExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)) =
        (ProbComp.eval sampleExp).bind fun ikA =>
          (ProbComp.eval sampleExp).bind fun ikB =>
            (ProbComp.eval (sampleOptScalar sampleExp useOPK)).bind (body ikA ikB) := by
      simp only [ddhRealExperiment, pqxdhClassicalToDDH, ProbComp.eval_bind, ProbComp.eval_uniform,
        pmf_norm, body]
      pmf_swap with ikA ikB opkB ekA spkB pksk ctss
      rfl
    rw [hL, hR]
    exact closeTo_three_scalars sampleExp hExp useOPK body
  have h2 : Game.advantage
      (ProbComp.eval (ddhRandomExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)))
      (ProbComp.eval (PRF.realExperiment S.pqxdhClassicalDualPRFFn
        (S.pqxdhClassicalToDualPRF sampleExp useOPK A))) ≤ 2 * δ := by
    refine Game.closeTo_iff_advantage_le.mp ?_
    let body (ekA spkB : ZMod q) : PMF Bool :=
      (PMF.uniformOfFintype G).bind fun z =>
        ProbComp.eval (S.pqxdhClassicalToDDH sampleExp useOPK A (ekA • S.g) (spkB • S.g) z)
    have hL : ProbComp.eval (ddhRandomExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)) =
        (PMF.uniformOfFintype (ZMod q)).bind fun ekA =>
          (PMF.uniformOfFintype (ZMod q)).bind (body ekA) := by
      simp only [ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, body]
      refine congrArg _ (funext fun ekA => congrArg _ (funext fun spkB => ?_))
      exact uniformOfFintype_bind_smul hg fun z =>
        ProbComp.eval (S.pqxdhClassicalToDDH sampleExp useOPK A (ekA • S.g) (spkB • S.g) z)
    have hR : ProbComp.eval (PRF.realExperiment S.pqxdhClassicalDualPRFFn
          (S.pqxdhClassicalToDualPRF sampleExp useOPK A)) =
        (ProbComp.eval sampleExp).bind fun ekA => (ProbComp.eval sampleExp).bind (body ekA) := by
      simp only [PRF.realExperiment, pqxdhClassicalToDualPRF, pqxdhClassicalDualPRFFn,
        pqxdhClassicalToDDH, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.run_bind,
        ProbOracleComp.run_sample, ProbOracleComp.run_query, ProbComp.eval_pure, pmf_norm, body]
      pmf_swap with ekA spkB z ikA ikB opkB pksk ctss
      rfl
    rw [hL, hR]
    simpa only [two_mul, ENNReal.coe_add] using hExp.bind fun ekA _ => hExp.bind_left (body ekA)
  have h3 : Game.advantage
      (ProbComp.eval (PRF.idealExperiment (S.pqxdhClassicalToDualPRF sampleExp useOPK A)))
      (ProbComp.eval (S.pqxdhClassicalKeyIndExperiment useOPK A true)) ≤
      (if useOPK then 5 else 4) * δ := by
    rw [Game.advantage_comm]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [pqxdhClassicalKeyIndExperiment, PRF.eval_idealExperiment_eq_runWith_memoize,
      pqxdhClassicalToDualPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_query, memoize, List.lookup, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]
    have hOrd : ∀ (f : ZMod q → ZMod q → ZMod q → ZMod q → PMF Bool),
        ((ProbComp.eval sampleExp).bind fun ekA => (ProbComp.eval sampleExp).bind fun spkB =>
          (ProbComp.eval sampleExp).bind fun ikA => (ProbComp.eval sampleExp).bind fun ikB =>
            f ikA ekA ikB spkB) =
        ((ProbComp.eval sampleExp).bind fun ikA => (ProbComp.eval sampleExp).bind fun ekA =>
          (ProbComp.eval sampleExp).bind fun ikB => (ProbComp.eval sampleExp).bind fun spkB =>
            f ikA ekA ikB spkB) := fun f => by
      pmf_hoist (occ := 3) (ProbComp.eval sampleExp)
      refine congrArg _ (funext fun ikA => congrArg _ (funext fun ekA => ?_))
      rw [PMF.bind_comm (ProbComp.eval sampleExp) (ProbComp.eval sampleExp)]
    rw [hOrd]
    exact closeTo_five_scalars sampleExp hExp useOPK _
  have hsum : ((if useOPK then (3 : ℝ≥0) else 2) * δ) + 2 * δ +
      ((if useOPK then (5 : ℝ≥0) else 4) * δ) = (if useOPK then 10 else 8) * δ := by
    cases useOPK <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [Experiment.advantage, pqxdhClassicalBound]
  game_trans [
    ProbComp.eval (ddhRealExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)),
    ProbComp.eval (ddhRandomExperiment q S.g (S.pqxdhClassicalToDDH sampleExp useOPK A)),
    ProbComp.eval (PRF.realExperiment S.pqxdhClassicalDualPRFFn
      (S.pqxdhClassicalToDualPRF sampleExp useOPK A)),
    ProbComp.eval (PRF.idealExperiment (S.pqxdhClassicalToDualPRF sampleExp useOPK A))]
    using [h1, le_rfl, h2, le_rfl, h3]
  refine le_of_eq ?_
  simp only [ddhAdvantage, PRF.advantage, Experiment.advantage]
  rw [← hsum]
  ring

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
/-- **Headline Theorem (`pqxdh_pq_keyInd_adv_le`) — Post-Quantum PQXDH Key Indistinguishability
(Zero Classical DH Assumptions)**: even when *all* classical Diffie–Hellman private scalars
`(ikA, ekA, ikB, spkB, opkB)` are exposed, distinguishing real `SK` from uniform `$ᵗ K` reduces
purely to `KEM.cpaExperiment` on `pqKem`, Dual-PRF security of `hkdfCombine` keyed by `ssPQ`, and
`(if useOPK then 10 else 8) * δ` exponent-sampling transfer. -/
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
  have h1 : Game.advantage
      (ProbComp.eval (S.pqxdhPQKeyIndExperiment useOPK A false))
      (ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ)
        (S.pqxdhPQToKEMCPA sampleExp useOPK A) false)) ≤
      (if useOPK then 5 else 4) * δ := by
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [pqxdhPQKeyIndExperiment, KEM.cpaExperiment, pqxdhPQToKEMCPA, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
    rw [S.pmf_swap_kem_five_scalars sampleExp useOPK]
    exact closeTo_five_scalars sampleExp hExp useOPK _
  have hMid : ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ)
        (S.pqxdhPQToKEMCPA sampleExp useOPK A) true) =
      ProbComp.eval (PRF.realExperiment S.pqxdhPQDualPRFFn
        (S.pqxdhPQToDualPRF sampleExp useOPK A)) := by
    simp only [KEM.cpaExperiment, pqxdhPQToKEMCPA, PRF.realExperiment, pqxdhPQToDualPRF,
      pqxdhPQDualPRFFn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_query,
      ProbComp.eval_pure, pmf_norm]
    pmf_swap with pksk ctss ssPQ ikA ekA ikB spkB opkB
    rfl
  have h3 : Game.advantage
      (ProbComp.eval (PRF.idealExperiment (S.pqxdhPQToDualPRF sampleExp useOPK A)))
      (ProbComp.eval (S.pqxdhPQKeyIndExperiment useOPK A true)) ≤
      (if useOPK then 5 else 4) * δ := by
    rw [Game.advantage_comm]
    refine Game.closeTo_iff_advantage_le.mp ?_
    simp only [pqxdhPQKeyIndExperiment, PRF.eval_idealExperiment_eq_runWith_memoize,
      pqxdhPQToDualPRF, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      ProbOracleComp.runWith_query, memoize, List.lookup, ↓reduceIte, ProbComp.eval_bind,
      ProbComp.eval_uniform, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id]
    rw [S.pmf_swap_kem_five_scalars sampleExp useOPK]
    exact closeTo_five_scalars sampleExp hExp useOPK _
  have hPRF : Game.advantage
      (ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ)
        (S.pqxdhPQToKEMCPA sampleExp useOPK A) true))
      (ProbComp.eval (PRF.idealExperiment (S.pqxdhPQToDualPRF sampleExp useOPK A))) ≤
      PRF.advantage S.pqxdhPQDualPRFFn (S.pqxdhPQToDualPRF sampleExp useOPK A) := by
    rw [hMid]
  have hsum : ((if useOPK then (5 : ℝ≥0) else 4) * δ) + ((if useOPK then (5 : ℝ≥0) else 4) * δ) =
      (if useOPK then 10 else 8) * δ := by
    cases useOPK <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [Experiment.advantage]
  game_trans [
    ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) false),
    ProbComp.eval (S.pqKem.cpaExperiment ($ᵗ K_PQ) (S.pqxdhPQToKEMCPA sampleExp useOPK A) true),
    ProbComp.eval (PRF.idealExperiment (S.pqxdhPQToDualPRF sampleExp useOPK A))]
    using [h1, le_rfl, hPRF, h3]
  refine le_of_eq ?_
  rw [← hsum]
  ring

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

/-- **Headline Theorem (`pqxdh_hybrid_keyInd_adv_le`) — Best-of-Both-Worlds Hybrid PQXDH Security**:
for any passive distinguisher `A` against Signal PQXDH (in either 3-DH or 4-DH mode), the
distinguishing advantage is bounded by the *minimum* of the classical (DDH + classical Dual-PRF)
bound and the post-quantum (KEM-CPA + PQ Dual-PRF) bound. Thus PQXDH remains secure whenever
*either* the classical X25519 leg *or* the post-quantum ML-KEM leg is secure. -/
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
         (if useOPK then 10 else 8) * δ) := by
  have hC : S.pqxdhHybridKeyIndExperiment useOPK A =
      S.pqxdhClassicalKeyIndExperiment useOPK (S.pqxdhLiftToClassical A) := by
    funext ideal
    simp only [pqxdhHybridKeyIndExperiment, pqxdhClassicalKeyIndExperiment, pqxdhLiftToClassical]
  have hP : S.pqxdhHybridKeyIndExperiment useOPK A =
      S.pqxdhPQKeyIndExperiment useOPK (S.pqxdhLiftToPQ A) := by
    funext ideal
    simp only [pqxdhHybridKeyIndExperiment, pqxdhPQKeyIndExperiment, pqxdhLiftToPQ]
  refine le_min ?_ ?_
  · rw [hC]
    exact S.pqxdh_classical_keyInd_adv_le hg sampleExp hExp useOPK (S.pqxdhLiftToClassical A)
  · rw [hP]
    exact S.pqxdh_pq_keyInd_adv_le sampleExp hExp useOPK (S.pqxdhLiftToPQ A)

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

/-- **Headline Theorem (`pqxdh_active_bundleAuth_adv_le`) — EUF-CMA Prekey-Bundle Authentication**:
under domain separation (`encodeSPKMsg x ≠ encodePQPKMsg y`) and injectivity of both message
encoders, the probability that an active server tricks Alice into accepting a substituted
`SPK_B' ≠ SPK_B` or `PQPK_B' ≠ PQPK_B` is bounded by `S.sig.eufCmaExperiment` plus `δ`. -/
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
  let sampleGame : Experiment := do
    let (pkSig, skSig) ← S.sig.keyGen
    let spkB ← sampleExp
    let spkBPub := spkB • S.g
    let (pqpkB, _) ← S.pqKem.keyGen
    let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg spkBPub)
    let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pqpkB)
    let (spk', sigSPK', pqpk', sigPQPK') ← A pkSig spkBPub sigSPK pqpkB sigPQPK
    return S.sig.verify pkSig (S.encodeSPKMsg spk') sigSPK' &&
      S.sig.verify pkSig (S.encodePQPKMsg pqpk') sigPQPK' &&
      (decide (spk' ≠ spkBPub) || decide (pqpk' ≠ pqpkB))
  have hTransfer : Experiment.succProbability (S.pqxdhBundleAuthExperiment A) ≤
      Experiment.succProbability sampleGame + δ := by
    have hClose : CloseTo (ProbComp.eval (S.pqxdhBundleAuthExperiment A))
        (ProbComp.eval sampleGame) δ := by
      simp only [pqxdhBundleAuthExperiment, sampleGame, ProbComp.eval_bind, ProbComp.eval_uniform]
      simpa only [zero_add] using
        (CloseTo.refl (ProbComp.eval S.sig.keyGen)).bind fun _ _ => hExp.bind_left fun _ => _
    have hAdv := Game.closeTo_iff_advantage_le.mp hClose
    by_cases hle : Experiment.succProbability sampleGame ≤
        Experiment.succProbability (S.pqxdhBundleAuthExperiment A)
    · rw [Game.advantage_eq_tsub_of_le hle] at hAdv
      exact tsub_le_iff_left.mp hAdv
    · exact (le_of_not_ge hle).trans le_self_add
  have hEUF : Experiment.succProbability sampleGame ≤
      Experiment.succProbability
        (S.sig.eufCmaExperiment (S.pqxdhBundleAuthToEUFCMA sampleExp A)) := by
    simp only [Experiment.succProbability, sampleGame, Signature.Scheme.eufCmaExperiment,
      forgeExperiment, pqxdhBundleAuthToEUFCMA, ProbOracleComp.runLogWith,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample,
      ProbOracleComp.runState_query, StateT.run_bind, StateT.run_lift,
      ProbOracleComp.logOracle_run, Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map,
      ProbComp.eval_pure, pmf_norm, List.nil_append, List.singleton_append]
    refine Game.succProbability_bind_mono_on_support _ fun ⟨pkSig, skSig⟩ _ =>
      Game.succProbability_bind_mono_on_support _ fun spkB _ =>
        Game.succProbability_bind_mono_on_support _ fun ⟨pqpkB, _⟩ _ =>
          Game.succProbability_bind_mono_on_support _ fun sigSPK _ =>
            Game.succProbability_bind_mono_on_support _ fun sigPQPK _ =>
              Game.succProbability_bind_mono_on_support _
                fun ⟨spk', sigSPK', pqpk', sigPQPK'⟩ _ => ?_
    by_cases h1 : spk' = spkB • S.g
    · subst h1
      by_cases h2 : pqpk' = pqpkB
      · subst h2
        simp [Game.succProbability]
      · have hne1 : S.encodePQPKMsg pqpk' ≠ S.encodeSPKMsg (spkB • S.g) :=
          Ne.symm (hDomSep _ _)
        have hne2 : S.encodePQPKMsg pqpk' ≠ S.encodePQPKMsg pqpkB :=
          fun heq => h2 (hPQInj heq)
        cases hv1 : S.sig.verify pkSig (S.encodeSPKMsg (spkB • S.g)) sigSPK' <;>
        cases hv2 : S.sig.verify pkSig (S.encodePQPKMsg pqpk') sigPQPK' <;>
          simp [Game.succProbability, freshMessage, h2, hne1, hne2, hv2,
            ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, pmf_norm]
    · have hne1 : S.encodeSPKMsg spk' ≠ S.encodeSPKMsg (spkB • S.g) :=
        fun heq => h1 (hSPKInj heq)
      have hne2 : S.encodeSPKMsg spk' ≠ S.encodePQPKMsg pqpkB := hDomSep _ _
      cases hv1 : S.sig.verify pkSig (S.encodeSPKMsg spk') sigSPK' <;>
      cases hv2 : S.sig.verify pkSig (S.encodePQPKMsg pqpk') sigPQPK' <;>
        simp [Game.succProbability, freshMessage, h1, hne1, hne2, hv1,
          ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure, pmf_norm]
  exact hTransfer.trans (add_le_add_left hEUF δ)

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
  let target (ikA ekA ikB : ZMod q) (ssPQ : K_PQ) : K :=
    S.hkdfCombine (spkM • (ikA • S.g)) (ikB • (ekA • S.g)) (spkM • (ekA • S.g)) none ssPQ
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hReal : Game.succProbability
      (ProbComp.eval (S.pqxdhUnverifiedKeyIndExperiment
        (S.pqxdhUnverifiedMITMAdversary spkM) false)) = 1 := by
    have hEval : ProbComp.eval (S.pqxdhUnverifiedKeyIndExperiment
          (S.pqxdhUnverifiedMITMAdversary spkM) false) = PMF.pure true := by
      simp only [pqxdhUnverifiedKeyIndExperiment, pqxdhUnverifiedMITMAdversary,
        pqxdhUnverifiedMITMPhase1, pqxdhUnverifiedMITMPhase2, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      have hInner (ikA ekA ikB : ZMod q) :
          ((ProbComp.eval S.pqKem.keyGen).bind fun ⟨pkM, skM⟩ =>
            (ProbComp.eval (S.pqKem.encaps pkM)).bind fun ⟨pqct, ssPQ⟩ =>
              ProbComp.eval (match S.pqKem.decaps skM pqct with
                | none => pure false
                | some ss' =>
                  pure (decide (S.hkdfCombine (ikA • (spkM • S.g)) (ekA • (ikB • S.g))
                    (ekA • (spkM • S.g)) none ssPQ = target ikA ekA ikB ss')))) =
            PMF.pure true := by
        refine (PMF.bind_congr_on_support _ _ _ fun ⟨pkM, skM⟩ hK =>
          (PMF.bind_congr_on_support _ _ _ fun ⟨pqct, ssPQ⟩ hE => ?_).trans
            (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
        dsimp only
        rw [hKEM (pkM, skM) hK (pqct, ssPQ) hE]
        simp only [target, hcomm ikA spkM, hcomm ekA ikB, hcomm ekA spkM, decide_true,
          ProbComp.eval_pure]
      dsimp only [target] at hInner
      simp_rw [hInner, PMF.bind_const]
    rw [hEval]
    simp [Game.succProbability]
  have hIdeal : Game.succProbability
      (ProbComp.eval (S.pqxdhUnverifiedKeyIndExperiment
        (S.pqxdhUnverifiedMITMAdversary spkM) true)) = (Fintype.card K : ℝ≥0)⁻¹ := by
    have hTrue : ProbComp.eval (S.pqxdhUnverifiedKeyIndExperiment
          (S.pqxdhUnverifiedMITMAdversary spkM) true) true = (Fintype.card K : ENNReal)⁻¹ := by
      simp only [pqxdhUnverifiedKeyIndExperiment, pqxdhUnverifiedMITMAdversary,
        pqxdhUnverifiedMITMPhase1, pqxdhUnverifiedMITMPhase2, ↓reduceIte, ProbComp.eval_bind,
        ProbComp.eval_uniform, ProbComp.eval_pure, pmf_norm]
      refine Probability.PMF.bind_apply_of_forall _ fun ikA =>
        Probability.PMF.bind_apply_of_forall _ fun ekA =>
          Probability.PMF.bind_apply_of_forall _ fun ikB => ?_
      have hSup :
          ((ProbComp.eval S.pqKem.keyGen).bind fun ⟨pkM, skM⟩ =>
            (ProbComp.eval (S.pqKem.encaps pkM)).bind fun ⟨pqct, _⟩ =>
              (PMF.uniformOfFintype K).bind fun key =>
                ProbComp.eval (match S.pqKem.decaps skM pqct with
                  | none => pure false
                  | some ss' => pure (decide (key = target ikA ekA ikB ss')))) =
          ((ProbComp.eval S.pqKem.keyGen).bind fun ⟨pkM, skM⟩ =>
            (ProbComp.eval (S.pqKem.encaps pkM)).bind fun ⟨pqct, ssPQ⟩ =>
              (PMF.uniformOfFintype K).bind fun key =>
                PMF.pure (decide (key = target ikA ekA ikB ssPQ))) := by
        refine PMF.bind_congr_on_support _ _ _ fun ⟨pkM, skM⟩ hK =>
          PMF.bind_congr_on_support _ _ _ fun ⟨pqct, ssPQ⟩ hE => ?_
        dsimp only
        rw [hKEM (pkM, skM) hK (pqct, ssPQ) hE]
        rfl
      dsimp only [target] at hSup
      rw [hSup]
      refine Probability.PMF.bind_apply_of_forall _ fun ⟨_, _⟩ =>
        Probability.PMF.bind_apply_of_forall _ fun ⟨_, ssPQ⟩ => ?_
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply]
      rw [tsum_eq_single
        (S.hkdfCombine (spkM • (ikA • S.g)) (ikB • (ekA • S.g)) (spkM • (ekA • S.g)) none ssPQ)]
      · simp
      · intro key hne
        simp [hne]
    simp only [Game.succProbability, hTrue, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast]
  have hle : (Fintype.card K : ℝ≥0)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Fintype.card_pos (α := K))
  rw [Experiment.advantage, Game.advantage_eq_tsub_of_le (by rw [hReal, hIdeal]; exact hle),
    hReal, hIdeal]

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
  have hv1 : S.sig.verify pkSig (S.encodeSPKMsg (spkB • S.g)) sigSPK = true :=
    hSig (pkSig, skSig) hSigK _ sigSPK hSPK
  have hv2 : S.sig.verify pkSig (S.encodePQPKMsg pkPQ) sigPQPK = true :=
    hSig (pkSig, skSig) hSigK _ sigPQPK hPQPK
  have hcomm (a b : ZMod q) : a • (b • S.g) = b • (a • S.g) := by
    rw [smul_smul, smul_smul, mul_comm]
  have hdh4 : (opkB.map (· • S.g)).map (ekA • ·) = opkB.map (· • (ekA • S.g)) := by
    cases opkB with
    | none => rfl
    | some o => simp only [Option.map_some, hcomm ekA o]
  constructor
  · intro out hOut
    simp only [pqxdhInitiator, pqxdhVerifyBundle, hv1, hv2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hOut
    obtain ⟨⟨pqct, ssPQ⟩, hEnc, rfl⟩ := hOut
    refine ⟨_, _, rfl, ?_⟩
    have hDec : S.pqKem.decaps skPQ pqct = some ssPQ := hKEM (pkPQ, skPQ) hPQ (pqct, ssPQ) hEnc
    dsimp only [pqxdhResponder]
    rw [hDec]
    dsimp only [Bind.bind, Option.bind]
    rw [← hColl, hcomm ikA₁ spkB, hcomm ekA ikB, hcomm ekA spkB, hdh4, hAEAD]
    rfl
  · intro out hOut
    simp only [pqxdhInitiator, pqxdhVerifyBundle, hv1, hv2, Bool.and_self, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hOut
    obtain ⟨⟨pqct, ssPQ⟩, hEnc, rfl⟩ := hOut
    refine ⟨_, _, _, rfl, ?_⟩
    have hDec : S.pqKem.decaps skPQ pqct = some ssPQ := hKEM (pkPQ, skPQ) hPQ (pqct, ssPQ) hEnc
    dsimp only [pqxdhResponder]
    rw [hDec]
    dsimp only [Bind.bind, Option.bind]
    rw [← hColl, hcomm ikA₁ spkB, hcomm ekA ikB, hcomm ekA spkB, hdh4,
      hADCheck _ m₀ _ _ 0 fun heq => hNe (hADInj _ _ _ heq)]

end Counterexamples

end PQXDHScheme

end Cslib.Crypto.Protocols.Handshake.PQXDH
