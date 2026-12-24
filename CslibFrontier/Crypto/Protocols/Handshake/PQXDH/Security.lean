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

1. **Honest agreement (`pqxdh_honest_agreement`, `pqxdh_honest_agreement_unused_opk`)**: under
   `pqKem.Correct`, `sig.Correct`, and `aead.Correct`, Alice and Bob agree on `(SK, AD, m₀)` in
   both 3-DH and 4-DH modes. `pqxdhVerifyBundle` and `pqxdhInitiator` verify Bob's bundle against
   Bob's authenticated expected signing key `expectedPKSig` (rejecting any bundle with
   `b.ikBSigPub ≠ expectedPKSig`, `pqxdhVerifyBundle_eq_false_of_ikBSigPub_ne`,
   `pqxdhInitiator_eq_pure_none_of_ikBSigPub_ne`), while `pqxdhResponder` checks `msg.usedOPK` so
   3-DH messages omit `DH4` even when Bob holds an unused `opkB` and `usedOPK = true` with
   `opkB = none` rejects (`pqxdhResponder_eq_none_of_usedOPK_none`).
2. **Classical pre-AEAD key-indistinguishability leg (`pqxdh_classical_keyInd_adv_le`, bridged to
   `pqxdhInitiator` via `eval_pqxdhClassicalInitiatorExperiment_eq`)**: even when Bob's PQ secret
   key `skPQ`, both long-term identity private keys `(ikA, ikB)`, and the one-time prekey scalar
   `opkB` are exposed to the distinguisher (prior to AEAD encryption of `initCiphertext` under `SK`
   and omitting bundle signatures from the view), distinguishing real `SK` from uniform `$ᵗ K`
   reduces to DDH on `(ekA, spkB)` (`DH3`), Dual-PRF security of `hkdfCombine` keyed by `dh3`, and
   `(if useOPK then 10 else 8) * δ` exponent-sampling transfer.
3. **Post-quantum pre-AEAD key-indistinguishability leg (`pqxdh_pq_keyInd_adv_le`, bridged to
   `pqxdhInitiator` via `eval_pqxdhPQInitiatorExperiment_eq`)**: even when *all* classical
   Diffie-Hellman private scalars `(ikA, ekA, ikB, spkB, opkB)` are exposed to a classical-I/O
   `ProbComp` distinguisher (modeling full discrete-log compromise; `Efficiency.lean` provides
   classical `IsPPTOn`/`IsOraclePPTOn` certificates rather than `Game.Quantum` QPT certificates),
   distinguishing pre-AEAD `SK` from uniform `$ᵗ K` reduces purely to `KEM.cpaExperiment` on
   `pqKem`, Dual-PRF security of `hkdfCombine` keyed by `ssPQ`, and exponent-sampling transfer
   (`8 * δ` without `OPK_B`, `10 * δ` with `OPK_B`).
4. **Best-of-both-worlds hybrid pre-AEAD key indistinguishability (`pqxdh_hybrid_keyInd_adv_le`,
   bridged to `pqxdhInitiator` via `eval_pqxdhHybridInitiatorExperiment_eq`)**: for a passive
   distinguisher observing only the public DH and PQKEM keys `(IK_A, EK_A, IK_B, SPK_B, OPK_B?,
   PK_PQ)` and PQKEM ciphertext `CT_PQ` (excluding `initCiphertext`, which is encrypted under `SK`,
   and excluding bundle signatures `ikBSigPub`/`sigSPK`/`sigPQPK`), the pre-AEAD `SK`
   distinguishing advantage is bounded by `min classicalBound pqBound`, remaining small whenever
   *either* the classical DH leg *or* the post-quantum KEM leg is secure.
5. **Active prekey-bundle authentication (`pqxdh_active_bundleAuth_adv_le`)**: any active server
   outputting a candidate `PQXDHPrekeyBundle` `b'` with `b'.spkBPub ≠ SPK_B` or `b'.pqpkB ≠ PQPK_B`
   that passes `S.pqxdhVerifyBundle pkSig b'` (requiring `b'.ikBSigPub = pkSig` and valid signatures
   under Bob's pinned `pkSig`) breaks `Signature.Scheme.eufCmaExperiment` (under domain separation
   and injectivity of `encodeSPKMsg` and `encodePQPKMsg`).

## Minimal defensive counterexamples

1. **Omitted SPK/PQPK signature check (`pqxdh_omitted_sigCheck_mitm_counterexample`)**: if Alice
   skips `pqxdhVerifyBundle`, an explicit active MITM attacker substituting its own
   `(spkM • g, pkM)` recovers Alice's exact `SK` whenever Bob's long-term identity scalar `ikB`
   is later compromised (exposed to `phase2`), achieving exact advantage `1 - (Fintype.card K)⁻¹`
   and destroying both Post-Quantum security and Forward Secrecy.
2. **Omitted `AD = Encode(IK_A) ∥ Encode(IK_B)` (`pqxdh_omitted_ad_misbinding_counterexample` and
   `pqxdh_ad_misbinding_rejects_of_aead_reject`)**: on an actual `PQXDHInitialMessage`
   re-attributed from `ikA₁ • g` to `ikA₂Pub ≠ ikA₁ • g` under `spkB • (ikA₁ • g) = spkB • ikA₂Pub`
   (either degenerate `spkB = 0` in a prime-order group, or a cofactor-torsion shift
   `ikA₂Pub = ikA₁ • g + T` outside `⟨g⟩` annihilated by clamped `spkB`), omitting `AD`
   (`SConst := { S with encodeAD := fun _ _ => ad₀ }`) causes `pqxdhResponder` to accept with
   plaintext `m₀` for *every* correct AEAD (including compressing-tag AEADs with `|CT| < |AD|`),
   whereas under `S` any session whose derived `sk` does not suffer an AEAD tag collision between
   `encodeAD (ikA₁ • g) (ikB • g)` and `encodeAD ikA₂Pub (ikB • g)` at nonce `0` rejects (`= none`).

## Model scope

Reductions are concrete `ℝ≥0` bounds in the algebraic fixed-group model parameterized by a
fair-coin exponent sampler `sampleExp` (`CloseTo ($ᵗ ZMod q) sampleExp δ`); uniform
`(1^n, d)`-indexed strict-PPT and strict oracle-PPT efficiency certificates for every reduction
over `PrimeOrderGroupFamily` live in `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`.
This models single-session PQXDH initial key agreement (not multi-session Double Ratchet
continuation or key-server equivocation). Because the algebraic `PQXDHScheme` separates the DH
group `G` from the abstract signature key type `PK_Sig` (whereas Signal XEdDSA derives both from
one Curve25519 identity key `IK_B`), Alice supplies Bob's authenticated expected signing key
`expectedPKSig : PK_Sig` to `pqxdhVerifyBundle` and `pqxdhInitiator`, rejecting any bundle whose
`b.ikBSigPub ≠ expectedPKSig`.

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

/-- Verify Bob's prekey bundle against Bob's authenticated expected signature verification key
`expectedPKSig`: checks `b.ikBSigPub = expectedPKSig` and verifies both prekey signatures
(`sigSPK` on `SPK_B` and `sigPQPK` on `PQPK_B`) under `expectedPKSig`. -/
@[expose] def pqxdhVerifyBundle [DecidableEq PK_Sig] (expectedPKSig : PK_Sig)
    (b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig) : Bool :=
  decide (b.ikBSigPub = expectedPKSig) &&
    S.sig.verify expectedPKSig (S.encodeSPKMsg b.spkBPub) b.sigSPK &&
    S.sig.verify expectedPKSig (S.encodePQPKMsg b.pqpkB) b.sigPQPK

omit [AddCommGroup G] [Module (ZMod q) G] in
/-- Any bundle whose advertised signing key `b.ikBSigPub` differs from Bob's pinned
`expectedPKSig` is rejected by `pqxdhVerifyBundle`, even when self-signed under `b.ikBSigPub`. -/
theorem pqxdhVerifyBundle_eq_false_of_ikBSigPub_ne [DecidableEq PK_Sig]
    {expectedPKSig : PK_Sig} {b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig}
    (hne : b.ikBSigPub ≠ expectedPKSig) :
    S.pqxdhVerifyBundle expectedPKSig b = false := by
  simp only [pqxdhVerifyBundle, decide_eq_false hne, Bool.false_and]

/-- Alice's probabilistic PQXDH initiation step: verifies Bob's bundle against Bob's authenticated
expected signature verification key `expectedPKSig` (`pqxdhVerifyBundle`), encapsulates under
`b.pqpkB`, computes `DH1..DH3 [∥ DH4]` and `SK = hkdfCombine ...`, forms
`AD = encodeAD IK_A IK_B`, and AEAD-encrypts `m₀`. -/
@[expose] def pqxdhInitiator [DecidableEq PK_Sig] (ikA ekA : ZMod q) (expectedPKSig : PK_Sig)
    (b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig)
    (m₀ : M) : ProbComp (Option (PQXDHInitialMessage G CT_PQ CT × K × AD)) := do
  if !S.pqxdhVerifyBundle expectedPKSig b then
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

/-- Any bundle whose advertised signing key `b.ikBSigPub` differs from Bob's pinned
`expectedPKSig` causes `pqxdhInitiator` to abort (`= pure none`). -/
theorem pqxdhInitiator_eq_pure_none_of_ikBSigPub_ne [DecidableEq PK_Sig]
    (ikA ekA : ZMod q) {expectedPKSig : PK_Sig} {b : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig}
    (m₀ : M) (hne : b.ikBSigPub ≠ expectedPKSig) :
    S.pqxdhInitiator ikA ekA expectedPKSig b m₀ = pure none := by
  simp only [pqxdhInitiator, S.pqxdhVerifyBundle_eq_false_of_ikBSigPub_ne hne,
    Bool.not_false, ↓reduceIte]

/-- Bob's deterministic PQXDH reception step: decapsulates `msg.pqct`, checks `msg.usedOPK`
(omitting `DH4` when `msg.usedOPK = false`, requiring `opkB = some o` when `msg.usedOPK = true`, and
returning `none` when `msg.usedOPK = true` with `opkB = none`), recomputes `DH1..DH3 [∥ DH4]`,
derives `SK` and `AD`, and AEAD-decrypts the initial ciphertext. -/
@[expose] def pqxdhResponder (ikB spkB : ZMod q) (opkB : Option (ZMod q)) (skPQ : SK_PQ)
    (msg : PQXDHInitialMessage G CT_PQ CT) : Option (PQXDHSession K AD M) := do
  let ssPQ ← S.pqKem.decaps skPQ msg.pqct
  let dh1 := spkB • msg.ikAPub
  let dh2 := ikB • msg.ekAPub
  let dh3 := spkB • msg.ekAPub
  let dh4 ← if msg.usedOPK then opkB.map fun o => some (o • msg.ekAPub) else some none
  let sk := S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ
  let ad := S.encodeAD msg.ikAPub (ikB • S.g)
  let m₀ ← S.aead.decrypt sk msg.initCiphertext ad 0
  return ⟨sk, ad, m₀⟩

/-- Whenever `msg.usedOPK = true` but Bob supplies `opkB = none`, `pqxdhResponder`
unconditionally rejects (`= none`). -/
theorem pqxdhResponder_eq_none_of_usedOPK_none (ikB spkB : ZMod q) (skPQ : SK_PQ)
    (msg : PQXDHInitialMessage G CT_PQ CT) (hUsed : msg.usedOPK = true) :
    S.pqxdhResponder ikB spkB none skPQ msg = none := by
  simp only [pqxdhResponder, hUsed, ↓reduceIte, Option.map_none, Bind.bind, Option.bind]
  cases S.pqKem.decaps skPQ msg.pqct <;> rfl

private theorem pqxdh_responder_of_initiator_support [DecidableEq PK_Sig]
    (hKEM : S.pqKem.Correct) (hSig : S.sig.Correct)
    (ikA₁ ekA ikB spkB : ZMod q) (ikA₂Pub : G) (bundleOPK respOPK : Option (ZMod q)) (m₀ : M)
    (hOPK : ∀ o, bundleOPK = some o → respOPK = some o)
    (hColl : spkB • (ikA₁ • S.g) = spkB • ikA₂Pub)
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support)
    {out : Option (PQXDHInitialMessage G CT_PQ CT × K × AD)}
    (hOut : out ∈ (ProbComp.eval (S.pqxdhInitiator ikA₁ ekA pkSig
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, bundleOPK.map (· • S.g), pkPQ, sigPQPK⟩ m₀)).support) :
    ∃ msg pqct ssPQ,
      (pqct, ssPQ) ∈ (ProbComp.eval (S.pqKem.encaps pkPQ)).support ∧
      let sk := S.hkdfCombine (ikA₁ • (spkB • S.g)) (ekA • (ikB • S.g)) (ekA • (spkB • S.g))
        ((bundleOPK.map (· • S.g)).map (ekA • ·)) ssPQ
      out = some (msg, sk, S.encodeAD (ikA₁ • S.g) (ikB • S.g)) ∧
      msg.ikAPub = ikA₁ • S.g ∧
      S.pqxdhResponder ikB spkB respOPK skPQ { msg with ikAPub := ikA₂Pub } =
        (S.aead.decrypt sk (S.aead.encrypt sk m₀ (S.encodeAD (ikA₁ • S.g) (ikB • S.g)) 0)
          (S.encodeAD ikA₂Pub (ikB • S.g)) 0).map
          fun m => ⟨sk, S.encodeAD ikA₂Pub (ikB • S.g), m⟩ := by
  have hv1 := hSig _ hSigK _ _ hSPK
  have hv2 := hSig _ hSigK _ _ hPQPK
  supp_cases hOut [pqxdhInitiator, pqxdhVerifyBundle, decide_true, hv1, hv2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true] with ⟨⟨pqct, ssPQ⟩, hEnc, rfl⟩
  refine ⟨_, pqct, ssPQ, hEnc, rfl, rfl, ?_⟩
  rcases bundleOPK with _ | o
  · simp only [pqxdhResponder, Bind.bind, Option.bind, hKEM _ hPQ _ hEnc, Option.map_none,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ← hColl, smul_smul, mul_comm spkB ikA₁,
      mul_comm ikB ekA, mul_comm spkB ekA]
    cases S.aead.decrypt _ _ _ 0 <;> rfl
  · rw [hOPK o rfl]
    simp only [pqxdhResponder, Bind.bind, Option.bind, hKEM _ hPQ _ hEnc, Option.map_some,
      Option.isSome_some, ↓reduceIte, ← hColl, smul_smul, mul_comm spkB ikA₁, mul_comm ikB ekA,
      mul_comm spkB ekA, mul_comm o ekA]
    cases S.aead.decrypt _ _ _ 0 <;> rfl

/-- **Honest agreement for algebraic PQXDH**: under `pqKem.Correct`, `sig.Correct`, and
`aead.Correct`, for every key tuple (both with and without `OPK_B`), every supported execution of
`pqxdhInitiator` succeeds and `pqxdhResponder` recovers the exact same `(SK, AD, m₀)`. -/
theorem pqxdh_honest_agreement [DecidableEq PK_Sig] (hKEM : S.pqKem.Correct) (hSig : S.sig.Correct)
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
    (hOut : out ∈ (ProbComp.eval (S.pqxdhInitiator ikA ekA pkSig
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩ m₀)).support) :
    ∃ msg sk ad, out = some (msg, sk, ad) ∧
      S.pqxdhResponder ikB spkB opkB skPQ msg = some ⟨sk, ad, m₀⟩ := by
  obtain ⟨msg, _, _, _, rfl, hik, hresp⟩ :=
    S.pqxdh_responder_of_initiator_support hKEM hSig ikA ekA ikB spkB (ikA • S.g) opkB opkB m₀
      (fun _ h => h) rfl hPQ hSigK hSPK hPQPK hOut
  refine ⟨msg, _, _, rfl, ?_⟩
  rw [← hik] at hresp
  rw [hresp, hAEAD, Option.map_some, hik]

/-- **3-DH agreement when Bob holds an unused `OPK_B`**: when Alice initiates against a prekey
bundle with `opkBPub = none` (setting `msg.usedOPK = false`), `pqxdhResponder` ignores any unused
`opkB` scalar held by Bob and recovers the exact same 3-DH `(SK, AD, m₀)`. -/
theorem pqxdh_honest_agreement_unused_opk [DecidableEq PK_Sig] (hKEM : S.pqKem.Correct)
    (hSig : S.sig.Correct) (hAEAD : S.aead.Correct)
    (ikA ekA ikB spkB : ZMod q) (opkB : Option (ZMod q)) (m₀ : M)
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support)
    {out : Option (PQXDHInitialMessage G CT_PQ CT × K × AD)}
    (hOut : out ∈ (ProbComp.eval (S.pqxdhInitiator ikA ekA pkSig
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, none, pkPQ, sigPQPK⟩ m₀)).support) :
    ∃ msg sk ad, out = some (msg, sk, ad) ∧
      S.pqxdhResponder ikB spkB opkB skPQ msg = some ⟨sk, ad, m₀⟩ := by
  obtain ⟨msg, _, _, _, rfl, hik, hresp⟩ :=
    S.pqxdh_responder_of_initiator_support hKEM hSig ikA ekA ikB spkB (ikA • S.g) none opkB m₀
      (by rintro _ ⟨⟩) rfl hPQ hSigK hSPK hPQPK hOut
  refine ⟨msg, _, _, rfl, ?_⟩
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

/-- Classical-leg pre-AEAD PQXDH key-indistinguishability experiment (even with `skPQ, ikA, ikB,
opkB` leaked, prior to encrypting `initCiphertext` under `SK`). -/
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

/-- Classical-leg PQXDH key-indistinguishability experiment executing `S.pqxdhInitiator` on an
honestly generated and signed prekey bundle and projecting out `initCiphertext` and bundle
signatures; any abort returns `ideal` so a reject-all scheme cannot collapse both worlds to zero
advantage. -/
@[expose] noncomputable def pqxdhClassicalInitiatorExperiment [DecidableEq PK_Sig]
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, skPQ) ← S.pqKem.keyGen
  let (pkSig, skSig) ← S.sig.keyGen
  let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g))
  let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pkPQ)
  let bundle : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig :=
    ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
  match ← S.pqxdhInitiator ikA ekA pkSig bundle m₀ with
  | none => return ideal
  | some (msg, sk, _) =>
    let key ← if ideal then $ᵗ K else pure sk
    A ⟨ikA, ikB, opkB, bundle.pqpkB, skPQ, msg.ekAPub, bundle.spkBPub, msg.pqct, key⟩

omit [NeZero q] [Fintype G] [DecidableEq G] [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ]
  [Fintype K] [Nonempty K] in
private theorem eval_signBundle_pqxdhInitiator [DecidableEq PK_Sig] {α : Type}
    (hSig : S.sig.Correct)
    (ikA ekA ikB spkB : ZMod q) (opkB : Option (ZMod q)) (pkPQ : PK_PQ) (m₀ : M)
    (cont : Option (PQXDHInitialMessage G CT_PQ CT × K × AD) → PMF α) :
    ((ProbComp.eval S.sig.keyGen).bind fun pkskSig =>
      (ProbComp.eval (S.sig.sign pkskSig.2 (S.encodeSPKMsg (spkB • S.g)))).bind fun sigSPK =>
        (ProbComp.eval (S.sig.sign pkskSig.2 (S.encodePQPKMsg pkPQ))).bind fun sigPQPK =>
          (ProbComp.eval (S.pqxdhInitiator ikA ekA pkskSig.1
            ⟨ikB • S.g, pkskSig.1, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
            m₀)).bind cont) =
    (ProbComp.eval (S.pqKem.encaps pkPQ)).bind fun ctss =>
      let sk := S.hkdfCombine ((ikA * spkB) • S.g) ((ekA * ikB) • S.g) ((ekA * spkB) • S.g)
        (opkB.map fun o => (ekA * o) • S.g) ctss.2
      let ad := S.encodeAD (ikA • S.g) (ikB • S.g)
      let ct := S.aead.encrypt sk m₀ ad 0
      cont (some (⟨ikA • S.g, ekA • S.g, ctss.1, ct, (opkB.map (· • S.g)).isSome⟩, sk, ad)) := by
  have hconst {β : Type} (μ : PMF β) (f : β → PMF α) (c : PMF α)
      (h : ∀ b ∈ μ.support, f b = c) : μ.bind f = c :=
    (PMF.bind_congr_on_support μ f (fun _ => c) h).trans (PMF.bind_const μ c)
  have hdh4 : (opkB.map (· • S.g)).map (ekA • ·) = opkB.map fun o => (ekA * o) • S.g := by
    cases opkB <;> simp only [Option.map_none, Option.map_some, smul_smul]
  refine hconst _ _ _ fun ⟨pkSig, skSig⟩ hK => hconst _ _ _ fun sigSPK hS1 =>
    hconst _ _ _ fun sigPQPK hS2 => ?_
  have hv1 := hSig _ hK _ _ hS1
  have hv2 := hSig _ hK _ _ hS2
  simp only [pqxdhInitiator, pqxdhVerifyBundle, decide_true, hv1, hv2, Bool.and_self, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, pmf_norm, smul_smul, hdh4]

omit [Fintype G] [DecidableEq G] [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ] in
/-- Under `S.sig.Correct`, `pqxdhClassicalInitiatorExperiment` (running `pqxdhInitiator` on an
honestly signed bundle and projecting out `initCiphertext`) has the exact same output distribution
as `pqxdhClassicalKeyIndExperiment` in both real (`ideal = false`) and ideal (`ideal = true`)
worlds. -/
theorem eval_pqxdhClassicalInitiatorExperiment_eq [DecidableEq PK_Sig] (hSig : S.sig.Correct)
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K) (ideal : Bool) :
    ProbComp.eval (S.pqxdhClassicalInitiatorExperiment useOPK m₀ A ideal) =
      ProbComp.eval (S.pqxdhClassicalKeyIndExperiment useOPK A ideal) := by
  simp only [pqxdhClassicalInitiatorExperiment, pqxdhClassicalKeyIndExperiment,
    ProbComp.eval_uniform, pmf_norm]
  peel_binds ikA ekA ikB spkB opkB pksk
  simpa only using S.eval_signBundle_pqxdhInitiator hSig ikA ekA ikB spkB opkB pksk.1 m₀ _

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
/-- Concrete classical-leg pre-AEAD key-indistinguishability reduction bound
(`pqxdh_classical_keyInd_adv_le`, fixed-parameter algebraic reduction lemma): even when `skPQ`,
`ikA`, `ikB`, and `opkB` are all exposed (prior to encrypting `initCiphertext` under `SK`),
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

/-- View for the post-quantum pre-AEAD key-indistinguishability leg: exposes *all* classical
Diffie-Hellman private scalars `(ikA, ekA, ikB, spkB, opkB)` (modeling discrete-log compromise of
X25519), together with `(PK_PQ, CT_PQ)` and pre-AEAD challenge key `SK` (excluding
`initCiphertext`). -/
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

/-- Post-quantum-leg classical-I/O `ProbComp` distinguisher (given all classical DH scalars). -/
abbrev PQXDHPQAdversary (q : ℕ) (PK_PQ CT_PQ K : Type) :=
  PQXDHPQView q PK_PQ CT_PQ K → Experiment

/-- Post-quantum-leg pre-AEAD PQXDH key-indistinguishability experiment (even with all classical DH
scalars `(ikA, ekA, ikB, spkB, opkB)` leaked, prior to encrypting `initCiphertext` under `SK`). -/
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

/-- Post-quantum-leg PQXDH key-indistinguishability experiment executing `S.pqxdhInitiator` on an
honestly generated and signed prekey bundle and projecting out `initCiphertext` and bundle
signatures; any abort returns `ideal` so a reject-all scheme cannot collapse both worlds to zero
advantage. -/
@[expose] noncomputable def pqxdhPQInitiatorExperiment [DecidableEq PK_Sig]
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, _) ← S.pqKem.keyGen
  let (pkSig, skSig) ← S.sig.keyGen
  let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g))
  let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pkPQ)
  let bundle : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig :=
    ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
  match ← S.pqxdhInitiator ikA ekA pkSig bundle m₀ with
  | none => return ideal
  | some (msg, sk, _) =>
    let key ← if ideal then $ᵗ K else pure sk
    A ⟨ikA, ekA, ikB, spkB, opkB, bundle.pqpkB, msg.pqct, key⟩

omit [Fintype G] [DecidableEq G] [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ] in
/-- Under `S.sig.Correct`, `pqxdhPQInitiatorExperiment` (running `pqxdhInitiator` on an honestly
signed bundle and projecting out `initCiphertext`) has the exact same output distribution as
`pqxdhPQKeyIndExperiment` in both real (`ideal = false`) and ideal (`ideal = true`) worlds. -/
theorem eval_pqxdhPQInitiatorExperiment_eq [DecidableEq PK_Sig] (hSig : S.sig.Correct)
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K) (ideal : Bool) :
    ProbComp.eval (S.pqxdhPQInitiatorExperiment useOPK m₀ A ideal) =
      ProbComp.eval (S.pqxdhPQKeyIndExperiment useOPK A ideal) := by
  simp only [pqxdhPQInitiatorExperiment, pqxdhPQKeyIndExperiment, ProbComp.eval_uniform, pmf_norm]
  peel_binds ikA ekA ikB spkB opkB pksk
  simpa only using S.eval_signBundle_pqxdhInitiator hSig ikA ekA ikB spkB opkB pksk.1 m₀ _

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
/-- Concrete post-quantum-leg pre-AEAD key-indistinguishability reduction bound
(`pqxdh_pq_keyInd_adv_le`, fixed-parameter algebraic reduction lemma): even when *all* classical
Diffie-Hellman private scalars `(ikA, ekA, ikB, spkB, opkB)` are exposed to a classical-I/O
`ProbComp` distinguisher (prior to encrypting `initCiphertext` under `SK`), distinguishing real
`SK` from uniform `$ᵗ K` reduces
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

/-- Passive pre-AEAD hybrid eavesdropper view observing only the public DH and PQKEM keys
`(IK_A, EK_A, IK_B, SPK_B, OPK_B?, PK_PQ)`, the PQKEM ciphertext `CT_PQ`, and the challenge key
`SK` (excluding `initCiphertext`, which is encrypted under `SK`, and excluding bundle signatures
`ikBSigPub`, `sigSPK`, and `sigPQPK`). -/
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

/-- Passive pre-AEAD hybrid PQXDH distinguisher. -/
abbrev PQXDHHybridAdversary (G PK_PQ CT_PQ K : Type) :=
  PQXDHHybridView G PK_PQ CT_PQ K → Experiment

/-- Passive pre-AEAD hybrid PQXDH key-indistinguishability experiment. -/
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

/-- Passive pre-AEAD hybrid PQXDH key-indistinguishability experiment executing `S.pqxdhInitiator`
on an honestly generated and signed prekey bundle and projecting out `initCiphertext` and bundle
signatures; any abort returns `ideal` so a reject-all scheme cannot collapse both worlds to zero
advantage. -/
@[expose] noncomputable def pqxdhHybridInitiatorExperiment [DecidableEq PK_Sig]
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) (ideal : Bool) : Experiment := do
  let ikA ← $ᵗ ZMod q
  let ekA ← $ᵗ ZMod q
  let ikB ← $ᵗ ZMod q
  let spkB ← $ᵗ ZMod q
  let opkB ← sampleOptScalar ($ᵗ ZMod q) useOPK
  let (pkPQ, _) ← S.pqKem.keyGen
  let (pkSig, skSig) ← S.sig.keyGen
  let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g))
  let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pkPQ)
  let bundle : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig :=
    ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
  match ← S.pqxdhInitiator ikA ekA pkSig bundle m₀ with
  | none => return ideal
  | some (msg, sk, _) =>
    let key ← if ideal then $ᵗ K else pure sk
    A ⟨msg.ikAPub, msg.ekAPub, bundle.ikBPub, bundle.spkBPub, bundle.opkBPub,
      bundle.pqpkB, msg.pqct, key⟩

omit [Fintype G] [DecidableEq G] [Fintype K_PQ] [Nonempty K_PQ] [DecidableEq K_PQ] in
/-- Under `S.sig.Correct`, `pqxdhHybridInitiatorExperiment` (running `pqxdhInitiator` on an honestly
signed bundle and projecting out `initCiphertext` and bundle signatures) has the exact same output
distribution as `pqxdhHybridKeyIndExperiment` in both real (`ideal = false`) and ideal
(`ideal = true`) worlds. -/
theorem eval_pqxdhHybridInitiatorExperiment_eq [DecidableEq PK_Sig] (hSig : S.sig.Correct)
    (useOPK : Bool) (m₀ : M)
    (A : PQXDHHybridAdversary G PK_PQ CT_PQ K) (ideal : Bool) :
    ProbComp.eval (S.pqxdhHybridInitiatorExperiment useOPK m₀ A ideal) =
      ProbComp.eval (S.pqxdhHybridKeyIndExperiment useOPK A ideal) := by
  simp only [pqxdhHybridInitiatorExperiment, pqxdhHybridKeyIndExperiment,
    ProbComp.eval_uniform, pmf_norm]
  peel_binds ikA ekA ikB spkB opkB pksk
  simpa only using S.eval_signBundle_pqxdhInitiator hSig ikA ekA ikB spkB opkB pksk.1 m₀ _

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

/-- Concrete best-of-both-worlds hybrid pre-AEAD key-indistinguishability reduction bound
(`pqxdh_hybrid_keyInd_adv_le`, fixed-parameter algebraic reduction lemma): for any passive
distinguisher `A` on `PQXDHHybridView` (observing the public DH/PQKEM keys and `CT_PQ` prior to
AEAD encryption of `initCiphertext` under `SK`, and omitting bundle signatures, in either 3-DH or
4-DH mode), the distinguishing advantage is bounded by the *minimum* of the classical (DDH +
classical Dual-PRF) bound and the post-quantum (KEM-CPA + PQ Dual-PRF) bound. Uniform `(1^n, d)`
strict-PPT certificates for the reductions live in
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

/-- Active prekey-bundle tampering adversary: receives Bob's pinned signature verification key and
honest signed prekeys `(pkSig, SPK_B, sigSPK, PQPK_B, sigPQPK)` and outputs a candidate tampered
prekey bundle `b'` (including an adversary-chosen `b'.ikBSigPub`). -/
abbrev PQXDHBundleAuthAdversary (G PK_PQ PK_Sig Sig : Type) :=
  PK_Sig → G → Sig → PK_PQ → Sig → ProbComp (PQXDHPrekeyBundle G PK_PQ PK_Sig Sig)

section BundleAuth

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] [DecidableEq PK_PQ] [DecidableEq PK_Sig] [DecidableEq Msg_Sig] [Inhabited Sig]
  (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)

/-- Active prekey-bundle authentication experiment: Bob publishes honestly signed
`(SPK_B, PQPK_B)` under `pkSig`, and `A` wins iff its candidate bundle `b'` passes Alice's
`S.pqxdhVerifyBundle pkSig b'` check (requiring `b'.ikBSigPub = pkSig` and valid signatures under
`pkSig`) while substituting `b'.spkBPub ≠ SPK_B` or `b'.pqpkB ≠ PQPK_B`. -/
@[expose] noncomputable def pqxdhBundleAuthExperiment
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig) : Experiment := do
  let (pkSig, skSig) ← S.sig.keyGen
  let spkB ← $ᵗ ZMod q
  let spkBPub := spkB • S.g
  let (pqpkB, _) ← S.pqKem.keyGen
  let sigSPK ← S.sig.sign skSig (S.encodeSPKMsg spkBPub)
  let sigPQPK ← S.sig.sign skSig (S.encodePQPKMsg pqpkB)
  let b' ← A pkSig spkBPub sigSPK pqpkB sigPQPK
  return S.pqxdhVerifyBundle pkSig b' &&
    (decide (b'.spkBPub ≠ spkBPub) || decide (b'.pqpkB ≠ pqpkB))

omit [DecidableEq PK_Sig] in
/-- Explicit EUF-CMA forger reducing active prekey-bundle tampering to `S.sig.eufCmaExperiment`. -/
@[expose] def pqxdhBundleAuthToEUFCMA (sampleExp : ProbComp (ZMod q))
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig) :
    Signature.Forger PK_Sig Msg_Sig Sig := fun pkSig => do
  let spkB ← ProbOracleComp.sample sampleExp
  let spkBPub := spkB • S.g
  let (pqpkB, _) ← ProbOracleComp.sample S.pqKem.keyGen
  let sigSPK ← ProbOracleComp.query (S.encodeSPKMsg spkBPub)
  let sigPQPK ← ProbOracleComp.query (S.encodePQPKMsg pqpkB)
  let b' ← ProbOracleComp.sample (A pkSig spkBPub sigSPK pqpkB sigPQPK)
  if b'.spkBPub ≠ spkBPub then
    return (S.encodeSPKMsg b'.spkBPub, b'.sigSPK)
  else
    return (S.encodePQPKMsg b'.pqpkB, b'.sigPQPK)

/-- Concrete active prekey-bundle authentication reduction bound (`pqxdh_active_bundleAuth_adv_le`,
fixed-parameter algebraic reduction lemma): under domain separation
(`encodeSPKMsg x ≠ encodePQPKMsg y`) and injectivity of both message encoders, the probability that
an active server tricks Alice into accepting a bundle `b'` via `S.pqxdhVerifyBundle pkSig b'` with
substituted `b'.spkBPub ≠ SPK_B` or `b'.pqpkB ≠ PQPK_B` is bounded by `S.sig.eufCmaExperiment`
plus `δ`. Uniform `(1^n, d)` strict oracle-PPT certificates for the reduction live in
`CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Efficiency`. -/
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
              Game.succProbability_bind_mono_on_support _ fun b' _ => ?_
    cases h : (S.pqxdhVerifyBundle pkSig b' &&
      (decide (b'.spkBPub ≠ spkB • S.g) || decide (b'.pqpkB ≠ pqpkB)))
    · simp [Game.succProbability]
    · simp only [pqxdhVerifyBundle, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, hVerSPK⟩, hVerPQPK⟩, hDiff⟩ := h
      split_ifs with h1
      · simp [Game.succProbability, freshMessage, hVerSPK, hSPKInj.ne h1, hDomSep, runWith_norm,
          pmf_norm]
      · simp [Game.succProbability, freshMessage, hVerPQPK, hPQInj.ne (hDiff.resolve_left h1),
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
the signature check `pqxdhVerifyBundle` on Bob's prekey bundle `(SPK_B, PQPK_B)` and Bob's static
classical DH scalar `ikB` is later compromised / recovered (passed to `phase2` by
`pqxdhUnverifiedKeyIndExperiment`), then for any `spkM : ZMod q` and any correct `pqKem` (regardless
of `pqKem`'s post-quantum security), `pqxdhUnverifiedMITMAdversary spkM` recovers Alice's exact
`SK` with probability `1` and achieves exact distinguishing advantage `1 - (Fintype.card K)⁻¹`. -/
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
/-- **Defensive Counterexample 2a (`pqxdh_omitted_ad_misbinding_counterexample`)**: unconditional
identity-misbinding attack against a PQXDH variant omitting associated data
(`SConst := { S with encodeAD := fun _ _ => ad₀ }`), valid for *every* correct AEAD (including
standard 128-bit-tag and 256-bit-tag AEADs with `|CT| < |AD|`). Whenever `ikA₁ • g ≠ ikA₂Pub` and
`spkB • (ikA₁ • g) = spkB • ikA₂Pub` (either degenerate `spkB = 0` in a prime-order group where
`c ↦ c • g` is bijective, or a cofactor-torsion shift `ikA₂Pub = ikA₁ • g + T` outside `⟨g⟩`
annihilated by clamped `spkB` with `spkB • g ≠ 0`), re-attributing Alice's `PQXDHInitialMessage`
to `{ msg with ikAPub := ikA₂Pub }` is accepted by `SConst.pqxdhResponder` with `(sk, ad₀, m₀)`. -/
theorem pqxdh_omitted_ad_misbinding_counterexample [DecidableEq PK_Sig] (hKEM : S.pqKem.Correct)
    (hSig : S.sig.Correct) (hAEAD : S.aead.Correct)
    (ikA₁ ekA ikB spkB : ZMod q) (ikA₂Pub : G) (opkB : Option (ZMod q)) (m₀ : M) (ad₀ : AD)
    (hNe : ikA₁ • S.g ≠ ikA₂Pub)
    (hColl : spkB • (ikA₁ • S.g) = spkB • ikA₂Pub)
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
    ∀ out ∈ (ProbComp.eval (SConst.pqxdhInitiator ikA₁ ekA pkSig bundle m₀)).support,
      ∃ msg sk, out = some (msg, sk, ad₀) ∧
        msg.ikAPub ≠ ikA₂Pub ∧
        SConst.pqxdhResponder ikB spkB opkB skPQ { msg with ikAPub := ikA₂Pub } =
          some ⟨sk, ad₀, m₀⟩ := by
  intro bundle SConst out hOut
  obtain ⟨msg, _, _, _, rfl, hik, hresp⟩ :=
    PQXDHScheme.pqxdh_responder_of_initiator_support SConst
      hKEM hSig ikA₁ ekA ikB spkB ikA₂Pub opkB opkB m₀ (fun _ h => h) hColl
      hPQ hSigK hSPK hPQPK hOut
  refine ⟨msg, _, rfl, hik ▸ hNe, ?_⟩
  rw [hresp, hAEAD, Option.map_some]

omit [NeZero q] [Fintype K] [Nonempty K] [DecidableEq K] in
/-- **Defensive Counterexample 2b (`pqxdh_ad_misbinding_rejects_of_aead_reject`)**: pointwise
session-rejection step for `S` against the identity-misbinding re-attribution
`{ msg with ikAPub := ikA₂Pub }` under `spkB • (ikA₁ • g) = spkB • ikA₂Pub`. Rather than assuming
global AD-injectivity of `aead.encrypt` (`∀ ad₁ ≠ ad₂, decrypt ... = none`, which fails by
pigeonhole whenever `|CT| < |AD|`), this step assumes pointwise AEAD rejection `hReject` only at the
session's derived `sk` and the specific pair `(encodeAD (ikA₁ • g) (ikB • g), encodeAD ikA₂Pub
(ikB • g))` at nonce `0` (bounding tag-collision probability over random `sk` requires reducing to
1-query `NonceCipher.CiphertextIntegrity` plus key indistinguishability of `sk`). -/
theorem pqxdh_ad_misbinding_rejects_of_aead_reject [DecidableEq PK_Sig] (hKEM : S.pqKem.Correct)
    (hSig : S.sig.Correct) (hAEAD : S.aead.Correct)
    (ikA₁ ekA ikB spkB : ZMod q) (ikA₂Pub : G) (opkB : Option (ZMod q)) (m₀ : M)
    (hColl : spkB • (ikA₁ • S.g) = spkB • ikA₂Pub)
    {pkPQ : PK_PQ} {skPQ : SK_PQ}
    (hPQ : (pkPQ, skPQ) ∈ (ProbComp.eval S.pqKem.keyGen).support)
    {pkSig : PK_Sig} {skSig : SK_Sig}
    (hSigK : (pkSig, skSig) ∈ (ProbComp.eval S.sig.keyGen).support)
    {sigSPK sigPQPK : Sig}
    (hSPK : sigSPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodeSPKMsg (spkB • S.g)))).support)
    (hPQPK : sigPQPK ∈ (ProbComp.eval (S.sig.sign skSig (S.encodePQPKMsg pkPQ))).support)
    (hReject : ∀ pqct ssPQ, (pqct, ssPQ) ∈ (ProbComp.eval (S.pqKem.encaps pkPQ)).support →
      let sk := S.hkdfCombine (ikA₁ • (spkB • S.g)) (ekA • (ikB • S.g)) (ekA • (spkB • S.g))
        ((opkB.map (· • S.g)).map (ekA • ·)) ssPQ
      S.aead.decrypt sk (S.aead.encrypt sk m₀ (S.encodeAD (ikA₁ • S.g) (ikB • S.g)) 0)
        (S.encodeAD ikA₂Pub (ikB • S.g)) 0 = none) :
    let bundle : PQXDHPrekeyBundle G PK_PQ PK_Sig Sig :=
      ⟨ikB • S.g, pkSig, spkB • S.g, sigSPK, opkB.map (· • S.g), pkPQ, sigPQPK⟩
    ∀ out ∈ (ProbComp.eval (S.pqxdhInitiator ikA₁ ekA pkSig bundle m₀)).support,
      ∃ msg sk ad, out = some (msg, sk, ad) ∧
        msg.ikAPub ≠ ikA₂Pub ∧
        S.pqxdhResponder ikB spkB opkB skPQ { msg with ikAPub := ikA₂Pub } = none := by
  intro bundle out hOut
  obtain ⟨msg, pqct, ssPQ, hEnc, rfl, hik, hresp⟩ :=
    S.pqxdh_responder_of_initiator_support hKEM hSig ikA₁ ekA ikB spkB ikA₂Pub opkB opkB m₀
      (fun _ h => h) hColl hPQ hSigK hSPK hPQPK hOut
  have hRej := hReject pqct ssPQ hEnc
  dsimp only at hRej
  have hNe : msg.ikAPub ≠ ikA₂Pub := by
    rw [hik]
    intro heq
    rw [heq, hAEAD] at hRej
    cases hRej
  refine ⟨msg, _, _, rfl, hNe, ?_⟩
  rw [hresp, hRej, Option.map_none]

end Counterexamples

end PQXDHScheme

end Cslib.Crypto.Protocols.Handshake.PQXDH
