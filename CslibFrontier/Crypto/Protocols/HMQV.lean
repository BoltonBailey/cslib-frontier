/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.KeyExchange
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# HMQV Raw Diffie–Hellman Key Derivation: Algebraic Core and Passive Key Exchange

This module formalizes the algebraic core, unconditioned static-key marginal `PMF` uniformity, and
passive eavesdropping security under `DDH` for the **raw Diffie–Hellman element** `σ` derived in
the two-message HMQV key-exchange protocol of Krawczyk (CRYPTO 2005) over an additive `ZMod q`-
module `G` with base point `g : G`:

* Each party holds static keys `(a, A = a • g)` and `(b, B = b • g)` and exchanges ephemeral
  public keys `X = x • g` and `Y = y • g`.
* Given explicit identity-tagged challenge scalars `H : G → Id → ZMod q` (`d = H X idB`,
  `e = H Y idA`), the parties form effective exponents `effExp g H idB a x = x + d * a` and
  `effExp g H idA b y = y + e * b`, deriving the raw Diffie–Hellman element
  `initiatorKey g H idA idB a x B Y = effExp g H idB a x • (Y + H Y idA • B)` and
  `responderKey g H idA idB b y A X = initiatorKey g H idB idA b y A X`.
* **Exact algebraic agreement (`initiatorKey_eq_responderKey`)**: over arbitrary `ZMod q`, honest
  execution agrees on `sharedKey g H idA idB a x b y = (effExp g H idB a x * effExp g H idA b y)
  • g`.
* **Unconditioned static marginal uniformity (`map_initiatorKey_static_uniform`)**: when
  `[Fact q.Prime]`, `Fintype.card G = q`, `H (x • g) idB ≠ 0`, and `Y + H Y idA • B ≠ 0`,
  sampling Alice's static secret `a` uniformly over `ZMod q` induces `PMF.uniformOfFintype G` on
  `initiatorKey` (marginally, omitting `(A = a • g, X = x • g)` from the view).
* **Passive `KeyExchange` consumer (`hmqvKeyExchangeProb`, `hmqvKeyExchangeProb_eavSecure`)**:
  over a `PrimeOrderGroupFamily`, instantiating the raw element derivation with `sampleExp`
  exponent draws yields a `KeyExchange` protocol whose honest executions satisfy
  `KeyExchange.Correct` (`hmqvKeyExchangeProb_correct`) and whose `(transcript, σ)` view satisfies
  `KeyExchange.EavSecureForTarget` relative to the uniform group element `hmqvIdealKey` under
  `DDH` when `H`
  is polynomial-time computable (`IsPolyTimeChallenge`).

## Scope

* `(x + d * a) • (Y + e • B)` is HMQV's **raw Diffie–Hellman element `σ`**, not Krawczyk's derived
  session key `K = KDF(σ)`.
* `map_initiatorKey_static_uniform` is **unconditioned marginal uniformity** over `a` when
  `(A, X)` are omitted from the view (and admits `g = 0` for arbitrary `(B, Y)`); it does not
  establish forward secrecy, KCI resilience, or ephemeral-leakage security. Ephemeral uniformity
  fails in general when `H (x • g) idB` varies arbitrarily with `x`.
* Krawczyk (CRYPTO 2005) is mentioned only as background context and was not consulted at source;
  no primary-source theorem, section, figure, or page locators are claimed. MQV, active multi-
  session AKE security (`Cslib.Crypto.AKE.Protocol.StaticallySecure`), Gap-CDH reductions, random-
  oracle modeling of `H`, key derivation `K = KDF(σ)`, and subgroup/cofactor checks are out of
  scope.

## Main definitions

* `Cslib.Crypto.Protocols.HMQV.effExp`: effective exponent `eph + H (eph • g) peerId * static`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey`: symmetric honest raw element
  `(effExp g H idB a x * effExp g H idA b y) • g`.
* `Cslib.Crypto.Protocols.HMQV.initiatorKey`,
  `Cslib.Crypto.Protocols.HMQV.responderKey`: initiator and responder raw-element derivations.
* `Cslib.Crypto.Protocols.HMQV.hmqvDDHShift`: DDH reduction shift relating `sharedKey` to
  `(x * y) • g`.
* `Cslib.Crypto.Protocols.HMQV.HMQVTranscript`,
  `Cslib.Crypto.Protocols.HMQV.encHMQVTranscript`: transcript `(d, A, B, X, Y)` and encoding.
* `Cslib.Crypto.Protocols.HMQV.HMQVKey`, `Cslib.Crypto.Protocols.HMQV.encHMQVKey`: raw key type
  and encoding.
* `Cslib.Crypto.Protocols.HMQV.HMQVChallengeInput`,
  `Cslib.Crypto.Protocols.HMQV.encHMQVChallengeInput`,
  `Cslib.Crypto.Protocols.HMQV.IsPolyTimeChallenge`: challenge input record, encoding, and
  polynomial-time predicate.
* `Cslib.Crypto.Protocols.HMQV.hmqvIdealKey`, `Cslib.Crypto.Protocols.HMQV.hmqvExecutionProb`,
  `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb`, `Cslib.Crypto.Protocols.HMQV.hmqvEavToDDH`:
  passive `KeyExchange` execution, ideal key law, and DDH distinguisher reduction.

## Main results

* `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_sharedKey`,
  `Cslib.Crypto.Protocols.HMQV.responderKey_eq_sharedKey`,
  `Cslib.Crypto.Protocols.HMQV.initiatorKey_eq_responderKey`: exact raw-element agreement over
  arbitrary `q : ℕ`.
* `Cslib.Crypto.Protocols.HMQV.sharedKey_eq_add_ddhShift`: decomposition into `(x * y) • g` plus
  `hmqvDDHShift`.
* `Cslib.Crypto.Protocols.HMQV.reflection_eq_sq`: reflection identity when
  `H (x • g) idA = H (x • g) idB`.
* `Cslib.Crypto.Protocols.HMQV.map_initiatorKey_static_uniform`: unconditioned marginal
  `PMF.uniformOfFintype G` law over uniform `a` when `H (x • g) idB ≠ 0` and
  `Y + H Y idA • B ≠ 0`.
* `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb_correct`: `KeyExchange.Correct` for
  `hmqvKeyExchangeProb`.
* `Cslib.Crypto.Protocols.HMQV.isPPT_hmqvEavToDDH`: uniform strict PPT certificate for
  `hmqvEavToDDH`.
* `Cslib.Crypto.Protocols.HMQV.advantage_eavGame_hmqvKeyExchangeProb_le`,
  `Cslib.Crypto.Protocols.HMQV.hmqvKeyExchangeProb_eavSecure`: passive `DDH`-to-`EavSecureForTarget`
  advantage bound and security theorem.
-/

public section

namespace Cslib.Crypto.Protocols.HMQV

open Cslib.Probability

section Definitions

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Effective HMQV exponent `eph + H (eph • g) peerId * static`. -/
@[expose] def effExp (g : G) (H : G → Id → ZMod q) (peerId : Id) (static eph : ZMod q) :
    ZMod q :=
  eph + H (eph • g) peerId * static

/-- Symmetric honest raw Diffie–Hellman element
`(effExp g H idB a x * effExp g H idA b y) • g`. -/
@[expose] def sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x b y : ZMod q) : G :=
  (effExp g H idB a x * effExp g H idA b y) • g

/-- Initiator raw Diffie–Hellman element `effExp g H idB a x • (Y + H Y idA • B)`. -/
@[expose] def initiatorKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x : ZMod q)
    (B Y : G) : G :=
  effExp g H idB a x • (Y + H Y idA • B)

/-- Responder raw Diffie–Hellman element, matching `initiatorKey` with swapped roles. -/
@[expose] def responderKey (g : G) (H : G → Id → ZMod q) (idA idB : Id) (b y : ZMod q)
    (A X : G) : G :=
  initiatorKey g H idB idA b y A X

/-- Additive shift relating `sharedKey` to `(x * y) • g` in the DDH reduction. -/
@[expose] def hmqvDDHShift (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a b : ZMod q)
    (U V : G) : G :=
  (H V idA * b) • U + (H U idB * a) • V + ((H U idB * a) * (H V idA * b)) • g

end Definitions

section Algebra

variable {q : ℕ} {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]

/-- Under honest public keys `B = b • g` and `Y = y • g`, `initiatorKey` equals `sharedKey`. -/
theorem initiatorKey_eq_sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) = sharedKey g H idA idB a x b y := by
  simp only [initiatorKey, sharedKey, effExp, smul_smul, ← add_smul]

/-- Under honest public keys `A = a • g` and `X = x • g`, `responderKey` equals `sharedKey`. -/
theorem responderKey_eq_sharedKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    responderKey g H idA idB b y (a • g) (x • g) = sharedKey g H idA idB a x b y := by
  simp only [responderKey, initiatorKey, sharedKey, effExp, smul_smul, ← add_smul]
  rw [mul_comm (y + H (y • g) idA * b)]

/-- Exact HMQV algebraic agreement on the raw Diffie–Hellman element over any modulus `q : ℕ`. -/
theorem initiatorKey_eq_responderKey (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    initiatorKey g H idA idB a x (b • g) (y • g) =
      responderKey g H idA idB b y (a • g) (x • g) :=
  (initiatorKey_eq_sharedKey g H idA idB a x b y).trans
    (responderKey_eq_sharedKey g H idA idB a x b y).symm

/-- Decomposition of `sharedKey` into the plain Diffie–Hellman element `(x * y) • g` plus
`hmqvDDHShift`. -/
theorem sharedKey_eq_add_ddhShift (g : G) (H : G → Id → ZMod q) (idA idB : Id)
    (a x b y : ZMod q) :
    sharedKey g H idA idB a x b y =
      (x * y) • g + hmqvDDHShift g H idA idB a b (x • g) (y • g) := by
  simp only [sharedKey, effExp, hmqvDDHShift, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Reflection identity**: when `H` assigns the same challenge to `idA` and `idB` at `x • g`,
reflecting `(B, Y) = (a • g, x • g)` back at Alice yields `((effExp g H idB a x) ^ 2) • g`. -/
theorem reflection_eq_sq (g : G) (H : G → Id → ZMod q) (idA idB : Id) (a x : ZMod q)
    (hBlind : H (x • g) idA = H (x • g) idB) :
    initiatorKey g H idA idB a x (a • g) (x • g) = ((effExp g H idB a x) ^ 2) • g := by
  rw [initiatorKey_eq_sharedKey]
  simp only [sharedKey, effExp, hBlind, sq]

end Algebra

section Uniformity

variable {q : ℕ} [Fact q.Prime] {G Id : Type*} [AddCommGroup G] [Module (ZMod q) G]
  [Fintype G]

private theorem uniformOfFintype_map_affSmul (hcard : Fintype.card G = q) (s c : ZMod q)
    (hc : c ≠ 0) (peerTerm : G) (hpeer : peerTerm ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun z => (s + c * z) • peerTerm) =
      PMF.uniformOfFintype G := by
  relabel_uniform (fun z : ZMod q => (s + c * z) • peerTerm)
  rw [ZMod.card, hcard]

/-- **Unconditioned static marginal uniformity**: for fixed `x : ZMod q` with `H (x • g) idB ≠ 0`
and `Y + H Y idA • B ≠ 0`, sampling `a` uniformly over `ZMod q` induces `PMF.uniformOfFintype G`
for `initiatorKey` (omitting `A = a • g` and `X = x • g` from the view). -/
theorem map_initiatorKey_static_uniform (hcard : Fintype.card G = q) (g : G)
    (H : G → Id → ZMod q) (idA idB : Id) (x : ZMod q) (B Y : G)
    (hd : H (x • g) idB ≠ 0) (hpeer : Y + H Y idA • B ≠ 0) :
    (PMF.uniformOfFintype (ZMod q)).map (fun a => initiatorKey g H idA idB a x B Y) =
      PMF.uniformOfFintype G := by
  exact uniformOfFintype_map_affSmul hcard x (H (x • g) idB) hd (Y + H Y idA • B) hpeer

end Uniformity

section PassiveKeyExchange

open Cslib.Crypto
open Cslib.Crypto.KeyExchange (Eavesdropper View realView idealView)
open scoped Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.KeyExchange
open Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- Public transcript of a two-message HMQV execution over a `PrimeOrderGroupFamily`. -/
structure HMQVTranscript (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Alice's static public key `a • g`. -/
  aliceStatic : F.Carrier groupParameters
  /-- Bob's static public key `b • g`. -/
  bobStatic : F.Carrier groupParameters
  /-- Alice's ephemeral public key `x • g`. -/
  aliceEphemeral : F.Carrier groupParameters
  /-- Bob's ephemeral public key `y • g`. -/
  bobEphemeral : F.Carrier groupParameters

/-- The encoding of an HMQV transcript: the group parameters `d` (`F.encDesc`) followed by the
four group-element words `F.encode d A`, `F.encode d B`, `F.encode d X`, and `F.encode d Y` for
`aliceStatic`, `bobStatic`, `aliceEphemeral`, and `bobEphemeral`, each framed except the last
(`encHMQVTranscript_apply`). -/
enc_structure encHMQVTranscript (F : PrimeOrderGroupFamily) : HMQVTranscript F where
  groupParameters : F.encDesc,
  aliceStatic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  bobStatic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  aliceEphemeral : (F.encode groupParameters) using (F.encode_injective groupParameters),
  bobEphemeral : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- Raw HMQV Diffie–Hellman group element type determined by `transcript.groupParameters`. -/
abbrev HMQVKey (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F) : Type :=
  F.Carrier transcript.groupParameters

/-- Encoding of `HMQVKey F transcript` via `F.encode transcript.groupParameters`. -/
@[expose] def encHMQVKey (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F) :
    HMQVKey F transcript ↪ List Bool :=
  ⟨F.encode transcript.groupParameters, F.encode_injective _⟩

@[simp] theorem encHMQVKey_apply (F : PrimeOrderGroupFamily) (transcript : HMQVTranscript F)
    (key : HMQVKey F transcript) :
    encHMQVKey F transcript key = F.encode transcript.groupParameters key := rfl

/-- Polynomial-time encoding rule for a computed `HMQVKey`. -/
@[fun_prop] theorem computableInPolyTime_encHMQVKey {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {t : α → HMQVTranscript F} {key : (a : α) → HMQVKey F (t a)}
    (h : ComputableInPolyTime (fun a => F.encode (t a).groupParameters (key a)) enc encBits) :
    ComputableInPolyTime (fun a => encHMQVKey F (t a) (key a)) enc encBits :=
  h

/-- Input record for evaluating an HMQV challenge function over `PrimeOrderGroupFamily`. -/
structure HMQVChallengeInput (F : PrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Ephemeral group element fed to the challenge map. -/
  point : F.Carrier groupParameters

/-- The encoding of an HMQV challenge input: the group parameters `d` framed via `F.encDesc`
followed by the unframed group-element word `F.encode d point` (`encHMQVChallengeInput_apply`). -/
enc_structure encHMQVChallengeInput (F : PrimeOrderGroupFamily) : HMQVChallengeInput F where
  groupParameters : F.encDesc,
  point : (F.encode groupParameters) using (F.encode_injective groupParameters)

/-- Polynomial-time computability of a per-group scalar challenge map `c`: given an
`HMQVChallengeInput F` encoded via `encHMQVChallengeInput F`, the scalar `(c d P).val` is
computable in binary via `encNat`. -/
abbrev IsPolyTimeChallenge (F : PrimeOrderGroupFamily)
    (c : (d : F.Desc) → F.Carrier d → ZMod (F.order d)) : Prop :=
  ComputableInPolyTime (fun x : HMQVChallengeInput F => (c x.groupParameters x.point).val)
    (encHMQVChallengeInput F) encNat

/-- DDH reduction from a passive eavesdropper on `HMQVTranscript`. -/
@[expose] noncomputable def hmqvEavToDDH (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) : F.DDHDistinguisher :=
  fun n d U V W => do
    let a ← F.sampleExp n d
    let b ← F.sampleExp n d
    let az : ZMod (F.order d) := a
    let bz : ZMod (F.order d) := b
    let g := F.generator d
    let sigma := W + hmqvDDHShift g (H d) idA idB az bz U V
    adversary n ⟨⟨d, az • g, bz • g, U, V⟩, sigma⟩

/-- Private flat input bundle `(ddh, alpha, beta)` for `computableInPolyTime_hmqvDDHShift`. -/
private structure HMQVShiftIn (F : PrimeOrderGroupFamily) where
  /-- Public DDH challenge tuple `(d, U, V, W)` (`F.encDDHInput`). -/
  ddh : F.DDHInput
  /-- Initiator static exponent `a` (binary `encNat`). -/
  alpha : ℕ
  /-- Responder static exponent `b` (binary `encNat`). -/
  beta : ℕ

/-- Purely private flat right-nested encoding of `HMQVShiftIn F`: framed `F.encDDHInput` `ddh`,
framed binary `alpha`, then binary `beta`. -/
private enc_structure encHMQVShiftIn (F : PrimeOrderGroupFamily) : HMQVShiftIn F where
  ddh : F.encDDHInput,
  alpha : encNat,
  beta : encNat

private theorem computableInPolyTime_hmqvDDHShift (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA)) :
    ComputableInPolyTime
      (fun p : HMQVShiftIn F =>
        F.encode p.ddh.groupParameters
          (p.ddh.candidateShared +
            hmqvDDHShift (F.generator p.ddh.groupParameters) (H p.ddh.groupParameters)
              idA idB p.alpha p.beta p.ddh.leftPublic p.ddh.rightPublic))
      (encHMQVShiftIn F) encBits := by
  have _ := hHB.comp (by realize_ppt :
    ComputableInPolyTime (fun p : HMQVShiftIn F =>
      (⟨p.ddh.groupParameters, p.ddh.leftPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F))
  have _ := hHA.comp (by realize_ppt :
    ComputableInPolyTime (fun p : HMQVShiftIn F =>
      (⟨p.ddh.groupParameters, p.ddh.rightPublic⟩ : HMQVChallengeInput F))
      (encHMQVShiftIn F) (encHMQVChallengeInput F))
  refine (by realize_ppt : ComputableInPolyTime
      (fun p : HMQVShiftIn F =>
        F.encode p.ddh.groupParameters
          (p.ddh.candidateShared +
            ((((H p.ddh.groupParameters p.ddh.rightPublic idA).val * p.beta : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) • p.ddh.leftPublic +
              (((H p.ddh.groupParameters p.ddh.leftPublic idB).val * p.alpha : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) • p.ddh.rightPublic +
              ((((H p.ddh.groupParameters p.ddh.leftPublic idB).val * p.alpha) *
                ((H p.ddh.groupParameters p.ddh.rightPublic idA).val * p.beta) : ℕ) :
                ZMod (F.order p.ddh.groupParameters)) •
                F.generator p.ddh.groupParameters)))
      (encHMQVShiftIn F) encBits).of_enc_eq fun p => ?_
  simp only [hmqvDDHShift, Nat.cast_mul, ZMod.natCast_zmod_val]

/-- `hmqvEavToDDH` is uniform strict PPT when `H` and `adversary` are efficient. -/
theorem isPPT_hmqvEavToDDH (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA))
    {adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)}
    (hA : adversary.IsPPT (encHMQVTranscript F) (encHMQVKey F)) :
    (hmqvEavToDDH F H idA idB adversary).IsPPT := by
  unfold Eavesdropper.IsPPT at hA
  have _ := (computableInPolyTime_hmqvDDHShift F H idA idB hHB hHA).comp'
    (g := fun ((ddh, a), b) => (⟨ddh, a, b⟩ : HMQVShiftIn F)) (by realize_ppt)
  realize_ppt [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, hmqvEavToDDH]

/-- Ideal key distribution for passive HMQV: uniform group element in `F.Carrier`. -/
@[expose] noncomputable def hmqvIdealKey (F : PrimeOrderGroupFamily)
    (transcript : HMQVTranscript F) : PMF (HMQVKey F transcript) :=
  (PMF.uniformOfFintype (ZMod (F.order transcript.groupParameters))).map
    fun z => z • F.generator transcript.groupParameters

/-- Fair-coin execution of two-message HMQV in group `d` at security parameter `n`, returning the
public transcript and raw Diffie–Hellman elements derived by initiator and responder. -/
@[expose] noncomputable def hmqvExecutionProb (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id) (n : ℕ)
    (d : F.Desc) : ProbComp (KeyExchange.Outcome (HMQVTranscript F) (HMQVKey F)) := do
  let a ← F.sampleExp n d
  let b ← F.sampleExp n d
  let x ← F.sampleExp n d
  let y ← F.sampleExp n d
  let az : ZMod (F.order d) := a
  let bz : ZMod (F.order d) := b
  let xz : ZMod (F.order d) := x
  let yz : ZMod (F.order d) := y
  let g := F.generator d
  let A := az • g
  let B := bz • g
  let X := xz • g
  let Y := yz • g
  return {
    transcript := ⟨d, A, B, X, Y⟩
    aliceKey := initiatorKey g (H d) idA idB az xz B Y
    bobKey := responderKey g (H d) idA idB bz yz A X }

/-- Fair-coin passive HMQV key-exchange protocol over `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def hmqvKeyExchangeProb (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) : KeyExchange (HMQVTranscript F) (HMQVKey F) where
  execute n := (setup n).bind fun d => ProbComp.eval (hmqvExecutionProb F H idA idB n d)

/-- Honest initiator and responder derive the identical raw element in `hmqvKeyExchangeProb`. -/
theorem hmqvKeyExchangeProb_correct (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) :
    (hmqvKeyExchangeProb F H idA idB setup).Correct := by
  intro n outcome h
  supp_cases h [hmqvKeyExchangeProb, hmqvExecutionProb] with ⟨d, -, a, -, b, -, x, -, y, -, rfl⟩
  exact initiatorKey_eq_responderKey (F.generator d) (H d) idA idB a x b y

private noncomputable def hmqvHybridReal (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            let g := F.generator d
            let az : ZMod (F.order d) := a
            let bz : ZMod (F.order d) := b
            ProbComp.eval (adversary n
              ⟨⟨d, az • g, bz • g, x • g, y • g⟩,
                initiatorKey g (H d) idA idB az x (bz • g) (y • g)⟩)

private noncomputable def hmqvHybridIdeal (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (F.sampleExp n d)).bind fun a =>
      (ProbComp.eval (F.sampleExp n d)).bind fun b =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
              let g := F.generator d
              let az : ZMod (F.order d) := a
              let bz : ZMod (F.order d) := b
              ProbComp.eval (adversary n ⟨⟨d, az • g, bz • g, x • g, y • g⟩, z • g⟩)

private theorem advantage_bind_hmqv_sampleExp_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (n : ℕ)
    (k : (d : F.Desc) → ℕ → ℕ → ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            (ProbComp.eval (F.sampleExp n d)).bind fun x =>
              (ProbComp.eval (F.sampleExp n d)).bind fun y =>
                k d a b x y)
      ((setup n).bind fun d =>
        (ProbComp.eval (F.sampleExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun x =>
              (PMF.uniformOfFintype (ZMod (F.order d))).bind fun y =>
                k d a b x y) ≤
      2 / 2 ^ n := by
  peel_binds d a b
  exact F.advantage_bind_sampleExp_pair_le n d (k d a b)

/-- Passive eavesdropping advantage against `hmqvKeyExchangeProb` is bounded by DDH advantage
via `hmqvEavToDDH` plus `4 / 2 ^ n` fair-coin ephemeral sampling loss. -/
theorem advantage_eavGame_hmqvKeyExchangeProb_le (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (adversary : Eavesdropper (HMQVTranscript F) (HMQVKey F)) (n : ℕ) :
    Game.advantage
      ((hmqvKeyExchangeProb F H idA idB setup).realGame adversary n)
      ((hmqvKeyExchangeProb F H idA idB setup).idealGame (fun _ => hmqvIdealKey F) adversary n) ≤
      Game.advantage
        (F.ddhRealGame setup (hmqvEavToDDH F H idA idB adversary) n)
        (F.ddhRandomGame setup (hmqvEavToDDH F H idA idB adversary) n) +
      4 / 2 ^ n := by
  have hreal : Game.advantage ((hmqvKeyExchangeProb F H idA idB setup).realGame adversary n)
      (hmqvHybridReal F H idA idB setup adversary n) ≤ 2 / 2 ^ n := by
    simp only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, hmqvKeyExchangeProb,
      hmqvExecutionProb, hmqvHybridReal, pmf_norm]
    exact advantage_bind_hmqv_sampleExp_le F setup n fun d a b x y =>
      ProbComp.eval (adversary n
        ⟨⟨d, (a : ZMod (F.order d)) • F.generator d, (b : ZMod (F.order d)) • F.generator d,
          x • F.generator d, y • F.generator d⟩,
          initiatorKey (F.generator d) (H d) idA idB a x
            ((b : ZMod (F.order d)) • F.generator d) (y • F.generator d)⟩)
  have hideal : Game.advantage
      ((hmqvKeyExchangeProb F H idA idB setup).idealGame (fun _ => hmqvIdealKey F) adversary n)
      (hmqvHybridIdeal F setup adversary n) ≤ 2 / 2 ^ n := by
    simp only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView, hmqvKeyExchangeProb,
      hmqvExecutionProb, hmqvIdealKey, hmqvHybridIdeal, pmf_norm]
    exact advantage_bind_hmqv_sampleExp_le F setup n fun d a b x y =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun z =>
        ProbComp.eval (adversary n
          ⟨⟨d, (a : ZMod (F.order d)) • F.generator d, (b : ZMod (F.order d)) • F.generator d,
            x • F.generator d, y • F.generator d⟩, z • F.generator d⟩)
  have hmidReal : hmqvHybridReal F H idA idB setup adversary n =
      F.ddhRealGame setup (hmqvEavToDDH F H idA idB adversary) n := by
    simp only [hmqvHybridReal, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup,
      eval_ddhRealExperiment, hmqvEavToDDH, pmf_norm]
    peel_binds d
    pmf_swap with x y a b
    rw [initiatorKey_eq_sharedKey, sharedKey_eq_add_ddhShift]
  have hmidRand : hmqvHybridIdeal F setup adversary n =
      F.ddhRandomGame setup (hmqvEavToDDH F H idA idB adversary) n := by
    simp only [hmqvHybridIdeal, PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup,
      eval_ddhRandomExperiment, hmqvEavToDDH, pmf_norm]
    peel_binds d a b x y
    exact (F.uniform_smul_generator_add d
      (hmqvDDHShift (F.generator d) (H d) idA idB a b (x • F.generator d) (y • F.generator d))
      fun w => ProbComp.eval (adversary n
        ⟨⟨d, (a : ZMod (F.order d)) • F.generator d, (b : ZMod (F.order d)) • F.generator d,
          x • F.generator d, y • F.generator d⟩, w⟩)).symm
  game_trans using [hreal, hmidReal, le_rfl, hmidRand, hideal]

/-- Under DDH and efficient challenge maps `H`, `hmqvKeyExchangeProb` is passively secure against
uniform strict PPT eavesdroppers relative to the uniform group-element ideal key. -/
theorem hmqvKeyExchangeProb_eavSecure (F : PrimeOrderGroupFamily) {Id : Type*}
    (H : (d : F.Desc) → F.Carrier d → Id → ZMod (F.order d)) (idA idB : Id)
    (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup)
    (hHB : IsPolyTimeChallenge F (fun d P => H d P idB))
    (hHA : IsPolyTimeChallenge F (fun d P => H d P idA)) :
    (hmqvKeyExchangeProb F H idA idB setup).EavSecureForTarget (encHMQVTranscript F) (encHMQVKey F)
      fun _ => hmqvIdealKey F := by
  intro adversary hA
  have hddh := hDDH _ (isPPT_hmqvEavToDDH F H idA idB hHB hHA hA)
  negligible using advantage_eavGame_hmqvKeyExchangeProb_le F H idA idB setup adversary

end PassiveKeyExchange

end Cslib.Crypto.Protocols.HMQV
