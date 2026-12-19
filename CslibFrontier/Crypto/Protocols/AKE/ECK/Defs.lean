/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.SuppCases

/-!
# Single-session-pair extended Canetti–Krawczyk (eCK) authenticated key exchange

Formalizes an active single-session-pair extended Canetti–Krawczyk (eCK) security game without
`SessionKeyReveal` (`eckRealGame`, `eckIdealGame`, `SingleSessionECKSecure`) and a
concrete 4-term split static+ephemeral Diffie–Hellman protocol (`splitDH`) over any
`DecodablePrimeOrderGroupFamily`, together with its honest-execution correctness theorem
`splitDH_correct`.

Mathematical background context: B. LaMacchia, K. Lauter, and A. Mityagin, *Stronger Security of
Authenticated Key Exchange*, ProvSec 2007; compare [BonehShoup2023], §21.9, pp. 885–888.

## Model scope

`eckRealGame`, `eckIdealGame`, and `SingleSessionECKSecure` model a **single-session-pair** active
experiment between two honest identities (Alice `.left` and Bob `.right`) with static keys
`(pkA, skA)` and `(pkB, skB)`, arbitrary active share injection (`sendRespond`, `sendFinish`),
long-term `corrupt`, ephemeral-state `ephemeralReveal` (both before and after `test`), and a single
`test` challenge masked by `eckFreshBool` across all 16 combinations of
`(corruptA, ephRevealA, corruptB, ephRevealB)`, with **no `SessionKeyReveal` oracle**. Restricting
to a single session pair without cross-session `SessionKeyReveal` reflects that raw group-element
Diffie–Hellman combinations without a hash/PRF over the full transcript do not hide static-DH
components across unrelated revealed sessions; under this model, `splitDH F` achieves concrete and
asymptotic `SingleSessionECKSecure` directly from `F.toPrimeOrderGroupFamily.DDH setup` in
`CslibFrontier.Crypto.Protocols.AKE.ECK` with no random oracle. Furthermore, `eckFreshBool` checks
one-sided honest-peer-share matching (`s.bobResponded && s.alicePeerShare == s.bobShare` for Alice,
`s.aliceInit && s.bobPeerShare == s.aliceShare` for Bob); because `!(corruptPeer && ephRevealPeer)`
is weaker than `!corruptPeer`, this one-sided check marks strictly more executions fresh (giving
the adversary strictly more power) than full two-sided transcript matching in this model.

## Main definitions

* `Cslib.Crypto.Protocols.AKE.ECKProtocol`, `Cslib.Crypto.Protocols.AKE.ECKOp`,
  `Cslib.Crypto.Protocols.AKE.ECKState`, `Cslib.Crypto.Protocols.AKE.eckFreshBool`,
  `Cslib.Crypto.Protocols.AKE.eckRealGame`, `Cslib.Crypto.Protocols.AKE.eckIdealGame`,
  `Cslib.Crypto.Protocols.AKE.SingleSessionECKSecure`:
  active single-session-pair eCK security game (without `SessionKeyReveal`) and security predicate.
* `Cslib.Crypto.Protocols.AKE.splitDH`: 4-term split static+ephemeral Diffie–Hellman AKE over a
  `DecodablePrimeOrderGroupFamily` (validating incoming shares with `F.isElem`).

## Main results

* `Cslib.Crypto.Protocols.AKE.splitDH_correct`: honest execution key agreement for `splitDH F`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411) and
  Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Active single-session-pair eCK security game -/

/-- Two-message static+ephemeral AKE protocol parameterized by public parameters `Desc`. -/
structure ECKProtocol (Desc : Type) where
  /-- Generate a party's long-term static key pair `(pk, sk)`. -/
  staticKeyGen : ℕ → Desc → ProbComp (List Bool × List Bool)
  /-- Initiator flow 1: given `(n, d, pkA, pkB)`, output `(ephA, shareA)`. -/
  init : ℕ → Desc → List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Responder flow 2: given `(n, d, pkA, pkB, skB, inShareA)`, output
  `(ephB, shareB, keyB, accepted)`. -/
  respond : ℕ → Desc → List Bool → List Bool → List Bool → List Bool →
    ProbComp (List Bool × List Bool × List Bool × Bool)
  /-- Initiator completion: given `(n, d, pkA, pkB, skA, ephA, inShareB)`, output
  `(keyA, accepted)`. -/
  finish : ℕ → Desc → List Bool → List Bool → List Bool → List Bool → List Bool →
    ProbComp (List Bool × Bool)
  /-- Ideal uniform session-key distribution for parameters `d`. -/
  idealKey : Desc → PMF (List Bool)

/-- Oracle operations exposed in the active single-session-pair eCK experiment (without
`SessionKeyReveal`). -/
inductive ECKOp where
  /-- Retrieve the encoded public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Activate Alice's initiator session (at most once) and obtain `shareA`. -/
  | sendInit
  /-- Deliver an arbitrary `inShareA` to Bob's responder session (at most once) and obtain
  `(shareB, accepted)`. -/
  | sendRespond
  /-- Deliver an arbitrary `inShareB` to Alice's initiator session (once initialized, at most
  once) and obtain `accepted`. -/
  | sendFinish
  /-- Corrupt Alice (`.left`) or Bob (`.right`) and obtain their long-term static secret key. -/
  | corrupt
  /-- Reveal the ephemeral secret state of Alice (`.left`) or Bob (`.right`) once activated. -/
  | ephemeralReveal
  /-- Issue the single challenge `Test` query against Alice (`.left`) or Bob (`.right`). -/
  | test
  deriving DecidableEq, Repr

instance : FinEnum ECKOp :=
  FinEnum.ofList [.getParams, .sendInit, .sendRespond, .sendFinish, .corrupt, .ephemeralReveal,
    .test] (by rintro (_ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active single-session-pair eCK adversary taking unary security parameter `n` and empty
auxiliary input `[]`. -/
abbrev ECKAdversary : Type := ℕ → List Bool → FunctionOracleComp ECKOp Bool

/-- Challenger state for the active single-session-pair eCK experiment. -/
@[ext]
structure ECKState where
  /-- Whether Alice's session has been initialized (`sendInit`). -/
  aliceInit : Bool := false
  /-- Whether Alice's session has accepted (`sendFinish`). -/
  aliceFinished : Bool := false
  /-- Alice's ephemeral secret state word. -/
  aliceEph : List Bool := []
  /-- Alice's outgoing public share word. -/
  aliceShare : List Bool := []
  /-- Incoming peer share delivered to Alice in `sendFinish`. -/
  alicePeerShare : List Bool := []
  /-- Alice's derived session key word. -/
  aliceKey : List Bool := []
  /-- Whether Bob's session has accepted (`sendRespond`). -/
  bobResponded : Bool := false
  /-- Bob's ephemeral secret state word. -/
  bobEph : List Bool := []
  /-- Incoming peer share delivered to Bob in `sendRespond`. -/
  bobPeerShare : List Bool := []
  /-- Bob's outgoing public share word. -/
  bobShare : List Bool := []
  /-- Bob's derived session key word. -/
  bobKey : List Bool := []
  /-- Whether Alice's static secret key has been corrupted. -/
  corruptA : Bool := false
  /-- Whether Bob's static secret key has been corrupted. -/
  corruptB : Bool := false
  /-- Whether Alice's ephemeral secret state has been revealed. -/
  ephRevealA : Bool := false
  /-- Whether Bob's ephemeral secret state has been revealed. -/
  ephRevealB : Bool := false
  /-- Whether a `Test` challenge has succeeded. -/
  tested : Bool := false
  /-- Role of the challenged session. -/
  testRole : Role := .left
  deriving DecidableEq, Repr

/-- Framing encoding of `ECKState`. -/
enc_structure encECKState : ECKState where
  aliceInit : encBool, aliceFinished : encBool, aliceEph : encBits, aliceShare : encBits,
  alicePeerShare : encBits, aliceKey : encBits, bobResponded : encBool, bobEph : encBits,
  bobPeerShare : encBits, bobShare : encBits, bobKey : encBits, corruptA : encBool,
  corruptB : encBool, ephRevealA : encBool, ephRevealB : encBool, tested : encBool,
  testRole : encRole

/-- Single-session-pair eCK freshness predicate (without `SessionKeyReveal`) on `ECKState`: checks
that the tested session finished, its owner did not suffer both static and ephemeral compromise,
and its peer either matches the honest peer's outgoing share without suffering both static and
ephemeral compromise, or else was not statically corrupted. Checking one-sided honest-peer-share
equality (`s.alicePeerShare == s.bobShare` for Alice, `s.bobPeerShare == s.aliceShare` for Bob)
marks strictly more executions fresh—hence gives the adversary strictly more power—than full
two-sided transcript matching in this no-`SessionKeyReveal` model. -/
@[expose] def eckFreshBool (s : ECKState) : Bool :=
  if s.testRole == .left then
    let peerMatched := s.bobResponded && s.alicePeerShare == s.bobShare
    s.aliceFinished && !(s.corruptA && s.ephRevealA) &&
      if peerMatched then !(s.corruptB && s.ephRevealB) else !s.corruptB
  else
    let peerMatched := s.aliceInit && s.bobPeerShare == s.aliceShare
    s.bobResponded && !(s.corruptB && s.ephRevealB) &&
      if peerMatched then !(s.corruptA && s.ephRevealA) else !s.corruptA

/-- Stateful challenger for the active single-session-pair eCK experiment without `SessionKeyReveal`
(`ideal = false` returns the real derived key on `test`; `ideal = true` returns an independent
sample from `P.idealKey d`). -/
@[expose] noncomputable def eckChallenger (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    ECKOp × List Bool → StateT ECKState PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendInit =>
      if s.aliceInit then PMF.pure ([], s)
      else
        (ProbComp.eval (P.init n d pkA pkB)).map fun (ephA, shareA) =>
          (shareA, { s with aliceInit := true, aliceEph := ephA, aliceShare := shareA })
    | .sendRespond =>
      if s.bobResponded then PMF.pure (encRespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.respond n d pkA pkB skB req)).map fun (ephB, shareB, keyB, ok) =>
          if ok then
            (encRespondReply ⟨shareB, true⟩,
              { s with
                bobResponded := true
                bobEph := ephB
                bobPeerShare := req
                bobShare := shareB
                bobKey := keyB })
          else (encRespondReply ⟨[], false⟩, s)
    | .sendFinish =>
      if !s.aliceInit || s.aliceFinished then PMF.pure (encBool false, s)
      else
        (ProbComp.eval (P.finish n d pkA pkB skA s.aliceEph req)).map fun (keyA, ok) =>
          if ok then
            (encBool true,
              { s with aliceFinished := true, alicePeerShare := req, aliceKey := keyA })
          else (encBool false, s)
    | .corrupt =>
      match decRole.decode req with
      | .left => PMF.pure (skA, { s with corruptA := true })
      | .right => PMF.pure (skB, { s with corruptB := true })
    | .ephemeralReveal =>
      match decRole.decode req with
      | .left =>
        if s.aliceInit then PMF.pure (s.aliceEph, { s with ephRevealA := true })
        else PMF.pure ([], s)
      | .right =>
        if s.bobResponded then PMF.pure (s.bobEph, { s with ephRevealB := true })
        else PMF.pure ([], s)
    | .test =>
      if s.tested then PMF.pure ([], s)
      else
        match decRole.decode req with
        | .left =>
          if s.aliceFinished then
            let s' := { s with tested := true, testRole := .left }
            if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
            else PMF.pure (encSilentOption encBits (some s.aliceKey), s')
          else PMF.pure ([], s)
        | .right =>
          if s.bobResponded then
            let s' := { s with tested := true, testRole := .right }
            if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
            else PMF.pure (encSilentOption encBits (some s.bobKey), s')
          else PMF.pure ([], s)

/-- Shared real/ideal single-session-pair eCK experiment (without `SessionKeyReveal`) outputting
`b && s.tested && eckFreshBool s`. -/
@[expose] noncomputable def eckGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : ECKAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.staticKeyGen n d)).bind fun (pkA, skA) =>
      (ProbComp.eval (P.staticKeyGen n d)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith (eckChallenger F P n d pkA skA pkB skB ideal)
          (adversary n []) {}).map fun out => out.1 && out.2.tested && eckFreshBool out.2

/-- Real single-session-pair eCK game (`ideal = false`). -/
@[expose] noncomputable def eckRealGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) : Game :=
  eckGame F P setup false adversary n

/-- Ideal single-session-pair eCK game (`ideal = true`). -/
@[expose] noncomputable def eckIdealGame (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) (adversary : ECKAdversary) (n : ℕ) : Game :=
  eckGame F P setup true adversary n

/-- Asymptotic active single-session-pair eCK security (without `SessionKeyReveal`): every
oracle-PPT adversary has negligible distinguishing advantage between `eckRealGame` and
`eckIdealGame` under the one-sided share-matching freshness predicate `eckFreshBool`. -/
@[expose] def SingleSessionECKSecure (F : PrimeOrderGroupFamily) (P : ECKProtocol F.Desc)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (eckRealGame F P setup) (eckIdealGame F P setup)
    (IsOraclePPT encBool)

/-! ### Split static+ephemeral Diffie–Hellman protocol (`splitDH`) -/

/-- Pair of encoded group elements used for static public keys and ephemeral public shares in
`splitDH`. -/
@[ext]
structure ECKSharePair where
  /-- First group element encoding. -/
  fst : List Bool
  /-- Second group element encoding. -/
  snd : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `ECKSharePair`. -/
dec_structure encECKSharePair decECKSharePair : ECKSharePair where
  fst : Decoder.bits, snd : Decoder.bits

/-- Pair of binary exponents used for static secret keys and ephemeral secret states in
`splitDH`. -/
@[ext]
structure ECKExpPair where
  /-- First secret exponent. -/
  exp1 : ℕ
  /-- Second secret exponent. -/
  exp2 : ℕ
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `ECKExpPair`. -/
dec_structure encECKExpPair decECKExpPair : ECKExpPair where
  exp1 : Decoder.nat, exp2 : Decoder.nat

/-- Combine four group-element words `(t₁ + t₂) + (t₃ + t₄)` using `F.add`. -/
@[expose] def combineFour (F : PrimeOrderGroupFamily) (d : F.Desc)
    (t₁ t₂ t₃ t₄ : List Bool) : List Bool :=
  F.add (d, F.add (d, t₁, t₂), F.add (d, t₃, t₄))

/-- **Split static+ephemeral Diffie–Hellman (`splitDH`)**: each party holds two static exponents
`(a₁, a₂)` / `(b₁, b₂)` and two ephemeral exponents `(x₁, x₂)` / `(y₁, y₂)`, validates incoming
peer shares with `F.isElem`, and derives the 4-term shared group element
`a₁•B₁ + x₁•B₂ + a₂•Y₁ + x₂•Y₂ = b₁•A₁ + b₂•X₁ + y₁•A₂ + y₂•X₂`. -/
@[expose] noncomputable def splitDH (F : DecodablePrimeOrderGroupFamily) : ECKProtocol F.Desc where
  staticKeyGen n d := do
    let e1 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let e2 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let g := F.encode d (F.generator d)
    pure (encECKSharePair ⟨F.smul (d, e1, g), F.smul (d, e2, g)⟩, encECKExpPair ⟨e1, e2⟩)
  init n d _ _ := do
    let e1 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let e2 ← F.toPrimeOrderGroupFamily.sampleExp n d
    let g := F.encode d (F.generator d)
    pure (encECKExpPair ⟨e1, e2⟩, encECKSharePair ⟨F.smul (d, e1, g), F.smul (d, e2, g)⟩)
  respond n d pkA _ skB inShareA := do
    let shA := decECKSharePair.decode inShareA
    if encECKSharePair shA == inShareA && F.isElem (d, shA.fst) && F.isElem (d, shA.snd) then
      let pkAp := decECKSharePair.decode pkA
      let skBp := decECKExpPair.decode skB
      let y1 ← F.toPrimeOrderGroupFamily.sampleExp n d
      let y2 ← F.toPrimeOrderGroupFamily.sampleExp n d
      let g := F.encode d (F.generator d)
      let shareB := encECKSharePair ⟨F.smul (d, y1, g), F.smul (d, y2, g)⟩
      let keyB := combineFour F.toPrimeOrderGroupFamily d
        (F.smul (d, skBp.exp1, pkAp.fst)) (F.smul (d, skBp.exp2, shA.fst))
        (F.smul (d, y1, pkAp.snd)) (F.smul (d, y2, shA.snd))
      pure (encECKExpPair ⟨y1, y2⟩, shareB, keyB, true)
    else
      pure ([], [], [], false)
  finish _ d _ pkB skA ephA inShareB := do
    let shB := decECKSharePair.decode inShareB
    if encECKSharePair shB == inShareB && F.isElem (d, shB.fst) && F.isElem (d, shB.snd) then
      let pkBp := decECKSharePair.decode pkB
      let skAp := decECKExpPair.decode skA
      let ephAp := decECKExpPair.decode ephA
      let keyA := combineFour F.toPrimeOrderGroupFamily d
        (F.smul (d, skAp.exp1, pkBp.fst)) (F.smul (d, ephAp.exp1, pkBp.snd))
        (F.smul (d, skAp.exp2, shB.fst)) (F.smul (d, ephAp.exp2, shB.snd))
      pure (keyA, true)
    else
      pure ([], false)
  idealKey d :=
    (PMF.uniformOfFintype (ZMod (F.order d))).map fun γ => F.encode d (γ • F.generator d)

/-- **Correctness of `splitDH`**: on any honest execution with static key pairs `(pkA, skA)`,
`(pkB, skB)` and honestly exchanged shares, both parties accept and derive the identical group
element key. -/
theorem splitDH_correct (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {pkA skA pkB skB ephA shareA ephB shareB keyB keyA : List Bool} {okB okA : Bool}
    (hKA : (pkA, skA) ∈ (ProbComp.eval ((splitDH F).staticKeyGen n d)).support)
    (hKB : (pkB, skB) ∈ (ProbComp.eval ((splitDH F).staticKeyGen n d)).support)
    (hI : (ephA, shareA) ∈ (ProbComp.eval ((splitDH F).init n d pkA pkB)).support)
    (hR : (ephB, shareB, keyB, okB) ∈
      (ProbComp.eval ((splitDH F).respond n d pkA pkB skB shareA)).support)
    (hF : (keyA, okA) ∈
      (ProbComp.eval ((splitDH F).finish n d pkA pkB skA ephA shareB)).support) :
    okB = true ∧ okA = true ∧ keyA = keyB := by
  simp only [splitDH] at hKA hKB hI
  supp_cases hKA
  supp_cases hKB
  supp_cases hI
  simp only [splitDH, decECKSharePair.decode_enc, decECKExpPair.decode_enc,
    F.smul_encode, F.isElem_encode, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hR
  supp_cases hR
  simp only [splitDH, decECKSharePair.decode_enc, decECKExpPair.decode_enc,
    F.smul_encode, F.isElem_encode, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hF
  supp_cases hF
  refine ⟨rfl, rfl, ?_⟩
  simp only [combineFour, F.add_encode, smul_smul, mul_comm]

end Cslib.Crypto.Protocols.AKE
