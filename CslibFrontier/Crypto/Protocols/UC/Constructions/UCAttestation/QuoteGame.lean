/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Attestation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Measured-Attestation Quote Unforgeability (`EUF-CMA` + `CRHF`)

Realization encodings, measured-attestation signing/verification algorithms (`measure`, `quoteMsg`,
`attestKeyGen`, `attestSign`, `attestVerify`), the adaptive quote-unforgeability experiment
`quoteForgeGame` / `QuoteUnforgeable`, explicit certified reductions to signature `EUF-CMA`
(`quoteSigForger`) and measurement `CRHF` (`quoteCollisionFinder`), and a concrete CRHF-necessity
attack witness (`fixedQuoteCollisionForger`, `not_quoteUnforgeable_of_collision`).

This is an original library construction adapting the hash-and-sign attestation paradigm (signing
`(H hk (eid, prog), inp, out)` with an unrestricted `WordSignatureScheme` and a keyed hash `H`).
The UC protocol `piAttest`, simulator `attestSim`, corrupted-host (`0 ∈ C`) exact UC equivalence,
honest-host (`0 ∉ C`) `CloseTo` resource coupling, and oracle rollback game live in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean`; the certified cut-forger
advantage bound `advantage_piAttest_le_quoteForge` and computational UC closeness `attest_close`
live in `CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/Realize.lean`.

## Main definitions

* `AttestKeys`: hardware attestation key bundle `(pk, hk, sk)`.
* `encQuoteStatement`/`decQuoteStatement`, `encSealedBlob`/`decSealedBlob`,
  `encAttestKeys`/`decAttestKeys`, `encEnclaveIdProg`, `encQuotePayload`,
  `encAttestPubKey`/`decAttestPubKey`, `encQuoteForgery`: canonical realization encodings and total
  decoders.
* `measure`, `quoteMsg`, `attestKeyGen`, `attestSign`, `attestVerify`: measured-attestation
  algorithms backed by a `WordSignatureScheme` and a keyed hash function `H`.
* `QuoteForger`, `attestQuoteOracle`, `runAttestQuoteOracle`, `quoteForgeGame`,
  `QuoteUnforgeable`: adaptive quote-unforgeability game and security predicate against uniform
  strict oracle-PPT forgers.
* `quoteCollisionOf`, `quoteCollisionFinder`, `quoteSigHandler`, `runQuoteSigHandler`,
  `quoteSigForger`, `fixedQuoteCollisionForger`: explicit CRHF and EUF-CMA reductions and
  collision-attack forger.

## Main results

* `attestVerify_attestSign`, `computableInPolyTime_quoteMsg`, `quoteMsg_collision_of_ne`,
  `isCollision_quoteCollisionOf_of_isSome`: completeness, polynomial-time computability, and
  collision extraction.
* `isPPT_quoteCollisionFinder`, `isOraclePPT_quoteSigForger`: uniform strict-PPT and oracle-PPT
  reduction certificates.
* `eval_run_quoteSigHandler`, `succProbability_quoteForgeGame_le`,
  `quoteUnforgeable_of_eufCma_collisionResistant`: oracle-simulation bridge, concrete bound, and
  asymptotic quote unforgeability from `WordSignatureScheme.EUFCMA` and `CollisionResistant`.
* `isOraclePPT_fixedQuoteCollisionForger`, `succProbability_quoteForgeGame_fixedCollisionForger`,
  `not_quoteUnforgeable_of_collision`: CRHF necessity witness.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 8.1 (collision resistance) and Section 13.1 (signature EUF-CMA).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 6.1 and Section 13.3 (hash-and-sign paradigm).
* [S. Goldwasser, S. Micali, R. L. Rivest, *A Digital Signature Scheme Secure Against Adaptive
  Chosen-Message Attacks*][GoldwasserMicaliRivest1988]: existential unforgeability.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Hardware key bundle and canonical realization encodings -/

/-- Encoding and total decoder for `QuoteStatement` (`eid`, `prog`, `inp` framed). -/
dec_structure encQuoteStatement decQuoteStatement : QuoteStatement where
  eid : Decoder.bits,
  prog : Decoder.bits,
  inp : Decoder.bits,
  out : Decoder.bits

/-- Encoding and total decoder for `SealedBlob` (`eid`, `prog`, binary `epoch` framed). -/
dec_structure encSealedBlob decSealedBlob : SealedBlob where
  eid : Decoder.bits,
  prog : Decoder.bits,
  epoch : Decoder.nat,
  payload : Decoder.bits

/-- Hardware attestation key bundle: verification key `pk`, hash key `hk`, signing key `sk`. -/
structure AttestKeys : Type where
  /-- Signature verification key. -/
  pk : List Bool
  /-- Measurement hash key. -/
  hk : List Bool
  /-- Hardware-protected signing key. -/
  sk : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total decoder for `AttestKeys` (`pk`, `hk` framed; `sk` unframed). -/
dec_structure encAttestKeys decAttestKeys : AttestKeys where
  pk : Decoder.bits,
  hk : Decoder.bits,
  sk : Decoder.bits

/-- Encoding of `(eid, prog)` hashed into an enclave measurement (`eid` framed). -/
abbrev encEnclaveIdProg : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- Encoding of a measured quote payload `(meas, inp, out)` (`meas` and `inp` framed). -/
abbrev encQuotePayload : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Encoding of a packed public key `(pk, hk)` (`pk` framed, `hk` unframed). -/
abbrev encAttestPubKey : (List Bool × List Bool) ↪ List Bool := encProd encBits encBits

/-- Total decoder for `encAttestPubKey`. -/
abbrev decAttestPubKey : Decoder encAttestPubKey := Decoder.bits.pair Decoder.bits

/-- Encoding of a candidate quote forgery `(stmt, sig)`. -/
abbrev encQuoteForgery : (QuoteStatement × List Bool) ↪ List Bool :=
  encProd encQuoteStatement encBits

private abbrev encQuoteRunLog : ((QuoteStatement × List Bool) × List (List Bool)) ↪ List Bool :=
  encProd encQuoteForgery (encList encBits)

private abbrev encAttestKeyInput : (ℕ × AttestKeys) ↪ List Bool := encProd encUnary encAttestKeys

/-! ### Measured-attestation algorithms and adaptive quote-unforgeability game -/

/-- Program measurement `H hk (encEnclaveIdProg (eid, prog))` binding enclave identity and code. -/
@[expose] def measure (H : List Bool → List Bool → List Bool) (hk eid prog : List Bool) :
    List Bool :=
  H hk (encEnclaveIdProg (eid, prog))

/-- Hardware-signed quote payload `(measure H hk eid prog, inp, out)`. -/
@[expose] def quoteMsg (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (stmt : QuoteStatement) : List Bool :=
  encQuotePayload (measure H hk stmt.eid stmt.prog, stmt.inp, stmt.out)

/-- Measured-attestation key generation: sample `(pk, sk) ← S.keyGen n` and `hk ← {0, 1}^n`. -/
@[expose] noncomputable def attestKeyGen (S : WordSignatureScheme) (n : ℕ) :
    ProbComp AttestKeys := do
  let keys ← S.keyGen n
  let hk ← BitString.sampleList n
  return { pk := keys.1, hk := hk, sk := keys.2 }

/-- Hardware quote signing on `stmt`: signs `quoteMsg H hk stmt` under `sk`. -/
@[expose] def attestSign (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk sk : List Bool) (stmt : QuoteStatement) : ProbComp (List Bool) :=
  S.sign sk (quoteMsg H hk stmt)

/-- Deterministic quote verification on `stmt` and `sig` under `(pk, hk)`. -/
@[expose] def attestVerify (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk pk : List Bool) (stmt : QuoteStatement) (sig : List Bool) : Bool :=
  S.verify pk (quoteMsg H hk stmt) sig

/-- **Completeness of measured attestation:** every honestly generated quote verifies. -/
theorem attestVerify_attestSign (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    {n : ℕ} {keys : AttestKeys}
    (hkeys : keys ∈ (ProbComp.eval (attestKeyGen S n)).support)
    (stmt : QuoteStatement) {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (attestSign S H keys.hk keys.sk stmt)).support) :
    attestVerify S H keys.hk keys.pk stmt sig = true := by
  supp_cases hkeys [attestKeyGen] with ⟨⟨pk₀, sk₀⟩, hkeys₀, hk₀, _, rfl⟩
  exact S.verify_sign n pk₀ sk₀ hkeys₀ (quoteMsg H hk₀ stmt) sig hsig

/-- `quoteMsg` is computable in deterministic polynomial time when `H` is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_quoteMsg {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun p : List Bool × QuoteStatement => quoteMsg H p.1 p.2)
      (encProd encBits encQuoteStatement) encBits := by
  realize_ppt [quoteMsg, measure]

/-- Adaptive quote forger receiving `(n, encAttestPubKey (pk, hk))` with oracle access to
`attestQuoteOracle` and outputting a candidate forgery `(stmt*, sig*)`. -/
abbrev QuoteForger := ℕ → List Bool → FunctionOracleComp Unit (QuoteStatement × List Bool)

/-- Stateful quote-issuance oracle: decodes each raw query to a `QuoteStatement`, signs its
measured `quoteMsg`, and logs the raw query. -/
@[expose] def attestQuoteOracle (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk sk : List Bool) (request : Unit × List Bool) :
    StateT (List (List Bool)) ProbComp (List Bool) := fun queried => do
  let stmt := decQuoteStatement.decode request.2
  let sig ← attestSign S H hk sk stmt
  return (sig, request.2 :: queried)

/-- Interpret an oracle program against `attestQuoteOracle`, starting from an empty query log. -/
@[expose] def runAttestQuoteOracle (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (hk sk : List Bool) {α : Type}
    (program : FunctionOracleComp Unit α) : ProbComp (α × List (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (attestQuoteOracle S H hk sk))
    program).run []

/-- Adaptive quote-unforgeability game for measured attestation `(S, H)`. -/
@[expose] noncomputable def quoteForgeGame (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (adversary : QuoteForger) (n : ℕ) : ProbComp Bool := do
  let keys ← attestKeyGen S n
  let ((stmtStar, sigStar), queried) ←
    runAttestQuoteOracle S H keys.hk keys.sk (adversary n (encAttestPubKey (keys.pk, keys.hk)))
  return !queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
    attestVerify S H keys.hk keys.pk stmtStar sigStar

/-- Adaptive quote unforgeability against all uniform strict oracle-PPT quote forgers. -/
abbrev QuoteUnforgeable (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (quoteForgeGame S H adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encQuoteForgery)

/-! ### CRHF reduction `quoteCollisionFinder` and EUF-CMA reduction `quoteSigForger` -/

/-- Extract a colliding `(eid, prog)` encoding pair from a quote-forgery run log. -/
@[expose] def quoteCollisionOf (H : List Bool → List Bool → List Bool) (hk : List Bool) :
    ((QuoteStatement × List Bool) × List (List Bool)) → List Bool × List Bool
  | ((stmtStar, _), queried) =>
    let rawHit := (queried.find? fun raw =>
      quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).getD []
    let stmtHit := decQuoteStatement.decode rawHit
    (encEnclaveIdProg (stmtStar.eid, stmtStar.prog), encEnclaveIdProg (stmtHit.eid, stmtHit.prog))

private theorem computableInPolyTime_quoteCollisionOf {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × ((QuoteStatement × List Bool) × List (List Bool)) =>
        quoteCollisionOf H p.1 p.2)
      (encProd encBits encQuoteRunLog) (encProd encBits encBits) := by
  have := computableInPolyTime_quoteMsg hH
  realize_ppt [quoteCollisionOf]

/-- Distinct statements with equal `quoteMsg` produce a collision for `H hk` on
`encEnclaveIdProg`. -/
theorem quoteMsg_collision_of_ne (H : List Bool → List Bool → List Bool) {hk : List Bool}
    {st₁ st₂ : QuoteStatement} (hne : st₁ ≠ st₂) (heq : quoteMsg H hk st₁ = quoteMsg H hk st₂) :
    encEnclaveIdProg (st₁.eid, st₁.prog) ≠ encEnclaveIdProg (st₂.eid, st₂.prog) ∧
      H hk (encEnclaveIdProg (st₁.eid, st₁.prog)) =
        H hk (encEnclaveIdProg (st₂.eid, st₂.prog)) := by
  obtain ⟨hmeas, hinp, hout⟩ := by simpa [Prod.mk.injEq] using encQuotePayload.injective heq
  refine ⟨fun he => hne ?_, hmeas⟩
  obtain ⟨heid, hprog⟩ := Prod.mk.inj (encEnclaveIdProg.injective he)
  rcases st₁ with ⟨e1, p1, i1, o1⟩
  rcases st₂ with ⟨e2, p2, i2, o2⟩
  simp only at heid hprog hinp hout
  subst heid
  subst hprog
  subst hinp
  subst hout
  rfl

/-- Whenever `stmtStar` was never queried and some queried statement matches `quoteMsg`,
`quoteCollisionOf` extracts a genuine collision for `H hk`. -/
theorem isCollision_quoteCollisionOf_of_isSome (H : List Bool → List Bool → List Bool)
    {n : ℕ} {hk sig : List Bool} {stmtStar : QuoteStatement} {queried : List (List Bool)}
    (hfresh : !queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) = true)
    (hfind : (queried.find? fun raw =>
      quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).isSome = true) :
    isCollision H (fun _ _ => true) n hk
      (quoteCollisionOf H hk ((stmtStar, sig), queried)).1
      (quoteCollisionOf H hk ((stmtStar, sig), queried)).2 = true := by
  obtain ⟨raw, hraw⟩ := Option.isSome_iff_exists.mp hfind
  have hmem : raw ∈ queried := List.mem_of_find?_eq_some hraw
  have hqeq : quoteMsg H hk (decQuoteStatement.decode raw) = quoteMsg H hk stmtStar :=
    beq_iff_eq.mp (List.find?_some (p := fun r =>
      quoteMsg H hk (decQuoteStatement.decode r) == quoteMsg H hk stmtStar) hraw)
  have hneStmt : stmtStar ≠ decQuoteStatement.decode raw := fun heq => by
    have hany : queried.any (fun r => decQuoteStatement.decode r == stmtStar) = true :=
      List.any_eq_true.mpr ⟨raw, hmem, beq_iff_eq.mpr heq.symm⟩
    simp [hany] at hfresh
  obtain ⟨hneEnc, hmeas⟩ := quoteMsg_collision_of_ne H hneStmt hqeq.symm
  simp only [quoteCollisionOf, hraw, Option.getD_some]
  exact isCollision_eq_true_iff.mpr ⟨rfl, rfl, hneEnc, hmeas⟩

private theorem isPPTOn_run_attestQuoteOracle (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsPPTOn encAttestKeyInput encQuoteRunLog
      (fun caller =>
        runAttestQuoteOracle S H caller.2.hk caller.2.sk
          (adversary caller.1 (encAttestPubKey (caller.2.pk, caller.2.hk)))) := by
  have := computableInPolyTime_quoteMsg hH
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × AttestKeys =>
      (caller.1, encAttestPubKey (caller.2.pk, caller.2.hk)))
    (initial := fun _ => ([] : List (List Bool)))
    (entryBound := fun _ query => query.length)
    (by realize_ppt) (by realize_ppt [attestQuoteOracle, attestSign])
    (by realize_ppt) (by growth_poly)
  intro _ request _ _ hresult
  supp_cases hresult [attestQuoteOracle, attestSign] with ⟨_, _, rfl⟩
  exact Or.inr ⟨request.2, rfl, le_rfl⟩

/-- **CRHF collision-finding reduction (`B_hash`):** simulates `attestQuoteOracle` under a fresh
signature key pair and extracts a measurement hash collision via `quoteCollisionOf`. -/
@[expose] def quoteCollisionFinder (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (adversary : QuoteForger) : CollisionFinder :=
  fun n hk => do
    let keys ← S.keyGen n
    let ak : AttestKeys := { pk := keys.1, hk := hk, sk := keys.2 }
    let out ← runAttestQuoteOracle S H ak.hk ak.sk (adversary n (encAttestPubKey (ak.pk, ak.hk)))
    return quoteCollisionOf H hk out

/-- Uniform strict-PPT witness for `quoteCollisionFinder` (`B_hash`). -/
@[program_certificate]
theorem isPPT_quoteCollisionFinder (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsPPT (encProd encBits encBits) (quoteCollisionFinder S H adversary) := by
  have := S.keyGen_ppt
  have := isPPTOn_run_attestQuoteOracle S hH hadversary
  have := computableInPolyTime_quoteCollisionOf hH
  realize_ppt [quoteCollisionFinder]

/-- Stateless open oracle handler forwarding measured `quoteMsg` queries to the external signature
oracle and clamping signature replies to `bound n msg.length` bits. -/
@[expose] def quoteSigHandler (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let msg := quoteMsg H hk (decQuoteStatement.decode request.2)
  let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
  return (sig, ())

/-- Interpret a quote-forger program via `quoteSigHandler` against an external signature oracle. -/
@[expose] def runQuoteSigHandler (H : List Bool → List Bool → List Bool) (hk : List Bool)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) {α : Type} (program : FunctionOracleComp Unit α) :
    FunctionOracleComp Unit (α × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
      (quoteSigHandler H hk bound n))
    program).run ()

/-- **Signature EUF-CMA reduction (`B_sig`):** samples a fresh `n`-bit hash key `hk`, forwards
measured quote queries to the external signing oracle, and outputs
`(quoteMsg H hk stmt*, sig*)`. -/
@[expose] noncomputable def quoteSigForger (H : List Bool → List Bool → List Bool)
    (bound : ℕ → ℕ → ℕ) (adversary : QuoteForger) : Forger := fun n pk => do
  let hk ← ProbOracleComp.sample (BitString.sampleList n)
  let (forgery, _) ← runQuoteSigHandler H hk bound n (adversary n (encAttestPubKey (pk, hk)))
  return (quoteMsg H hk forgery.1, forgery.2)

private theorem isOraclePPTOn_quoteSigHandler {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) encBits)
        (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨⟨⟨n, _⟩, hk⟩, req, st⟩ => quoteSigHandler H hk bound n req st) := by
  have := computableInPolyTime_quoteMsg hH
  realize_ppt [quoteSigHandler]

/-- Uniform strict oracle-PPT witness for `quoteSigForger` (`B_sig`). -/
theorem isOraclePPT_quoteSigForger {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hboundPoly : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : QuoteForger} (hadversary : IsOraclePPT encQuoteForgery adversary) :
    IsOraclePPT (encProd encBits encBits) (quoteSigForger H bound adversary) := by
  have := computableInPolyTime_quoteMsg hH
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (prepare := fun (⟨⟨n, pk⟩, hk⟩ : (ℕ × List Bool) × List Bool) =>
      (n, encAttestPubKey (pk, hk)))
    (handler := fun (⟨⟨n, _⟩, hk⟩ : (ℕ × List Bool) × List Bool) req st =>
      quoteSigHandler H hk bound n req st)
    (initial := fun _ => ())
    (by realize_ppt) (isOraclePPTOn_quoteSigHandler hH hboundPoly) (.const ())
  realize_ppt [quoteSigForger, runQuoteSigHandler]

/-- Running `runQuoteSigHandler` against `S.signingOracle sk` matches `runAttestQuoteOracle`,
mapping the logged raw quote queries through `quoteMsg H hk ∘ decQuoteStatement.decode`. -/
theorem eval_run_quoteSigHandler (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {n : ℕ} {sk hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign sk msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S.signingOracle sk q state))
      (runQuoteSigHandler H hk bound n program) [] =
      (ProbComp.eval (runAttestQuoteOracle S H hk sk program)).map (fun r =>
        ((r.1, ()), r.2.map fun raw => quoteMsg H hk (decQuoteStatement.decode raw))) := by
  rw [← ProbOracleComp.eval_run_interpret_eq_runWith, runQuoteSigHandler, runAttestQuoteOracle,
    ProbOracleComp.eval_run_interpret, ProbOracleComp.eval_run_interpret,
    ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun (q : Unit × List Bool) (queried : List (List Bool)) =>
      ProbComp.eval (attestQuoteOracle S H hk sk q queried))
    (oracle' := fun (q : Unit × List Bool) (state : Unit × List (List Bool)) =>
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q state => ProbComp.eval (S.signingOracle sk q state)))
        ((quoteSigHandler H hk bound n q).run state.1)).run state.2).map
          (fun ⟨⟨sig, u⟩, log⟩ => (sig, u, log)))
    (represent := fun queried =>
      ((), queried.map fun raw => quoteMsg H hk (decQuoteStatement.decode raw)))
    (step := by
      rintro ⟨⟨⟩, raw⟩ queried
      let msg := quoteMsg H hk (decQuoteStatement.decode raw)
      change PMF.map
          (fun x => (x.1, (), List.map (fun r => quoteMsg H hk (decQuoteStatement.decode r)) x.2))
          (ProbComp.eval (attestQuoteOracle S H hk sk ((), raw) queried)) =
        PMF.map (fun ⟨⟨sig, u⟩, log⟩ => (sig, u, log))
          ((OracleComp.interpret
            (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
              (fun q state => ProbComp.eval (S.signingOracle sk q state)))
            (do let sig ← List.take (bound n msg.length) <$> ProbOracleComp.query ((), msg)
                return (sig, ()))).run
            (queried.map fun r => quoteMsg H hk (decQuoteStatement.decode r)))
      simp only [OracleComp.interpret_bind, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, OracleComp.interpret_pure, StateT.run_bind,
        StateT.run_map, StateT.run_pure]
      simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
        SignatureScheme.signingOracleOn, ↓reduceIte, attestQuoteOracle, attestSign,
        List.map_cons, pmf_norm, msg]
      refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
      rw [List.take_of_length_le (hbound _ sig hsig)])
    program []
  rw [show ((), ([] : List (List Bool)).map fun raw =>
    quoteMsg H hk (decQuoteStatement.decode raw)) = ((), []) from rfl] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-! ### Concrete and asymptotic quote-unforgeability theorems -/

/-- **Concrete quote-unforgeability bound:** forging a measured attestation quote succeeds at most
as often as `quoteSigForger` (`B_sig`) breaks `S.eufCmaGame` plus `quoteCollisionFinder` (`B_hash`)
finds a collision in `H`. -/
theorem succProbability_quoteForgeGame_le (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {bound : ℕ → ℕ → ℕ}
    (adversary : QuoteForger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval (quoteForgeGame S H adversary n)) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame (quoteSigForger H bound adversary) n)) +
        Game.succProbability (ProbComp.eval (collisionGame H (fun _ _ => true)
          (quoteCollisionFinder S H adversary) n)) := by
  let runDist (keys : List Bool × List Bool) (hk : List Bool) :=
    ProbComp.eval
      (runAttestQuoteOracle S H hk keys.2 (adversary n (encAttestPubKey (keys.1, hk))))
  have hsig : ProbComp.eval (S.eufCmaGame (quoteSigForger H bound adversary) n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun ⟨⟨stmtStar, sigStar⟩, queried⟩ =>
            PMF.pure (!(queried.map fun raw =>
                  quoteMsg H hk (decQuoteStatement.decode raw)).contains
                (quoteMsg H hk stmtStar) &&
              S.verify keys.1 (quoteMsg H hk stmtStar) sigStar) := by
    simp only [WordSignatureScheme.eufCmaGame, quoteSigForger,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      BitString.eval_sampleList, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
    rw [eval_run_quoteSigHandler S H (hbound keys hkeys), PMF.bind_map]
    rfl
  have hcol : ProbComp.eval (collisionGame H (fun _ _ => true)
        (quoteCollisionFinder S H adversary) n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun out =>
            PMF.pure (isCollision H (fun _ _ => true) n hk
              (quoteCollisionOf H hk out).1 (quoteCollisionOf H hk out).2) := by
    simp only [collisionGame, quoteCollisionFinder, BitString.eval_sampleList, pmf_norm]
    rw [PMF.bind_comm]
  have hgame : ProbComp.eval (quoteForgeGame S H adversary n) =
      (ProbComp.eval (S.keyGen n)).bind fun keys =>
        (BitString.uniformList n).bind fun hk =>
          (runDist keys hk).bind fun ⟨⟨stmtStar, sigStar⟩, queried⟩ =>
            PMF.pure (!queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
              attestVerify S H hk keys.1 stmtStar sigStar) := by
    simp only [quoteForgeGame, attestKeyGen, BitString.eval_sampleList, pmf_norm]
    rfl
  rw [hgame, hsig, hcol]
  refine Game.succProbability_bind_le_add_on_support _ fun keys _ =>
    Game.succProbability_bind_le_add_on_support _ fun hk _ =>
      Game.succProbability_bind_le_add_on_support _ fun ⟨⟨stmtStar, sigStar⟩, queried⟩ _ => ?_
  dsimp only
  cases hwin : (!queried.any (fun raw => decQuoteStatement.decode raw == stmtStar) &&
      attestVerify S H hk keys.1 stmtStar sigStar)
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    cases hfind : (queried.find? fun raw =>
        quoteMsg H hk (decQuoteStatement.decode raw) == quoteMsg H hk stmtStar).isSome
    · have hnotmem : (queried.map fun raw =>
          quoteMsg H hk (decQuoteStatement.decode raw)).contains (quoteMsg H hk stmtStar) = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨raw, hraw, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨raw, hraw, beq_iff_eq.mpr hcoll⟩))
      have hver' : S.verify keys.1 (quoteMsg H hk stmtStar) sigStar = true := hver
      simp only [hnotmem, hver', Bool.not_false, Bool.and_self]
      exact le_add_right le_rfl
    · rw [isCollision_quoteCollisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-- **Asymptotic quote unforgeability from `WordSignatureScheme.EUFCMA` + `CollisionResistant`:**
under signature `EUF-CMA` and polynomial-time collision resistance of `H`, measured attestation is
`QuoteUnforgeable` against all uniform strict oracle-PPT adversaries. -/
theorem quoteUnforgeable_of_eufCma_collisionResistant
    {S : WordSignatureScheme} (hS : S.EUFCMA)
    {H : List Bool → List Bool → List Bool} (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    QuoteUnforgeable S H := by
  obtain ⟨bound, hboundPoly, hbound_le⟩ := S.toSignatureScheme.exists_sign_length_bound
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  have hsig := hS.negligible (quoteSigForger H bound adversary)
    (isOraclePPT_quoteSigForger hH hboundPoly hadversary)
  have hcol := hCR.negligible (quoteCollisionFinder S H adversary)
    (isPPT_quoteCollisionFinder S hH hadversary)
  negligible using fun n => succProbability_quoteForgeGame_le S H adversary n (hbound_le n)

/-! ### CRHF necessity witness -/

/-- Explicit 1-query oracle-PPT quote forger exploiting a key-independent measurement collision. -/
@[expose] def fixedQuoteCollisionForger (bound : ℕ → ℕ) (stmt₀ stmt₁ : QuoteStatement) :
    QuoteForger := fun n _ => do
  let sig ← List.take (bound n) <$> ProbOracleComp.query ((), encQuoteStatement stmt₀)
  return (stmt₁, sig)

/-- `fixedQuoteCollisionForger` is uniformly strict oracle-PPT when `bound` is polynomial-time. -/
theorem isOraclePPT_fixedQuoteCollisionForger {bound : ℕ → ℕ}
    (hbound : ComputableInPolyTime bound encUnary encUnary)
    (stmt₀ stmt₁ : QuoteStatement) :
    IsOraclePPT encQuoteForgery (fixedQuoteCollisionForger bound stmt₀ stmt₁) := by
  realize_ppt [fixedQuoteCollisionForger]

/-- Under a key-independent `quoteMsg` collision `stmt₀ ≠ stmt₁`, `fixedQuoteCollisionForger` wins
`quoteForgeGame` with exact probability `1`. -/
theorem succProbability_quoteForgeGame_fixedCollisionForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {n : ℕ} {bound : ℕ → ℕ}
    {stmt₀ stmt₁ : QuoteStatement} (hne : stmt₀ ≠ stmt₁)
    (hcoll : ∀ hk : List Bool, hk.length = n → quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁)
    (hbound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk : List Bool, hk.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (quoteMsg H hk stmt₀))).support,
        sig.length ≤ bound n) :
    Game.succProbability (ProbComp.eval
      (quoteForgeGame S H (fixedQuoteCollisionForger bound stmt₀ stmt₁) n)) = 1 := by
  have heval : ProbComp.eval
      (quoteForgeGame S H (fixedQuoteCollisionForger bound stmt₀ stmt₁) n) = PMF.pure true := by
    simp only [quoteForgeGame, attestKeyGen, runAttestQuoteOracle, fixedQuoteCollisionForger,
      OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
      OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure]
    simp only [StateT.run, attestQuoteOracle, attestSign, BitString.eval_sampleList, pmf_norm]
    refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ _ fun hk hhk => ?_).trans (PMF.bind_const _ _)
    have hlen : hk.length = n := BitString.length_of_mem_support_uniformList hhk
    rw [decQuoteStatement.decode_enc]
    refine (PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_).trans (PMF.bind_const _ _)
    rw [List.take_of_length_le (hbound keys hkeys hk hlen sig hsig)]
    have hver : attestVerify S H hk keys.1 stmt₁ sig = true := by
      unfold attestVerify
      rw [← hcoll hk hlen]
      exact S.verify_sign n keys.1 keys.2 hkeys (quoteMsg H hk stmt₀) sig hsig
    simp only [List.any_cons, List.any_nil, Bool.or_false, decQuoteStatement.decode_enc,
      beq_false_of_ne hne, hver, Bool.not_false, Bool.and_self]
  simp only [heval, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

/-- **CRHF necessity:** a key-independent measurement collision breaks `QuoteUnforgeable S H` for
every signature scheme `S`. -/
theorem not_quoteUnforgeable_of_collision (S : WordSignatureScheme)
    {H : List Bool → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {eid₀ prog₀ eid₁ prog₁ : List Bool} (hne : (eid₀, prog₀) ≠ (eid₁, prog₁))
    (hcoll : ∀ hk, measure H hk eid₀ prog₀ = measure H hk eid₁ prog₁) :
    ¬ QuoteUnforgeable S H := by
  intro hsec
  let stmt₀ : QuoteStatement := { eid := eid₀, prog := prog₀, inp := [], out := [] }
  let stmt₁ : QuoteStatement := { eid := eid₁, prog := prog₁, inp := [], out := [] }
  have hneStmt : stmt₀ ≠ stmt₁ := fun h =>
    hne (Prod.ext (congrArg QuoteStatement.eid h) (congrArg QuoteStatement.prog h))
  obtain ⟨ck, dk, hlenk⟩ := S.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := S.sign_ppt.length_le
  obtain ⟨cH, dH, hHlen⟩ := hH.isPPTOn.length_le
  let qLen : ℕ → ℕ := fun n =>
    2 * (cH * (2 * n + 1 + (2 * eid₀.length + 1 + prog₀.length) + 1) ^ dH) + 6
  let bound : ℕ → ℕ := fun n => cs * (2 * (ck * (n + 1) ^ dk) + qLen n + 2) ^ ds
  have hboundPoly : ComputableInPolyTime bound encUnary encUnary := by
    dsimp only [bound, qLen]
    fun_prop
  have hbound : ∀ n, ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support,
      ∀ hk : List Bool, hk.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign keys.2 (quoteMsg H hk stmt₀))).support,
        sig.length ≤ bound n := by
    intro n keys hkeys hk hhk sig hsig
    have hkeyLen := hlenk n keys hkeys
    simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hkeyLen
    have hml : (measure H hk eid₀ prog₀).length ≤
        cH * (2 * n + 1 + (2 * eid₀.length + 1 + prog₀.length) + 1) ^ dH := by
      have h1 := hHlen (hk, encEnclaveIdProg (eid₀, prog₀)) (measure H hk eid₀ prog₀)
        (by simp [measure])
      simp only [encBits_apply, length_encProd, hhk] at h1
      exact h1
    have hql : (quoteMsg H hk stmt₀).length ≤ qLen n := by
      simp only [quoteMsg, encQuotePayload, stmt₀, length_encProd, encBits_apply,
        List.length_nil, qLen]
      omega
    have hsigLen := hlens (keys.2, quoteMsg H hk stmt₀) sig hsig
    simp only [length_encProd, encBits_apply] at hsigLen
    exact hsigLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  have hqColl : ∀ n (hk : List Bool), hk.length = n → quoteMsg H hk stmt₀ = quoteMsg H hk stmt₁ :=
    fun _ hk _ => by simp only [quoteMsg, stmt₀, stmt₁, hcoll hk]
  exact not_negligible_const one_ne_zero
    ((hsec (fixedQuoteCollisionForger bound stmt₀ stmt₁)
      (isOraclePPT_fixedQuoteCollisionForger hboundPoly stmt₀ stmt₁)).congr fun n => by
      simpa only [Game.advantage_pure_false] using
        succProbability_quoteForgeGame_fixedCollisionForger S H hneStmt (hqColl n) (hbound n))

/-! ### Executable collision-extraction and CRHF-necessity witnesses -/

/-- `quoteCollisionOf` extracts a genuine collision for a constant hash function on a colliding
quote log. -/
private example :
    let constHash : List Bool → List Bool → List Bool := fun _ _ => []
    let stmt0 : QuoteStatement := { eid := [false], prog := [], inp := [], out := [] }
    let stmt1 : QuoteStatement := { eid := [true], prog := [], inp := [], out := [] }
    let pair := quoteCollisionOf constHash [] ((stmt1, []), [encQuoteStatement stmt0])
    isCollision constHash (fun _ _ => true) 0 [] pair.1 pair.2 = true := by
  decide

/-- Concrete CRHF-necessity and `WordSignatureScheme` non-vacuity witness: the constant hash
breaks `QuoteUnforgeable` against an explicit echo `WordSignatureScheme` (and every `S`). -/
private example :
    let echoSig : WordSignatureScheme :=
      { keyGen := fun _ => pure ([], [])
        sign := fun _ msg => pure msg
        verify := fun _ msg sig => msg == sig
        keyGen_ppt := by realize_ppt
        sign_ppt := by realize_ppt
        verify_polyTime := by realize_ppt
        verify_sign := fun _ _ _ _ _ _ hsig => by
          simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsig
          subst hsig
          simp }
    let constHash : List Bool → List Bool → List Bool := fun _ _ => []
    ¬ QuoteUnforgeable echoSig constHash := by
  intro echoSig constHash
  have hH : ComputableInPolyTime (fun p : List Bool × List Bool => constHash p.1 p.2)
      (encProd encBits encBits) encBits := by
    realize_ppt [constHash]
  exact not_quoteUnforgeable_of_collision echoSig hH
    (eid₀ := [false]) (prog₀ := []) (eid₁ := [true]) (prog₁ := [])
    (by decide) (fun _ => rfl)

end Cslib.Crypto.Protocols.UC.Attestation
