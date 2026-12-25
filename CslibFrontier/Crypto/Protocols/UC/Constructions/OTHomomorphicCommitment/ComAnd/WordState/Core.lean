/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Sim
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Association-List Word State and Transitions for `comAndSimWord`

Defines the word-state straight-line simulator `comAndSimWord` counterpart of `comAndSim`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/OTHomomorphicCommitment/ComAnd/Protocol/Sim.lean`,
#1212), together with its internal state representation, codecs, lazy auxiliary-slot overlay, and
in-place transition helpers (`ComAndWordInternal`) shared by `ComAnd.WordState.Equiv` and
`ComAnd.WordState`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.comAndSimWord`: word-state straight-line simulator counterpart of
  `comAndSim`.
* `Cslib.Crypto.Protocols.UC.ComAndWordInternal.ComAndSimWordState`,
  `encComAndSimWordState`, `comAndSimWordStateDecoder`, `comAndSimWordHandle`: internal word state,
  binary framing codec, and transition handler consumed by `ComAnd.WordState.Equiv` and
  `ComAnd.WordState`.

## Scope and guarantees

All definitions operate inside the two-party static-corruption pull-based word-port UC model
(`WordInterface.lean` and `PPT.lean`); no equivalence with [Canetti2020] interactive Turing
machines is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC.ComAndWordInternal

open Turing.MultiTapeTM Cslib.Probability

/-! ### Phase codecs, association-list state, and in-place list updates -/

/-- Sum presentation of `SimProverState` framing `(idA, idB)` identically in `.committed` and
`.responded` so updating `.committed → .responded` in place adds only `2 * |es| + |tBits| + 1`
bits. -/
@[expose] port_equiv simProverEquiv :
    SimProverState ≃ Unit ⊕ ((ℕ × ℕ) × (Unit ⊕ (List Bool × List Bool))) where
  | .idle <=> .inl ()
  | .committed idA idB <=> .inr ((idA, idB), .inl ())
  | .responded idA idB es tBits <=> .inr ((idA, idB), .inr (es, tBits))

/-- Binary encoding of `SimProverState`. -/
abbrev encSimProverState : SimProverState ↪ List Bool :=
  simProverEquiv.toEmbedding.trans
    (encSum encUnit (encProd (encProd encNat encNat) (encSum encUnit (encProd encBits encBits))))

/-- Total decoder for `SimProverState`. -/
@[expose] def simProverDecoder : Decoder encSimProverState :=
  (Decoder.unit.sum ((Decoder.nat.pair Decoder.nat).pair
    (Decoder.unit.sum (Decoder.bits.pair Decoder.bits)))).mapEquiv simProverEquiv

/-- Sum presentation of `VerifierProofState` so updating `.challenged → .verified` or `.aborted`
in place has non-positive encoded-length delta. -/
@[expose] port_equiv verifierProofEquiv :
    VerifierProofState ≃ Unit ⊕ (Unit ⊕ ((ℕ × ℕ) × Option (List Bool))) where
  | .idle <=> .inl ()
  | .aborted <=> .inr (.inl ())
  | .verified idA idB <=> .inr (.inr ((idA, idB), none))
  | .challenged idA idB es <=> .inr (.inr ((idA, idB), some es))

/-- Binary encoding of `VerifierProofState`. -/
abbrev encVerifierProofState : VerifierProofState ↪ List Bool :=
  verifierProofEquiv.toEmbedding.trans
    (encSum encUnit (encSum encUnit (encProd (encProd encNat encNat) (encSilentOption encBits))))

/-- Total decoder for `VerifierProofState`. -/
@[expose] def verifierProofDecoder : Decoder encVerifierProofState :=
  (Decoder.unit.sum (Decoder.unit.sum
    ((Decoder.nat.pair Decoder.nat).pair (Decoder.option Decoder.bits)))).mapEquiv
    verifierProofEquiv

/-- Association-list word state mirroring `ComAndSimState`. -/
structure ComAndSimWordState : Type where
  /-- Embedded word state for child `fHCom2` (user/corrupted entries plus delivery/abort). -/
  simHCom : HCom2WordState
  /-- Honest-prover AND-proof phases for `sender = 0`. -/
  prover0 : List (ℕ × SimProverState) := []
  /-- Honest-prover AND-proof phases for `sender = 1`. -/
  prover1 : List (ℕ × SimProverState) := []
  /-- Honest-verifier AND-verification phases for `sender = 0`. -/
  verifier0 : List (ℕ × VerifierProofState) := []
  /-- Honest-verifier AND-verification phases for `sender = 1`. -/
  verifier1 : List (ℕ × VerifierProofState) := []
  deriving DecidableEq, Repr

/-- Framing binary encoding and total decoder for `ComAndSimWordState`. -/
dec_structure encComAndSimWordState comAndSimWordStateDecoder : ComAndSimWordState where
  simHCom : hcom2WordStateDecoder,
  prover0 : (Decoder.list (Decoder.nat.pair simProverDecoder)),
  prover1 : (Decoder.list (Decoder.nat.pair simProverDecoder)),
  verifier0 : (Decoder.list (Decoder.nat.pair verifierProofDecoder)),
  verifier1 : (Decoder.list (Decoder.nat.pair verifierProofDecoder))

/-- Update the first entry with key `k` in an association list via `f` (in place). -/
@[expose] def updateFirst {α : Type} (k : ℕ) (f : α → α) : List (ℕ × α) → List (ℕ × α)
  | [] => []
  | (k', v) :: rest => if k' = k then (k', f v) :: rest else (k', v) :: updateFirst k f rest

/-- Lookup law for `updateFirst`. -/
theorem lookup_updateFirst {α : Type} (k : ℕ) (f : α → α) (l : List (ℕ × α)) (j : ℕ) :
    (updateFirst k f l).lookup j = if j = k then (l.lookup k).map f else l.lookup j := by
  induction l with
  | nil => simp [updateFirst]
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    dsimp only [updateFirst]
    by_cases hk : k' = k
    · subst hk
      by_cases hj : j = k' <;> simp [List.lookup_cons_eq_ite, hj]
    · simp only [hk, ↓reduceIte]
      by_cases hj : j = k'
      · subst hj
        simp [hk]
      · by_cases hjk : j = k
        · subst hjk
          simp [List.lookup_cons_eq_ite, hj, ih]
        · simp [List.lookup_cons_eq_ite, hj, hjk, ih]

/-- In-place entry transition `.committed idA idB → .responded idA idB es tBits`. -/
@[expose] def respondEntry (es tBits : List Bool) : SimProverState → SimProverState
  | .committed idA idB => .responded idA idB es tBits
  | st => st

/-- In-place entry transition `.challenged idA idB _ → .verified idA idB`. -/
@[expose] def verifyEntry : VerifierProofState → VerifierProofState
  | .challenged idA idB _ => .verified idA idB
  | st => st

/-- In-place entry transition `.challenged _ _ _ → .aborted`. -/
@[expose] def abortEntry : VerifierProofState → VerifierProofState
  | .challenged _ _ _ => .aborted
  | st => st

/-- Initial `ComAndSimWordState` with child `fHCom2` capacity `c`. -/
@[expose] def ComAndSimWordState.init (c : ℕ) : ComAndSimWordState :=
  { simHCom := HCom2WordState.init c }

/-- Project `sender`'s prover association list. -/
@[expose] def ComAndSimWordState.proverList (s : ComAndSimWordState) (sender : Fin 2) :
    List (ℕ × SimProverState) :=
  if sender = 0 then s.prover0 else s.prover1

/-- Replace `sender`'s prover association list. -/
@[expose] def ComAndSimWordState.setProverList (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × SimProverState)) : ComAndSimWordState :=
  if sender = 0 then { s with prover0 := l } else { s with prover1 := l }

/-- Look up simulated prover phase for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.prover (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ) :
    SimProverState :=
  ((s.proverList sender).lookup idD).getD .idle

/-- Record simulated prover phase `st` for `(sender, idD)` by prepending. -/
@[expose] def ComAndSimWordState.setProver (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (st : SimProverState) : ComAndSimWordState :=
  s.setProverList sender ((idD, st) :: s.proverList sender)

/-- Update `(sender, idD)` from `.committed` to `.responded` in place. -/
@[expose] def ComAndSimWordState.respondProver (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (es tBits : List Bool) : ComAndSimWordState :=
  s.setProverList sender (updateFirst idD (respondEntry es tBits) (s.proverList sender))

/-- Project `sender`'s verifier association list. -/
@[expose] def ComAndSimWordState.verifierList (s : ComAndSimWordState) (sender : Fin 2) :
    List (ℕ × VerifierProofState) :=
  if sender = 0 then s.verifier0 else s.verifier1

/-- Replace `sender`'s verifier association list. -/
@[expose] def ComAndSimWordState.setVerifierList (s : ComAndSimWordState) (sender : Fin 2)
    (l : List (ℕ × VerifierProofState)) : ComAndSimWordState :=
  if sender = 0 then { s with verifier0 := l } else { s with verifier1 := l }

/-- Look up simulated verifier phase for `(sender, idD)`. -/
@[expose] def ComAndSimWordState.verifier (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ) :
    VerifierProofState :=
  ((s.verifierList sender).lookup idD).getD .idle

/-- Record simulated verifier phase `st` for `(sender, idD)` by prepending. -/
@[expose] def ComAndSimWordState.setVerifier (s : ComAndSimWordState) (sender : Fin 2) (idD : ℕ)
    (st : VerifierProofState) : ComAndSimWordState :=
  s.setVerifierList sender ((idD, st) :: s.verifierList sender)

/-- Update `(sender, idD)` from `.challenged` to `.verified` in place. -/
@[expose] def ComAndSimWordState.verifyVerifier (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) : ComAndSimWordState :=
  s.setVerifierList sender (updateFirst idD verifyEntry (s.verifierList sender))

/-- Update `(sender, idD)` from `.challenged` to `.aborted` in place. -/
@[expose] def ComAndSimWordState.abortVerifier (s : ComAndSimWordState) (sender : Fin 2)
    (idD : ℕ) : ComAndSimWordState :=
  s.setVerifierList sender (updateFirst idD abortEntry (s.verifierList sender))

/-- Replace `sender`'s `simHCom` bank. -/
@[expose] def ComAndSimWordState.setBank (s : ComAndSimWordState) (sender : Fin 2)
    (b : HComWordState) : ComAndSimWordState :=
  { s with simHCom := s.simHCom.setBank sender b }

/-! ### Lazy auxiliary-slot overlay and pure loop mirrors -/

/-- Virtual auxiliary commitment bit for `id ∈ [c, c + 2 * κ * c)` derived from `p`. -/
@[expose] def auxBit? (c κ : ℕ) (p : List (ℕ × SimProverState)) (id : ℕ) : Option Bool :=
  if 0 < κ && c ≤ id && id < c + 2 * κ * c then
    match (p.lookup (((id - c) / 2) / κ)).getD .idle with
    | .idle => none
    | .committed _ _ | .responded _ _ _ _ => some false
  else none

/-- Virtual auxiliary linear opening for `ids` derived from `p` in constant time via `ids.head?`. -/
@[expose] def auxOpened? (c κ : ℕ) (p : List (ℕ × SimProverState)) (ids : List ℕ) : Option Bool :=
  match ids with
  | [] => none
  | hd :: _ =>
    if 0 < κ && c ≤ hd && hd < c + 2 * κ * c then
      let idD := ((hd - c) / 2) / κ
      let r := ((hd - c) / 2) % κ
      let rU := min r κ
      match (p.lookup idD).getD .idle with
      | .responded idA idB es tBits =>
        let e := es.getD rU false
        let t := tBits.getD rU false
        if (hd - c) % 2 = 0 then
          if ids == andLin1 c κ idD idA r e then some t else none
        else
          if ids == andLin2 c κ idD idB r e t then some false else none
      | .idle | .committed _ _ => none
    else none

/-- Effective commitment bit of bank `sender` combining lazy auxiliary slots with `simHCom`. -/
@[expose] def ComAndSimWordState.virtualBit (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (id : ℕ) : Option Bool :=
  let b := s.simHCom.bank sender
  if sender ∈ C then b.bits.lookup id
  else (auxBit? c κ (s.proverList sender) id).or (b.bits.lookup id)

/-- Effective linear opening of bank `sender` combining lazy auxiliary openings with `simHCom`. -/
@[expose] def ComAndSimWordState.virtualOpened (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) (ids : List ℕ) : Option Bool :=
  let b := s.simHCom.bank sender
  if sender ∈ C then b.opened.lookup ids
  else (auxOpened? c κ (s.proverList sender) ids).or (b.opened.lookup ids)

/-- Interpret bank `sender` of `ComAndSimWordState` as `HComState`. -/
@[expose] def ComAndSimWordState.toBank (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) (sender : Fin 2) : HComState where
  cap := (s.simHCom.bank sender).cap
  bits id := s.virtualBit C c κ sender id
  comDelivered id := (s.simHCom.bank sender).comDelivered.contains id
  opened ids := s.virtualOpened C c κ sender ids
  openDelivered ids := (s.simHCom.bank sender).openDelivered.contains ids
  aborted := (s.simHCom.bank sender).aborted

/-- Interpret `ComAndSimWordState` as `ComAndSimState`. -/
@[expose] def ComAndSimWordState.toComAndSimState (C : Finset (Fin 2)) (c κ : ℕ)
    (s : ComAndSimWordState) : ComAndSimState where
  simHCom := { bank := fun sender => s.toBank C c κ sender }
  simProver := s.prover
  simVerifier := s.verifier

/-- Iterative fold counterpart of `evalCheckAuxCom`. -/
@[expose] def evalCheckAuxComWord (b : HComWordState) (c κ idD k : ℕ) : Bool :=
  (List.range k).foldl (fun acc r =>
    acc && b.comDelivered.contains (andRSlot c κ idD r) &&
      b.comDelivered.contains (andUSlot c κ idD r)) true

/-- Single repetition step of `evalVerifyAuxWord`. -/
@[expose] def verifyAuxStepWord (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) (st : VerifyStatus) (r : ℕ) :
    VerifyStatus :=
  if st == .rejected then .rejected
  else
    let e := es.getD r false
    let l1 := andLin1 c κ idD idA r e
    let b := s.simHCom.bank sender
    if b.openDelivered.contains l1 then
      match s.virtualOpened C c κ sender l1 with
      | some t =>
        let l2 := andLin2 c κ idD idB r e t
        if b.openDelivered.contains l2 then
          match s.virtualOpened C c κ sender l2 with
          | some false => st | some true => .rejected | none => .waiting
        else .waiting
      | none => .waiting
    else .waiting

/-- Iterative fold counterpart of `evalVerifyAux`. -/
@[expose] def evalVerifyAuxWord (C : Finset (Fin 2)) (c κ : ℕ) (s : ComAndSimWordState)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) (k : ℕ) : VerifyStatus :=
  (List.range k).foldl (verifyAuxStepWord C c κ s sender idD idA idB es) .accepted

/-- Receiver-side poll on `bank sender` using `virtualOpened`. -/
@[expose] def ComAndSimWordState.stepReceiverWord (C : Finset (Fin 2)) (c κ : ℕ)
    (sender : Fin 2) (x : HComInput) (s : ComAndSimWordState) : Option HComOutput :=
  let b := s.simHCom.bank sender
  match x with
  | .queryCommit id =>
    if b.comDelivered.contains id then some (.committed id)
    else if b.aborted then some .aborted else none
  | .queryOpen ids =>
    if b.openDelivered.contains ids then
      match s.virtualOpened C c κ sender ids with
      | some v => some (.openedLin ids v) | none => none
    else if b.aborted then some .aborted else none
  | .commit _ _ | .openLin _ => none

/-- Child `fHCom2` backdoor step on `bank sender` using `virtualBit` and `virtualOpened`. -/
@[expose] def ComAndSimWordState.stepBackdoorWord (C : Finset (Fin 2)) (c κ : ℕ)
    (sender : Fin 2) (q : HComBackdoor) (s : ComAndSimWordState) :
    Option HComOutput × ComAndSimWordState :=
  let b := s.simHCom.bank sender
  match q with
  | .queryCommit id =>
    (if (s.virtualBit C c κ sender id).isSome then some (.committed id)
      else if b.aborted then some .aborted else none, s)
  | .queryOpen ids =>
    (match s.virtualOpened C c κ sender ids with
      | some v => some (.openedLin ids v)
      | none => if b.aborted then some .aborted else none, s)
  | .deliverCommit id =>
    if !b.aborted && (s.virtualBit C c κ sender id).isSome then
      (none, s.setBank sender { b with comDelivered := id :: b.comDelivered })
    else (none, s)
  | .deliverOpen ids =>
    if !b.aborted && (s.virtualOpened C c κ sender ids).isSome then
      (none, s.setBank sender { b with openDelivered := ids :: b.openDelivered })
    else (none, s)
  | .abort => (none, s.setBank sender { b with aborted := true })

/-! ### Word-state simulator transitions and `comAndSimWord` -/

/-- Ideal routed network specification queried by `comAndSimWord`. -/
abbrev FComAndRoutedSpecW :=
  netSpec (RoutedNetQ 2 HComAndInput HComAndBackdoor)
    (RoutedNetR HComAndOutput (Option HComAndOutput))

/-- Conditionally forward a query to the ideal network, discarding its reply. -/
@[expose] def maybeQueryNetWord (cond : Bool) (q : RoutedNetQ 2 HComAndInput HComAndBackdoor) :
    ProbOracleComp FComAndRoutedSpecW Unit :=
  if cond then queryNet q >>= fun _ => pure () else pure ()

/-- Conditional backdoor synchronization step. -/
@[expose] def syncIfWord (skip : Bool) (q : HComAndBackdoor)
    (f : Option HComAndOutput → ComAndSimWordState) (s : ComAndSimWordState) :
    ProbOracleComp FComAndRoutedSpecW ComAndSimWordState :=
  if skip then pure s
  else queryNet (.inr q) >>= fun r => pure <| match r with
    | .inr o => f o
    | .inl _ => s

/-- Word-state mirror of `simSyncUserOpen`. -/
@[expose] def simSyncUserOpenWord (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (ids : List ℕ)
    (s : ComAndSimWordState) : ProbOracleComp FComAndRoutedSpecW ComAndSimWordState :=
  let b := s.simHCom.bank sender
  syncIfWord (sender ∈ C || !ids.all (· < c) || (b.opened.lookup ids).isSome)
    (.hcom ⟨sender, .queryOpen ids⟩) (fun
    | some (.openedLin _ v) =>
      { s with simHCom := s.simHCom.setBankOpened sender ids v }
    | _ => s) s

/-- Word-state mirror of `simSyncProof` (auxiliary commitment bits resolved lazily via `auxBit?`).
-/
@[expose] def simSyncProofWord (C : Finset (Fin 2)) (c : ℕ) (sender : Fin 2) (idD : ℕ)
    (s : ComAndSimWordState) : ProbOracleComp FComAndRoutedSpecW ComAndSimWordState :=
  syncIfWord (sender ∈ C || s.prover sender idD ≠ .idle || !(idD < c))
    (.queryAnd sender idD) (fun
    | some (.andVerified _ idA idB _) => s.setProver sender idD (.committed idA idB)
    | _ => s) s

/-- Word-state mirror of `simSyncSlot`. -/
@[expose] def simSyncSlotWord (C : Finset (Fin 2)) (c κ : ℕ) (sender : Fin 2) (id : ℕ)
    (s : ComAndSimWordState) : ProbOracleComp FComAndRoutedSpecW ComAndSimWordState :=
  if sender ∈ C then pure s
  else if id < c then
    let b := s.simHCom.bank sender
    syncIfWord (b.bits.lookup id).isSome (.hcom ⟨sender, .queryCommit id⟩) (fun
      | some (.committed _) => { s with simHCom := s.simHCom.setBankBit sender id false }
      | _ => s) s
  else if 0 < κ && id < c + 2 * κ * c then
    simSyncProofWord C c sender (((id - c) / 2) / κ) s
  else pure s

/-- Word-state mirror of `simBackdoorStep`. -/
@[expose] def simBackdoorStepWord (C : Finset (Fin 2)) (c κ : ℕ) (s1 : ComAndSimWordState)
    (sender : Fin 2) (bq : HComBackdoor) (fwd : Bool) :
    ProbOracleComp FComAndRoutedSpecW
      (RoutedNetR HComAndOutput ComAndFullNetR × ComAndSimWordState) := do
  let res := s1.stepBackdoorWord C c κ sender bq
  maybeQueryNetWord fwd (.inr (.hcom ⟨sender, bq⟩))
  return (.inr (.inr (.inr res.1)), res.2)

/-- Single-activation word-state handler matching `comAndSimHandle`. -/
@[expose] def comAndSimWordHandle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 HComAndInput ComAndFullNetQ) :
    StateT ComAndSimWordState (ProbOracleComp FComAndRoutedSpecW)
      (RoutedNetR HComAndOutput ComAndFullNetR) :=
  fun s =>
  let c := cap κ
  match q with
  | .inl _ => pure (.inl none, s)
  | .inr (.inl (.readProof sender idD)) =>
    if sender ∈ C then pure (.inr (.inl (.proofAnn none)), s)
    else do
      let s1 ← simSyncProofWord C c sender idD s
      return (.inr (.inl (.proofAnn (s1.prover sender idD).ann?)), s1)
  | .inr (.inl (.sendChallenge sender idA idB idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl (.challenge none)), s)
    else do
      let s1 ← simSyncProofWord C c sender idD s
      match s1.verifier sender idD with
      | .challenged idA' idB' es =>
        if idA' = idA && idB' = idB then return (.inr (.inl (.challenge (some es))), s1)
        else return (.inr (.inl (.challenge none)), s1)
      | .idle =>
        let authOk := if sender ∈ C then true
          else (s1.prover sender idD).ann? == some (idA, idB)
        let b := s1.simHCom.bank sender
        if idA < c && idB < c && idD < c && authOk && !b.aborted &&
            b.comDelivered.contains idA && b.comDelivered.contains idB &&
            b.comDelivered.contains idD && evalCheckAuxComWord b c κ idD κ then do
          let es ← ProbOracleComp.sample (sampleBits κ)
          return (.inr (.inl (.challenge (some es))),
            s1.setVerifier sender idD (.challenged idA idB es))
        else return (.inr (.inl (.challenge none)), s1)
      | .verified _ _ | .aborted => return (.inr (.inl (.challenge none)), s1)
  | .inr (.inl (.deliverChallenge sender idD es)) =>
    if sender ∈ C then pure (.inr (.inl .ack), s)
    else do
      let s1 ← simSyncProofWord C c sender idD s
      match s1.prover sender idD with
      | .committed _ _ =>
        if es.length = κ then do
          let tBits ← ProbOracleComp.sample (sampleBits κ)
          return (.inr (.inl .ack), s1.respondProver sender idD es tBits)
        else return (.inr (.inl .ack), s1)
      | .idle | .responded _ _ _ _ => return (.inr (.inl .ack), s1)
  | .inr (.inl (.finishVerify sender idD)) =>
    let v := 1 - sender
    if v ∈ C then pure (.inr (.inl .ack), s)
    else match s.verifier sender idD with
      | .challenged idA idB es =>
        if (s.simHCom.bank sender).aborted then pure (.inr (.inl .ack), s)
        else match evalVerifyAuxWord C c κ s sender idD idA idB es κ with
          | .accepted => do
            maybeQueryNetWord (decide (sender ∈ C)) (.inl (sender, .proveAnd idA idB idD))
            let _ ← queryNet (.inr (.deliverAnd sender idD))
            return (.inr (.inl .ack), s.verifyVerifier sender idD)
          | .rejected => do
            let _ ← queryNet (.inr (.abortAnd sender idD))
            return (.inr (.inl .ack), s.abortVerifier sender idD)
          | .waiting => pure (.inr (.inl .ack), s)
      | .idle | .verified _ _ | .aborted => pure (.inr (.inl .ack), s)
  | .inr (.inr (.inl (i, cmd))) =>
    if i ∉ C then pure (.inr (.inr (.inl none)), s)
    else match cmd with
      | .commit id b => do
        let res := s.simHCom.stepInput i (.commit id b)
        maybeQueryNetWord (decide (id < c)) (.inl (i, .commit id b))
        return (.inr (.inr (.inl res.1)), { s with simHCom := res.2 })
      | .openLin ids => do
        let res := s.simHCom.stepInput i (.openLin ids)
        maybeQueryNetWord (ids.all (· < c)) (.inl (i, .openLin ids))
        return (.inr (.inr (.inl res.1)), { s with simHCom := res.2 })
      | .queryCommit id =>
        pure (.inr (.inr (.inl (s.stepReceiverWord C c κ (1 - i) (.queryCommit id)))), s)
      | .queryOpen ids =>
        pure (.inr (.inr (.inl (s.stepReceiverWord C c κ (1 - i) (.queryOpen ids)))), s)
  | .inr (.inr (.inr ⟨sender, bq⟩)) => match bq with
      | .queryCommit id =>
        simSyncSlotWord C c κ sender id s >>= (simBackdoorStepWord C c κ · sender bq false)
      | .queryOpen ids =>
        simSyncUserOpenWord C c sender ids s >>= (simBackdoorStepWord C c κ · sender bq false)
      | .deliverCommit id =>
        simSyncSlotWord C c κ sender id s >>=
          (simBackdoorStepWord C c κ · sender bq (decide (id < c)))
      | .deliverOpen ids =>
        simSyncUserOpenWord C c sender ids s >>=
          (simBackdoorStepWord C c κ · sender bq (ids.all (· < c)))
      | .abort => simBackdoorStepWord C c κ s sender .abort true

end Cslib.Crypto.Protocols.UC.ComAndWordInternal

namespace Cslib.Crypto.Protocols.UC

/-- Word-state straight-line simulator counterpart of `comAndSim cap`. -/
@[expose] def comAndSimWord (cap : ℕ → ℕ) : ComAndSim := fun κ C =>
  { State := ComAndWordInternal.ComAndSimWordState
    init := pure (ComAndWordInternal.ComAndSimWordState.init (extCap cap κ))
    handle := ComAndWordInternal.comAndSimWordHandle cap κ C }

end Cslib.Crypto.Protocols.UC

end
