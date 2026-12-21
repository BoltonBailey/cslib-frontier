/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.OT.CorrelatedBound.Information
public import CslibFrontier.Crypto.Protocols.MPC.Basic
public import CslibFrontier.Crypto.Protocols.MPC.BatchOT
import CslibFrontier.Crypto.Protocols.MPC.NoOracle
import CslibFrontier.Crypto.Protocols.MPC.RandomOT
import CslibFrontier.Probability.MutualInformation.DataProcessing
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Semi-honest two-party protocols over correlated randomness with a public transcript

This module specializes the synchronous two-party plain-channel protocol model
`Cslib.Crypto.Protocols.MPC.Protocol` (`m = 2`, `spec = noOracleSpec`) to executions over a
correlated source `source : PMF (A × B)` with a public communication transcript, and also connects
adaptive-speaker binary communication trees `Cslib.Communication.Protocol` and
`Cslib.Communication.PrivateCoin` over `(A, B)`.

Every inter-party message round (`sender ≠ receiver`) contributes to the public transcript
`PublicTranscript sc`, which both parties reconstruct deterministically from their views
(`transcriptOfView`). For any `Protocol 2 noOracleSpec sc`, conditioning on the public transcript
never increases the conditional mutual information between the two parties' initial correlated-plus-
coin states (`condMutualInfo_transcript_le_mutualInfo`). Combined with
`natCast_le_mutualInfo_of_rot`,
any protocol realizing `k` independent random OTs (`rotFunctionality k`) or `k` chosen-input OTs
(`batchOTFunctionality k Bool`) with perfect semi-honest privacy over `source` requires
`k ≤ I(A; B)` (`rot_le_mutualInfo`, `chosenOT_le_mutualInfo`, `commProtocol_rot_le_mutualInfo`,
`privateCoin_rot_le_mutualInfo`).

Privacy over a correlated source is the shared MPC notion
`Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProperWithSetup`, with the source dealt by the
trusted setup `dealSource source` (or `dealSourceWithInput source` next to external inputs) and
simulators `Cslib.Crypto.Protocols.MPC.SetupSimulator` that never see the dealt share.

## Main definitions

* `Cslib.Crypto.Protocols.OT.PublicMsg`, `Cslib.Crypto.Protocols.OT.PublicTranscript`: public
  communication transcript type of a two-party plain-channel schedule.
* `Cslib.Crypto.Protocols.OT.stepsTranscriptOfView`, `Cslib.Crypto.Protocols.OT.transcriptOfView`:
  deterministic reconstruction of the public transcript from either party's `PartyView`.
* `Cslib.Crypto.Protocols.OT.realWithInputDist`, `Cslib.Crypto.Protocols.OT.realCorrelated`: real
  executions over a joint input distribution and over a correlated source.
* `Cslib.Crypto.Protocols.OT.dealSource`, `Cslib.Crypto.Protocols.OT.dealSourceWithInput`: trusted
  setups dealing a correlated source to the two parties, alone or next to their external inputs.
* `Cslib.Crypto.Protocols.OT.idealROT`, `Cslib.Crypto.Protocols.OT.rotFunctionality`: ideal
  distribution and input-free functionality of `k` independent random 1-out-of-2 bit oblivious
  transfers.

## Main results

* `Cslib.Crypto.Protocols.OT.idealROT_eq_map`, `Cslib.Crypto.Protocols.OT.idealROT_eq_reparam`:
  paired-bit expansion and pad reparameterization of `idealROT`.
* `Cslib.Crypto.Protocols.OT.transcriptOfView_zero_eq_one`: both parties reconstruct the same public
  transcript on every supported execution.
* `Cslib.Crypto.Protocols.OT.dealSource_bind_realJoint`: the real side of privacy over
  `dealSource source` is `realCorrelated` restricted to the coalition.
* `Cslib.Crypto.Protocols.OT.condMutualInfo_transcript_le_mutualInfo_input`,
  `Cslib.Crypto.Protocols.OT.condMutualInfo_transcript_le_mutualInfo`: public communication over a
  correlated source satisfies `I((In₀, R₀); (In₁, R₁) | T) ≤ I(In₀; In₁)`.
* `Cslib.Crypto.Protocols.OT.rot_le_mutualInfo`: any perfectly semi-honest private `k`-ROT protocol
  over `source` satisfies `(k : ℝ) ≤ I(A; B)`.
* `Cslib.Crypto.Protocols.OT.chosenOT_le_mutualInfo`: any perfectly semi-honest private chosen-input
  `k`-OT protocol (`batchOTFunctionality k Bool`) over `source` satisfies `(k : ℝ) ≤ I(A; B)`.
* `Cslib.Crypto.Protocols.OT.commProtocol_rot_le_mutualInfo`,
  `Cslib.Crypto.Protocols.OT.privateCoin_rot_le_mutualInfo`: `(k : ℝ) ≤ I(A; B)` for adaptive-
  speaker binary communication trees `Cslib.Communication.Protocol` and
  `Cslib.Communication.PrivateCoin`.

## Implementation notes

* `PublicTranscript` keeps only inter-party messages (`sender ≠ receiver`), omitting self-messages.
* `stepsTranscriptPure` and `stepsReceivedOfTranscript` link party-local transcript reconstruction
  (`transcriptOfView`) to deterministic plain-channel execution (`MPC.stepsExecDet`).
* Both `rot_le_mutualInfo` and `chosenOT_le_mutualInfo`, as well as the binary communication tree
  bounds `commProtocol_rot_le_mutualInfo` and `privateCoin_rot_le_mutualInfo`, reduce to
  `natCast_le_mutualInfo_of_rot`.

## References

* [R. Ahlswede and I. Csiszár, *Common Randomness in Information Theory and Cryptography.
  Part I: Secret Sharing*][AhlswedeCsiszar1993] (bibliographic metadata verified; primary full text
  uninspected; locators unverified).
* [A. C. A. Nascimento and A. Winter, *On the Oblivious-Transfer Capacity of Noisy
  Resources*][NascimentoWinter2008] (bibliographic metadata verified; primary full text uninspected;
  locators unverified).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004]
  (semi-honest simulation background; primary full text uninspected; locators unverified).
-/

public section

namespace Cslib.Crypto.Protocols.OT

open Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.Protocols.MPC Cslib.Communication
open scoped ENNReal

/-- Dependent pair constructor on `Fin 2`. -/
@[expose] def pairVec {F : Fin 2 → Type} (x0 : F 0) (x1 : F 1) : (i : Fin 2) → F i
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1

/-- Restrict a constant value at party `i` to the singleton coalition `{i}`. -/
private def restrictSingleton {F : Fin 2 → Type} (i : Fin 2) (x : F i) :
    (j : ({i} : Finset (Fin 2))) → F j.val :=
  fun ⟨_, hj⟩ => Finset.mem_singleton.mp hj ▸ x

private theorem restrictSingleton_eq {F : Fin 2 → Type} (i : Fin 2) (f : (j : Fin 2) → F j) :
    ({i} : Finset (Fin 2)).restrict f = restrictSingleton i (f i) :=
  funext fun ⟨j, hj⟩ => match j, Finset.mem_singleton.mp hj with | _, rfl => rfl

/-! ### Public transcripts of two-party plain-channel schedules -/

/-- Public message payload of a round in a two-party plain-channel schedule: inter-party messages
(`sender ≠ receiver`) are public, while self-messages carry no public payload. -/
@[expose, reducible] def PublicMsg : Round 2 noOracleSpec → Type
  | .message sender receiver Msg => (sender ≠ receiver) → Msg
  | .oracle (op := op) _ => op.elim

/-- Public communication transcript along a two-party plain-channel schedule. -/
@[expose, reducible] def PublicTranscript : Schedule 2 noOracleSpec → Type
  | [] => Unit
  | r :: sc => PublicMsg r × PublicTranscript sc

/-- Reconstruct the public transcript from party `i`'s current local state and received messages. -/
@[expose] noncomputable def stepsTranscriptOfView {State Out : Fin 2 → Type}
    {sc : Schedule 2 noOracleSpec}
    (steps : Steps State Out sc) (i : Fin 2) (st_i : State i)
    (recv_i : sc.Received i) : PublicTranscript sc :=
  match steps, recv_i with
  | .done _, () => ()
  | .message (sender := sender) (receiver := receiver) send next, (r_head, r_tail) =>
      let msgHead : (sender ≠ receiver) → _ := fun hne =>
        if hi : i = sender then
          send (hi ▸ st_i)
        else
          r_head (by omega)
      (msgHead, stepsTranscriptOfView next i (st_i, r_head) r_tail)
  | .oracle (op := op) _ _, _ => op.elim

/-- Reconstruct the public transcript of `proto` from party `i`'s `PartyView`. -/
@[expose] noncomputable def transcriptOfView {sc : Schedule 2 noOracleSpec}
    {In Coins Out : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc In Coins Out) (i : Fin 2)
    (v : PartyView In Coins sc i) : PublicTranscript sc :=
  stepsTranscriptOfView proto.steps i (v.input, v.coins) v.received

/-- Deterministic public transcript produced by `steps` from initial states `st`. -/
private noncomputable def stepsTranscriptPure {State Out : Fin 2 → Type}
    {sc : Schedule 2 noOracleSpec} (steps : Steps State Out sc)
    (st : (i : Fin 2) → State i) : PublicTranscript sc :=
  match steps with
  | .done _ => ()
  | .message (sender := sender) send next =>
      let r_head : (i : Fin 2) → _ := Round.deliverMessage (send (st sender))
      (fun _ => send (st sender), stepsTranscriptPure next (fun i => (st i, r_head i)))
  | .oracle (op := op) _ _ => op.elim

private theorem stepsTranscriptOfView_execPure :
    ∀ {sc : Schedule 2 noOracleSpec} {State Out : Fin 2 → Type}
      (steps : Steps State Out sc) (st : (i : Fin 2) → State i) (i : Fin 2),
      stepsTranscriptOfView steps i (st i) (stepsExecDet steps st i) =
        stepsTranscriptPure steps st
  | [], _, _, .done _, _, _ => rfl
  | _ :: _, _, _, .message (sender := sender) send next, st, i =>
      Prod.ext (funext fun _ => by
        dsimp only [stepsTranscriptOfView, stepsExecDet, stepsTranscriptPure]
        split_ifs with hi
        · cases hi
          rfl
        · rfl) (stepsTranscriptOfView_execPure next
          (fun j => (st j, Round.deliverMessage (send (st sender)) j)) i)
  | _ :: _, _, _, .oracle (op := op) _ _, _, _ => op.elim

/-- In every supported execution of a two-party plain-channel protocol, Alice (`0`) and Bob (`1`)
reconstruct the exact same public transcript from their views. -/
theorem transcriptOfView_zero_eq_one {sc : Schedule 2 noOracleSpec} {In Coins Out : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc In Coins Out) {x : (i : Fin 2) → In i}
    {res : ((i : Fin 2) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)}
    (h : res ∈ (proto.evalWith noOracleWorld x).support) :
    transcriptOfView proto 0 (res.1 0) = transcriptOfView proto 1 (res.1 1) := by
  supp_cases h [Protocol.evalWith_eq, stepsEvalWith_noOracle_eq_pure] with ⟨r, _, rfl⟩
  exact (stepsTranscriptOfView_execPure proto.steps (fun i => (x i, r i)) 0).trans
    (stepsTranscriptOfView_execPure proto.steps (fun i => (x i, r i)) 1).symm

/-- Given `st_i` and the public transcript `T`, party `i` deterministically reconstructs its
received messages `sc.Received i` along `steps`. -/
private noncomputable def stepsReceivedOfTranscript {State Out : Fin 2 → Type}
    {sc : Schedule 2 noOracleSpec} (steps : Steps State Out sc) (i : Fin 2) (st_i : State i)
    (T : PublicTranscript sc) : sc.Received i :=
  match steps, T with
  | .done _, () => ()
  | .message (sender := sender) (receiver := receiver) send next, (msgHead, msgTail) =>
      let r_head : (Round.message (spec := noOracleSpec) sender receiver _).Received i := fun hr =>
        if hs : sender = receiver then
          have hi : i = sender := hr.trans hs.symm
          send (hi ▸ st_i)
        else
          msgHead hs
      (r_head, stepsReceivedOfTranscript next i (st_i, r_head) msgTail)
  | .oracle (op := op) _ _, _ => op.elim

private theorem stepsReceivedOfTranscript_transcriptPure :
    ∀ {sc : Schedule 2 noOracleSpec} {State Out : Fin 2 → Type}
      (steps : Steps State Out sc) (st : (i : Fin 2) → State i) (i : Fin 2),
      stepsReceivedOfTranscript steps i (st i) (stepsTranscriptPure steps st) =
        stepsExecDet steps st i
  | [], _, _, .done _, _, _ => rfl
  | _ :: _, _, _, .message (sender := sender) (receiver := receiver) send next, st, i => by
      simp only [stepsReceivedOfTranscript, stepsTranscriptPure, stepsExecDet]
      rw [show (fun hr : i = receiver =>
            if hs : sender = receiver then send ((hr.trans hs.symm) ▸ st i)
            else send (st sender)) =
          Round.deliverMessage (spec := noOracleSpec) (sender := sender) (receiver := receiver)
            (send (st sender)) i from
        Round.received_message_ext fun hr => by
          split_ifs with hs
          · cases hr.trans hs.symm
            rfl
          · rfl]
      exact Prod.ext rfl (stepsReceivedOfTranscript_transcriptPure next
        (fun j => (st j, Round.deliverMessage (send (st sender)) j)) i)
  | _ :: _, _, _, .oracle (op := op) _ _, _, _ => op.elim

/-- Auxiliary round-by-round induction: conditioning on a public transcript never increases
conditional mutual information between Alice's and Bob's initial correlated-plus-coin states. -/
private theorem exists_state_next_of_party {Ω τ₀ χ : Type*} {State : Fin 2 → Type}
    {sender receiver : Fin 2} {Msg : Type} (send : State sender → Msg)
    (ν : PMF Ω) (T0 : Ω → τ₀) (X : Ω → χ) (st : Ω → (j : Fin 2) → State j)
    (i : Fin 2) (f : χ × τ₀ → State i) (hf : ∀ ω ∈ ν.support, st ω i = f (X ω, T0 ω)) :
    ∃ f' : χ × (τ₀ × PublicMsg (Round.message sender receiver Msg)) →
        State i × (Round.message (spec := noOracleSpec) sender receiver Msg).Received i,
      ∀ ω ∈ ν.support,
        (st ω i, Round.deliverMessage (send (st ω sender)) i) =
          f' (X ω, (T0 ω, fun _ => send (st ω sender))) := by
  by_cases hs : sender = i
  · subst hs
    exact ⟨fun (x, t, _) => (f (x, t), Round.deliverMessage (send (f (x, t))) sender),
      fun ω hω => by simp only [hf ω hω]⟩
  · exact ⟨fun (x, t, m) => (f (x, t), fun hr => m (fun h => hs (h.trans hr.symm))),
      fun ω hω => Prod.ext (hf ω hω) (Round.received_message_ext fun _ => rfl)⟩

/-- Adding a plain-channel communication schedule cannot increase conditional mutual information
between the parties' local states. -/
private theorem condMutualInfo_steps_transcriptPure_le
    {Ω α₀ β₀ τ₀ : Type*} [Finite α₀] [Finite β₀] [Finite τ₀]
    (ν : PMF Ω) (A0 : Ω → α₀) (B0 : Ω → β₀) (T0 : Ω → τ₀) :
    ∀ {sc : Schedule 2 noOracleSpec} {State Out : Fin 2 → Type}
      [Finite (PublicTranscript sc)]
      (steps : Steps State Out sc) (st : Ω → (i : Fin 2) → State i),
      (∃ f0 : α₀ × τ₀ → State 0, ∀ ω ∈ ν.support, st ω 0 = f0 (A0 ω, T0 ω)) →
      (∃ f1 : β₀ × τ₀ → State 1, ∀ ω ∈ ν.support, st ω 1 = f1 (B0 ω, T0 ω)) →
      condMutualInfo (ν.map fun ω => ((T0 ω, stepsTranscriptPure steps (st ω)), A0 ω, B0 ω)) ≤
        condMutualInfo (ν.map fun ω => (T0 ω, A0 ω, B0 ω))
  | [], _, _, _, .done _, _, _, _ =>
      (condMutualInfo_map_congr_cond ν A0 B0 (e := (·, ()))
        (fun _ _ h => congrArg Prod.fst h) (fun _ _ => rfl)).le
  | _ :: sc, _, _, _,
      .message (sender := sender) (receiver := receiver) (Msg := Msg) send next,
      st, ⟨f0, hf0⟩, ⟨f1, hf1⟩ => by
      obtain ⟨ω₀, _⟩ := ν.support_nonempty
      let msgPub : Ω → PublicMsg (Round.message sender receiver Msg) :=
        fun ω _ => send (st ω sender)
      let st' : Ω → (i : Fin 2) →
          _ × (Round.message (spec := noOracleSpec) sender receiver Msg).Received i :=
        fun ω i => (st ω i, Round.deliverMessage (send (st ω sender)) i)
      have : Finite (PublicMsg (Round.message sender receiver Msg)) :=
        Finite.of_injective (·, stepsTranscriptPure next (st' ω₀)) fun _ _ h => (Prod.mk.inj h).1
      have : Finite (PublicTranscript sc) :=
        Finite.of_injective (msgPub ω₀, ·) fun _ _ h => (Prod.mk.inj h).2
      have hStep : condMutualInfo (ν.map fun ω => ((T0 ω, msgPub ω), A0 ω, B0 ω)) ≤
          condMutualInfo (ν.map fun ω => (T0 ω, A0 ω, B0 ω)) := by
        fin_cases sender
        · exact condMutualInfo_map_pair_fst_le_of_eq_zero ν T0 msgPub A0 B0 <|
            (condMutualInfo_map_swap ν _ _ _).trans <| condMutualInfo_map_eq_zero_of_determined ν _
              B0 msgPub (fun t _ => send (f0 (t.2, t.1)))
              fun ω h => funext fun _ => congrArg send (hf0 ω h)
        · exact condMutualInfo_map_pair_snd_le_of_eq_zero ν T0 msgPub A0 B0 <|
            (condMutualInfo_map_swap ν _ _ _).trans <| condMutualInfo_map_eq_zero_of_determined ν _
              A0 msgPub (fun t _ => send (f1 (t.2, t.1)))
              fun ω h => funext fun _ => congrArg send (hf1 ω h)
      refine (condMutualInfo_map_congr_cond ν A0 B0
        (C := fun ω => (T0 ω, stepsTranscriptPure (.message send next) (st ω)))
        (e := (Equiv.prodAssoc τ₀ _ _).symm) (Equiv.prodAssoc τ₀ _ _).symm.injective
        (fun _ _ => rfl)).symm.trans_le
        ((condMutualInfo_steps_transcriptPure_le ν A0 B0 (fun ω => (T0 ω, msgPub ω)) next st'
          (exists_state_next_of_party send ν T0 A0 st 0 f0 hf0)
          (exists_state_next_of_party send ν T0 B0 st 1 f1 hf1)).trans hStep)
  | _ :: _, _, _, _, .oracle (op := op) _ _, _, _, _ => op.elim

/-! ### Correlated-source 2PC semantics and privacy -/

section Correlated2PC

variable {A B : Type} {sc : Schedule 2 noOracleSpec} {Coins Out : Fin 2 → Type}

/-- Real execution of a two-party plain-channel protocol over an arbitrary joint input distribution
`inputDist : PMF (In 0 × In 1)`. -/
@[expose] noncomputable def realWithInputDist {In : Fin 2 → Type}
    (proto : Protocol 2 noOracleSpec sc In Coins Out)
    (inputDist : PMF (In 0 × In 1)) :
    PMF (((i : Fin 2) → PartyView In Coins sc i) × ((i : Fin 2) → Out i)) :=
  inputDist.bind fun xy => proto.evalWith noOracleWorld (pairVec xy.1 xy.2)

/-- Real execution of a two-party plain-channel protocol over correlated source
`source : PMF (A × B)`. -/
@[expose] noncomputable def realCorrelated
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins Out)
    (source : PMF (A × B)) :
    PMF (((i : Fin 2) → PartyView (Fin.cases A (fun _ => B)) Coins sc i) × ((i : Fin 2) → Out i)) :=
  source.bind fun ab => proto.evalWith noOracleWorld (Fin.cases ab.1 (fun _ => ab.2))

/-- The trusted setup dealing correlated source `source : PMF (A × B)` to the two parties: party `0`
receives the `A` share and party `1` the `B` share. Privacy over `source` is
`PerfectSemiHonestPrivateProperWithSetup` with setup `fun _ => dealSource source`. -/
noncomputable def dealSource (source : PMF (A × B)) :
    PMF ((i : Fin 2) → Fin.cases A (fun _ => B) i) :=
  source.map fun ab => Fin.cases ab.1 (fun _ => ab.2)

/-- The real side of privacy over `dealSource source` is the correlated execution restricted to
the coalition. -/
theorem dealSource_bind_realJoint
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins Out)
    (source : PMF (A × B)) (I : Finset (Fin 2)) :
    (dealSource source).bind (proto.realJoint noOracleWorld I) =
      (realCorrelated proto source).map (Prod.map I.restrict id) := by
  rw [Protocol.bind_realJoint, dealSource, PMF.bind_map]
  rfl

/-- Packing adapter translating `(r, (b, rb))` from `randomOTSpec k Bool` into paired-bit
answers `((r j false, r j true), (b j, rb j))`. -/
private def packRandomOTBits (k : ℕ)
    (ans : (i : Fin 2) → (randomOTSpec k Bool).Answer () i) :
    (i : Fin 2) → Fin k → Bool × Bool :=
  Fin.cases (Equiv.piCongrRight (fun _ => Equiv.boolArrowEquivProd Bool) (ans 0))
    (fun _ j => ((ans 1).fst j, (ans 1).snd j))

/-- The ideal distribution of `k` independent random 1-out-of-2 bit oblivious transfers:
party `0` (sender) receives `k` pairs of independent fair bits, and party `1` (receiver) receives
`k` independent fair choice bits paired with the selected sender bits. -/
noncomputable def idealROT (k : ℕ) : PMF ((i : Fin 2) → (Fin k → Bool × Bool)) :=
  (randomOTDist k Bool).map (packRandomOTBits k)

/-- Explicit bit-pair expansion of `idealROT k` via `Equiv.boolArrowEquivProd`. -/
theorem idealROT_eq_map (k : ℕ) :
    idealROT k =
      (PMF.uniformOfFintype ((Fin k → Bool × Bool) × (Fin k → Bool))).map
        fun (senderBits, choices) =>
          Fin.cases senderBits (fun _ j => (choices j, otSelect (senderBits j) (choices j))) := by
  let e := (Equiv.piCongrRight fun _ : Fin k => Equiv.boolArrowEquivProd Bool).prodCongr
    (Equiv.refl (Fin k → Bool))
  rw [idealROT, randomOTDist]
  relabel_uniform e.symm

/-- The input-free functionality of `k` independent random 1-out-of-2 bit oblivious transfers: it
samples from the shared `randomOTWorld k Bool` sampler and packs outputs to bit pairs. -/
noncomputable def rotFunctionality (k : ℕ) :
    Functionality 2 (fun _ => Unit) (fun _ => Fin k → Bool × Bool) :=
  fun _ => packRandomOTBits k <$> randomOTWorld k Bool () (fun _ => ())

/-- `rotFunctionality k` samples `idealROT k`. -/
@[simp] theorem eval_rotFunctionality (k : ℕ) (x : (i : Fin 2) → Unit) :
    ProbComp.eval (rotFunctionality k x) = idealROT k := by
  rw [rotFunctionality, ProbComp.eval_map, eval_randomOTWorld, idealROT]

/-- Public communication over any joint input distribution `inputDist : PMF (In 0 × In 1)` never
increases conditional mutual information: `I((In₀, R₀); (In₁, R₁) | T) ≤ I(In₀; In₁)`. -/
theorem condMutualInfo_transcript_le_mutualInfo_input {In : Fin 2 → Type}
    [Finite (In 0)] [Finite (In 1)] [Finite (Coins 0)] [Finite (Coins 1)]
    [Finite (PublicTranscript sc)]
    (proto : Protocol 2 noOracleSpec sc In Coins Out)
    (inputDist : PMF (In 0 × In 1)) :
    condMutualInfo ((realWithInputDist proto inputDist).map fun (views, _) =>
      (transcriptOfView proto 0 (views 0),
        ((views 0).input, (views 0).coins, transcriptOfView proto 0 (views 0)),
        ((views 1).input, (views 1).coins, transcriptOfView proto 0 (views 0)))) ≤
      mutualInfo inputDist := by
  let ν := inputDist.bind fun xy => (ProbComp.eval (proto.sampleCoins 0)).bind fun r0 =>
    (ProbComp.eval (proto.sampleCoins 1)).map fun r1 => ((xy.1, r0), (xy.2, r1))
  let T_pure (ω : (In 0 × Coins 0) × (In 1 × Coins 1)) :=
    stepsTranscriptPure proto.steps (pairVec ω.1 ω.2)
  rw [show ((realWithInputDist proto inputDist).map fun (views, _) =>
        (transcriptOfView proto 0 (views 0),
          ((views 0).input, (views 0).coins, transcriptOfView proto 0 (views 0)),
          ((views 1).input, (views 1).coins, transcriptOfView proto 0 (views 0)))) =
      ν.map fun ω => (T_pure ω, (ω.1.1, ω.1.2, T_pure ω), (ω.2.1, ω.2.2, T_pure ω)) by
    simp only [realWithInputDist, ν, Protocol.evalWith_eq, OracleComp.pi_succ, OracleComp.pi_zero,
      stepsEvalWith_noOracle_eq_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, PMF.map_comp]
    refine congrArg _ (funext fun ⟨x0, x1⟩ => congrArg _ (funext fun r0 =>
      (congrArg _ (funext fun r1 => ?_)).trans (PMF.bind_pure_comp _ _)))
    rw [show (fun j : Fin 2 => (pairVec x0 x1 j, Fin.cons r0 (Fin.cons r1 fun i => i.elim0) j)) =
        pairVec (x0, r0) (x1, r1) from funext fun j => by fin_cases j <;> rfl]
    dsimp only [Function.comp_def, transcriptOfView, T_pure, pairVec, Fin.cons_zero, Fin.cons_succ]
    exact congrArg (fun t => PMF.pure (t, (x0, r0, t), (x1, r1, t)))
      (stepsTranscriptOfView_execPure proto.steps (pairVec (x0, r0) (x1, r1)) 0)]
  exact (condMutualInfo_map_le_of_comp ν T_pure (fun ω => (ω.1, T_pure ω)) _
    (fun ω => (ω.2, T_pure ω)) _ (Equiv.prodAssoc _ _ _) (fun _ _ => rfl)
    (Equiv.prodAssoc _ _ _) (fun _ _ => rfl)).trans <|
    (condMutualInfo_map_pair_self ν T_pure Prod.fst Prod.snd).trans_le <|
    (condMutualInfo_map_congr_cond ν (C := T_pure) Prod.fst Prod.snd
      (e := ((), ·)) (Equiv.punitProd _).symm.injective (fun _ _ => rfl)).symm.trans_le <|
    (condMutualInfo_steps_transcriptPure_le ν Prod.fst Prod.snd (fun _ => ())
      proto.steps (fun ω => pairVec ω.1 ω.2) ⟨Prod.fst, fun _ _ => rfl⟩
      ⟨Prod.fst, fun _ _ => rfl⟩).trans <|
    (condMutualInfo_map_le_mutualInfo ν (fun _ => ()) Prod.fst Prod.snd).trans_eq <|
    (mutualInfo_map_prodMap ν (Equiv.punitProd _).symm.injective Function.injective_id).trans
      (mutualInfo_bind_pair_indep inputDist _ _)

private theorem realCorrelated_eq_realWithInputDist
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins Out)
    (source : PMF ((Fin.cases A (fun _ => B) : Fin 2 → Type) 0 ×
      (Fin.cases A (fun _ => B) : Fin 2 → Type) 1)) :
    realCorrelated proto source = realWithInputDist proto source :=
  congrArg source.bind (funext fun _ => congrArg (proto.evalWith noOracleWorld)
    (funext fun i => by fin_cases i <;> rfl))

/-- Public communication over a correlated source never increases conditional mutual information:
`I((A, R₀); (B, R₁) | T) ≤ I(A; B)`. -/
theorem condMutualInfo_transcript_le_mutualInfo
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins Out)
    (source : PMF (A × B)) :
    condMutualInfo ((realCorrelated proto source).map fun (views, _) =>
      (transcriptOfView proto 0 (views 0),
        ((views 0).input, (views 0).coins, transcriptOfView proto 0 (views 0)),
        ((views 1).input, (views 1).coins, transcriptOfView proto 0 (views 0))) :
        PMF (PublicTranscript sc × (A × Coins 0 × PublicTranscript sc) ×
          (B × Coins 1 × PublicTranscript sc))) ≤
      mutualInfo source := by
  let In : Fin 2 → Type := Fin.cases A (fun _ => B)
  have : Finite (In 0) := inferInstanceAs (Finite A)
  have : Finite (In 1) := inferInstanceAs (Finite B)
  exact (realCorrelated_eq_realWithInputDist proto source).symm ▸
    condMutualInfo_transcript_le_mutualInfo_input proto (source : PMF (In 0 × In 1))

private theorem transcriptOfView_zero_eq_one_of_mem_support_bind {Ω : Type*}
    {In Coins Out : Fin 2 → Type} (proto : Protocol 2 noOracleSpec sc In Coins Out)
    (μ : PMF Ω) (f : Ω → (i : Fin 2) → In i)
    {views : (i : Fin 2) → PartyView In Coins sc i} {out : (i : Fin 2) → Out i}
    (h : (views, out) ∈ (μ.bind fun a => proto.evalWith noOracleWorld (f a)).support) :
    transcriptOfView proto 0 (views 0) = transcriptOfView proto 1 (views 1) := by
  supp_cases h with ⟨_, _, hev⟩
  exact transcriptOfView_zero_eq_one proto hev

private theorem rot_bound_of_realWithInputDist {In : Fin 2 → Type}
    [Finite (In 0)] [Finite (In 1)] [Finite (Coins 0)] [Finite (Coins 1)]
    [Finite (PublicTranscript sc)] {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc In Coins Out) (inputDist : PMF (In 0 × In 1))
    (gA : In 0 × Out 0 → Fin k → Bool × Bool) (gB : In 1 × Out 1 → Fin k → Bool × Bool)
    (hCorrect : ∀ ω ∈ (realWithInputDist proto inputDist).support, ∀ j : Fin k,
      (gB ((ω.1 1).input, ω.2 1) j).2 =
        otSelect (gA ((ω.1 0).input, ω.2 0) j) (gB ((ω.1 1).input, ω.2 1) j).1)
    (hAlicePriv : IndepUniform (realWithInputDist proto inputDist)
      (fun ω => (gA ((ω.1 0).input, ω.2 0), transcriptOfView proto 0 (ω.1 0)))
      (fun ω => rotChoices (gB ((ω.1 1).input, ω.2 1))))
    (hBobPriv : IndepUniform (realWithInputDist proto inputDist)
      (fun ω => (transcriptOfView proto 0 (ω.1 0), gB ((ω.1 1).input, ω.2 1)))
      (fun ω => rotUnselected (gA ((ω.1 0).input, ω.2 0)) (gB ((ω.1 1).input, ω.2 1)))) :
    (k : ℝ) ≤ mutualInfo inputDist := by
  have hIn : (realWithInputDist proto inputDist).map (fun ω => ((ω.1 0).input, (ω.1 1).input)) =
      inputDist := by
    simp only [realWithInputDist, Protocol.evalWith_eq, stepsEvalWith_noOracle_eq_pure,
      PMF.pure_map, PMF.map_bind, PMF.bind_const, pairVec]
    exact (PMF.bind_pure_comp id inputDist).trans (PMF.map_id inputDist)
  have hout (i : Fin 2) : ∀ ω ∈ (realWithInputDist proto inputDist).support,
      ω.2 i = proto.outputOfView i ⟨(ω.1 i).input, (ω.1 i).coins,
        stepsReceivedOfTranscript proto.steps i ((ω.1 i).input, (ω.1 i).coins)
          (transcriptOfView proto 0 (ω.1 0))⟩ := fun ⟨_, _⟩ h => by
    supp_cases h [realWithInputDist, Protocol.evalWith_eq, stepsEvalWith_noOracle_eq_pure] with
      ⟨xy, _, r, _, rfl, rfl⟩
    exact congrArg (proto.outputOfView i) (PartyView.ext rfl rfl <|
      ((congrArg (stepsReceivedOfTranscript proto.steps i _)
        (stepsTranscriptOfView_execPure proto.steps (fun j => (pairVec xy.1 xy.2 j, r j)) 0)).trans
        (stepsReceivedOfTranscript_transcriptPure proto.steps _ i)).symm)
  exact (natCast_le_mutualInfo_of_rot (realWithInputDist proto inputDist)
    (fun ω => (ω.1 0).input) (fun ω => (ω.1 1).input)
    (fun ω => ((ω.1 0).input, (ω.1 0).coins, transcriptOfView proto 0 (ω.1 0)))
    (fun ω => ((ω.1 1).input, (ω.1 1).coins, transcriptOfView proto 0 (ω.1 0)))
    (fun ω => transcriptOfView proto 0 (ω.1 0))
    (fun ω => gA ((ω.1 0).input, ω.2 0)) (fun ω => gB ((ω.1 1).input, ω.2 1))
    ((condMutualInfo_transcript_le_mutualInfo_input proto inputDist).trans_eq
      (congrArg mutualInfo hIn.symm))
    (fun (a, r0, t) =>
      gA (a, proto.outputOfView 0 ⟨a, r0, stepsReceivedOfTranscript proto.steps 0 (a, r0) t⟩))
    (fun ω h => congrArg (fun y => gA ((ω.1 0).input, y)) (hout 0 ω h))
    (fun (b, r1, t) =>
      gB (b, proto.outputOfView 1 ⟨b, r1, stepsReceivedOfTranscript proto.steps 1 (b, r1) t⟩))
    (fun ω h => congrArg (fun y => gB ((ω.1 1).input, y)) (hout 1 ω h))
    hCorrect hAlicePriv hBobPriv).trans_eq (congrArg mutualInfo hIn)

private theorem indepUniform_of_map_eq_bind_bind_uniform {Ω α β γ δ : Type*}
    [Fintype β] [Nonempty β] {ν : PMF Ω} {X : Ω → δ} {Y : Ω → β}
    (μ : PMF α) (sim : α → PMF γ) (f : α → γ → δ)
    (h : ν.map (fun ω => (X ω, Y ω)) =
      μ.bind fun a => (PMF.uniformOfFintype β).bind fun b =>
        (sim a).map fun v => (f a v, b)) :
    IndepUniform ν X Y := by
  have h2 : ν.map (fun ω => (X ω, Y ω)) =
      (μ.bind fun a => (sim a).map (f a)).bind fun x => (PMF.uniformOfFintype β).map (x, ·) := by
    rw [h]
    pmf_swap
  have hX : ν.map X = μ.bind fun a => (sim a).map (f a) := by
    simpa only [PMF.map_comp, Function.comp_def, map_fst_bind_pair] using
      congrArg (PMF.map Prod.fst) h2
  exact ⟨hX ▸ h2⟩

private theorem indepUniform_of_idealJoint_bind_uniform
    {α β δ : Type*} {X In Coins Out : Fin 2 → Type} [Fintype β] [Nonempty β] {i₀ : Fin 2}
    {real : PMF (((i : Fin 2) → PartyView In Coins sc i) × ((i : Fin 2) → Out i))}
    {DX : _ → δ} {DY : _ → β} {f : Functionality 2 X Out}
    (S : SetupSimulator sc X In Coins Out {i₀}) (x : (i : Fin 2) → X i)
    (hPriv : ProbComp.eval (idealJoint f {i₀} S x) =
      real.map (Prod.map ({i₀} : Finset (Fin 2)).restrict id))
    (proj : (PartyView In Coins sc i₀ × ((i : Fin 2) → Out i)) → δ × β)
    (hrealProj : ∀ ω ∈ real.support, (DX ω, DY ω) = proj (ω.1 i₀, ω.2))
    {μ : PMF α} {g : α → β → (i : Fin 2) → Out i}
    (hf : ProbComp.eval (f x) = μ.bind fun a => (PMF.uniformOfFintype β).map (g a))
    (r : α → Out i₀) (hr : ∀ a b, g a b i₀ = r a)
    (outF : α → PartyView In Coins sc i₀ → δ)
    (hproj : ∀ a b v, proj (v, g a b) = (outF a v, b)) :
    IndepUniform real DX DY := by
  refine indepUniform_of_map_eq_bind_bind_uniform μ
    (fun a => ProbComp.eval (S (({i₀} : Finset (Fin 2)).restrict x) (restrictSingleton i₀ (r a))))
    (fun a v => outF a (v ⟨i₀, Finset.mem_singleton_self i₀⟩)) ?_
  rw [map_congr_on_support real _ (fun ω => proj (ω.1 i₀, ω.2)) hrealProj,
    show (fun ω => proj (ω.1 i₀, ω.2)) =
      (fun p => proj (p.1 ⟨i₀, Finset.mem_singleton_self i₀⟩, p.2)) ∘
        Prod.map ({i₀} : Finset (Fin 2)).restrict id from rfl,
    ← PMF.map_comp, ← hPriv, eval_idealJoint, hf, PMF.map_bind, PMF.bind_bind]
  congr 1 with a : 1
  rw [PMF.bind_map]
  congr 1 with b : 1
  simp only [restrictSingleton_eq i₀, hr a b, PMF.map_comp, Function.comp_def, hproj a b]

/-- Reparameterize `idealROT k` by Bob's output `rb : Fin k → Bool × Bool` and Alice's unselected
bit `ub : Fin k → Bool`: given `(rb j).1` and `(rb j).2`, Alice's pair is
`if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j)`. -/
theorem idealROT_eq_reparam (k : ℕ) :
    idealROT k =
      (PMF.uniformOfFintype (Fin k → Bool × Bool)).bind fun rb =>
        (PMF.uniformOfFintype (Fin k → Bool)).map fun ub =>
          Fin.cases (fun j => if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j))
            (fun _ => rb) := by
  rw [idealROT, randomOTDist_eq_reparam k Bool]
  relabel_uniform (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Bool) (fun _ => Bool)).symm
    with x
  rcases x with ⟨b, rb⟩
  refine congrArg (PMF.map · _) (funext fun rnot => funext fun i => funext fun j => ?_)
  fin_cases i
  · cases h : b j <;> simp [packRandomOTBits, randomOTAnswer, h]
  · change (b j, if b j = b j then rb j else rnot j) = (b j, rb j)
    simp

/-- **Ahlswede–Csiszár-style upper bound for correlated-source MPC protocols**:
any two-party plain-channel protocol over correlated source `source : PMF (A × B)` that realizes
`k` independent random OTs (`rotFunctionality k`) with perfect semi-honest privacy against `{0}`
and `{1}` requires `(k : ℝ) ≤ I(A; B)`. -/
theorem rot_le_mutualInfo
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc (Fin.cases A (fun _ => B)) Coins
      (fun _ => Fin k → Bool × Bool))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc (fun _ => Unit) (Fin.cases A (fun _ => B)) Coins
        (fun _ => Fin k → Bool × Bool) I)
    (hPriv : PerfectSemiHonestPrivateProperWithSetup proto noOracleWorld
      (fun _ => dealSource source) (rotFunctionality k) S) :
    (k : ℝ) ≤ mutualInfo source := by
  let In : Fin 2 → Type := Fin.cases A (fun _ => B)
  have : Finite (In 0) := inferInstanceAs (Finite A)
  have : Finite (In 1) := inferInstanceAs (Finite B)
  have hP (i : Fin 2) : ProbComp.eval (idealJoint (rotFunctionality k) {i} (S {i}) fun _ => ()) =
      (realWithInputDist proto (source : PMF (In 0 × In 1))).map
        (Prod.map ({i} : Finset (Fin 2)).restrict id) :=
    realCorrelated_eq_realWithInputDist proto source ▸
      (hPriv {i} (by fin_cases i <;> decide) _).trans (dealSource_bind_realJoint proto source {i})
  refine rot_bound_of_realWithInputDist proto (source : PMF (In 0 × In 1)) Prod.snd Prod.snd
    (fun ⟨views, out⟩ hω j => ?_) ?_ ?_
  · have hmem := hP 0 ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(views, out), hω, rfl⟩
    supp_cases hmem [eval_idealJoint, eval_rotFunctionality, idealROT_eq_map]
    rfl
  · exact indepUniform_of_idealJoint_bind_uniform (S {0}) (fun _ => ()) (hP 0)
      (fun (v0, y) => ((y 0, transcriptOfView proto 0 v0), rotChoices (y 1))) (fun _ _ => rfl)
      (by
        rw [eval_rotFunctionality, idealROT_eq_map, ← uniformOfFintype_prod]
        pmf_swap)
      id (fun _ _ => rfl) (fun sb v0 => (sb, transcriptOfView proto 0 v0)) fun _ _ _ => rfl
  · exact indepUniform_of_idealJoint_bind_uniform (S {1}) (fun _ => ()) (hP 1)
      (fun (v1, y) => ((transcriptOfView proto 1 v1, y 1), rotUnselected (y 0) (y 1)))
      (fun ⟨_, _⟩ hω => Prod.ext (Prod.ext
        (transcriptOfView_zero_eq_one_of_mem_support_bind proto _ _ hω) rfl) rfl)
      (by rw [eval_rotFunctionality, idealROT_eq_reparam])
      id (fun _ _ => rfl) (fun rb v1 => (transcriptOfView proto 1 v1, rb))
      fun rb ub _ => Prod.ext rfl (funext fun j => by
        change otSelect (if (rb j).1 then (ub j, (rb j).2) else ((rb j).2, ub j)) (!(rb j).1) = ub j
        cases (rb j).1 <;> rfl)

end Correlated2PC

/-! ### Chosen-input OT protocols over correlated randomness -/

section ChosenInputOT

variable {A B : Type} {sc : Schedule 2 noOracleSpec} {ExtIn Coins Out : Fin 2 → Type}

/-- Real execution of a correlated-source protocol taking external party inputs
`x : (i : Fin 2) → ExtIn i`. -/
@[expose] noncomputable def realCorrelatedWithInput
    (proto : Protocol 2 noOracleSpec sc (fun i => ExtIn i × Fin.cases A (fun _ => B) i) Coins Out)
    (source : PMF (A × B)) (x : (i : Fin 2) → ExtIn i) :
    PMF (((i : Fin 2) → PartyView (fun i => ExtIn i × Fin.cases A (fun _ => B) i) Coins sc i) ×
      ((i : Fin 2) → Out i)) :=
  source.bind fun ab =>
    proto.evalWith noOracleWorld (fun i => (x i, Fin.cases ab.1 (fun _ => ab.2) i))

/-- The trusted setup dealing correlated source `source : PMF (A × B)` next to the external inputs
`x`: party `i` receives `(x i, share i)`. Privacy over `source` with external inputs is
`PerfectSemiHonestPrivateProperWithSetup` with setup `dealSourceWithInput source`. -/
noncomputable def dealSourceWithInput (source : PMF (A × B))
    (x : (i : Fin 2) → ExtIn i) : PMF ((i : Fin 2) → ExtIn i × Fin.cases A (fun _ => B) i) :=
  source.map fun ab i => (x i, Fin.cases ab.1 (fun _ => ab.2) i)

/-- The real side of privacy over `dealSourceWithInput source` on inputs `x` is the correlated
execution on `x` restricted to the coalition. -/
private theorem dealSourceWithInput_bind_realJoint
    (proto : Protocol 2 noOracleSpec sc (fun i => ExtIn i × Fin.cases A (fun _ => B) i) Coins Out)
    (source : PMF (A × B)) (I : Finset (Fin 2)) (x : (i : Fin 2) → ExtIn i) :
    (dealSourceWithInput source x).bind (proto.realJoint noOracleWorld I) =
      (realCorrelatedWithInput proto source x).map (Prod.map I.restrict id) := by
  rw [Protocol.bind_realJoint, dealSourceWithInput, PMF.bind_map]
  rfl

/-- Reparametrize `(y1, u)` into sender input tables `Fin k → Bool → Bool` relative to choice
vector `c : Fin k → Bool` so `x0 j (c j) = y1 j` and `x0 j (!(c j)) = u j`. -/
private def otPairEquiv {k : ℕ} (c : Fin k → Bool) :
    ((Fin k → Bool) × (Fin k → Bool)) ≃ (Fin k → Bool → Bool) where
  toFun p j b := if b == c j then p.1 j else p.2 j
  invFun x0 := (fun j => x0 j (c j), fun j => x0 j (!(c j)))
  left_inv p := Prod.ext (funext fun j => by cases hc : c j <;> simp [hc])
    (funext fun j => by cases hc : c j <;> simp [hc])
  right_inv x0 := funext fun j => funext fun b => by cases hc : c j <;> cases b <;> simp [hc]

private theorem chosenOT_inOfSupport {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i) Coins
      ((batchOTSpec k Bool).Answer ()))
    (source : PMF (A × B))
    (x0 : (batchOTSpec k Bool).Query () 0) (x1 : (batchOTSpec k Bool).Query () 1)
    {views : (i : Fin 2) → PartyView _ Coins sc i}
    {out : (i : Fin 2) → (batchOTSpec k Bool).Answer () i}
    (hmem : (views, out) ∈ (realCorrelatedWithInput proto source (pairVec x0 x1)).support) :
    (views 0).input.1 = x0 ∧ (views 1).input.1 = x1 := by
  supp_cases hmem [realCorrelatedWithInput, Protocol.evalWith_eq]
  exact ⟨rfl, rfl⟩

private theorem indepUniform_of_chosenOT_bind {α β δ : Type*} {k : ℕ} {i₀ : Fin 2}
    [Fintype β] [Nonempty β]
    {proto : Protocol 2 noOracleSpec sc
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i) Coins
      ((batchOTSpec k Bool).Answer ())}
    {source : PMF (A × B)}
    {S : SetupSimulator sc ((batchOTSpec k Bool).Query ())
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i) Coins
      ((batchOTSpec k Bool).Answer ()) {i₀}}
    (hPriv : ∀ x, ProbComp.eval (idealJoint (batchOTFunctionality k Bool) {i₀} S x) =
      (realCorrelatedWithInput proto source x).map
        (Prod.map ({i₀} : Finset (Fin 2)).restrict id))
    {real : PMF (((i : Fin 2) → PartyView _ Coins sc i) ×
      ((i : Fin 2) → (batchOTSpec k Bool).Answer () i))}
    {DX : _ → δ} {DY : _ → β}
    (μ : PMF α) (x0 : α → β → (batchOTSpec k Bool).Query () 0)
    (x1 : α → β → (batchOTSpec k Bool).Query () 1)
    (hReal : real = μ.bind fun a => (PMF.uniformOfFintype β).bind fun b =>
      realCorrelatedWithInput proto source
        (pairVec (F := (batchOTSpec k Bool).Query ()) (x0 a b) (x1 a b)))
    (rX : α → (batchOTSpec k Bool).Query () i₀)
    (hrX : ∀ a b, pairVec (F := (batchOTSpec k Bool).Query ()) (x0 a b) (x1 a b) i₀ = rX a)
    (rY : α → (batchOTSpec k Bool).Answer () i₀)
    (hrY : ∀ a b,
      batchOTAnswer (pairVec (F := (batchOTSpec k Bool).Query ()) (x0 a b) (x1 a b)) i₀ = rY a)
    (outF : α → PartyView _ Coins sc i₀ → δ)
    (hproj : ∀ a b views out,
      (views, out) ∈ (realCorrelatedWithInput proto source (pairVec (x0 a b) (x1 a b))).support →
      (views 0).input.1 = x0 a b → (views 1).input.1 = x1 a b →
      out = batchOTAnswer (pairVec (F := (batchOTSpec k Bool).Query ()) (x0 a b) (x1 a b)) →
      (DX (views, out), DY (views, out)) = (outF a (views i₀), b)) :
    IndepUniform real DX DY := by
  refine indepUniform_of_map_eq_bind_bind_uniform μ
    (fun a => ProbComp.eval (S (restrictSingleton i₀ (rX a)) (restrictSingleton i₀ (rY a))))
    (fun a v => outF a (v ⟨i₀, Finset.mem_singleton_self i₀⟩)) ?_
  rw [hReal, PMF.map_bind]
  congr 1 with a : 1
  rw [PMF.map_bind]
  congr 1 with b : 1
  rw [map_congr_on_support _ _ (fun ω => (outF a (ω.1 i₀), b)) fun ⟨views, out⟩ hω => by
      obtain ⟨h0, h1⟩ := chosenOT_inOfSupport proto source (x0 a b) (x1 a b) hω
      have hout : out = batchOTAnswer (pairVec (x0 a b) (x1 a b)) := by
        have hmem := hPriv _ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(views, out), hω, rfl⟩
        supp_cases hmem [eval_idealJoint, batchOTFunctionality, Functionality.ofDeterministic]
        rfl
      exact hproj a b views out hω h0 h1 hout,
    show (fun ω => (outF a (ω.1 i₀), b)) =
      (fun p => (outF a (p.1 ⟨i₀, Finset.mem_singleton_self i₀⟩), b)) ∘
        Prod.map ({i₀} : Finset (Fin 2)).restrict id from rfl,
    ← PMF.map_comp, ← hPriv _, eval_idealJoint, batchOTFunctionality, Functionality.ofDeterministic,
    ProbComp.eval_pure, PMF.pure_bind, restrictSingleton_eq i₀, restrictSingleton_eq i₀,
    hrX, hrY, PMF.map_comp]
  rfl

/-- Choosing uniform random sender tables and receiver choices turns any perfectly semi-honest
private chosen-input `k`-OT protocol (`batchOTFunctionality k Bool`) over correlated source
`source : PMF (A × B)` into a `k`-ROT protocol over `source`, hence `(k : ℝ) ≤ I(A; B)`. -/
theorem chosenOT_le_mutualInfo
    [Finite A] [Finite B] [Finite (Coins 0)] [Finite (Coins 1)] [Finite (PublicTranscript sc)]
    {k : ℕ}
    (proto : Protocol 2 noOracleSpec sc
      (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i) Coins
      ((batchOTSpec k Bool).Answer ()))
    (source : PMF (A × B))
    (S : (I : Finset (Fin 2)) →
      SetupSimulator sc ((batchOTSpec k Bool).Query ())
        (fun i => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i) Coins
        ((batchOTSpec k Bool).Answer ()) I)
    (hPriv : PerfectSemiHonestPrivateProperWithSetup proto noOracleWorld
      (dealSourceWithInput source) (batchOTFunctionality k Bool) S) :
    (k : ℝ) ≤ mutualInfo source := by
  let In := fun i : Fin 2 => (batchOTSpec k Bool).Query () i × Fin.cases A (fun _ => B) i
  have : Finite (In 0) := inferInstanceAs (Finite ((Fin k → Bool → Bool) × A))
  have : Finite (In 1) := inferInstanceAs (Finite ((Fin k → Bool) × B))
  let inputDist : PMF (In 0 × In 1) := source.bind fun ab =>
    (PMF.uniformOfFintype (Fin k → Bool → Bool)).bind fun x0 =>
      (PMF.uniformOfFintype (Fin k → Bool)).map fun x1 => ((x0, ab.1), (x1, ab.2))
  have hRealUnif : realWithInputDist proto inputDist =
      (PMF.uniformOfFintype (Fin k → Bool → Bool)).bind fun x0 =>
        (PMF.uniformOfFintype (Fin k → Bool)).bind fun x1 =>
          realCorrelatedWithInput proto source
            (pairVec (F := (batchOTSpec k Bool).Query ()) x0 x1) := by
    dsimp only [realWithInputDist, inputDist]
    pmf_swap with x0 x1
    exact congrArg source.bind (funext fun _ => congrArg (proto.evalWith noOracleWorld)
      (funext fun i => by fin_cases i <;> rfl))
  have hPrivI (i : Fin 2) x :=
    (hPriv {i} (by fin_cases i <;> decide) x).trans
      (dealSourceWithInput_bind_realJoint proto source {i} x)
  rw [← (mutualInfo_map_prodMap (α := (Fin k → Bool → Bool) × A) (β := (Fin k → Bool) × B)
      inputDist Prod.swap_injective Prod.swap_injective).symm.trans <|
      (congrArg mutualInfo (by
        dsimp only [inputDist]
        pmf_swap)).trans
        (mutualInfo_bind_pair_indep source (PMF.uniformOfFintype (Fin k → Bool → Bool))
          (PMF.uniformOfFintype (Fin k → Bool)))]
  refine rot_bound_of_realWithInputDist proto inputDist
    (fun p j => (p.1.1 j false, p.1.1 j true)) (fun p j => (p.1.1 j, p.2 j))
    (fun ⟨views, out⟩ hω j => ?_) ?_ ?_
  · supp_cases hω [hRealUnif] with ⟨x0, x1, hω⟩
    obtain ⟨hin0, hin1⟩ := chosenOT_inOfSupport proto source x0 x1 hω
    have hmem := hPrivI 0 _ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(views, out), hω, rfl⟩
    supp_cases hmem [eval_idealJoint, batchOTFunctionality, Functionality.ofDeterministic]
    change x0 j (x1 j) =
      otSelect ((views 0).input.1 j false, (views 0).input.1 j true) ((views 1).input.1 j)
    rw [hin0, hin1]
    cases x1 j <;> rfl
  · exact indepUniform_of_chosenOT_bind (i₀ := 0) (hPrivI 0)
      (PMF.uniformOfFintype (Fin k → Bool → Bool)) (fun x0 _ => x0) (fun _ x1 => x1) hRealUnif
      id (fun _ _ => rfl) (fun _ => ()) (fun _ _ => rfl)
      (fun x0 v0 => (fun j => (x0 j false, x0 j true), transcriptOfView proto 0 v0))
      fun _ _ _ _ _ hin0 hin1 _ =>
        Prod.ext (Prod.ext (congrArg (fun f j => (f j false, f j true)) hin0) rfl) hin1
  · exact indepUniform_of_chosenOT_bind (i₀ := 1) (hPrivI 1)
      (PMF.uniformOfFintype ((Fin k → Bool) × (Fin k → Bool)))
      (fun xy u => otPairEquiv xy.1 (xy.2, u)) (fun xy _ => xy.1)
      (by
        rw [hRealUnif, ← uniformOfFintype_prod]
        pmf_swap with x1
        relabel_uniform (otPairEquiv x1))
      Prod.fst (fun _ _ => rfl) Prod.snd
      (fun ⟨x1, y1⟩ u => congrArg Prod.fst ((otPairEquiv x1).left_inv (y1, u)))
      (fun xy v1 => (transcriptOfView proto 1 v1, fun j => (xy.1 j, xy.2 j)))
      fun ⟨x1, y1⟩ u views _ hω hin0 hin1 hout =>
        Prod.ext (Prod.ext (transcriptOfView_zero_eq_one_of_mem_support_bind proto source _ hω)
          (funext fun j => Prod.ext (congrFun hin1 j)
            (congrFun ((congrFun hout 1).trans
              (congrArg Prod.fst ((otPairEquiv x1).left_inv (y1, u)))) j)))
          (funext fun j => by
            simp only [rotUnselected, hin0, hin1, otPairEquiv, Equiv.coe_fn_mk]
            cases x1 j <;> rfl)

end ChosenInputOT

/-! ### Adaptive binary communication trees over correlated randomness -/

section CommunicationTrees

variable {X Y A B Z : Type*}

/-- **Ahlswede–Csiszár-style upper bound for binary communication trees**:
any `Cslib.Communication.Protocol` over joint source `μ : PMF (X × Y)` whose leaf-determined
outputs form `k` independent, correct, and perfectly private random OTs satisfies
`(k : ℝ) ≤ I(X; Y)`. -/
theorem commProtocol_rot_le_mutualInfo [Finite X] [Finite Y] {k : ℕ}
    (p : Cslib.Communication.Protocol X Y Z) (μ : PMF (X × Y))
    (outA : X × Fin p.leafCount → Fin k → Bool × Bool)
    (outB : Y × Fin p.leafCount → Fin k → Bool × Bool)
    (hCorrect : ∀ x y j, (x, y) ∈ μ.support →
      (outB (y, p.leaf x y) j).2 = otSelect (outA (x, p.leaf x y) j) (outB (y, p.leaf x y) j).1)
    (hAlicePriv : IndepUniform (p.transcriptLaw μ) (fun (x, _, t) => (outA (x, t), t))
      (fun (_, y, t) => rotChoices (outB (y, t))))
    (hBobPriv : IndepUniform (p.transcriptLaw μ) (fun (_, y, t) => (t, outB (y, t)))
      (fun (x, y, t) => rotUnselected (outA (x, t)) (outB (y, t)))) :
    (k : ℝ) ≤ mutualInfo μ := by
  have hMu : (p.transcriptLaw μ).map (fun ω => (ω.1, ω.2.1)) = μ :=
    (congrArg _ (p.transcriptLaw_eq μ)).trans ((PMF.map_comp _ _ _).trans (PMF.map_id μ))
  rw [← hMu]
  refine natCast_le_mutualInfo_of_rot (p.transcriptLaw μ) Prod.fst (fun ω => ω.2.1)
    (fun ω => (ω.1, ω.2.2)) (fun ω => (ω.2.1, ω.2.2)) (fun ω => ω.2.2)
    (fun ω => outA (ω.1, ω.2.2)) (fun ω => outB (ω.2.1, ω.2.2))
    (by
      rw [condMutualInfo_map_pair_self]
      exact condMutualInfo_le_mutualInfo_of_internal_le_external _
        (p.internalInfoCost_le_externalInfoCost μ))
    outA (fun _ _ => rfl) outB (fun _ _ => rfl) (fun ⟨_, _, _⟩ hω j => ?_) hAlicePriv hBobPriv
  supp_cases hω [p.transcriptLaw_eq]
  exact hCorrect _ _ j ‹_›

/-- **Ahlswede–Csiszár-style upper bound for private-coin binary communication protocols** over
correlated source `source : PMF (A × B)`. -/
theorem privateCoin_rot_le_mutualInfo [Finite A] [Finite B] {a b k : ℕ}
    (P : Cslib.Communication.PrivateCoin a b A B Z) (source : PMF (A × B))
    (outA : (A × BitString a) × Fin P.leafCount → Fin k → Bool × Bool)
    (outB : (B × BitString b) × Fin P.leafCount → Fin k → Bool × Bool)
    (hCorrect : ∀ u v j, (u.1, v.1) ∈ source.support →
      (outB (v, P.leaf u v) j).2 = otSelect (outA (u, P.leaf u v) j) (outB (v, P.leaf u v) j).1)
    (hAlicePriv : IndepUniform (Cslib.Communication.Protocol.transcriptLaw P
        (Cslib.Communication.PrivateCoin.inputLaw a b source))
      (fun (x, _, t) => (outA (x, t), t)) (fun (_, y, t) => rotChoices (outB (y, t))))
    (hBobPriv : IndepUniform (Cslib.Communication.Protocol.transcriptLaw P
        (Cslib.Communication.PrivateCoin.inputLaw a b source))
      (fun (_, y, t) => (t, outB (y, t)))
      (fun (x, y, t) => rotUnselected (outA (x, t)) (outB (y, t)))) :
    (k : ℝ) ≤ mutualInfo source := by
  have hMu : Cslib.Communication.PrivateCoin.inputLaw a b source = source.bind fun ab =>
      (PMF.uniformOfFintype (BitString a)).bind fun ra =>
        (PMF.uniformOfFintype (BitString b)).map fun rb => ((ab.1, ra), (ab.2, rb)) :=
    (show (source.bind fun ab => (PMF.uniformOfFintype (BitString a)).bind fun ra =>
          (PMF.uniformOfFintype (BitString b)).map fun rb => ((ab.1, ra), (ab.2, rb))) =
        (source.bind fun ab => (PMF.uniformOfFintype (BitString a × BitString b)).map
          (ab, ·)).map (Equiv.prodProdProdComm A B (BitString a) (BitString b)) by
      rw [← uniformOfFintype_prod]
      pmf_swap) ▸ PMF.ext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => by
      rw [Cslib.Communication.PrivateCoin.inputLaw_apply, map_equiv_apply,
        bind_map_prodMk_apply, PMF.uniformOfFintype_apply]
      rfl
  rw [← mutualInfo_bind_pair_indep source (PMF.uniformOfFintype (BitString a))
    (PMF.uniformOfFintype (BitString b)), ← hMu]
  exact commProtocol_rot_le_mutualInfo P _ outA outB (fun ⟨x, r⟩ ⟨y, r'⟩ j huv =>
    hCorrect (x, r) (y, r') j (by
      rw [PMF.mem_support_iff, Cslib.Communication.PrivateCoin.inputLaw_apply,
        mul_ne_zero_iff] at huv
      exact huv.1)) hAlicePriv hBobPriv

end CommunicationTrees

end Cslib.Crypto.Protocols.OT
