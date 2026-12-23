/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.WordInterface
import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Ideal UC Commitment Functionalities (`fcomVal`, `fcom`) and Plain-Model Schemes

In `fcomVal sender E` ([CanettiFischlin2001], Figure 2), party `sender : Fin 2` submits `.commit v`
and later `.openCom` and receives no party-port output (`none`), while the other party polls
`.query` and receives `some .receipt` and later `some (.opened v)` once those outputs are released
by the simulator through the backdoor (`CommitmentBackdoor.deliverCommit`,
`CommitmentBackdoor.deliverOpen`, with premature `deliverOpen` before receipt delivery leaving the
state unchanged). The simulator can also poll `CommitmentBackdoor.query` to read the current status
(`none` when idle, `some .receipt` when committed, and `some (.opened v)` when opened).
Specializing `fcomVal` to `sender = 0` and `E = Bool` yields the bit-commitment functionality
`fcom` (`CommitmentInput`, `CommitmentOutput`, `CommitmentState`).

In the plain model (`PlainCommitmentScheme`), committer `0 : Fin 2` and receiver `1 : Fin 2` share
no trusted setup (such as a common reference string with a simulator trapdoor). Honest committer `0`
samples a commit message and opening message `(c, o) ← scheme.commit κ b`, and honest receiver `1`
verifies a delivered pair `(c, o)` using `scheme.verify κ c o`. When committer `0` is statically
corrupted (`C = {0}`), the adversary may inject arbitrary commit and opening messages `(c, o)` to
honest receiver `1`; when receiver `1` is statically corrupted (`C = {1}`), the adversary reads the
commit and opening messages sent by honest committer `0`.


## Main definitions

* `Cslib.Crypto.Protocols.UC.ValComInput`,
  `Cslib.Crypto.Protocols.UC.ValComOutput`,
  `Cslib.Crypto.Protocols.UC.CommitmentBackdoor`,
  `Cslib.Crypto.Protocols.UC.CommitmentPhase`,
  `Cslib.Crypto.Protocols.UC.ValComState`: value-typed inputs, outputs, backdoor queries, and
  states of the ideal two-party commitment functionality, together with shared pure transitions
  `ValComState.receiverView`, `ValComState.backdoorView`, `ValComState.applyOpen`,
  `ValComState.applyDeliverCommit`, `ValComState.applyDeliverOpen`, `ValComState.stepInput`,
  `ValComState.stepBackdoor`, and `ValComState.stepRouted`.
* `Cslib.Crypto.Protocols.UC.fcomVal`: the value-typed two-party ideal commitment functionality
  parameterized by `sender : Fin 2` and value type `E`.
* `Cslib.Crypto.Protocols.UC.CommitmentInput`,
  `Cslib.Crypto.Protocols.UC.CommitmentOutput`,
  `Cslib.Crypto.Protocols.UC.CommitmentState`,
  `Cslib.Crypto.Protocols.UC.fcom`,
  `Cslib.Crypto.Protocols.UC.FcomAdversary`: bit-commitment specializations (`sender = 0`,
  `E = Bool`) of `fcomVal`.
* `Cslib.Crypto.Protocols.UC.valComInputPort`, `Cslib.Crypto.Protocols.UC.valComPartyPort`,
  `Cslib.Crypto.Protocols.UC.valComBackPort`, `Cslib.Crypto.Protocols.UC.valComNetPort`,
  `Cslib.Crypto.Protocols.UC.fcomPartyPort`, `Cslib.Crypto.Protocols.UC.fcomBackPort`,
  `Cslib.Crypto.Protocols.UC.fcomIdealNetPort`: certified binary word ports for the party,
  backdoor, and routed network interfaces of `fcomVal` and its `Bool` specialization `fcom`.
* `Cslib.Crypto.Protocols.UC.PlainNetQ`, `Cslib.Crypto.Protocols.UC.PlainNetR`,
  `Cslib.Crypto.Protocols.UC.CommitterState`, `Cslib.Crypto.Protocols.UC.ReceiverState`,
  `Cslib.Crypto.Protocols.UC.PlainCommitmentScheme`,
  `Cslib.Crypto.Protocols.UC.PlainCommitmentSim`: plain-model two-party commitment schemes, their
  compilation `PlainCommitmentScheme.toProtocol` into a UC `Protocol`, and their dummy-adversary
  simulators against `fcom`.

## Main results

* `Cslib.Crypto.Protocols.UC.fcomVal_polyBounded`,
  `Cslib.Crypto.Protocols.UC.PlainCommitmentScheme.toProtocol_polyBounded`: call-budget bounds.
* `Cslib.Crypto.Protocols.UC.ValComInput.equivSum`,
  `Cslib.Crypto.Protocols.UC.ValComOutput.equivOption`,
  `Cslib.Crypto.Protocols.UC.CommitmentBackdoor.equivOptionBool`,
  `Cslib.Crypto.Protocols.UC.finite_commitmentInput`,
  `Cslib.Crypto.Protocols.UC.finite_commitmentOutput`,
  `Cslib.Crypto.Protocols.UC.finite_commitmentBackdoor`,
  `Cslib.Crypto.Protocols.UC.instFiniteCommitmentPhase`: bijective payload equivalences and
  finiteness witnesses for `fcomVal`/`fcom` message and phase types.
* `Cslib.Crypto.Protocols.UC.length_valComPartyPort_reply`,
  `Cslib.Crypto.Protocols.UC.length_valComBackPort_reply`,
  `Cslib.Crypto.Protocols.UC.length_fcomPartyPort_reply_le`: exact reply-length formulas and
  bounds for `valComPartyPort`, `valComBackPort`, and `fcomPartyPort`.
* `Cslib.Crypto.Protocols.UC.finset_fin2_cases`: exhaustive 4-way split on static corruption
  subsets of `Fin 2`.
* `Cslib.Crypto.Protocols.UC.ValComState.backdoorView_active`: explicit `backdoorView` reduction
  on `.active v phase`.

## References

* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: Figure 2
  ($\mathcal{F}_{\mathrm{com}}$), numbered as in the full version (Cryptology ePrint Archive,
  Report 2001/055).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Turing.MultiTapeTM
open scoped NNReal

/-! ### Ideal two-party value- and bit-commitment functionalities `fcomVal`, `fcom` -/

/-- Inputs to the two-party commitment functionality over `E`: the committer submits `commit v` and
`openCom`, and the receiver submits `query` to read its output. -/
inductive ValComInput (E : Type) : Type
  | commit (v : E)
  | openCom
  | query
  deriving DecidableEq, Repr

/-- Bijective payload representation of `ValComInput E` as `E ⊕ Bool`:
`commit v ↦ .inl v`, `openCom ↦ .inr false`, `query ↦ .inr true`. -/
def ValComInput.equivSum {E : Type} : ValComInput E ≃ E ⊕ Bool where
  toFun
    | .commit v => .inl v
    | .openCom => .inr false
    | .query => .inr true
  invFun
    | .inl v => .commit v
    | .inr false => .openCom
    | .inr true => .query
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- Outputs of the two-party commitment functionality over `E`: `receipt` acknowledges that a
commitment has been recorded without revealing the value, and `opened v` reveals the committed
value `v`. -/
inductive ValComOutput (E : Type) : Type
  | receipt
  | opened (v : E)
  deriving DecidableEq, Repr

/-- Bijective payload representation of `ValComOutput E` as `Option E`:
`receipt ↦ none`, `opened v ↦ some v`. -/
def ValComOutput.equivOption {E : Type} : ValComOutput E ≃ Option E where
  toFun
    | .receipt => none
    | .opened v => some v
  invFun
    | none => .receipt
    | some v => .opened v
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- Backdoor queries of `fcomVal` and `fcom`: the simulator can `query` the commitment status
(`none` when idle, `some .receipt` when committed, `some (.opened v)` when opened), `deliverCommit`
to release the receipt to the receiver, and `deliverOpen` to release the opened value to the
receiver. -/
inductive CommitmentBackdoor : Type
  | query
  | deliverCommit
  | deliverOpen
  deriving DecidableEq, Repr

/-- Bijective payload representation of `CommitmentBackdoor` as `Option Bool`:
`query ↦ none`, `deliverCommit ↦ some false`, `deliverOpen ↦ some true`. -/
def CommitmentBackdoor.equivOptionBool : CommitmentBackdoor ≃ Option Bool where
  toFun
    | .query => none
    | .deliverCommit => some false
    | .deliverOpen => some true
  invFun
    | none => .query
    | some false => .deliverCommit
    | some true => .deliverOpen
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | (_ | _)) <;> rfl

/-- `CommitmentBackdoor` is finite, witnessed by `CommitmentBackdoor.equivOptionBool`. -/
theorem finite_commitmentBackdoor : Finite CommitmentBackdoor :=
  Finite.of_equiv _ CommitmentBackdoor.equivOptionBool.symm

/-- Post-commit phase of `fcomVal` and `fcom`: tracks whether the committer has opened (`opened`),
whether the simulator has delivered the receipt to the receiver (`recDelivered`), and whether the
simulator has delivered the opened value to the receiver (`openDelivered`). -/
structure CommitmentPhase : Type where
  /-- Whether the committer has submitted `openCom`. -/
  opened : Bool := false
  /-- Whether the simulator has delivered the commitment receipt to the receiver. -/
  recDelivered : Bool := false
  /-- Whether the simulator has delivered the opening to the receiver. -/
  openDelivered : Bool := false
  deriving DecidableEq, Repr

/-- `CommitmentPhase` is finite (three Boolean flags). -/
instance instFiniteCommitmentPhase : Finite CommitmentPhase :=
  Finite.of_equiv (Bool × Bool × Bool) {
    toFun := fun (op, rd, od) => ⟨op, rd, od⟩
    invFun := fun ph => (ph.opened, ph.recDelivered, ph.openDelivered)
    left_inv := fun ⟨_, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _⟩ => rfl
  }

/-- Internal state of `fcomVal sender E`: initially `idle`, and `active v phase` once `sender` has
committed to `v`. -/
inductive ValComState (E : Type) : Type
  | idle
  | active (v : E) (phase : CommitmentPhase)
  deriving DecidableEq, Repr

/-- State of `fcomVal` when value `v` has been committed (`opened = false`,
`openDelivered = false`) and the receipt-delivery flag is `recDelivered`. -/
def ValComState.committed {E : Type} (v : E) (recDelivered : Bool) : ValComState E :=
  .active v { opened := false, recDelivered := recDelivered, openDelivered := false }

/-- State of `fcomVal` when value `v` has been opened by the committer (`opened = true`,
`openDelivered = false`) and the receipt-delivery flag is `recDelivered`. -/
def ValComState.opened {E : Type} (v : E) (recDelivered : Bool) : ValComState E :=
  .active v { opened := true, recDelivered := recDelivered, openDelivered := false }

/-- Receiver output view of a commitment state: `some (.opened v)` once the opening has been
delivered, `some .receipt` once the commitment receipt has been delivered, and `none` otherwise. -/
def ValComState.receiverView {E : Type} : ValComState E → Option (ValComOutput E)
  | .idle => none
  | .active v phase =>
    if phase.openDelivered then some (.opened v)
    else if phase.recDelivered then some .receipt
    else none

/-- Backdoor query view of a commitment state: `none` in `idle`, `some (.opened v)` once the
committer has opened, and `some .receipt` while committed and unopened. -/
def ValComState.backdoorView {E : Type} : ValComState E → Option (ValComOutput E)
  | .idle => none
  | .active v phase => if phase.opened then some (.opened v) else some .receipt

/-- On an active state, `ValComState.backdoorView` returns `some (.opened v)` once opened and
`some .receipt` otherwise. -/
theorem ValComState.backdoorView_active {E : Type} (v : E) (phase : CommitmentPhase) :
    (ValComState.active v phase).backdoorView =
      some (if phase.opened then .opened v else .receipt) := by
  dsimp only [ValComState.backdoorView]
  split_ifs <;> rfl

/-- Pure `openCom` transition on a commitment state: sets `opened := true` when active and leaves
`idle` unchanged. -/
def ValComState.applyOpen {E : Type} : ValComState E → ValComState E
  | .idle => .idle
  | .active v phase => .active v { phase with opened := true }

/-- Pure `deliverCommit` transition on a commitment state: sets `recDelivered := true` when active
and leaves `idle` unchanged. -/
def ValComState.applyDeliverCommit {E : Type} : ValComState E → ValComState E
  | .idle => .idle
  | .active v phase => .active v { phase with recDelivered := true }

/-- Pure `deliverOpen` transition on a commitment state: returns `some` with
`openDelivered := true` when active with both `opened` and `recDelivered` set, and `none`
otherwise (so premature opening delivery leaves the state unchanged). -/
def ValComState.applyDeliverOpen {E : Type} : ValComState E → Option (ValComState E)
  | .idle => none
  | .active v phase =>
    if phase.opened && phase.recDelivered then
      some (.active v { phase with openDelivered := true })
    else
      none

/-- Pure party-port transition of `fcomVal sender E`, shared with simulators that emulate it
internally. -/
def ValComState.stepInput {E : Type} (sender i : Fin 2) (x : ValComInput E)
    (s : ValComState E) : Option (ValComOutput E) × ValComState E :=
  if i = sender then
    match x, s with
    | .commit v, .idle => (none, .committed v false)
    | .openCom, s => (none, s.applyOpen)
    | _, _ => (none, s)
  else
    match x with
    | .query => (s.receiverView, s)
    | _ => (none, s)

/-- Pure backdoor transition of `fcomVal sender E`, shared with simulators that emulate it
internally. Premature `deliverOpen` (when `applyDeliverOpen` returns `none`) leaves `s`
unchanged. -/
def ValComState.stepBackdoor {E : Type} (q : CommitmentBackdoor) (s : ValComState E) :
    Option (ValComOutput E) × ValComState E :=
  match q with
  | .query => (s.backdoorView, s)
  | .deliverCommit => (none, s.applyDeliverCommit)
  | .deliverOpen =>
    match s.applyDeliverOpen with
    | some s' => (none, s')
    | none => (none, s)

/-- Pure routed-network transition of `corruptRouter C (fcomVal sender E)`: party-port inputs act
via `ValComState.stepInput` only for `i ∈ C`, and backdoor queries act via
`ValComState.stepBackdoor`. -/
def ValComState.stepRouted {E : Type} (sender : Fin 2) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (ValComInput E) CommitmentBackdoor) (s : ValComState E) :
    RoutedNetR (ValComOutput E) (Option (ValComOutput E)) × ValComState E :=
  match q with
  | .inl (i, cx) =>
    if i ∈ C then
      let res := s.stepInput sender i cx
      (.inl res.1, res.2)
    else (.inl none, s)
  | .inr bq =>
    let res := s.stepBackdoor bq
    (.inr res.1, res.2)

/-- The ideal two-party value-commitment functionality $\mathcal{F}_{\mathrm{com}}$ over `E`
([CanettiFischlin2001], Figure 2) for committer `sender : Fin 2` and the other party as receiver,
with simulator-controlled output delivery:
- Committer `sender` receives no party-port output (`none`). Sending `commit v` in `idle` records
  `v` in state `ValComState.committed v false` (subsequent `commit` inputs are ignored), and
  sending `openCom` in `active v phase` sets `phase.opened := true`.
- The receiver polling `query` receives `s.receiverView`: `none` until the simulator sends
  `deliverCommit` on the backdoor (after `sender` has committed), then `some .receipt` until the
  simulator sends `deliverOpen` on the backdoor (after `sender` has opened and `deliverCommit` has
  been sent; premature `deliverOpen` leaves the state unchanged), and then `some (.opened v)`.
- On backdoor `query`, the simulator receives `s.backdoorView`: `none` in `idle`, `some .receipt`
  when `v` is committed and not yet opened (hiding `v`), and `some (.opened v)` once `sender` has
  opened.

Figure 2 halts on an `Open` with no recorded value; here `openCom` in `idle` is ignored instead,
matching `PlainCommitmentScheme.toProtocol`. -/
def fcomVal (sender : Fin 2) (E : Type) :
    IdealFunctionality 2 (ValComInput E) (ValComOutput E)
      CommitmentBackdoor (Option (ValComOutput E)) where
  State := ValComState E
  init _ _ := pure .idle
  onInput i x s := pure (s.stepInput sender i x)
  onBackdoor q s := pure (s.stepBackdoor q)

/-- `fcomVal` is purely deterministic and makes zero oracle calls per activation. -/
private theorem fcomVal_isBounded (sender : Fin 2) (E : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fcomVal sender E).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fcomVal` has polynomial call budget `0`. -/
theorem fcomVal_polyBounded (sender : Fin 2) (E : Type) :
    (fcomVal sender E).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fcomVal_isBounded sender E κ C

/-- Routing corruptions around `fcomVal` still makes zero oracle calls per activation. -/
private theorem corruptRouter_fcomVal_isBounded (sender : Fin 2) (E : Type) (κ : ℕ)
    (C : Finset (Fin 2)) :
    (corruptRouter C ((fcomVal sender E).toProtocol κ C)).IsBounded 0 :=
  isBounded_routeCorrupt C (fcomVal_isBounded sender E κ C)

/-- Exhaustive 4-way case split on static corruption subsets of `Fin 2`. -/
theorem finset_fin2_cases (C : Finset (Fin 2)) : C = ∅ ∨ C = {0} ∨ C = {1} ∨ C = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ C <;> by_cases h1 : (1 : Fin 2) ∈ C
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · left; ext i; fin_cases i <;> simp [h0, h1]

/-- Party inputs to the two-party bit-commitment functionality `fcom` (`ValComInput Bool`). -/
abbrev CommitmentInput : Type := ValComInput Bool

/-- Party outputs of the two-party bit-commitment functionality `fcom` (`ValComOutput Bool`). -/
abbrev CommitmentOutput : Type := ValComOutput Bool

/-- Internal state of the two-party bit-commitment functionality `fcom` (`ValComState Bool`). -/
abbrev CommitmentState : Type := ValComState Bool

/-- The ideal two-party bit-commitment functionality $\mathcal{F}_{\mathrm{com}}$
([CanettiFischlin2001], Figure 2) for committer `0 : Fin 2` and receiver `1 : Fin 2`, defined as
the specialization `fcomVal 0 Bool`. -/
abbrev fcom :
    IdealFunctionality 2 CommitmentInput CommitmentOutput
      CommitmentBackdoor (Option CommitmentOutput) :=
  fcomVal 0 Bool

/-- `fcom` is purely deterministic and makes zero oracle calls per activation. -/
theorem fcom_isBounded (κ : ℕ) (C : Finset (Fin 2)) : (fcom.toProtocol κ C).IsBounded 0 :=
  fcomVal_isBounded 0 Bool κ C

/-- `fcom` has polynomial call budget `0`. -/
theorem fcom_polyBounded : fcom.toProtocol.PolyBounded 0 :=
  fcomVal_polyBounded 0 Bool

/-- Routing corruptions around `fcom` still makes zero oracle calls per activation. -/
theorem corruptRouter_fcom_isBounded (κ : ℕ) (C : Finset (Fin 2)) :
    (corruptRouter C (fcom.toProtocol κ C)).IsBounded 0 :=
  corruptRouter_fcomVal_isBounded 0 Bool κ C

/-- Adversaries (and simulators) facing `fcom`: environment queries `AdvQ` with replies `AdvR`,
and access to the party ports and backdoor of `fcom` on the network side. -/
abbrev FcomAdversary (AdvQ AdvR : Type) : Type 1 :=
  ExecAdversary 2 CommitmentInput CommitmentOutput CommitmentBackdoor (Option CommitmentOutput)
    AdvQ AdvR

/-- `CommitmentInput` is finite, witnessed by `ValComInput.equivSum`. -/
theorem finite_commitmentInput : Finite CommitmentInput :=
  Finite.of_equiv _ (ValComInput.equivSum (E := Bool)).symm

/-- `CommitmentOutput` is finite, witnessed by `ValComOutput.equivOption`. -/
theorem finite_commitmentOutput : Finite CommitmentOutput :=
  Finite.of_equiv _ (ValComOutput.equivOption (E := Bool)).symm

/-- Per-party certified `WordPort` for `fcomVal sender E`:
* *Query*: `commit v ↦ false :: encE v`, `openCom ↦ [true, false]`, `query ↦ [true, true]`.
* *Reply*: `receipt ↦ []`, `opened v ↦ true :: encE v`. -/
def valComInputPort {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE) :
    WordPort (ValComInput E) (ValComOutput E) where
  query := ValComInput.equivSum.toEmbedding.trans (encSum encE encBool)
  queryDecoder := (Decoder.sum decE Decoder.bool).mapEquiv ValComInput.equivSum
  reply := ValComOutput.equivOption.toEmbedding.trans (encSilentOption encE)
  replyDecoder := (Decoder.option decE).mapEquiv ValComOutput.equivOption

/-- Certified two-party `WordPort` for `fcomVal sender E`
(`Fin 2 × ValComInput E → Option (ValComOutput E)`), built via `WordPort.party`. -/
abbrev valComPartyPort {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE) :
    WordPort (Fin 2 × ValComInput E) (Option (ValComOutput E)) :=
  WordPort.party (valComInputPort decE)

/-- Certified backdoor `WordPort` for `fcomVal sender E`
(`CommitmentBackdoor → Option (ValComOutput E)`).

Wire layout:
* *Query*: `query ↦ []`, `deliverCommit ↦ [true, false]`, `deliverOpen ↦ [true, true]`.
* *Reply*: `none ↦ []`, `some .receipt ↦ [true]`, `some (.opened v) ↦ true :: true :: encE v`. -/
def valComBackPort {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE) :
    WordPort CommitmentBackdoor (Option (ValComOutput E)) where
  query := CommitmentBackdoor.equivOptionBool.toEmbedding.trans (encSilentOption encBool)
  queryDecoder := (Decoder.option Decoder.bool).mapEquiv CommitmentBackdoor.equivOptionBool
  reply := encSilentOption (valComInputPort decE).reply
  replyDecoder := Decoder.option (valComInputPort decE).replyDecoder

/-- Certified corruption-routed network `WordPort` for `fcomVal sender E`:
`WordPort.sum (valComPartyPort decE) (valComBackPort decE)`. -/
abbrev valComNetPort {E : Type} {encE : E ↪ List Bool} (decE : Decoder encE) :
    WordPort (RoutedNetQ 2 (ValComInput E) CommitmentBackdoor)
      (RoutedNetR (ValComOutput E) (Option (ValComOutput E))) :=
  WordPort.sum (valComPartyPort decE) (valComBackPort decE)

/-- Exact length of an encoded `valComPartyPort` reply. -/
@[simp] theorem length_valComPartyPort_reply {E : Type} {encE : E ↪ List Bool}
    (decE : Decoder encE) (o : Option (ValComOutput E)) :
    ((valComPartyPort decE).reply o).length = match o with
      | none => 0
      | some .receipt => 1
      | some (.opened v) => (encE v).length + 2 := by
  rcases o with _ | (_ | v) <;>
    simp [valComPartyPort, valComInputPort, WordPort.party, ValComOutput.equivOption]

/-- Exact length of an encoded `valComBackPort` reply. -/
@[simp] theorem length_valComBackPort_reply {E : Type} {encE : E ↪ List Bool}
    (decE : Decoder encE) (o : Option (ValComOutput E)) :
    ((valComBackPort decE).reply o).length = match o with
      | none => 0
      | some .receipt => 1
      | some (.opened v) => (encE v).length + 2 := by
  rcases o with _ | (_ | v) <;>
    simp [valComBackPort, valComInputPort, ValComOutput.equivOption]

/-- Certified binary word presentation of the two-party `fcom` party port, defined as
`valComPartyPort Decoder.bool` (`commit b ↦ [false, b]`, `openCom ↦ [true, false]`,
`query ↦ [true, true]`, `receipt ↦ []`, `opened b ↦ [true, b]`; framed unary party index on
requests and `none ↦ []`, `some .receipt ↦ [true]`, `some (.opened b) ↦ [true, true, b]` on
replies). -/
def fcomPartyPort : WordPort (Fin 2 × CommitmentInput) (Option CommitmentOutput) :=
  valComPartyPort Decoder.bool

/-- Certified binary word presentation of the pull-based `fcom` backdoor port, defined as
`valComBackPort Decoder.bool`: requests `query ↦ []`, `deliverCommit ↦ [true, false]`,
`deliverOpen ↦ [true, true]`, and replies `none ↦ []`, `some .receipt ↦ [true]`,
`some (.opened b) ↦ [true, true, b]`. -/
def fcomBackPort : WordPort CommitmentBackdoor (Option CommitmentOutput) :=
  valComBackPort Decoder.bool

/-- Certified routed ideal network word port for `fcom` behind static two-party corruption routing,
defined as `valComNetPort Decoder.bool` (`WordPort.sum fcomPartyPort fcomBackPort`, `false :: _` for
routed party requests and replies, `true :: _` for the backdoor). Every encoded reply has at most
`4` bits. -/
def fcomIdealNetPort :
    WordPort (RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (RoutedNetR CommitmentOutput (Option CommitmentOutput)) :=
  valComNetPort Decoder.bool

/-- Every encoded reply of `fcomPartyPort` (and of `fcomBackPort`) has at most `3` bits. -/
theorem length_fcomPartyPort_reply_le (r : Option CommitmentOutput) :
    (fcomPartyPort.reply r).length ≤ 3 := by
  rcases r with _ | _ | (_ | _) <;> decide

/-! ### Plain-model two-party commitment schemes and UC protocol compilation -/

/-- Network queries for a two-party plain-model commitment protocol: the adversary can read the
commit and opening messages posted by honest committer `0` (`readCommit`, `readOpen`) and deliver
commit and opening messages to receiver `1` (`deliverCommit`, `deliverOpen`). -/
inductive PlainNetQ (CommitMsg OpenMsg : Type) : Type
  | readCommit
  | readOpen
  | deliverCommit (c : CommitMsg)
  | deliverOpen (o : OpenMsg)
  deriving DecidableEq, Repr

/-- Network responses for a two-party plain-model commitment protocol. -/
inductive PlainNetR (CommitMsg OpenMsg : Type) : Type
  | commitMsg (c : Option CommitMsg)
  | openMsg (o : Option OpenMsg)
  | ack
  deriving DecidableEq, Repr

/-- Local state of honest committer `0` in a plain-model commitment protocol. -/
inductive CommitterState (CommitMsg OpenMsg : Type) : Type
  | idle
  | committed (c : CommitMsg) (o : OpenMsg)
  | opened (c : CommitMsg) (o : OpenMsg)
  deriving DecidableEq, Repr

/-- Local state of honest receiver `1` in a plain-model commitment protocol. -/
inductive ReceiverState (CommitMsg : Type) : Type
  | waiting
  | committed (c : CommitMsg)
  | finished (res : Option Bool)
  deriving DecidableEq, Repr

/-- A simulator for the dummy adversary of a two-party plain-model commitment scheme with messages
`CommitMsg` and `OpenMsg` against the ideal commitment functionality `fcom`. -/
abbrev PlainCommitmentSim (CommitMsg OpenMsg : Type) : Type 1 :=
  FcomAdversary (RoutedNetQ 2 CommitmentInput (PlainNetQ CommitMsg OpenMsg))
    (RoutedNetR CommitmentOutput (PlainNetR CommitMsg OpenMsg))

/-- A two-party plain-model bit-commitment scheme with commit message type `CommitMsg` and opening
message type `OpenMsg`:
- `commit κ b` samples the commit message `c` and opening message `o` for bit `b` at security
  parameter `κ`.
- `verify κ c o` verifies a commit message `c` and opening message `o`, returning `some b` if the
  opening is accepted for bit `b` and `none` otherwise. -/
structure PlainCommitmentScheme (CommitMsg OpenMsg : Type) : Type where
  /-- Committer's commit and opening sampler. -/
  commit : ℕ → Bool → ProbComp (CommitMsg × OpenMsg)
  /-- Receiver's verification algorithm. -/
  verify : ℕ → CommitMsg → OpenMsg → ProbComp (Option Bool)

namespace PlainCommitmentScheme

variable {CommitMsg OpenMsg : Type} [DecidableEq CommitMsg] [DecidableEq OpenMsg]

/-- Polynomial call budgets `pC` and `pV` for `scheme.commit` and `scheme.verify`. -/
structure IsPolyBounded (scheme : PlainCommitmentScheme CommitMsg OpenMsg)
    (pC pV : Polynomial ℕ) : Prop where
  /-- Every commitment to `b` at security parameter `κ` makes at most `pC.eval κ` calls. -/
  commit : ∀ κ b, (scheme.commit κ b).IsQueryBounded (pC.eval κ)
  /-- Every verification at security parameter `κ` makes at most `pV.eval κ` calls. -/
  verify : ∀ κ c o, (scheme.verify κ c o).IsQueryBounded (pV.eval κ)

/-- The standalone completeness experiment for bit `b` at security parameter `κ`: sample
`(c, o) ← scheme.commit κ b`, run `res ← scheme.verify κ c o`, and check `res = some b`. -/
noncomputable def acceptGame (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (b : Bool) : Game :=
  ProbComp.eval do
    let (c, o) ← scheme.commit κ b
    let res ← scheme.verify κ c o
    return decide (res = some b)

/-- Probability that an honest commitment to `b` followed by an honest opening is accepted by the
receiver at security parameter `κ`. -/
noncomputable def acceptProb (scheme : PlainCommitmentScheme CommitMsg OpenMsg) (κ : ℕ)
    (b : Bool) : ℝ≥0 :=
  Game.succProbability (scheme.acceptGame κ b)

/-- Perfect completeness: honest commitments to both `false` and `true` are accepted with
probability `1` at every security parameter. -/
def PerfectlyComplete (scheme : PlainCommitmentScheme CommitMsg OpenMsg) : Prop :=
  ∀ κ b, scheme.acceptProb κ b = 1

/-- Compile a `PlainCommitmentScheme` into a two-party UC `Protocol` in the plain model:
- Committer `0` and receiver `1` maintain independent local states `CommitterState` and
  `ReceiverState` with no shared secret state. Committer `0` produces no party-port output (`none`).
- When `0 ∉ C` (honest committer), `deliverCommit c` and `deliverOpen o` deliver `c` and `o` to
  receiver `1` when they match the messages posted by `0`; when `0 ∈ C` (corrupted committer), the
  adversary may inject any `c` and `o` to honest receiver `1`.
- Sticky receipt on rejected openings: once receiver `1` has received a commit message
  (`.committed _`), `.query` returns `some .receipt`; if the single delivered opening fails
  verification (`.finished none`), `.query` continues to return `some .receipt` rather than
  retracting back to `none`, matching `fcom`'s monotone `receiverView`. -/
def toProtocol (scheme : PlainCommitmentScheme CommitMsg OpenMsg) :
    Protocol 2 CommitmentInput CommitmentOutput
      (PlainNetQ CommitMsg OpenMsg) (PlainNetR CommitMsg OpenMsg) := fun κ C => {
  State := CommitterState CommitMsg OpenMsg × ReceiverState CommitMsg
  init := pure (.idle, .waiting)
  handle q s :=
    match q with
    | .inl (i, x) =>
      if i = 0 then
        if (0 : Fin 2) ∈ C then
          pure (none, s)
        else
          match x, s.1 with
          | .commit b, .idle => do
            let co ← ProbOracleComp.sample (scheme.commit κ b)
            return (none, (.committed co.1 co.2, s.2))
          | .openCom, .committed c o =>
            pure (none, (.opened c o, s.2))
          | _, _ => pure (none, s)
      else
        if (1 : Fin 2) ∈ C then
          pure (none, s)
        else
          match x, s.2 with
          | .query, .waiting => pure (none, s)
          | .query, .committed _ => pure (some .receipt, s)
          | .query, .finished (some b) => pure (some (.opened b), s)
          | .query, .finished none => pure (some .receipt, s)
          | _, _ => pure (none, s)
    | .inr netQ =>
      match netQ with
      | .readCommit =>
        match s.1 with
        | .idle => pure (.commitMsg none, s)
        | .committed c _ => pure (.commitMsg (some c), s)
        | .opened c _ => pure (.commitMsg (some c), s)
      | .readOpen =>
        match s.1 with
        | .opened _ o => pure (.openMsg (some o), s)
        | _ => pure (.openMsg none, s)
      | .deliverCommit c =>
        match s.2 with
        | .waiting =>
          if (0 : Fin 2) ∈ C then
            pure (.ack, (s.1, .committed c))
          else
            match s.1 with
            | .committed c' _ =>
              if c = c' then pure (.ack, (s.1, .committed c)) else pure (.ack, s)
            | .opened c' _ =>
              if c = c' then pure (.ack, (s.1, .committed c)) else pure (.ack, s)
            | .idle => pure (.ack, s)
        | _ => pure (.ack, s)
      | .deliverOpen o =>
        match s.2 with
        | .committed c =>
          if (0 : Fin 2) ∈ C then do
            let res ← ProbOracleComp.sample (scheme.verify κ c o)
            return (.ack, (s.1, .finished res))
          else
            match s.1 with
            | .opened _ o' =>
              if o = o' then do
                let res ← ProbOracleComp.sample (scheme.verify κ c o)
                return (.ack, (s.1, .finished res))
              else
                pure (.ack, s)
            | _ => pure (.ack, s)
        | _ => pure (.ack, s) }

/-- If `scheme` has polynomial call budgets `pC` and `pV`, then `scheme.toProtocol` has polynomial
call budget `pC + pV`. -/
theorem toProtocol_polyBounded {scheme : PlainCommitmentScheme CommitMsg OpenMsg}
    {pC pV : Polynomial ℕ} (h : scheme.IsPolyBounded pC pV) :
    scheme.toProtocol.PolyBounded (pC + pV) := fun κ C => by
  rw [Polynomial.eval_add]
  refine ⟨OracleComp.IsCostBounded.pure _ _, fun q ⟨s₁, s₂⟩ => ?_⟩
  have h10 : (⟨1, by decide⟩ : Fin 2) ≠ 0 := by decide
  have hverify (c : CommitMsg) (o : OpenMsg) :
      OracleComp.IsQueryBounded
        (ProbOracleComp.sample (spec := OracleSpec.empty) (scheme.verify κ c o) >>= fun res =>
          pure (PlainNetR.ack (CommitMsg := CommitMsg) (OpenMsg := OpenMsg),
            (s₁, ReceiverState.finished (CommitMsg := CommitMsg) res)))
        (pC.eval κ + pV.eval κ) :=
    (Machine.isQueryBounded_sample (h.verify κ c o)).bind_pure.mono (by omega)
  rcases q with ⟨i, x⟩ | netQ
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C <;> [skip; cases x <;> cases s₁] <;>
        simp only [toProtocol, StateT.run, h0, ↓reduceIte] <;>
        first
        | exact (Machine.isQueryBounded_sample (h.commit κ _)).bind_pure.mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ _
    · by_cases h1 : (1 : Fin 2) ∈ C <;> [skip; rcases s₂ with _ | c | (_ | b) <;> cases x] <;>
        simp only [toProtocol, StateT.run, h10, h1, ↓reduceIte] <;>
        exact OracleComp.IsCostBounded.pure _ _
  · cases netQ with
    | readCommit | readOpen => cases s₁ <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverCommit c =>
      cases s₂ <;> cases s₁ <;> simp only [toProtocol, StateT.run] <;>
        (try split_ifs) <;> exact OracleComp.IsCostBounded.pure _ _
    | deliverOpen o =>
      cases s₂ <;> cases s₁ <;> simp only [toProtocol, StateT.run] <;>
        (try split_ifs) <;> (first | exact hverify _ _ | exact OracleComp.IsCostBounded.pure _ _)

end PlainCommitmentScheme

end Cslib.Crypto.Protocols.UC

end
