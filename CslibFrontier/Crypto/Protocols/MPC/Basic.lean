/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Sharing
import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum

/-!
# Multi-party oracle-aided protocols and semi-honest privacy

This module defines the party-structured syntax and execution semantics of synchronous `m`-party
protocols over pairwise private authenticated point-to-point channels with `k`-ary ideal oracle
calls (`MultiOracleSpec`), together with Goldreich's joint view-and-output definition of perfect
semi-honest privacy against static coalitions (`PerfectSemiHonestPrivate`).

`PerfectSemiHonestPrivate` departs from [Goldreich2004], Definitions 7.2.1 and 7.5.1 (locator not
verified) in two ways. Privacy is exact equality of distributions, not computational
indistinguishability. The coalition simulators are arbitrary `ProbComp` values with no efficiency
requirement, whereas Goldreich asks for a probabilistic polynomial-time simulator. Efficient
simulators for the $\text{OT}_1^4$ completeness theorem are certified separately, in
`CslibFrontier.Crypto.Protocols.MPC.PolyTime`.

Each party's view (`PartyView`) is derived from the protocol execution: it records only that
party's own input `x i`, its own private coins `r i` drawn from `proto.sampleCoins i`, the messages
addressed to `i`, and the oracle answer parts for slots assigned to `i`. In `Round.Received`,
message delivery to `receiver` has type `(i = receiver) → Msg` and oracle answer delivery has
type `(s : Fin (spec.arity op)) → (parties s = i) → spec.Answer op s`, so parties outside the
recipient set receive functions over an empty proof domain and transport under party embeddings is
definitional function composition. Each party's output (`Protocol.outputOfView`) is extracted
deterministically from its own `PartyView`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.MultiOracleSpec`,
  `Cslib.Crypto.Protocols.MPC.MultiOracleSpec.toOracleSpec`,
  `Cslib.Crypto.Protocols.MPC.MultiOracleWorld`,
  `Cslib.Crypto.Protocols.MPC.MultiOracleWorld.handler`,
  `Cslib.Crypto.Protocols.MPC.noOracleSpec`,
  `Cslib.Crypto.Protocols.MPC.noOracleWorld`: `k`-ary ideal oracle specifications and memoryless
  worlds.
* `Cslib.Crypto.Protocols.MPC.Round`, `Cslib.Crypto.Protocols.MPC.Schedule`,
  `Cslib.Crypto.Protocols.MPC.Schedule.oracleCost`,
  `Cslib.Crypto.Protocols.MPC.Round.Received`, `Cslib.Crypto.Protocols.MPC.Schedule.Received`,
  `Cslib.Crypto.Protocols.MPC.PartyView`: synchronous communication schedules, additive oracle
  costs, and derived per-party views.
* `Cslib.Crypto.Protocols.MPC.Steps`, `Cslib.Crypto.Protocols.MPC.Protocol`,
  `Cslib.Crypto.Protocols.MPC.Protocol.outputOfView`,
  `Cslib.Crypto.Protocols.MPC.Steps.mapState`, `Cslib.Crypto.Protocols.MPC.Steps.append`,
  `Cslib.Crypto.Protocols.MPC.Steps.run`, `Cslib.Crypto.Protocols.MPC.Protocol.run`,
  `Cslib.Crypto.Protocols.MPC.Steps.isCostBounded_run`,
  `Cslib.Crypto.Protocols.MPC.Protocol.isCostBounded_run`,
  `Cslib.Crypto.Protocols.MPC.Protocol.evalWith`, `Cslib.Crypto.Protocols.MPC.Protocol.realJoint`,
  `Cslib.Crypto.Protocols.MPC.Protocol.mapInput`,
  `Cslib.Crypto.Protocols.MPC.mapInputSim`:
  local step-by-step party strategies, local input re-encoding, and their real execution semantics.
* `Cslib.Crypto.Protocols.MPC.Functionality`,
  `Cslib.Crypto.Protocols.MPC.Functionality.ofDeterministic`,
  `Cslib.Crypto.Protocols.MPC.CoalitionSimulator`, `Cslib.Crypto.Protocols.MPC.SetupSimulator`,
  `Cslib.Crypto.Protocols.MPC.idealJoint`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateFor`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivate`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProper`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateLe`: ideal joint view-and-output
  execution and perfect semi-honest privacy (full, proper-coalition, and `t`-threshold).
* `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProperWithSetup`: proper-coalition privacy
  for protocols whose party inputs are dealt by a trusted setup, with simulators that do not see
  the setup's output.

## Main results

* `Cslib.Crypto.Protocols.MPC.Schedule.Received.split_append`,
  `Cslib.Crypto.Protocols.MPC.Schedule.Received.append_split`: splitting and concatenating
  received transcripts along concatenated schedules.
* `Cslib.Crypto.Protocols.MPC.Protocol.evalWith_eq`,
  `Cslib.Crypto.Protocols.MPC.Steps.evalWith_done`,
  `Cslib.Crypto.Protocols.MPC.Steps.evalWith_message`,
  `Cslib.Crypto.Protocols.MPC.Steps.evalWith_oracle`, `Cslib.Crypto.Protocols.MPC.eval_idealJoint`:
  structural evaluation rules for protocols, steps and the ideal sampler.
* `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivate.proper`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivate.le`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivate.mapInput`,
  `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateLe.proper_of_succ_eq`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProperWithSetup_pure_iff`: implications
  between full-coalition, threshold (`I.card ≤ t`), proper-coalition and trivial-setup privacy,
  and preservation under local party input encodings.
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_of_deterministic`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateLe_of_deterministic`: for deterministic
  functionalities, matching the marginal coalition view distribution (Eq. 7.39, cf. Eqs. 7.7–7.8,
  locator not verified) together with output correctness on the support yields full joint
  view-and-output privacy (Eq. 7.40, cf. Eqs. 7.9–7.10, locator not verified).

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.2.2.1 (Definition 7.2.1, pp. 620–622), Section 7.5.1.2 (Definition 7.5.1, pp. 696–697),
  and Section 7.5.2.1 (Definitions 7.5.5–7.5.6, pp. 701–702) (locator not verified).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.MPC

open Probability

/-! ### Multi-party oracle specifications and worlds -/

/-- Specification of `k`-ary oracle operations ([Goldreich2004], Def. 7.5.5, pp. 701–702, locator
not verified). -/
structure MultiOracleSpec where
  /-- The type of oracle operations. -/
  Op : Type
  /-- The arity `k` of each operation. -/
  arity : Op → ℕ
  /-- The query part submitted by slot `s : Fin (arity op)`. -/
  Query : (op : Op) → Fin (arity op) → Type
  /-- The answer part returned to slot `s : Fin (arity op)`. -/
  Answer : (op : Op) → Fin (arity op) → Type

/-- Underlying `OracleSpec` of a `MultiOracleSpec`. -/
abbrev MultiOracleSpec.toOracleSpec (spec : MultiOracleSpec) :
    OracleSpec (Σ op : spec.Op, (s : Fin (spec.arity op)) → spec.Query op s) :=
  fun q => (s : Fin (spec.arity q.1)) → spec.Answer q.1 s

/-- A memoryless implementation (world) of `spec`. -/
abbrev MultiOracleWorld (spec : MultiOracleSpec) :=
  (op : spec.Op) → ((s : Fin (spec.arity op)) → spec.Query op s) →
    ProbComp ((s : Fin (spec.arity op)) → spec.Answer op s)

/-- Combined `PMF` handler for `ProbOracleComp spec.toOracleSpec` in a memoryless world `W`. -/
noncomputable def MultiOracleWorld.handler {spec : MultiOracleSpec}
    (W : MultiOracleWorld spec) :
    (q : ℕ ⊕ (Σ op : spec.Op, (s : Fin (spec.arity op)) → spec.Query op s)) →
      PMF (probOracleSpec spec.toOracleSpec q) :=
  OracleComp.sumHandler (spec₂ := spec.toOracleSpec) ProbComp.unifOracle
    (fun q => ProbComp.eval (W q.1 q.2))

/-- The empty multi-party oracle specification (plain point-to-point channel model). -/
def noOracleSpec : MultiOracleSpec where
  Op := Empty
  arity := Empty.elim
  Query := fun op => op.elim
  Answer := fun op => op.elim

/-- The unique world for `noOracleSpec`. -/
def noOracleWorld : MultiOracleWorld noOracleSpec :=
  fun op => Empty.elim op

/-! ### Synchronous rounds, schedules, and received transcripts -/

/-- A single synchronous step in an `m`-party protocol over pairwise private point-to-point
channels and `k`-ary oracle `spec`. -/
inductive Round (m : ℕ) (spec : MultiOracleSpec) : Type 1 where
  /-- Point-to-point private message of type `Msg` from `sender` to `receiver`. -/
  | message (sender receiver : Fin m) (Msg : Type)
  /-- Joint `k`-ary oracle invocation of `op` by `k` distinct parties `parties`. -/
  | oracle (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m)

/-- A fixed-schedule `m`-party protocol shape over `spec`. -/
abbrev Schedule (m : ℕ) (spec : MultiOracleSpec) : Type 1 := List (Round m spec)

/-- Additive oracle cost of `sc`, charging `cost op` per `.oracle op` round and `0` per
`.message` round. -/
def Schedule.oracleCost {m : ℕ} {spec : MultiOracleSpec} (cost : spec.Op → ℕ) :
    Schedule m spec → ℕ
  | [] => 0
  | .message _ _ _ :: rest => Schedule.oracleCost cost rest
  | .oracle op _ :: rest => Schedule.oracleCost cost rest + cost op

@[simp] theorem Schedule.oracleCost_nil {m : ℕ} {spec : MultiOracleSpec}
    (cost : spec.Op → ℕ) : Schedule.oracleCost cost ([] : Schedule m spec) = 0 := rfl

@[simp] theorem Schedule.oracleCost_message {m : ℕ} {spec : MultiOracleSpec}
    (cost : spec.Op → ℕ) (sender receiver : Fin m) (Msg : Type) (rest : Schedule m spec) :
    Schedule.oracleCost cost (.message sender receiver Msg :: rest) =
      Schedule.oracleCost cost rest := rfl

@[simp] theorem Schedule.oracleCost_oracle {m : ℕ} {spec : MultiOracleSpec}
    (cost : spec.Op → ℕ) (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m)
    (rest : Schedule m spec) :
    Schedule.oracleCost cost (.oracle op parties :: rest) =
      Schedule.oracleCost cost rest + cost op := rfl

/-- `Schedule.oracleCost` distributes over schedule concatenation. -/
theorem Schedule.oracleCost_append {m : ℕ} {spec : MultiOracleSpec} (cost : spec.Op → ℕ)
    (sc₁ sc₂ : Schedule m spec) :
    Schedule.oracleCost cost (sc₁ ++ sc₂) =
      Schedule.oracleCost cost sc₁ + Schedule.oracleCost cost sc₂ := by
  induction sc₁ with
  | nil => simp
  | cons r _ ih => cases r <;> simp [ih, Nat.add_right_comm]

@[simp] theorem Schedule.oracleCost_zero {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) :
    Schedule.oracleCost (fun _ => 0) sc = 0 := by
  induction sc with
  | nil => rfl
  | cons r _ ih => cases r <;> simp [ih]

/-- What party `i` receives in round `r`, using proof-domain functions so transport under
party embeddings is definitional function composition without `if`-casts. -/
@[reducible] def Round.Received {m : ℕ} {spec : MultiOracleSpec} :
    Round m spec → Fin m → Type
  | .message _ receiver Msg, i => (i = receiver) → Msg
  | .oracle op parties, i =>
    (s : Fin (spec.arity op)) → (parties s = i) → spec.Answer op s

/-- Deliver a point-to-point message `msg` to `receiver`; parties `i ≠ receiver` have an empty
proof domain `i = receiver`. -/
def Round.deliverMessage {m : ℕ} {spec : MultiOracleSpec}
    {sender receiver : Fin m} {Msg : Type} (msg : Msg) (i : Fin m) :
    (Round.message (spec := spec) sender receiver Msg).Received i :=
  fun _ => msg

/-- Deliver oracle answer parts `ans` to the participating `parties`; for slots `s` with
`parties s ≠ i`, the proof domain `parties s = i` is empty. -/
def Round.deliverOracle {m : ℕ} {spec : MultiOracleSpec} {op : spec.Op}
    (parties : Fin (spec.arity op) ↪ Fin m)
    (ans : (s : Fin (spec.arity op)) → spec.Answer op s) (i : Fin m) :
    (Round.oracle op parties).Received i :=
  fun s _ => ans s

@[simp] theorem Round.deliverMessage_apply {m : ℕ} {spec : MultiOracleSpec}
    {sender receiver i : Fin m} {Msg : Type} (msg : Msg) (h : i = receiver) :
    Round.deliverMessage (spec := spec) (sender := sender) msg i h = msg := rfl

@[simp] theorem Round.deliverOracle_apply {m : ℕ} {spec : MultiOracleSpec} {op : spec.Op}
    (parties : Fin (spec.arity op) ↪ Fin m)
    (ans : (s : Fin (spec.arity op)) → spec.Answer op s)
    (i : Fin m) (s : Fin (spec.arity op)) (h : parties s = i) :
    Round.deliverOracle parties ans i s h = ans s := rfl

/-- For a non-recipient `i ≠ receiver`, any two received-message records are equal. -/
theorem Round.received_message_eq_of_ne {m : ℕ} {spec : MultiOracleSpec}
    {sender receiver i : Fin m} {Msg : Type} (hne : i ≠ receiver)
    (f g : (Round.message (spec := spec) sender receiver Msg).Received i) : f = g :=
  funext fun h => (hne h).elim

/-- Two received-message records at `i` are equal if they agree when `i = receiver`. -/
theorem Round.received_message_ext {m : ℕ} {spec : MultiOracleSpec}
    {sender receiver i : Fin m} {Msg : Type}
    {f g : (Round.message (spec := spec) sender receiver Msg).Received i}
    (h : ∀ hr : i = receiver, f hr = g hr) : f = g :=
  funext h

/-- Two received-oracle records at `i` are equal if they agree on every slot assigned to `i`. -/
theorem Round.received_oracle_ext {m : ℕ} {spec : MultiOracleSpec} {op : spec.Op}
    {parties : Fin (spec.arity op) ↪ Fin m} {i : Fin m}
    {f g : (Round.oracle op parties).Received i}
    (h : ∀ (s : Fin (spec.arity op)) (hs : parties s = i), f s hs = g s hs) : f = g :=
  funext fun s => funext (h s)

/-- Party `i`'s received-oracle record for an identity-embedding (`Function.Embedding.refl`) oracle
round, determined by its own answer `val : spec.Answer op i`. -/
def Round.receivedOracleRefl {spec : MultiOracleSpec} {op : spec.Op}
    (i : Fin (spec.arity op)) (val : spec.Answer op i) :
    (Round.oracle (m := spec.arity op) op
      (Function.Embedding.refl (Fin (spec.arity op)))).Received i :=
  fun (s : Fin (spec.arity op)) (hs : s = i) => hs.symm ▸ val

@[simp] theorem Round.receivedOracleRefl_apply {spec : MultiOracleSpec} {op : spec.Op}
    (i : Fin (spec.arity op)) (val : spec.Answer op i) :
    Round.receivedOracleRefl (op := op) i val i rfl = val := rfl

/-- Delivering oracle answers along the identity party embedding produces `Round.receivedOracleRefl`
at each party `i`. -/
theorem Round.deliverOracle_refl_eq {spec : MultiOracleSpec} {op : spec.Op}
    (ans : (s : Fin (spec.arity op)) → spec.Answer op s) (i : Fin (spec.arity op)) :
    Round.deliverOracle (m := spec.arity op) (op := op)
        (Function.Embedding.refl (Fin (spec.arity op))) ans i =
      Round.receivedOracleRefl (op := op) i (ans i) :=
  Round.received_oracle_ext fun s (hs : s = i) => by subst hs; rfl

/-- The sequence of values received by party `i` across all rounds of `sc`. -/
@[reducible] def Schedule.Received {m : ℕ} {spec : MultiOracleSpec} :
    Schedule m spec → Fin m → Type
  | [], _ => Unit
  | r :: sc, i => r.Received i × Schedule.Received sc i

/-- Concatenate received transcripts along `sc₁` and `sc₂` into a transcript along `sc₁ ++ sc₂`. -/
def Schedule.Received.append {m : ℕ} {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule m spec} {i : Fin m} :
    sc₁.Received i → sc₂.Received i → (sc₁ ++ sc₂).Received i :=
  match sc₁ with
  | [] => fun _ r₂ => r₂
  | _ :: sc₁ => fun r₁ r₂ => (r₁.1, Schedule.Received.append (sc₁ := sc₁) r₁.2 r₂)

/-- Split a received transcript along `sc₁ ++ sc₂` into transcripts along `sc₁` and `sc₂`. -/
def Schedule.Received.split {m : ℕ} {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule m spec} {i : Fin m} :
    (sc₁ ++ sc₂).Received i → sc₁.Received i × sc₂.Received i :=
  match sc₁ with
  | [] => fun r => ((), r)
  | _ :: sc₁ => fun r =>
    let p := Schedule.Received.split (sc₁ := sc₁) r.2
    ((r.1, p.1), p.2)

@[simp] theorem Schedule.Received.split_append {m : ℕ} {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule m spec} {i : Fin m}
    (r₁ : sc₁.Received i) (r₂ : sc₂.Received i) :
    Schedule.Received.split (sc₁ := sc₁) (Schedule.Received.append r₁ r₂) = (r₁, r₂) := by
  induction sc₁ with
  | nil => rfl
  | cons _ sc₁ ih => simp [Schedule.Received.append, Schedule.Received.split, ih]

@[simp] theorem Schedule.Received.append_split {m : ℕ} {spec : MultiOracleSpec}
    {sc₁ sc₂ : Schedule m spec} {i : Fin m}
    (r : (sc₁ ++ sc₂).Received i) :
    Schedule.Received.append
      (Schedule.Received.split (sc₁ := sc₁) r).1
      (Schedule.Received.split (sc₁ := sc₁) r).2 = r := by
  induction sc₁ with
  | nil => rfl
  | cons _ sc₁ ih => simp [Schedule.Received.append, Schedule.Received.split, ih]

/-- Party `i`'s complete view of an execution along schedule `sc` ([Goldreich2004], Def. 7.2.1,
p. 620, locator not verified). -/
@[ext] structure PartyView {m : ℕ} {spec : MultiOracleSpec}
    (In Coins : Fin m → Type) (sc : Schedule m spec) (i : Fin m) where
  /-- Party `i`'s input. -/
  input : In i
  /-- Party `i`'s private random coins. -/
  coins : Coins i
  /-- Messages and oracle answers received by party `i` along `sc`. -/
  received : sc.Received i

/-! ### Party-structured protocols and execution semantics -/

/-- Local step-by-step party computations along schedule `sc`, with `State` and `Out` as indices
after the colon so Lean's kernel accepts the varying state type in `next`. -/
inductive Steps {m : ℕ} {spec : MultiOracleSpec} :
    (Fin m → Type) → (Fin m → Type) → Schedule m spec → Type 1 where
  /-- End of interaction: each party `i` deterministically computes its output from its local
  state. -/
  | done {State Out : Fin m → Type} (output : (i : Fin m) → State i → Out i) :
      Steps State Out []
  /-- Point-to-point message round: `sender` computes `Msg` from its local state, `receiver`
  receives it, and execution continues with each party's state augmented by its `Round.Received`
  record. -/
  | message {State Out : Fin m → Type} {sender receiver : Fin m} {Msg : Type}
      {sc : Schedule m spec} (send : State sender → Msg)
      (next :
        Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
          Out sc) :
      Steps State Out (.message sender receiver Msg :: sc)
  /-- Joint `k`-ary oracle round: each participating party `parties s` computes its query part
  from its own local state, the oracle returns answer parts, and execution continues with each
  party's state augmented by its `Round.Received` record. -/
  | oracle {State Out : Fin m → Type} {op : spec.Op}
      {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
      (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
      (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc) :
      Steps State Out (.oracle op parties :: sc)

/-- An `m`-party protocol along schedule `sc`. -/
structure Protocol (m : ℕ) (spec : MultiOracleSpec) (sc : Schedule m spec)
    (In Coins Out : Fin m → Type) where
  /-- Independent private coin sampler for each party `i`. -/
  sampleCoins : (i : Fin m) → ProbComp (Coins i)
  /-- Interactive step-by-step party computations starting from `(input, coins)`. -/
  steps : Steps (fun i => In i × Coins i) Out sc

/-- Extract party `i`'s output from its own current local state `st_i` and its own remaining
received transcript `recv_i` along `sc`. -/
def Steps.outputAt {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    {sc : Schedule m spec} (steps : Steps State Out sc) (i : Fin m)
    (st_i : State i) (recv_i : sc.Received i) : Out i :=
  match steps, recv_i with
  | .done output, () => output i st_i
  | .message _ next, (r_head, r_tail) => next.outputAt i (st_i, r_head) r_tail
  | .oracle _ next, (r_head, r_tail) => next.outputAt i (st_i, r_head) r_tail

/-- Deterministic extraction of party `i`'s output from its complete `PartyView`. -/
def Protocol.outputOfView {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (i : Fin m) (v : PartyView In Coins sc i) : Out i :=
  proto.steps.outputAt i (v.input, v.coins) v.received

/-- Execute `steps` in `ProbOracleComp spec.toOracleSpec` from current local states `st`,
returning each party's received transcript along `sc`. -/
def Steps.run {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    {sc : Schedule m spec} (steps : Steps State Out sc) (st : (i : Fin m) → State i) :
    ProbOracleComp spec.toOracleSpec ((i : Fin m) → sc.Received i) :=
  match steps with
  | .done _ => pure (fun _ => ())
  | .message (sender := sender) send next => do
    let r_head : (i : Fin m) → _ := Round.deliverMessage (send (st sender))
    let r_tail ← next.run (fun i => (st i, r_head i))
    return fun i => (r_head i, r_tail i)
  | .oracle (op := op) (parties := parties) query next => do
    let ans ← ProbOracleComp.query (spec := spec.toOracleSpec)
      ⟨op, fun s => query s (st (parties s))⟩
    let r_head : (i : Fin m) → _ := Round.deliverOracle parties ans
    let r_tail ← next.run (fun i => (st i, r_head i))
    return fun i => (r_head i, r_tail i)

/-- Pinned execution of `proto` on input tuple `x` in `ProbOracleComp spec.toOracleSpec`:
samples each party's coins independently, runs `proto.steps`, and sets outputs to
`fun i => proto.outputOfView i (views i)` by definition. -/
def Protocol.run {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (x : (i : Fin m) → In i) :
    ProbOracleComp spec.toOracleSpec
      (((i : Fin m) → PartyView In Coins sc i) × ((i : Fin m) → Out i)) := do
  let r ← ProbOracleComp.sample (OracleComp.pi proto.sampleCoins)
  let recv ← proto.steps.run (fun i => (x i, r i))
  let views : (i : Fin m) → PartyView In Coins sc i := fun i => ⟨x i, r i, recv i⟩
  return (views, fun i => proto.outputOfView i (views i))

/-- Evaluate `steps.run st` against `W : MultiOracleWorld spec` via `OracleComp.evalWith`. -/
noncomputable def Steps.evalWith {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    {sc : Schedule m spec} (steps : Steps State Out sc) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) : PMF ((i : Fin m) → sc.Received i) :=
  OracleComp.evalWith W.handler (steps.run st)

@[simp] theorem Steps.evalWith_done {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    (output : (i : Fin m) → State i → Out i) (W : MultiOracleWorld spec)
    (st : (i : Fin m) → State i) :
    (Steps.done (spec := spec) output).evalWith W st = PMF.pure (fun _ => ()) := rfl

@[simp] theorem Steps.evalWith_message {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    {sender receiver : Fin m} {Msg : Type} {sc : Schedule m spec}
    (send : State sender → Msg)
    (next :
      Steps (fun i => State i × (Round.message (spec := spec) sender receiver Msg).Received i)
        Out sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (Steps.message send next).evalWith W st =
      (next.evalWith W (fun i => (st i, Round.deliverMessage (send (st sender)) i))).map
        (fun r_tail i => (Round.deliverMessage (send (st sender)) i, r_tail i)) := by
  simp [Steps.evalWith, Steps.run, bind_pure_comp]

@[simp] theorem Steps.evalWith_oracle {m : ℕ} {spec : MultiOracleSpec} {State Out : Fin m → Type}
    {op : spec.Op} {parties : Fin (spec.arity op) ↪ Fin m} {sc : Schedule m spec}
    (query : (s : Fin (spec.arity op)) → State (parties s) → spec.Query op s)
    (next : Steps (fun i => State i × (Round.oracle op parties).Received i) Out sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (Steps.oracle query next).evalWith W st =
      (ProbComp.eval (W op (fun s => query s (st (parties s))))).bind fun ans =>
        (next.evalWith W (fun i => (st i, Round.deliverOracle parties ans i))).map
          (fun r_tail i => (Round.deliverOracle parties ans i, r_tail i)) := by
  simp [Steps.evalWith, Steps.run, MultiOracleWorld.handler, ProbOracleComp.query,
    OracleComp.sumHandler, bind_pure_comp]

/-- Evaluate `proto.run x` against `W : MultiOracleWorld spec` via `OracleComp.evalWith`. -/
noncomputable def Protocol.evalWith {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    PMF (((i : Fin m) → PartyView In Coins sc i) × ((i : Fin m) → Out i)) :=
  OracleComp.evalWith W.handler (proto.run x)

/-- Precompose a step-by-step protocol computation with a local state transformation `f`. -/
def Steps.mapState {m : ℕ} {spec : MultiOracleSpec} {A B Out : Fin m → Type}
    {sc : Schedule m spec} (f : (i : Fin m) → A i → B i)
    (steps : Steps B Out sc) : Steps A Out sc :=
  match steps with
  | .done output => .done (fun i a => output i (f i a))
  | .message (sender := sender) send next =>
    .message (fun a => send (f sender a))
      (next.mapState (fun i p => (f i p.1, p.2)))
  | .oracle (parties := parties) query next =>
    .oracle (fun s a => query s (f (parties s) a))
      (next.mapState (fun i p => (f i p.1, p.2)))

@[simp] theorem Steps.outputAt_mapState {m : ℕ} {spec : MultiOracleSpec}
    {A B Out : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → A i → B i) (steps : Steps B Out sc)
    (i : Fin m) (st_i : A i) (recv_i : sc.Received i) :
    (steps.mapState f).outputAt i st_i recv_i = steps.outputAt i (f i st_i) recv_i := by
  induction steps generalizing A with
  | done => rfl
  | message _ _ ih | oracle _ _ ih =>
    exact ih (fun j (p : A j × _) => (f j p.1, p.2)) (st_i, recv_i.1) recv_i.2

@[simp] theorem Steps.run_mapState {m : ℕ} {spec : MultiOracleSpec}
    {A B Out : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → A i → B i) (steps : Steps B Out sc) (st : (i : Fin m) → A i) :
    (steps.mapState f).run st = steps.run (fun i => f i (st i)) := by
  induction steps generalizing A with
  | done => rfl
  | message _ _ ih | oracle _ _ ih => simp [Steps.mapState, Steps.run, ih]

@[simp] theorem Steps.evalWith_mapState {m : ℕ} {spec : MultiOracleSpec}
    {A B Out : Fin m → Type} {sc : Schedule m spec}
    (f : (i : Fin m) → A i → B i) (steps : Steps B Out sc)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → A i) :
    (steps.mapState f).evalWith W st = steps.evalWith W (fun i => f i (st i)) := by
  simp [Steps.evalWith]

/-- Sequentially compose `steps₁ : Steps State Mid sc₁` (whose `.done` node computes each
party's intermediate state `Mid i`) with `steps₂ : Steps Mid Out sc₂` along `sc₁ ++ sc₂`. -/
def Steps.append {m : ℕ} {spec : MultiOracleSpec} {State Mid Out : Fin m → Type}
    {sc₁ sc₂ : Schedule m spec} (steps₁ : Steps State Mid sc₁)
    (steps₂ : Steps Mid Out sc₂) : Steps State Out (sc₁ ++ sc₂) :=
  match steps₁ with
  | .done mid => steps₂.mapState mid
  | .message send next => .message send (next.append steps₂)
  | .oracle query next => .oracle query (next.append steps₂)

@[simp] theorem Steps.outputAt_append {m : ℕ} {spec : MultiOracleSpec}
    {State Mid Out : Fin m → Type} {sc₁ sc₂ : Schedule m spec}
    (steps₁ : Steps State Mid sc₁) (steps₂ : Steps Mid Out sc₂)
    (i : Fin m) (st_i : State i) (r₁ : sc₁.Received i) (r₂ : sc₂.Received i) :
    (steps₁.append steps₂).outputAt i st_i (Schedule.Received.append r₁ r₂) =
      steps₂.outputAt i (steps₁.outputAt i st_i r₁) r₂ := by
  induction steps₁ with
  | done => simp [Steps.append, Steps.outputAt, Schedule.Received.append]
  | message _ _ ih | oracle _ _ ih => exact ih steps₂ (st_i, r₁.1) r₁.2

theorem Steps.run_append {m : ℕ} {spec : MultiOracleSpec}
    {State Mid Out : Fin m → Type} {sc₁ sc₂ : Schedule m spec}
    (steps₁ : Steps State Mid sc₁) (steps₂ : Steps Mid Out sc₂)
    (st : (i : Fin m) → State i) :
    (steps₁.append steps₂).run st = do
      let r₁ ← steps₁.run st
      let r₂ ← steps₂.run (fun i => steps₁.outputAt i (st i) (r₁ i))
      return fun i => Schedule.Received.append (r₁ i) (r₂ i) := by
  induction steps₁ <;>
    simp [Steps.append, Steps.run, *, bind_assoc, Steps.outputAt, Schedule.Received.append]

theorem Steps.evalWith_append {m : ℕ} {spec : MultiOracleSpec}
    {State Mid Out : Fin m → Type} {sc₁ sc₂ : Schedule m spec}
    (steps₁ : Steps State Mid sc₁) (steps₂ : Steps Mid Out sc₂)
    (W : MultiOracleWorld spec) (st : (i : Fin m) → State i) :
    (steps₁.append steps₂).evalWith W st =
      (steps₁.evalWith W st).bind fun r₁ =>
        (steps₂.evalWith W (fun i => steps₁.outputAt i (st i) (r₁ i))).map fun r₂ i =>
          Schedule.Received.append (r₁ i) (r₂ i) := by
  simp [Steps.evalWith, Steps.run_append, bind_pure_comp]

/-- Unfold `proto.evalWith W x` into independent coin sampling followed by
`proto.steps.evalWith W`. -/
theorem Protocol.evalWith_eq {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (x : (i : Fin m) → In i) :
    proto.evalWith W x =
      (ProbComp.eval (OracleComp.pi proto.sampleCoins)).bind fun r =>
        (proto.steps.evalWith W (fun i => (x i, r i))).map fun recv =>
          let views : (i : Fin m) → PartyView In Coins sc i := fun i => ⟨x i, r i, recv i⟩
          (views, fun i => proto.outputOfView i (views i)) := by
  simp [Protocol.evalWith, Protocol.run, Steps.evalWith, MultiOracleWorld.handler,
    ProbOracleComp.sample_eq_liftLeft, ProbComp.eval_eq_evalWith, bind_pure_comp]

/-- Generalized cost budget for `Steps.run`: charging `coinCost` for private draws and `cost op`
per `.oracle op` round bounds `(steps.run st)` by `sc.oracleCost cost`. -/
theorem Steps.isCostBounded_run {m : ℕ} {spec : MultiOracleSpec}
    {State Out : Fin m → Type} {sc : Schedule m spec}
    (steps : Steps State Out sc) (st : (i : Fin m) → State i)
    (cost : spec.Op → ℕ) (coinCost : ℕ → ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost fun r => cost r.1)
      (steps.run st) (sc.oracleCost cost) := by
  induction steps with
  | done _ =>
    exact .pure _ 0
  | @message _ _ s r Msg rest _ next ih =>
    dsimp only [Steps.run]
    refine ((ih _).bind fun _ => .pure _ 0).mono ?_
    simp only [Schedule.oracleCost_message, Nat.add_zero, le_refl]
  | @oracle _ _ op parties rest _ next ih =>
    dsimp only [Steps.run]
    refine ((OracleComp.IsCostBounded.query (Sum.inr _)).bind fun ans =>
      (ih _).bind fun _ => .pure _ 0).mono ?_
    dsimp only [Sum.elim_inr, Schedule.oracleCost_oracle]
    omega

/-- Generalized cost budget for `Protocol.run`: if each party's `sampleCoins i` has `coinCost`
budget at most `cCoin`, then `proto.run x` has cost at most `m * cCoin + sc.oracleCost cost`. -/
theorem Protocol.isCostBounded_run {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (coinCost : ℕ → ℕ) {cCoin : ℕ}
    (hc : ∀ i, OracleComp.IsCostBounded coinCost (proto.sampleCoins i) cCoin)
    (x : (i : Fin m) → In i) (cost : spec.Op → ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost fun r => cost r.1)
      (proto.run x) (m * cCoin + sc.oracleCost cost) := by
  unfold Protocol.run
  have hpi : OracleComp.IsCostBounded (Sum.elim coinCost fun r => cost r.1)
      (ProbOracleComp.sample (spec := spec.toOracleSpec) (OracleComp.pi proto.sampleCoins))
      (m * cCoin) := by
    rw [ProbOracleComp.sample_eq_liftLeft]
    exact OracleComp.IsCostBounded.liftLeft (OracleComp.isCostBounded_pi hc) fun _ => le_rfl
  refine (hpi.bind fun _ => (proto.steps.isCostBounded_run _ cost coinCost).bind
    fun _ => .pure _ 0).mono ?_
  omega

/-- Every supported outcome of `proto.evalWith W x` has outputs equal to `proto.outputOfView` of its
views. -/
theorem Protocol.snd_eq_outputOfView_of_mem_support_evalWith {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {x : (i : Fin m) → In i}
    {res : ((i : Fin m) → PartyView In Coins sc i) × ((i : Fin m) → Out i)}
    (h : res ∈ (proto.evalWith W x).support) :
    res.2 = fun i => proto.outputOfView i (res.1 i) := by
  simp only [Protocol.evalWith_eq, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  rcases h with ⟨_, _, _, _, rfl⟩
  rfl

/-- Real joint distribution of the coalition `I`'s views and all `m` parties' outputs when running
`proto` in world `W` on inputs `x` ([Goldreich2004], Def. 7.5.1, Eq. 7.40, p. 696, locator not
verified). -/
noncomputable def Protocol.realJoint {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (I : Finset (Fin m)) (x : (i : Fin m) → In i) :
    PMF (((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i)) :=
  (proto.evalWith W x).map (Prod.map I.restrict id)

/-! ### Ideal functionalities, coalition simulators, and semi-honest privacy -/

/-- A general (possibly randomized) `m`-party functionality mapping an input tuple to a
distribution over output tuples. -/
abbrev Functionality (m : ℕ) (In Out : Fin m → Type) :=
  ((i : Fin m) → In i) → ProbComp ((i : Fin m) → Out i)

/-- Lift a deterministic `m`-party function to a `Functionality`. -/
def Functionality.ofDeterministic {m : ℕ} {In Out : Fin m → Type}
    (f : ((i : Fin m) → In i) → (i : Fin m) → Out i) : Functionality m In Out :=
  fun x => pure (f x)

/-- A simulator for a static coalition `I : Finset (Fin m)` receives the coalition's inputs
`(i : I) → In i` and the coalition's outputs `(i : I) → Out i`, and samples simulated views
`(i : I) → PartyView In Coins sc i`. It is an arbitrary `ProbComp`: unlike Goldreich's
simulators, it need not run in probabilistic polynomial time. -/
abbrev CoalitionSimulator {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec)
    (In Coins Out : Fin m → Type) (I : Finset (Fin m)) :=
  ((i : I) → In i) → ((i : I) → Out i) → ProbComp ((i : I) → PartyView In Coins sc i)

/-- A simulator for a static coalition `I` of a protocol run after a trusted setup: it receives the
coalition's functionality inputs `(i : I) → X i` and outputs `(i : I) → Out i`, and samples
simulated views `(i : I) → PartyView In Coins sc i` of the protocol, whose party inputs `In i` are
dealt by the setup. It does not receive the setup's output, so it must simulate that part of the
views too. `CoalitionSimulator sc In Coins Out I` is the case `X = In` without a setup. -/
abbrev SetupSimulator {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec)
    (X In Coins Out : Fin m → Type) (I : Finset (Fin m)) :=
  ((i : I) → X i) → ((i : I) → Out i) → ProbComp ((i : I) → PartyView In Coins sc i)

/-- Ideal joint view-and-output sampler ([Goldreich2004], Def. 7.2.1 Eqs. 7.9–7.10, p. 620;
Def. 7.5.1 Eq. 7.40, p. 696; locator not verified): samples the full functionality output
`y ← f x`, feeds the coalition's inputs and outputs to the simulator `S`, and returns `(v, y)`.
The simulated views may belong to a protocol whose party inputs come from a trusted setup
(`SetupSimulator`); without a setup `S` is a `CoalitionSimulator`. -/
def idealJoint {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {X In Coins Out : Fin m → Type} (f : Functionality m X Out) (I : Finset (Fin m))
    (S : SetupSimulator sc X In Coins Out I) (x : (i : Fin m) → X i) :
    ProbComp (((i : I) → PartyView In Coins sc i) × ((i : Fin m) → Out i)) := do
  let y ← f x
  let v ← S (I.restrict x) (I.restrict y)
  return (v, y)

/-- The ideal joint distribution samples the functionality output and then the simulated views. -/
theorem eval_idealJoint {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {X In Coins Out : Fin m → Type} (f : Functionality m X Out) (I : Finset (Fin m))
    (S : SetupSimulator sc X In Coins Out I) (x : (i : Fin m) → X i) :
    ProbComp.eval (idealJoint f I S x) =
      (ProbComp.eval (f x)).bind fun y =>
        (ProbComp.eval (S (I.restrict x) (I.restrict y))).map (·, y) := by
  simp only [idealJoint, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map]

/-- Perfect semi-honest privacy against a single static coalition `I : Finset (Fin m)`
([Goldreich2004], Def. 7.5.1, Eq. 7.40, p. 696, locator not verified), with exact equality of the
ideal and real joint distributions and an unrestricted simulator `S`. -/
def PerfectSemiHonestPrivateFor {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out) (I : Finset (Fin m))
    (S : CoalitionSimulator sc In Coins Out I) : Prop :=
  ∀ x : (i : Fin m) → In i, ProbComp.eval (idealJoint f I S x) = proto.realJoint W I x

/-- Perfect semi-honest privacy for all static coalitions `I : Finset (Fin m)` ([Goldreich2004],
Def. 7.5.1, Eq. 7.40, p. 696; cf. Def. 7.2.1, Eqs. 7.9–7.10, p. 620; locator not verified), with
exact equality in place of computational indistinguishability. The simulators `S` are unrestricted:
Goldreich requires a probabilistic polynomial-time simulator, and this definition does not. -/
def PerfectSemiHonestPrivate {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) : Prop :=
  ∀ (I : Finset (Fin m)) (x : (i : Fin m) → In i),
    ProbComp.eval (idealJoint f I (S I) x) = proto.realJoint W I x

/-- Perfect semi-honest privacy against all proper static coalitions `I ≠ Finset.univ`, with the
same exact equality and unrestricted simulators as `PerfectSemiHonestPrivate`. -/
def PerfectSemiHonestPrivateProper {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) : Prop :=
  ∀ (I : Finset (Fin m)), I ≠ Finset.univ → ∀ (x : (i : Fin m) → In i),
    ProbComp.eval (idealJoint f I (S I) x) = proto.realJoint W I x

/-- Threshold (`t`-private) perfect semi-honest privacy against all static coalitions `I` of size
at most `t` (`I.card ≤ t`, following [BenOrGoldwasserWigderson1988] and [AsharovLindell2017],
Section 2.1, Definition 2.1; cf. [Goldreich2004], Definition 7.5.1, locator not verified), with the
same exact equality and unrestricted simulators as `PerfectSemiHonestPrivate`. -/
def PerfectSemiHonestPrivateLe {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (t : ℕ) (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (f : Functionality m In Out)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I) : Prop :=
  ∀ (I : Finset (Fin m)), I.card ≤ t → ∀ (x : (i : Fin m) → In i),
    ProbComp.eval (idealJoint f I (S I) x) = proto.realJoint W I x

/-- Full-coalition perfect semi-honest privacy implies proper-coalition privacy. -/
theorem PerfectSemiHonestPrivate.proper
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivate proto W f S) :
    PerfectSemiHonestPrivateProper proto W f S :=
  fun I _ x => h I x

/-- Full-coalition perfect semi-honest privacy implies threshold privacy for every `t`. -/
theorem PerfectSemiHonestPrivate.le
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivate proto W f S) (t : ℕ) :
    PerfectSemiHonestPrivateLe t proto W f S :=
  fun I _ x => h I x

/-- When `t + 1 = m`, threshold privacy `PerfectSemiHonestPrivateLe t` implies proper-coalition
privacy `PerfectSemiHonestPrivateProper` (`I ≠ Finset.univ`). -/
theorem PerfectSemiHonestPrivateLe.proper_of_succ_eq
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {t : ℕ} {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I}
    (h : PerfectSemiHonestPrivateLe t proto W f S) (htm : t + 1 = m) :
    PerfectSemiHonestPrivateProper proto W f S := by
  intro I hI x
  have hlt : I.card < m := by
    simpa [Fintype.card_fin] using Finset.card_lt_card (Ne.lt_top hI)
  exact h I (by omega) x

/-- Bridge lemma ([Goldreich2004], Def. 7.5.1, Eqs. 7.39–7.40, p. 696; cf. Def. 7.2.1,
Eqs. 7.7–7.10, p. 620, and equivalence remark on p. 621; locator not verified): for a deterministic
functionality `f`, matching the marginal coalition view distribution (Eq. 7.39, cf. Eqs. 7.7–7.8)
together with perfect output correctness on the support yields full joint view-and-output privacy
(Eq. 7.40, cf. Eqs. 7.9–7.10). -/
theorem perfectSemiHonestPrivate_of_deterministic
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : ((i : Fin m) → In i) → (i : Fin m) → Out i)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hView : ∀ I x,
      ProbComp.eval (S I (I.restrict x) (I.restrict (f x))) =
        (proto.evalWith W x).map (fun r => I.restrict r.1))
    (hOut : ∀ x r, r ∈ (proto.evalWith W x).support → r.2 = f x) :
    PerfectSemiHonestPrivate proto W (Functionality.ofDeterministic f) S := fun I x => by
  simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
    ProbComp.eval_map, hView I x, PMF.map_comp, Protocol.realJoint]
  exact PMF.map_congr_on_support (proto.evalWith W x) _ _ fun r hr => by
    simp [Prod.map, hOut x r hr]

/-- Deterministic bridge lemma for threshold semi-honest privacy (cf.
`perfectSemiHonestPrivate_of_deterministic`): for a deterministic functionality `f`, matching the
marginal coalition view distribution whenever `I.card ≤ t` together with output correctness on the
support yields `PerfectSemiHonestPrivateLe t`. -/
theorem perfectSemiHonestPrivateLe_of_deterministic
    {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    (t : ℕ) (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (f : ((i : Fin m) → In i) → (i : Fin m) → Out i)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I)
    (hView : ∀ I, I.card ≤ t → ∀ x,
      ProbComp.eval (S I (I.restrict x) (I.restrict (f x))) =
        (proto.evalWith W x).map (fun r => I.restrict r.1))
    (hOut : ∀ x r, r ∈ (proto.evalWith W x).support → r.2 = f x) :
    PerfectSemiHonestPrivateLe t proto W (Functionality.ofDeterministic f) S := fun I hI x => by
  simp only [idealJoint, Functionality.ofDeterministic, pure_bind, bind_pure_comp,
    ProbComp.eval_map, hView I hI x, PMF.map_comp, Protocol.realJoint]
  exact PMF.map_congr_on_support (proto.evalWith W x) _ _ fun r hr => by
    simp [Prod.map, hOut x r hr]

/-! ### Privacy with a trusted setup -/

/-- Averaging the real joint distribution over the inputs dealt by a setup restricts the averaged
execution to the coalition. -/
theorem Protocol.bind_realJoint {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In Coins Out : Fin m → Type} (proto : Protocol m spec sc In Coins Out)
    (W : MultiOracleWorld spec) (I : Finset (Fin m)) (setup : PMF ((i : Fin m) → In i)) :
    setup.bind (proto.realJoint W I) =
      (setup.bind (proto.evalWith W)).map (Prod.map I.restrict id) := by
  rw [PMF.map_bind]
  rfl

/-- Perfect semi-honest privacy against all proper static coalitions `I ≠ Finset.univ` for a
protocol whose party inputs are dealt by a trusted setup: on functionality inputs `x`, the setup
samples the protocol inputs `setup x`, and the real joint distribution averaged over the setup
equals the ideal one. The simulators see only the coalition's functionality inputs and outputs
(`SetupSimulator`), so they must also simulate the coalition's share of the setup. With a setup
dealing correlated randomness this is perfect privacy in the trusted-dealer (correlated-randomness)
model; `perfectSemiHonestPrivateProperWithSetup_pure_iff` recovers `PerfectSemiHonestPrivateProper`
when the setup passes the inputs through. -/
def PerfectSemiHonestPrivateProperWithSetup {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {X In Coins Out : Fin m → Type}
    (proto : Protocol m spec sc In Coins Out) (W : MultiOracleWorld spec)
    (setup : ((i : Fin m) → X i) → PMF ((i : Fin m) → In i)) (f : Functionality m X Out)
    (S : (I : Finset (Fin m)) → SetupSimulator sc X In Coins Out I) : Prop :=
  ∀ (I : Finset (Fin m)), I ≠ Finset.univ → ∀ (x : (i : Fin m) → X i),
    ProbComp.eval (idealJoint f I (S I) x) = (setup x).bind (proto.realJoint W I)

/-- With the trivial setup `PMF.pure`, privacy with a setup is proper-coalition privacy. -/
theorem perfectSemiHonestPrivateProperWithSetup_pure_iff {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins Out : Fin m → Type}
    {proto : Protocol m spec sc In Coins Out} {W : MultiOracleWorld spec}
    {f : Functionality m In Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In Coins Out I} :
    PerfectSemiHonestPrivateProperWithSetup proto W PMF.pure f S ↔
      PerfectSemiHonestPrivateProper proto W f S := by
  simp only [PerfectSemiHonestPrivateProperWithSetup, PerfectSemiHonestPrivateProper,
    PMF.pure_bind]

/-! ### Local party input encodings -/

/-- Precompose an `m`-party protocol `P` with local party input encodings
`enc : (i : Fin m) → In i → In' i`. -/
def Protocol.mapInput {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In In' Coins Out : Fin m → Type}
    (enc : (i : Fin m) → In i → In' i)
    (P : Protocol m spec sc In' Coins Out) :
    Protocol m spec sc In Coins Out where
  sampleCoins := P.sampleCoins
  steps := P.steps.mapState fun i ⟨x_i, c_i⟩ => (enc i x_i, c_i)

/-- Coalition simulator for `P.mapInput enc`. -/
def mapInputSim {m : ℕ} {spec : MultiOracleSpec} {sc : Schedule m spec}
    {In In' Coins Out : Fin m → Type}
    (enc : (i : Fin m) → In i → In' i)
    (S : (I : Finset (Fin m)) → CoalitionSimulator sc In' Coins Out I)
    (I : Finset (Fin m)) :
    CoalitionSimulator sc In Coins Out I :=
  fun xI yI => do
    let v ← S I (fun i => enc i.val (xI i)) yI
    return fun i => ⟨xI i, (v i).coins, (v i).received⟩

/-- Perfect semi-honest privacy is preserved under local input encodings `Protocol.mapInput`. -/
theorem PerfectSemiHonestPrivate.mapInput {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In In' Coins Out : Fin m → Type}
    {enc : (i : Fin m) → In i → In' i}
    {P : Protocol m spec sc In' Coins Out}
    {W : MultiOracleWorld spec}
    {f : Functionality m In' Out}
    {S : (I : Finset (Fin m)) → CoalitionSimulator sc In' Coins Out I}
    (hP : PerfectSemiHonestPrivate P W f S) :
    PerfectSemiHonestPrivate (P.mapInput enc) W
      (fun x => f (fun i => enc i (x i))) (mapInputSim enc S) := by
  intro I x
  have h := hP I (fun i => enc i (x i))
  have hmap := congrArg (PMF.map fun res :
        ((i : I) → PartyView In' Coins sc i.val) × ((i : Fin m) → Out i) =>
      (fun i : I =>
        (⟨x i.val, (res.1 i).coins, (res.1 i).received⟩ : PartyView In Coins sc i.val),
        res.2)) h
  simp only [idealJoint, mapInputSim, Protocol.realJoint, Protocol.evalWith_eq,
    Protocol.outputOfView, Protocol.mapInput, Steps.evalWith_mapState, Steps.outputAt_mapState,
    bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, Prod.map_apply, Finset.restrict_def, id_eq] at hmap ⊢
  exact hmap

end Cslib.Crypto.Protocols.MPC
