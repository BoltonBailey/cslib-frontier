/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Asymptotic
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridProg
public import CslibFrontier.Crypto.Protocols.MPC.Composition.ViewEncoding

/-!
# Fixed-schedule MPC composition systems, view encodings, and PPT component bundles

This module defines the parameterized schedule families, structural composed-view encodings,
and `CompositionSystem` data structures underlying `HybridPPT.lean` (asymptotic semi-honest
composition for fixed-shape outer schedules).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ParamValue`, `Cslib.Crypto.Protocols.MPC.encParamValue`:
  `(n, d)`-dependent value record and its unary-parameterized structural encoding.
* `Cslib.Crypto.Protocols.MPC.ScheduleFamily`, `Cslib.Crypto.Protocols.MPC.indexedOracleSpec`:
  fixed-shape outer round skeleton with `(n, d)`-dependent message, query, and answer types.
* `Cslib.Crypto.Protocols.MPC.SubViewWords`, `Cslib.Crypto.Protocols.MPC.SubProtocolEncoding`:
  decomposed subprotocol view encoding supporting arbitrary (possibly oracle-hybrid) subprotocols.
* `Cslib.Crypto.Protocols.MPC.OuterStepsPPT`: per-round message encodings and polynomial-time
  witnesses for an outer protocol's `send`, `query`, and `output` maps.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.Encoding`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.ComponentsPPT`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.SubSimulators`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.SubSimulatorsIsPPT`: composed protocol family,
  encodings, honest component PPT witnesses, and subprotocol simulator predicates.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal

/-! ### Parameterized records and embedded-schedule injectivity -/

/-- A `(n, d)`-dependent value bundled with its security parameter and public parameters. -/
structure ParamValue (Desc : Type) (Val : ℕ → Desc → Type) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Public parameters. -/
  desc : Desc
  /-- Dependent payload at `(secParam, desc)`. -/
  val : Val secParam desc

section ParamValueEnc

variable {Desc : Type} {Val : ℕ → Desc → Type}

/-- Structural encoding of `ParamValue`: unary `secParam`, `encDesc desc`, and `encVal n d val`,
each framed except the last. -/
enc_structure encParamValue (encDesc : Desc ↪ List Bool)
    (encVal : (n : ℕ) → (d : Desc) → Val n d ↪ List Bool) : ParamValue Desc Val where
  secParam : encUnary, desc : encDesc,
  val : (encVal secParam desc) using (encVal secParam desc).injective

end ParamValueEnc

namespace Detail

/-- Pulling an embedded schedule transcript back to an embedded slot is injective. -/
theorem pullScheduleReceived_injective {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) {s : Fin k} {i : Fin m} (hs : parties s = i) :
    (sc : Schedule k spec) → Function.Injective (pullScheduleReceived parties sc hs)
  | [], _, _, _ => rfl
  | .message _ r₀ _ :: rest, r₁, r₂, h => by
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    refine Prod.ext (funext fun hr => ?_) (pullScheduleReceived_injective parties hs rest h₂)
    have hsr : s = r₀ := parties.injective (hs.trans hr)
    subst hsr
    exact congrFun h₁ rfl
  | .oracle _ subParties :: rest, r₁, r₂, h => by
    rcases Prod.mk.inj h with ⟨h₁, h₂⟩
    refine Prod.ext (funext fun t => funext fun ht => ?_)
      (pullScheduleReceived_injective parties hs rest h₂)
    have hst : subParties t = s := parties.injective (ht.trans hs.symm)
    exact congrFun (congrFun h₁ t) hst

/-- Restricting the full-coalition real joint distribution to `J` yields `P.realJoint W J x`. -/
theorem realJoint_univ_map_restrict {k : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule k spec} {In Coins Out : Fin k → Type}
    (P : Protocol k spec sc In Coins Out) (W : MultiOracleWorld spec) (J : Finset (Fin k))
    (x : (s : Fin k) → In s) :
    (P.realJoint W Finset.univ x).map
        (fun r => (fun s : J => r.1 ⟨s.val, Finset.mem_univ _⟩, r.2)) =
      P.realJoint W J x := by
  simp only [Protocol.realJoint, PMF.map_comp]
  rfl

end Detail

open Detail

/-! ### `ScheduleFamily`, slot encodings, and `SubProtocolEncoding` -/

/-- The `MultiOracleSpec` at `(n, d)` with fixed operation set `Op` and arities `arity`, and
`(n, d)`-dependent query and answer types. -/
@[expose, reducible] def indexedOracleSpec {Desc : Type} (Op : Type) (arity : Op → ℕ)
    (Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type)
    (n : ℕ) (d : Desc) : MultiOracleSpec where
  Op := Op
  arity := arity
  Query := Query n d
  Answer := Answer n d

/-- Static round skeleton of an `m`-party protocol family calling `indexedOracleSpec`, with
`(n, d)`-dependent message types. -/
inductive ScheduleFamily (m : ℕ) (Desc : Type) (Op : Type) (arity : Op → ℕ)
    (Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type) : Type 1 where
  /-- End of the protocol. -/
  | nil
  /-- Point-to-point message from `sender` to `receiver` of `(n, d)`-dependent type `Msg n d`. -/
  | message (sender receiver : Fin m) (Msg : ℕ → Desc → Type)
      (rest : ScheduleFamily m Desc Op arity Query Answer)
  /-- Ideal oracle call to `op` by parties `parties`. -/
  | oracle (op : Op) (parties : Fin (arity op) ↪ Fin m)
      (rest : ScheduleFamily m Desc Op arity Query Answer)

namespace ScheduleFamily

variable {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
  {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}

/-- Instantiate a `ScheduleFamily` at security parameter `n` and public parameters `d`. -/
@[expose, reducible] def atParam :
    ScheduleFamily m Desc Op arity Query Answer → (n : ℕ) → (d : Desc) →
      Schedule m (indexedOracleSpec Op arity Query Answer n d)
  | .nil, _, _ => []
  | .message s r Msg rest, n, d => .message s r (Msg n d) :: rest.atParam n d
  | .oracle op parties rest, n, d => .oracle op parties :: rest.atParam n d

/-- Static count of oracle rounds in a `ScheduleFamily`. -/
@[expose, reducible] def oracleRounds : ScheduleFamily m Desc Op arity Query Answer → ℕ
  | .nil => 0
  | .message _ _ _ rest => rest.oracleRounds
  | .oracle _ _ rest => rest.oracleRounds + 1

/-- Every instantiation `sc.atParam n d` has `sc.oracleRounds` oracle rounds. -/
@[simp] theorem oracleRounds_atParam (sc : ScheduleFamily m Desc Op arity Query Answer)
    (n : ℕ) (d : Desc) : (sc.atParam n d).oracleRounds = sc.oracleRounds := by
  induction sc with
  | nil => rfl
  | message _ _ _ _ ih => exact ih
  | oracle _ _ _ ih => exact congrArg (· + 1) ih

/-- Operation invoked at the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthOp : (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → j < sc.oracleRounds → Op
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthOp j hj
  | .oracle op _ _, 0, _ => op
  | .oracle _ _ rest, j + 1, hj => rest.nthOp j (Nat.lt_of_succ_lt_succ hj)

/-- Party embedding of the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthParties : (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → (hj : j < sc.oracleRounds) → Fin (arity (sc.nthOp j hj)) ↪ Fin m
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthParties j hj
  | .oracle _ parties _, 0, _ => parties
  | .oracle _ _ rest, j + 1, hj => rest.nthParties j (Nat.lt_of_succ_lt_succ hj)

/-- Corrupted sub-coalition of the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[expose, reducible] def nthSubCoalition (I : Finset (Fin m))
    (sc : ScheduleFamily m Desc Op arity Query Answer) (j : ℕ) (hj : j < sc.oracleRounds) :
    Finset (Fin (arity (sc.nthOp j hj))) :=
  subCoalition (sc.nthParties j hj) I

end ScheduleFamily

/-! #### Slot encodings for embedded rounds and proof-domain indexed tuples -/

/-- The unique slot `s : Fin k` with `parties s = i`, if any. -/
@[expose] noncomputable def slotOf {k m : ℕ} (parties : Fin k ↪ Fin m) (i : Fin m) :
    Option { s : Fin k // parties s = i } :=
  if h : ∃ s : Fin k, parties s = i then some ⟨Classical.choose h, Classical.choose_spec h⟩
  else none

/-- If `parties s = i`, then `slotOf parties i` returns `some ⟨s, hs⟩`. -/
theorem slotOf_eq_some {k m : ℕ} (parties : Fin k ↪ Fin m) {i : Fin m} {s : Fin k}
    (hs : parties s = i) : slotOf parties i = some ⟨s, hs⟩ := by
  have hex : ∃ s' : Fin k, parties s' = i := ⟨s, hs⟩
  simp only [slotOf, hex, ↓reduceDIte, Option.some.injEq]
  exact Subtype.ext (parties.injective ((Classical.choose_spec hex).trans hs.symm))

/-- Encode a proof-domain indexed slot tuple `(s : Fin k) → parties s = i → F s` into a single
word: the word of the unique slot mapped to `i`, or `[]` when `i` is outside the image of
`parties`. -/
@[expose] noncomputable def encSlotTuple {k m : ℕ} (parties : Fin k ↪ Fin m) {F : Fin k → Type}
    (encF : (s : Fin k) → F s ↪ List Bool) (i : Fin m) :
    ((s : Fin k) → parties s = i → F s) ↪ List Bool where
  toFun f := match slotOf parties i with
    | none => []
    | some ⟨s, hs⟩ => encF s (f s hs)
  inj' f₁ f₂ h := funext fun s => funext fun hs => by
    rw [slotOf_eq_some parties hs] at h
    exact (encF s).injective h

/-- Unfolding equation for `encSlotTuple` in terms of `slotOf`. -/
@[simp] theorem encSlotTuple_apply {k m : ℕ} (parties : Fin k ↪ Fin m) {F : Fin k → Type}
    (encF : (s : Fin k) → F s ↪ List Bool) (i : Fin m) (f : (s : Fin k) → parties s = i → F s) :
    encSlotTuple parties encF i f = match slotOf parties i with
      | none => []
      | some ⟨s, hs⟩ => encF s (f s hs) := rfl

private theorem subsingleton_embedded_received {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) {i : Fin m} (hi : ∀ s, parties s ≠ i) :
    (sc : Schedule k spec) → ∀ r₁ r₂ : Schedule.Received (sc.map (Round.embed parties)) i, r₁ = r₂
  | [], _, _ => rfl
  | .message _ r₀ _ :: rest, r₁, r₂ =>
    Prod.ext (funext fun h => absurd h.symm (hi r₀))
      (subsingleton_embedded_received parties hi rest r₁.2 r₂.2)
  | .oracle _ subParties :: rest, r₁, r₂ =>
    Prod.ext (funext fun t => funext fun h => absurd h (hi (subParties t)))
      (subsingleton_embedded_received parties hi rest r₁.2 r₂.2)

/-- Encode an embedded subprotocol transcript `Schedule.Received (sc.map (Round.embed parties)) i`
via the subprotocol's per-slot transcript encoding `encR`: uses `pullScheduleReceived` at the unique
slot mapped to `i`, or `[]` outside the image of `parties`. Works for arbitrary (possibly
oracle-hybrid) subschedules `sc`. -/
@[expose] noncomputable def encEmbeddedReceived {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec)
    (encR : (s : Fin k) → sc.Received s ↪ List Bool) (i : Fin m) :
    Schedule.Received (sc.map (Round.embed parties)) i ↪ List Bool where
  toFun r := match slotOf parties i with
    | none => []
    | some ⟨s, hs⟩ => encR s (pullScheduleReceived parties sc hs r)
  inj' r₁ r₂ h := by
    by_cases hex : ∃ s, parties s = i
    · obtain ⟨s, hs⟩ := hex
      rw [slotOf_eq_some parties hs] at h
      exact pullScheduleReceived_injective parties hs sc ((encR s).injective h)
    · exact subsingleton_embedded_received parties (fun s hs => hex ⟨s, hs⟩) sc r₁ r₂

/-- Unfolding equation for `encEmbeddedReceived` in terms of `slotOf` and `pullScheduleReceived`. -/
@[simp] theorem encEmbeddedReceived_apply {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec)
    (encR : (s : Fin k) → sc.Received s ↪ List Bool) (i : Fin m)
    (r : Schedule.Received (sc.map (Round.embed parties)) i) :
    encEmbeddedReceived parties sc encR i r = match slotOf parties i with
      | none => []
      | some ⟨s, hs⟩ => encR s (pullScheduleReceived parties sc hs r) := rfl

/-- Word representation of a subprotocol party's view: its encoded input, coins, and received
transcript. -/
structure SubViewWords where
  /-- The party's encoded input word. -/
  input : List Bool
  /-- The party's encoded coin word. -/
  coins : List Bool
  /-- The party's encoded received-transcript word. -/
  received : List Bool

/-- Framing encoding for `SubViewWords`: `input` and `coins` framed, then `received`. -/
enc_structure encSubViewWords : SubViewWords where
  input : encBits, coins : encBits, received : encBits

/-- Decomposed encoding of a subprotocol family `Sub`: encodes public parameters, inputs, outputs,
coins, and received transcripts separately so composed protocols can embed arbitrary (possibly
oracle-hybrid) subprotocols without flattening their internal schedules. -/
structure SubProtocolEncoding {k : ℕ} (Sub : ProtocolFamily k) where
  /-- Encoding of public parameters. -/
  desc : Sub.Desc ↪ List Bool
  /-- Encoding of subprotocol party inputs. -/
  input : PartyEncoding Sub.Desc k Sub.In
  /-- Encoding of subprotocol party outputs. -/
  output : PartyEncoding Sub.Desc k Sub.Out
  /-- Encoding of subprotocol party coins. -/
  coins : PartyEncoding Sub.Desc k Sub.Coins
  /-- Encoding of subprotocol party received transcripts. -/
  received : PartyEncoding Sub.Desc k fun n d s => (Sub.sc n d).Received s

/-- Turn a `SubProtocolEncoding` into a `ProtocolFamily.Encoding` whose view representation is
`SubViewWords`. -/
@[expose, reducible] noncomputable def SubProtocolEncoding.toEncoding {k : ℕ}
    {Sub : ProtocolFamily k} (E : SubProtocolEncoding Sub) : Sub.Encoding where
  desc := E.desc
  input := E.input
  output := E.output
  view :=
    { Rep := fun _ => SubViewWords
      enc := fun _ => encSubViewWords
      rep := fun n d s =>
        { toFun v := ⟨E.input.enc s (E.input.rep n d s v.input),
            E.coins.enc s (E.coins.rep n d s v.coins),
            E.received.enc s (E.received.rep n d s v.received)⟩
          inj' v₁ v₂ h := by
            rcases SubViewWords.mk.inj h with ⟨hi, hc, hr⟩
            exact PartyView.ext ((E.input.rep n d s).injective ((E.input.enc s).injective hi))
              ((E.coins.rep n d s).injective ((E.coins.enc s).injective hc))
              ((E.received.rep n d s).injective ((E.received.enc s).injective hr)) } }

/-! ### Structural composed-view encodings and `OuterStepsPPT` -/

/-- Step-by-step polynomial-time witness and message-encoding bundle for a family of `Steps`
along a `ScheduleFamily`: supplies an encoding `encMsg` for each `.message` round alongside
`ComputableInPolyTime` certificates for `send`, `query`, and `output` relative to the inductively
built per-party state encodings `encState`. -/
inductive OuterStepsPPT {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (encDesc : Desc ↪ List Bool)
    (qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op))
    (aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op))
    {Out : ℕ → Desc → Fin m → Type} (outEnc : PartyEncoding Desc m Out) :
    (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (State : ℕ → Desc → Fin m → Type) →
    ((n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool) →
    ((n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)) → Type 1 where
  /-- Final output computation for each party is computable in polynomial time. -/
  | done {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (output : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i → Out n d i)
      (houtput : ∀ i : Fin m, ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d i) =>
          outEnc.enc i (outEnc.rep p.secParam p.desc i (output p.secParam p.desc i p.val)))
        (encParamValue encDesc (fun n d => encState n d i)) encBits) :
      OuterStepsPPT encDesc qEnc aEnc outEnc .nil State encState (fun n d => .done (output n d))
  /-- Message round: message encoding `encMsg` and polynomial-time `send`, plus continuation. -/
  | message {s₀ r₀ : Fin m} {Msg : ℕ → Desc → Type}
      {rest : ScheduleFamily m Desc Op arity Query Answer}
      {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (encMsg : (n : ℕ) → (d : Desc) → Msg n d ↪ List Bool)
      (send : (n : ℕ) → (d : Desc) → State n d s₀ → Msg n d)
      {nextSteps : (n : ℕ) → (d : Desc) →
        Steps (fun i => State n d i ×
          (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
            (Msg n d)).Received i) (Out n d) (rest.atParam n d)}
      (hsend : ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d s₀) =>
          encMsg p.secParam p.desc (send p.secParam p.desc p.val))
        (encParamValue encDesc (fun n d => encState n d s₀)) encBits)
      (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
        (fun n d i => State n d i ×
          (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
            (Msg n d)).Received i)
        (fun n d i => encProd (encState n d i) (encRoundMessageReceived (encMsg n d) i))
        nextSteps) :
      OuterStepsPPT encDesc qEnc aEnc outEnc (.message s₀ r₀ Msg rest) State encState
        (fun n d => .message (send n d) (nextSteps n d))
  /-- Oracle round: polynomial-time per-slot `query`, plus continuation. -/
  | oracle {op : Op} {parties : Fin (arity op) ↪ Fin m}
      {rest : ScheduleFamily m Desc Op arity Query Answer}
      {State : ℕ → Desc → Fin m → Type}
      {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
      (query : (n : ℕ) → (d : Desc) → (s : Fin (arity op)) →
        State n d (parties s) → Query n d op s)
      {nextSteps : (n : ℕ) → (d : Desc) →
        Steps (fun i => State n d i ×
          (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received
            i) (Out n d) (rest.atParam n d)}
      (hquery : ∀ s : Fin (arity op), ComputableInPolyTime
        (fun p : ParamValue Desc (fun n d => State n d (parties s)) =>
          (qEnc op).enc s ((qEnc op).rep p.secParam p.desc s
            (query p.secParam p.desc s p.val)))
        (encParamValue encDesc (fun n d => encState n d (parties s))) encBits)
      (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
        (fun n d i => State n d i ×
          (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received
            i)
        (fun n d i => encProd (encState n d i)
          (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i))
        nextSteps) :
      OuterStepsPPT encDesc qEnc aEnc outEnc (.oracle op parties rest) State encState
        (fun n d => .oracle (query n d) (nextSteps n d))

namespace OuterStepsPPT

variable {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
  {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
  {encDesc : Desc ↪ List Bool}
  {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
  {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
  {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out}

/-- Structural encoding of an outer party's received transcript `(sc.atParam n d).Received i`. -/
@[expose] noncomputable def encOuterReceived :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (n : ℕ) → (d : Desc) → (i : Fin m) → (sc.atParam n d).Received i ↪ List Bool
  | .nil, _, _, _, .done _ _, _, _, _ => encUnit
  | .message _ _ _ _, _, _, _, .message encMsg _ _ next, n, d, i =>
    encProd (encRoundMessageReceived (encMsg n d) i) (encOuterReceived next n d i)
  | .oracle op parties _, _, _, _, .oracle _ _ next, n, d, i =>
    encProd
      (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i)
      (encOuterReceived next n d i)

/-- Structural encoding of a party's composed subprotocol coins and composed received transcript
along `Schedule.compose (fun op => sc₂ op n d) (sc.atParam n d)`. -/
@[expose] noncomputable def encComposedSubView
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s)) :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (n : ℕ) → (d : Desc) → (i : Fin m) →
    (Schedule.SubCoins (fun op => Coins₂ op n d) (sc.atParam n d) i ×
      Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (sc.atParam n d)) i) ↪ List Bool
  | .nil, _, _, _, .done _ _, _, _, _ => encProd encUnit encUnit
  | .message _ _ _ _, _, _, _, .message encMsg _ _ next, n, d, i =>
    let eM := encRoundMessageReceived (encMsg n d) i
    let eNext := encComposedSubView sc₂ Coins₂ cEnc rEnc next n d i
    { toFun := fun (c, (msg, rTail)) => encProd encBits encBits (eM msg, eNext (c, rTail))
      inj' := fun (c₁, (m₁, r₁)) (c₂, (m₂, r₂)) h => by
        rcases Prod.mk.inj ((encProd encBits encBits).injective h) with ⟨hm, ht⟩
        rcases Prod.mk.inj (eNext.injective ht) with ⟨hc, hr⟩
        exact Prod.ext hc (Prod.ext (eM.injective hm) hr) }
  | .oracle op parties _, _, _, _, .oracle _ _ next, n, d, i =>
    let eC := encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i
    let eR := encEmbeddedReceived parties (sc₂ op n d)
      (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i
    let eNext := encComposedSubView sc₂ Coins₂ cEnc rEnc next n d i
    { toFun := fun ((cHead, cTail), r) =>
        let (rHead, rTail) :=
          Schedule.Received.split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r
        encProd (encProd encBits encBits) encBits ((eC cHead, eR rHead), eNext (cTail, rTail))
      inj' := fun ((cH₁, cT₁), r₁) ((cH₂, cT₂), r₂) h => by
        rcases Prod.mk.inj ((encProd (encProd encBits encBits) encBits).injective h) with ⟨hcr, ht⟩
        rcases Prod.mk.inj hcr with ⟨hc, hr⟩
        rcases Prod.mk.inj (eNext.injective ht) with ⟨hct, hrt⟩
        refine Prod.ext (Prod.ext (eC.injective hc) hct) ?_
        rw [← Schedule.Received.append_split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r₁,
            ← Schedule.Received.append_split (sc₁ := (sc₂ op n d).map (Round.embed parties)) r₂]
        exact congrArg₂ Schedule.Received.append (eR.injective hr) hrt }

/-- Unfolding equation for `encComposedSubView` at a `.message` round. -/
@[simp] theorem encComposedSubView_message
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s))
    {s₀ r₀ : Fin m} {Msg : ℕ → Desc → Type} {rest : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    (encMsg : (n : ℕ) → (d : Desc) → Msg n d ↪ List Bool)
    (send : (n : ℕ) → (d : Desc) → State n d s₀ → Msg n d)
    {nextSteps : (n : ℕ) → (d : Desc) →
      Steps (fun i => State n d i ×
        (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
          (Msg n d)).Received i) (Out n d) (rest.atParam n d)}
    (hsend : ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => State n d s₀) =>
        encMsg p.secParam p.desc (send p.secParam p.desc p.val))
      (encParamValue encDesc (fun n d => encState n d s₀)) encBits)
    (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
      (fun n d i => State n d i ×
        (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
          (Msg n d)).Received i)
      (fun n d i => encProd (encState n d i) (encRoundMessageReceived (encMsg n d) i)) nextSteps)
    (n : ℕ) (d : Desc) (i : Fin m)
    (c : Schedule.SubCoins (fun op => Coins₂ op n d) (rest.atParam n d) i)
    (msg : (Round.message (spec := indexedOracleSpec Op arity Query Answer n d) s₀ r₀
      (Msg n d)).Received i)
    (rTail : Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (rest.atParam n d)) i) :
    (OuterStepsPPT.message encMsg send hsend next).encComposedSubView sc₂ Coins₂ cEnc rEnc n d i
        (c, (msg, rTail)) =
      encProd encBits encBits
        (encRoundMessageReceived (encMsg n d) i msg,
         next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (c, rTail)) := rfl

/-- Unfolding equation for `encComposedSubView` at an `.oracle` round on an appended transcript. -/
theorem encComposedSubView_oracle
    {spec₂ : ℕ → Desc → MultiOracleSpec}
    (sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d))
    (Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type)
    (cEnc : (op : Op) → PartyEncoding Desc (arity op) (Coins₂ op))
    (rEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d s => (sc₂ op n d).Received s))
    {op : Op} {parties : Fin (arity op) ↪ Fin m}
    {rest : ScheduleFamily m Desc Op arity Query Answer}
    {State : ℕ → Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool}
    (query : (n : ℕ) → (d : Desc) → (s : Fin (arity op)) → State n d (parties s) → Query n d op s)
    {nextSteps : (n : ℕ) → (d : Desc) →
      Steps (fun i => State n d i ×
        (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received i)
        (Out n d) (rest.atParam n d)}
    (hquery : ∀ s : Fin (arity op), ComputableInPolyTime
      (fun p : ParamValue Desc (fun n d => State n d (parties s)) =>
        (qEnc op).enc s ((qEnc op).rep p.secParam p.desc s (query p.secParam p.desc s p.val)))
      (encParamValue encDesc (fun n d => encState n d (parties s))) encBits)
    (next : OuterStepsPPT encDesc qEnc aEnc outEnc rest
      (fun n d i => State n d i ×
        (Round.oracle (spec := indexedOracleSpec Op arity Query Answer n d) op parties).Received i)
      (fun n d i => encProd (encState n d i)
        (encSlotTuple parties (fun s => ((aEnc op).rep n d s).trans ((aEnc op).enc s)) i))
      nextSteps)
    (n : ℕ) (d : Desc) (i : Fin m)
    (cHead : (s : Fin (arity op)) → parties s = i → Coins₂ op n d s)
    (cTail : Schedule.SubCoins (fun op => Coins₂ op n d) (rest.atParam n d) i)
    (rHead : Schedule.Received ((sc₂ op n d).map (Round.embed parties)) i)
    (rTail : Schedule.Received (Schedule.compose (fun op => sc₂ op n d) (rest.atParam n d)) i) :
    (OuterStepsPPT.oracle query hquery next).encComposedSubView sc₂ Coins₂ cEnc rEnc n d i
        ((cHead, cTail), rHead.append rTail) =
      encProd (encProd encBits encBits) encBits
        ((encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i cHead,
          encEmbeddedReceived parties (sc₂ op n d)
            (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i rHead),
         next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (cTail, rTail)) := by
  change encProd (encProd encBits encBits) encBits
    ((encSlotTuple parties (fun s => ((cEnc op).rep n d s).trans ((cEnc op).enc s)) i cHead,
      encEmbeddedReceived parties (sc₂ op n d)
        (fun s => ((rEnc op).rep n d s).trans ((rEnc op).enc s)) i (rHead.append rTail).split.1),
     next.encComposedSubView sc₂ Coins₂ cEnc rEnc n d i (cTail, (rHead.append rTail).split.2)) = _
  rw [Schedule.Received.split_append]

end OuterStepsPPT

/-! ### Composed protocol family, encodings, and component efficiency -/

/-- Bundle of a `ScheduleFamily`-shaped outer protocol family and compatible subprotocol families
sharing public parameters `Desc` and lower oracle spec `spec₂`. -/
structure CompositionSystem (m : ℕ) where
  /-- Shared public parameter type. -/
  Desc : Type
  /-- Operation index type of the intermediate oracle spec. -/
  Op : Type
  /-- Arity of each intermediate oracle operation. -/
  arity : Op → ℕ
  /-- Query types of the intermediate oracle spec at `(n, d)`. -/
  Query : ℕ → Desc → (op : Op) → Fin (arity op) → Type
  /-- Answer types of the intermediate oracle spec at `(n, d)`. -/
  Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type
  /-- Fixed outer schedule skeleton with `(n, d)`-dependent message types. -/
  sc₁ : ScheduleFamily m Desc Op arity Query Answer
  /-- Outer party input types. -/
  In : ℕ → Desc → Fin m → Type
  /-- Outer party coin types. -/
  Coins₁ : ℕ → Desc → Fin m → Type
  /-- Outer party output types. -/
  Out : ℕ → Desc → Fin m → Type
  /-- Outer protocol at `(n, d)`. -/
  outer : (n : ℕ) → (d : Desc) →
    Protocol m (indexedOracleSpec Op arity Query Answer n d) (sc₁.atParam n d)
      (In n d) (Coins₁ n d) (Out n d)
  /-- Lower-level oracle specification shared by all subprotocols at `(n, d)`. -/
  spec₂ : ℕ → Desc → MultiOracleSpec
  /-- Subprotocol schedule for operation `op` at `(n, d)`. -/
  sc₂ : (op : Op) → (n : ℕ) → (d : Desc) → Schedule (arity op) (spec₂ n d)
  /-- Subprotocol coin types for operation `op` at `(n, d)`. -/
  Coins₂ : (op : Op) → (n : ℕ) → (d : Desc) → Fin (arity op) → Type
  /-- Subprotocol for operation `op` at `(n, d)`. -/
  sub : (op : Op) → (n : ℕ) → (d : Desc) →
    Protocol (arity op) (spec₂ n d) (sc₂ op n d) (Query n d op) (Coins₂ op n d) (Answer n d op)

namespace CompositionSystem

variable {m : ℕ} (S : CompositionSystem m)

/-- The outer protocol of `S` as a `ProtocolFamily m`. -/
@[expose, reducible] noncomputable def outerFamily : ProtocolFamily m where
  Desc := S.Desc
  spec := indexedOracleSpec S.Op S.arity S.Query S.Answer
  sc := S.sc₁.atParam
  In := S.In
  Coins := S.Coins₁
  Out := S.Out
  protocol := S.outer

/-- The subprotocol for operation `op` of `S` as a `ProtocolFamily (S.arity op)`. -/
@[expose, reducible] noncomputable def subFamily (op : S.Op) : ProtocolFamily (S.arity op) where
  Desc := S.Desc
  spec := S.spec₂
  sc := S.sc₂ op
  In n d := S.Query n d op
  Coins := S.Coins₂ op
  Out n d := S.Answer n d op
  protocol := S.sub op

/-- The composed protocol `P.compose Sub` of `S` as a `ProtocolFamily m`. -/
@[expose, reducible] noncomputable def composedFamily : ProtocolFamily m where
  Desc := S.Desc
  spec := S.spec₂
  sc n d := Schedule.compose (fun op => S.sc₂ op n d) (S.sc₁.atParam n d)
  In := S.In
  Coins n d := Schedule.ComposedCoins (fun op => S.Coins₂ op n d) (S.Coins₁ n d) (S.sc₁.atParam n d)
  Out := S.Out
  protocol n d := (S.outer n d).compose fun op => S.sub op n d

/-- The ideal intermediate oracle world for `S.outerFamily` given sub-functionalities `f₂`. -/
@[expose, reducible] def idealWorld (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op)) :
    WorldFamily S.outerFamily :=
  fun n d op => f₂ op n d

/-- Machine encodings and step-by-step outer polynomial-time witness for a `CompositionSystem`. -/
structure Encoding (S : CompositionSystem m) : Type 1 where
  /-- Encoding of public parameters. -/
  desc : S.Desc ↪ List Bool
  /-- Encoding of outer party inputs. -/
  input : PartyEncoding S.Desc m S.In
  /-- Encoding of outer party coins. -/
  coins₁ : PartyEncoding S.Desc m S.Coins₁
  /-- Encoding of outer party outputs. -/
  output : PartyEncoding S.Desc m S.Out
  /-- Encoding of intermediate oracle queries. -/
  query : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (fun n d => S.Query n d op)
  /-- Encoding of intermediate oracle answers. -/
  answer : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (fun n d => S.Answer n d op)
  /-- Encoding of subprotocol party coins. -/
  coins₂ : (op : S.Op) → PartyEncoding S.Desc (S.arity op) (S.Coins₂ op)
  /-- Encoding of subprotocol party received transcripts. -/
  received₂ : (op : S.Op) → PartyEncoding S.Desc (S.arity op)
    (fun n d s => (S.sc₂ op n d).Received s)
  /-- Step-by-step polynomial-time witness and message encodings for `S.outer`. -/
  stepsPPT : OuterStepsPPT desc query answer output S.sc₁
    (fun n d i => S.In n d i × S.Coins₁ n d i)
    (fun n d i => encProd ((input.rep n d i).trans (input.enc i))
      ((coins₁.rep n d i).trans (coins₁.enc i)))
    (fun n d => (S.outer n d).steps)

namespace Encoding

variable {S} (E : S.Encoding)

/-- Decomposed encoding for the subprotocol `S.subFamily op`. -/
@[expose, reducible] noncomputable def subProtocolEncoding (op : S.Op) :
    SubProtocolEncoding (S.subFamily op) where
  desc := E.desc
  input := E.query op
  output := E.answer op
  coins := E.coins₂ op
  received := E.received₂ op

/-- `ProtocolFamily.Encoding` for `S.subFamily op`. -/
@[expose, reducible] noncomputable def subEncoding (op : S.Op) : (S.subFamily op).Encoding :=
  (E.subProtocolEncoding op).toEncoding

/-- `ProtocolFamily.Encoding` for `S.outerFamily`. -/
@[expose, reducible] noncomputable def outerEncoding : S.outerFamily.Encoding :=
  (⟨E.desc, E.input, E.output, E.coins₁,
    { Rep := fun _ => List Bool
      enc := fun _ => encBits
      rep := fun n d i => E.stepsPPT.encOuterReceived n d i }⟩ :
    SubProtocolEncoding S.outerFamily).toEncoding

/-- `ProtocolFamily.Encoding` for `S.composedFamily`.

`SubViewWords.coins` stores only the outer party's coins `v.coins.1`, while
`SubViewWords.received` stores the interleaved `(v.coins.2, v.received)` via
`OuterStepsPPT.encComposedSubView` (so nested composition requires encoding transport). -/
@[expose, reducible] noncomputable def composedEncoding : S.composedFamily.Encoding where
  desc := E.desc
  input := E.input
  output := E.output
  view :=
    { Rep := fun _ => SubViewWords
      enc := fun _ => encSubViewWords
      rep := fun n d i =>
        { toFun v := ⟨E.input.enc i (E.input.rep n d i v.input),
            E.coins₁.enc i (E.coins₁.rep n d i v.coins.1),
            E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i
              (v.coins.2, v.received)⟩
          inj' v₁ v₂ h := by
            rcases SubViewWords.mk.inj h with ⟨hi, hc, hr⟩
            have hsub := (E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d
              i).injective hr
            rcases Prod.mk.inj hsub with ⟨hsc, hsr⟩
            exact PartyView.ext ((E.input.rep n d i).injective ((E.input.enc i).injective hi))
              (Prod.ext ((E.coins₁.rep n d i).injective ((E.coins₁.enc i).injective hc)) hsc)
              hsr } }

end Encoding

/-- Uniform strict-PPT efficiency of the honest components of a `CompositionSystem`:
each outer party's coin sampler, each subprotocol's full real joint execution, and each ideal
sub-functionality. -/
structure ComponentsPPT (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op)) : Prop where
  /-- Each outer party's coin sampler is uniform strict PPT. -/
  outerCoins : ∀ i : Fin m, IsPPTOn (encProd encUnary E.desc) encBits fun p =>
    (fun c => E.coins₁.enc i (E.coins₁.rep p.1 p.2 i c)) <$> (S.outer p.1 p.2).sampleCoins i
  /-- Each subprotocol's full real joint execution is uniform strict PPT. -/
  subReal : ∀ op : S.Op, IsPPTOn
    (encParamValue E.desc (fun n d => (E.query op).encAll n d)) (encProd encBits encBits) fun p =>
      (fun r => ((E.subEncoding op).view.encCoalition p.secParam p.desc Finset.univ r.1,
          (E.answer op).encAll p.secParam p.desc r.2)) <$>
        (S.sub op p.secParam p.desc).realJointProg (W₂ p.secParam p.desc) Finset.univ p.val
  /-- Each ideal sub-functionality is uniform strict PPT. -/
  idealFunc : ∀ op : S.Op, IsPPTOn
    (encParamValue E.desc (fun n d => (E.query op).encAll n d)) encBits fun p =>
      (fun ans => (E.answer op).encAll p.secParam p.desc ans) <$>
        f₂ op p.secParam p.desc p.val

/-- Collection of subprotocol simulator families for every operation and sub-coalition of `S`. -/
abbrev SubSimulators (S : CompositionSystem m) : Type :=
  (op : S.Op) → (J : Finset (Fin (S.arity op))) → SimulatorFamily (S.subFamily op) J

/-- A `SubSimulators` collection is uniform strict PPT along `S.sc₁` for outer coalition `I` when
every `(op, J)` occurring at an oracle round of `S.sc₁` has a uniform strict-PPT simulator. -/
@[expose] def SubSimulatorsIsPPT (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : S.SubSimulators) : Prop :=
  ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
    (S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj)).IsPPT
      (E.subEncoding (S.sc₁.nthOp j hj))


end CompositionSystem

end Cslib.Crypto.Protocols.MPC
