/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Probabilistic.Oracle.RunState
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Port and state-codec generators for typed UC interfaces

Library infrastructure for UC constructions (`WordPort`, `WordCodec`, and `PPTCertificate`; no
cited result). Re-exports the general `dec_enc%`, `dec_structure`, and `dec_inductive` commands
from `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands`, and adds
the `port_equiv%` / `port_equiv` bijective pattern-table generator together with shared UC port,
codec, clamping, and lowered-call certificate helpers.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPort.ofDecoder`, `Cslib.Crypto.Protocols.UC.WordPort.ofEquiv`:
  construct a `WordPort` from total query and reply decoders (optionally transported along
  equivalences), inferring both word injections.
* `Cslib.Crypto.Protocols.UC.WordCodec.ofDecoder`: build a `WordCodec` from a total `Decoder`.
* `Cslib.Crypto.Protocols.UC.clampWord`: clamp a bitstring to `[]` if its length exceeds a bound.

## Declaration commands

* `port_equiv%`, `port_equiv`: construct or declare an `Equiv` from a bijective pattern table.

## Main results

* `Cslib.Crypto.Protocols.UC.WordCodec.computable_normalize_ofDecoder`: polynomial-time state-word
  normalization `enc ∘ decode` for `WordCodec.ofDecoder` (for `PPTCertificate.normalize`).
* `Cslib.Crypto.Protocols.UC.WordPort.isOraclePPTOn_netCall`: uniform strict oracle PPT for a
  lowered `queryNet` call on `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.computable_finset_mem`: polynomial-time membership predicate for
  `Finset` over finite types.
* `Cslib.Crypto.Protocols.UC.WordPort.lowerWith_pure`, `.lowerWith_sample`, `.lowerWith_bind`,
  `.lowerWith_queryPure`, `.lowerWith_forwardParty`: port-parameterized `ProbOracleComp.lowerWith`
  combinators over `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.WordInterface.isOraclePPTOn_lowerWith_pure`,
  `.isOraclePPTOn_lowerWith_sample`, `.isOraclePPTOn_lowerWith_bind`,
  `.isOraclePPTOn_lowerWith_sampleBind`, `.isOraclePPTOn_lowerWith_sampleBool`,
  `.isOraclePPTOn_lowerWith_cond`, `.isOraclePPTOn_lowerWith_ite`,
  `.isOraclePPTOn_lowerWith_optionCases`, `.isOraclePPTOn_lowerWith_optionCases2`,
  `.isOraclePPTOn_lowerWith_foldlM`, `.isOraclePPTOn_lowerWith_foldlM_const`,
  `.isOraclePPTOn_lowerWith_queryBind`, `.isOraclePPTOn_lowerWith_queryIgnore`: general lowered
  combinators over an arbitrary `WordInterface E`.
* `Cslib.Crypto.Protocols.UC.clampWord_clampWord`: clamping an already-clamped word is idempotent.
* `Cslib.Crypto.Protocols.UC.computableInPolyTime_clampWord`: clamping a word to a unary bound is
  computable in polynomial time.
* `Cslib.Crypto.Protocols.UC.WordPort.lowerWith_sampleBind`, `.lowerWith_queryBind`,
  `.lowerWith_queryThen`, `.lowerWith_cond`, `.lowerWith_ite`: additional lowered control and
  query-bind combinators over `WordInterface.net port`.
* `Cslib.Crypto.Protocols.UC.AllOut`, `.allOut_pure`, `.allOut_bind`, `.allOut_ite`:
  postcondition closure over typed `ProbOracleComp` supports.
* `Cslib.Crypto.Protocols.UC.WordPort.exists_decodeReply_length_bound`: uniform polynomial
  length bound on decoded replies for any `WordPort`.
* `Cslib.Crypto.Protocols.UC.WordInterface.eq_of_mem_lowerWith_pure`,
  `.mem_lowerWith_bind_iff`, `.mem_lowerWith_ite`: support characterization for lowered `pure`,
  `bind`, and `ite`.
* `Cslib.Crypto.Protocols.UC.WordInterface.eval_map_fst_runState_eq_eval_run`: closed run
  correspondence for `ProbOracleComp.runState` against a flat-state oracle.
-/

public section

namespace Cslib.Crypto.Protocols.UC
open Turing.MultiTapeTM Cslib.Probability

/-- Construct a `WordPort` from total query and reply decoders, inferring both injections. -/
abbrev WordPort.ofDecoder {Q R : Type} {encQ : Q ↪ List Bool} {encR : R ↪ List Bool}
    (dQ : Decoder encQ) (dR : Decoder encR) : WordPort Q R := ⟨encQ, dQ, encR, dR⟩

/-- Construct a `WordPort` by transporting total decoders along payload equivalences. -/
abbrev WordPort.ofEquiv {Q R Q' R' : Type} {encQ : Q' ↪ List Bool} {encR : R' ↪ List Bool}
    (eQ : Q ≃ Q') (dQ : Decoder encQ) (eR : R ≃ R') (dR : Decoder encR) : WordPort Q R :=
  WordPort.ofDecoder (dQ.mapEquiv eQ) (dR.mapEquiv eR)

/-- Build a `WordCodec` from a total `Decoder`. -/
abbrev WordCodec.ofDecoder {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) : WordCodec α :=
  ⟨enc, D.decode, D.decode_enc⟩

/-- Polynomial-time state-word normalization `enc ∘ decode` for `WordCodec.ofDecoder`. -/
theorem WordCodec.computable_normalize_ofDecoder {n : ℕ} {α : Type} {enc : α ↪ List Bool}
    (D : Decoder enc) :
    ComputableInPolyTime
      (fun x : PPTParam n × List Bool =>
        (WordCodec.ofDecoder D).enc ((WordCodec.ofDecoder D).decode x.2))
      (encProd (encPPTParam n) encBits) encBits :=
  D.computableInPolyTime.encoding_comp.comp (ComputableInPolyTime.snd (encPPTParam n) encBits)

/-- Lowered `queryNet` call on `WordInterface.net port` is uniform strict oracle PPT. -/
@[fun_prop]
theorem WordPort.isOraclePPTOn_netCall {Q R α : Type} (port : WordPort Q R)
    {input : α ↪ List Bool} {q : α → Q} {limit : α → ℕ}
    (hq : ComputableInPolyTime q input port.query)
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn (Operation := Unit) input port.reply
      (fun a => ProbOracleComp.lowerWith (WordInterface.net port) (limit a) (queryNet (q a))) :=
  ((IsOraclePPTOn.query_take () hq.encoding_comp hlimit).map
    port.replyDecoder.computableInPolyTime).congr fun _ _ _ _ => by
      simp only [queryNet, ProbOracleComp.lowerWith, ProbOracleComp.simulate_query,
        WordInterface.lowerQuery, WordInterface.net]

/-- Testing `i ∈ C` on a finite set `C : Finset ι` over a finite type `ι` is polynomial-time. -/
@[fun_prop]
theorem computable_finset_mem {ι γ : Type} [Finite ι] [DecidableEq ι] {encIn : γ ↪ List Bool}
    {encS : Finset ι ↪ List Bool} {encI : ι ↪ List Bool} {C : γ → Finset ι} {i : γ → ι}
    (hC : ComputableInPolyTime C encIn encS) (hi : ComputableInPolyTime i encIn encI) :
    ComputableInPolyTime (fun a => decide (i a ∈ C a)) encIn encBool := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (ComputableInPolyTime.of_finite (fun x : Finset ι × ι => decide (x.2 ∈ x.1))).comp
    (hC.prod hi)

/-- Lifting a deterministic polynomial-time output into a `WordInterface E` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_pure {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn ea eb fun x => ProbOracleComp.lowerWith I (lim x) (pure (f x)) :=
  hf.isOraclePPTOn.congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_pure]

/-- Lifting a uniform strict-PPT `ProbComp` sampler into a `WordInterface E` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_sample {ι α β : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbComp β} (hp : IsPPTOn ea eb p) :
    IsOraclePPTOn ea eb fun x =>
      ProbOracleComp.lowerWith I (lim x) (ProbOracleComp.sample (p x)) :=
  (hp.isOraclePPTOn (Operation := I.Channel)).congr fun _ _ _ _ => by
    rw [ProbOracleComp.lowerWith_sample]

/-- Monadic `bind` under a `WordInterface E` preserves uniform strict oracle PPT with captured
input. -/
theorem WordInterface.isOraclePPTOn_lowerWith_bind {ι α β γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbOracleComp E β} {k : α → β → ProbOracleComp E γ}
    (hp : IsOraclePPTOn ea eb fun x => ProbOracleComp.lowerWith I (lim x) (p x))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith I (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn ea ec fun x => ProbOracleComp.lowerWith I (lim x) (p x >>= k x) :=
  (hp.bind_with hk).congr fun _ _ _ _ => by rw [ProbOracleComp.lowerWith_bind]

/-- Monadic `sample` followed by a lowered continuation under a `WordInterface E` is uniform
strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_sampleBind {ι α β γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {samp : α → ProbComp β} {k : α → β → ProbOracleComp E γ}
    (hs : IsPPTOn ea eb samp)
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith I (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (ProbOracleComp.sample (samp a) >>= k a) :=
  I.isOraclePPTOn_lowerWith_bind (I.isOraclePPTOn_lowerWith_sample hs) hk

/-- Sampling any fair Boolean computation (`samp.eval = PMF.uniformOfFintype Bool`) followed by a
lowered continuation under a `WordInterface E` is uniform strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_sampleBool {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {samp : ProbComp Bool} (hsamp : samp.eval = PMF.uniformOfFintype Bool)
    {k : α → Bool → ProbOracleComp E γ}
    (hk : IsOraclePPTOn (encProd ea encBool) ec fun z =>
      ProbOracleComp.lowerWith I (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (ProbOracleComp.sample samp >>= k a) :=
  I.isOraclePPTOn_lowerWith_sampleBind
    ((isPPTOn_uniform_bool ea).congr fun _ => by rw [ProbComp.eval_uniform, hsamp]) hk

/-- A Boolean-branched lowered program under a `WordInterface E` is uniform strict oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_cond {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {c : α → Bool} {yes no : α → ProbOracleComp E γ}
    (hc : ComputableInPolyTime c ea encBool)
    (hyes : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (yes a))
    (hno : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (no a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (if c a then yes a else no a) :=
  (IsOraclePPTOn.cond hc hyes hno).congr fun _ _ _ _ => by split_ifs <;> simp

/-- A decidable-proposition-branched lowered program under a `WordInterface E` is uniform strict
oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_ite {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {c : α → Prop} [∀ a, Decidable (c a)] {yes no : α → ProbOracleComp E γ}
    (hc : ComputableInPolyTime (fun a => decide (c a)) ea encBool)
    (hyes : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (yes a))
    (hno : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (no a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (if c a then yes a else no a) :=
  (IsOraclePPTOn.ite hc hyes hno).congr fun _ _ _ _ => by split_ifs <;> simp

/-- Branching a lowered `WordInterface E` program on `Option β` encoded via `encSilentOption eb`
preserves uniform strict oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_optionCases {ι α β γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} (eb : β ↪ List Bool) {ec : γ ↪ List Bool}
    {lim : α → ℕ} {o : α → Option β}
    {hs : α → β → ProbOracleComp E γ} {hn : α → ProbOracleComp E γ}
    (ho : ComputableInPolyTime o ea (encSilentOption eb))
    (hys : IsOraclePPTOn (encProd ea eb) ec fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (hs p.1 p.2))
    (hyn : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (hn a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) ((o a).elim (hn a) (hs a)) :=
  (IsOraclePPTOn.optionElim ho hyn hys).of_eq fun a =>
    (ProbOracleComp.lowerWith_option_elim I (lim a) (o a) (hn a) (hs a)).symm

/-- Jointly branching a lowered `WordInterface E` program on two `encSilentOption`-encoded options
preserves uniform strict oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_optionCases2 {ι α β₁ β₂ γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} (eb₁ : β₁ ↪ List Bool)
    (eb₂ : β₂ ↪ List Bool) {ec : γ ↪ List Bool} {lim : α → ℕ}
    {o₁ : α → Option β₁} {o₂ : α → Option β₂}
    {hs : α → β₁ → β₂ → ProbOracleComp E γ} {hn : α → ProbOracleComp E γ}
    (ho₁ : ComputableInPolyTime o₁ ea (encSilentOption eb₁))
    (ho₂ : ComputableInPolyTime o₂ ea (encSilentOption eb₂))
    (hys : IsOraclePPTOn (encProd ea (encProd eb₁ eb₂)) ec fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (hs p.1 p.2.1 p.2.2))
    (hyn : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (hn a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a)
        ((o₁ a).elim (hn a) fun b₁ => (o₂ a).elim (hn a) (hs a b₁)) := by
  have hreas : ComputableInPolyTime (fun q : (α × β₁) × β₂ => (q.1.1, (q.1.2, q.2)))
      (encProd (encProd ea eb₁) eb₂) (encProd ea (encProd eb₁ eb₂)) := by
    realize_ppt
  refine I.isOraclePPTOn_lowerWith_optionCases eb₁ ho₁ ?_ hyn
  exact I.isOraclePPTOn_lowerWith_optionCases eb₂
    (ho₂.comp (ComputableInPolyTime.fst ea eb₁))
    (hys.preprocess hreas) (hyn.preprocess (ComputableInPolyTime.fst ea eb₁))

/-- Left-folding a fixed list of monadic steps over a `WordInterface E` preserves uniform strict
oracle PPT. -/
theorem WordInterface.isOraclePPTOn_lowerWith_foldlM {ι κ α β : Type} {E : κ → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ}
    (xs : List ι) {step : α → β → ι → ProbOracleComp E β}
    (hstep : ∀ j ∈ xs, IsOraclePPTOn (encProd ea eb) eb fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (step p.1 p.2 j)) :
    IsOraclePPTOn (encProd ea eb) eb fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (xs.foldlM (step p.1) p.2) := by
  induction xs with
  | nil =>
    exact (I.isOraclePPTOn_lowerWith_pure (ComputableInPolyTime.snd ea eb)).congr
      fun _ _ _ _ => rfl
  | cons j rest ih =>
    have hj := hstep j List.mem_cons_self
    have hr := ih fun x hx => hstep x (List.mem_cons_of_mem j hx)
    have hre : ComputableInPolyTime (fun z : (α × β) × β => (z.1.1, z.2))
        (encProd (encProd ea eb) eb) (encProd ea eb) := by realize_ppt
    exact (I.isOraclePPTOn_lowerWith_bind hj (hr.preprocess hre)).congr fun _ _ _ _ => rfl

/-- Left-folding a fixed list of monadic steps from a polynomial-time initial state preserves
uniform strict oracle PPT over a `WordInterface E`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_foldlM_const {ι κ α β : Type} {E : κ → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {eb : β ↪ List Bool} {lim : α → ℕ}
    (xs : List ι) {init : α → β} {step : α → β → ι → ProbOracleComp E β}
    (hinit : ComputableInPolyTime init ea eb)
    (hstep : ∀ j ∈ xs, IsOraclePPTOn (encProd ea eb) eb fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (step p.1 p.2 j)) :
    IsOraclePPTOn ea eb fun a =>
      ProbOracleComp.lowerWith I (lim a) (xs.foldlM (step a) (init a)) :=
  (I.isOraclePPTOn_lowerWith_foldlM xs hstep).preprocess (ComputableInPolyTime.id'.prod hinit)

/-- Lifting a deterministic polynomial-time output into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_pure {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {f : α → β} (hf : ComputableInPolyTime f ea eb) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (pure (f x)) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_pure hf

/-- Lifting a uniform strict-PPT `ProbComp` sampler into `WordInterface.net port` via
`ProbOracleComp.lowerWith` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_sample {Q R α β : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {lim : α → ℕ} {p : α → ProbComp β} (hp : IsPPTOn ea eb p) :
    IsOraclePPTOn (Operation := Unit) ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (ProbOracleComp.sample (p x)) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_sample hp

/-- Monadic `bind` under `WordInterface.net port` preserves uniform strict oracle PPT with
captured input. -/
theorem WordPort.lowerWith_bind {Q R α β γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {p : α → ProbOracleComp (netSpec Q R) β}
    {k : α → β → ProbOracleComp (netSpec Q R) γ}
    (hp : IsOraclePPTOn ea eb fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x))
    (hk : IsOraclePPTOn (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x) (p x >>= k x) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_bind hp hk

/-- A lowered `queryNet` call followed by a deterministic polynomial-time output under
`WordInterface.net port` is uniform strict oracle PPT. -/
theorem WordPort.lowerWith_queryPure {Q R α γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → Q} {out : α → γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hout : ComputableInPolyTime out ea ec) :
    IsOraclePPTOn (Operation := Unit) ea ec fun x =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim x)
        (queryNet (q x) >>= fun _ => pure (out x)) :=
  port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim)
    (port.lowerWith_pure (hout.comp (ComputableInPolyTime.fst ea port.reply)))

/-- Forwarding a left-injected party query over `WordPort.sum partyPort backPort`, retaining a
party reply, mapping non-party replies to `.inl none`, and preserving the encoded state is uniform
strict oracle PPT. -/
theorem WordPort.lowerWith_forwardParty {PQ PO BQ BR NQ NR α S : Type}
    (partyPort : WordPort PQ (Option PO)) (backPort : WordPort BQ BR)
    (netPort : WordPort NQ NR)
    {ea : α ↪ List Bool} {es : S ↪ List Bool}
    {lim : α → ℕ} {state : α → S}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hstate : ComputableInPolyTime state ea es) :
    IsOraclePPTOn (Operation := Unit) (encProd ea partyPort.query)
      (encProd (WordPort.sum partyPort netPort).reply es)
      fun x =>
        ProbOracleComp.lowerWith (WordInterface.net (WordPort.sum partyPort backPort)) (lim x.1)
          (queryNet (.inl x.2) >>= fun r =>
            match r with
            | .inl o => pure (.inl o, state x.1)
            | .inr _ => pure (.inl none, state x.1)) := by
  have hq : ComputableInPolyTime (fun x : α × PQ => (.inl x.2 : PQ ⊕ BQ))
      (encProd ea partyPort.query) (WordPort.sum partyPort backPort).query := by
    unfold WordPort.sum
    realize_ppt
  have hOut : ComputableInPolyTime
      (fun z : (α × PQ) × (Option PO ⊕ BR) =>
        (Sum.elim Sum.inl (fun _ => (.inl none : Option PO ⊕ NR)) z.2, state z.1.1))
      (encProd (encProd ea partyPort.query) (WordPort.sum partyPort backPort).reply)
      (encProd (WordPort.sum partyPort netPort).reply es) := by
    unfold WordPort.sum
    realize_ppt
  exact (WordPort.sum partyPort backPort).lowerWith_bind
    ((WordPort.sum partyPort backPort).isOraclePPTOn_netCall hq (by realize_ppt))
    (((WordPort.sum partyPort backPort).lowerWith_pure
      (lim := fun z => lim z.1.1) hOut).congr fun z _ _ _ => by cases z.2 <;> rfl)

/-- A lowered typed query followed by a continuation reading the re-encoded reply word is uniform
strict oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_queryBind {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} {q : α → ι} {k : α → List Bool → ProbOracleComp E γ}
    (hch : ComputableInPolyTime (fun a => I.channel (q a)) ea (encFinite I.Channel))
    (hreq : ComputableInPolyTime (fun a => I.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn (encProd ea encBits) ec fun p =>
      ProbOracleComp.lowerWith I (lim p.1) (k p.1 p.2)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a)
        (ProbOracleComp.query (q a) >>= fun r => k a (I.reply (q a) r)) :=
  (IsOraclePPTOn.bind_with
    (second := fun a w => ProbOracleComp.lowerWith I (lim a) (k a w))
    (I.isOraclePPTOn_lowerWith_query hch hreq hlim) hk).congr
    fun _ _ _ _ => by
      simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_map, PMF.bind_map]
      rfl

/-- A lowered typed query whose reply is ignored, followed by a continuation, is uniform strict
oracle PPT over `I.Channel`. -/
theorem WordInterface.isOraclePPTOn_lowerWith_queryIgnore {ι α γ : Type} {E : ι → Type}
    (I : WordInterface E) {ea : α ↪ List Bool} {ec : γ ↪ List Bool}
    {lim : α → ℕ} (q : α → ι) {k : α → ProbOracleComp E γ}
    (hch : ComputableInPolyTime (fun a => I.channel (q a)) ea (encFinite I.Channel))
    (hreq : ComputableInPolyTime (fun a => I.request (q a)) ea encBits)
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hk : IsOraclePPTOn ea ec fun a => ProbOracleComp.lowerWith I (lim a) (k a)) :
    IsOraclePPTOn ea ec fun a =>
      ProbOracleComp.lowerWith I (lim a) (ProbOracleComp.query (q a) >>= fun _ => k a) :=
  I.isOraclePPTOn_lowerWith_queryBind (q := q) (k := fun a _ => k a) hch hreq hlim
    (hk.preprocess (ComputableInPolyTime.fst ea encBits))

/-- Clamp a bitstring to `[]` if its length exceeds `bound`. -/
@[expose] def clampWord (bound : ℕ) (w : List Bool) : List Bool :=
  if w.length ≤ bound then w else []

/-- Clamping is the identity on words of length at most `bound`. -/
theorem clampWord_of_le {bound : ℕ} {w : List Bool} (h : w.length ≤ bound) :
    clampWord bound w = w := by
  simp only [clampWord, h, ↓reduceIte]

/-- A clamped word has at most `bound` bits. -/
theorem length_clampWord_le (bound : ℕ) (w : List Bool) : (clampWord bound w).length ≤ bound := by
  unfold clampWord
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- Clamping an already-clamped word is idempotent. -/
theorem clampWord_clampWord (bound : ℕ) (w : List Bool) :
    clampWord bound (clampWord bound w) = clampWord bound w :=
  clampWord_of_le (length_clampWord_le bound w)

/-- Clamping a computed word to a computed unary bound is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_clampWord {α : Type} {enc : α ↪ List Bool}
    {bound : α → ℕ} {w : α → List Bool} (hb : ComputableInPolyTime bound enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => clampWord (bound a) (w a)) enc encBits :=
  ComputableInPolyTime.ite_decide ((ComputableInPolyTime.length_bits_comp hw).unary_le' hb) hw
    (.const [])

/-- Monadic `sample` followed by a lowered continuation under `WordInterface.net port` is uniform
strict oracle PPT. -/
theorem WordPort.lowerWith_sampleBind {Q R α β γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {samp : α → ProbComp β} {k : α → β → ProbOracleComp (netSpec Q R) γ}
    (hs : IsPPTOn ea eb samp)
    (hk : IsOraclePPTOn (Operation := Unit) (encProd ea eb) ec fun z =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim z.1) (k z.1 z.2)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a)
        (ProbOracleComp.sample (samp a) >>= k a) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_sampleBind hs hk

/-- A lowered `queryNet` call followed by a reply-dependent continuation under
`WordInterface.net port` is uniform strict oracle PPT when `R` is finite. -/
theorem WordPort.lowerWith_queryBind {Q R α γ : Type} (port : WordPort Q R) [Finite R]
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ} {q : α → Q}
    {k : α → R → ProbOracleComp (netSpec Q R) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hk : ∀ r, IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (k a r)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (queryNet (q a) >>= k a) := by
  have hsecond : IsOraclePPTOn (encProd ea port.reply) ec fun pair =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim pair.1) (k pair.1 pair.2) :=
    IsOraclePPTOn.finite_cases (tagEncoding := port.reply) (tag := Prod.snd)
      (branch := fun r (pair : α × R) =>
        ProbOracleComp.lowerWith (WordInterface.net port) (lim pair.1) (k pair.1 r))
      (by realize_ppt) (fun r => (hk r).preprocess (prepare := Prod.fst) (by realize_ppt))
  exact port.lowerWith_bind (port.isOraclePPTOn_netCall hq hlim) hsecond

/-- A lowered `queryNet` call followed by a continuation ignoring its reply under
`WordInterface.net port` is uniform strict oracle PPT when `R` is finite. -/
theorem WordPort.lowerWith_queryThen {Q R α γ : Type} (port : WordPort Q R) [Finite R]
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ} {q : α → Q}
    {k : α → ProbOracleComp (netSpec Q R) γ}
    (hlim : ComputableInPolyTime lim ea encUnary)
    (hq : ComputableInPolyTime q ea port.query)
    (hk : IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (k a)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a)
        (queryNet (q a) >>= fun _ => k a) :=
  port.lowerWith_queryBind hlim hq fun _ => hk

/-- A Boolean-branched lowered program under `WordInterface.net port` is uniform strict oracle
PPT. -/
theorem WordPort.lowerWith_cond {Q R α γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ} {c : α → Bool}
    {yes no : α → ProbOracleComp (netSpec Q R) γ}
    (hc : ComputableInPolyTime c ea encBool)
    (hyes : IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (yes a))
    (hno : IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (no a)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (if c a then yes a else no a) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_cond hc hyes hno

/-- A decidable-proposition-branched lowered program under `WordInterface.net port` is uniform
strict oracle PPT. -/
theorem WordPort.lowerWith_ite {Q R α γ : Type} (port : WordPort Q R)
    {ea : α ↪ List Bool} {ec : γ ↪ List Bool} {lim : α → ℕ}
    {c : α → Prop} [∀ a, Decidable (c a)]
    {yes no : α → ProbOracleComp (netSpec Q R) γ}
    (hc : ComputableInPolyTime (fun a => decide (c a)) ea encBool)
    (hyes : IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (yes a))
    (hno : IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (no a)) :
    IsOraclePPTOn (Operation := Unit) ea ec fun a =>
      ProbOracleComp.lowerWith (WordInterface.net port) (lim a) (if c a then yes a else no a) :=
  (WordInterface.net port).isOraclePPTOn_lowerWith_ite hc hyes hno

/-- Every possible result of a typed program satisfies `P`, whatever the replies to its calls. -/
@[expose] def AllOut {ι : Type} {spec : ι → Type} {α : Type} (P : α → Prop)
    (prog : ProbOracleComp spec α) : Prop :=
  ∀ y ∈ OracleComp.support prog, P y

/-- `AllOut` holds for `pure a` whenever `P a`. -/
theorem allOut_pure {ι : Type} {spec : ι → Type} {α : Type} {P : α → Prop} {a : α}
    (h : P a) : AllOut P (pure a : ProbOracleComp spec α) := fun y hy => by
  rw [OracleComp.eq_of_mem_supportWith_pure hy]
  exact h

/-- `AllOut` is preserved under `bind` when every continuation satisfies `AllOut`. -/
theorem allOut_bind {ι : Type} {spec : ι → Type} {α β : Type} {P : β → Prop}
    {x : ProbOracleComp spec α} {f : α → ProbOracleComp spec β} (h : ∀ a, AllOut P (f a)) :
    AllOut P (x >>= f) := fun y hy => by
  obtain ⟨a, -, ha⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
  exact h a y ha

/-- `AllOut` distributes across `if c then a else b`. -/
theorem allOut_ite {ι : Type} {spec : ι → Type} {α : Type} {P : α → Prop}
    {c : Prop} [Decidable c] {a b : ProbOracleComp spec α}
    (ha : AllOut P a) (hb : AllOut P b) : AllOut P (if c then a else b) := by
  by_cases h : c
  · simpa [h] using ha
  · simpa [h] using hb

/-- Running a lowered program with `ProbOracleComp.runState` against a flat-state oracle matches
the closed output law of a machine `M` when every lowered query step commutes with `toFlat`. -/
theorem WordInterface.eval_map_fst_runState_eq_eval_run {ι α Flat : Type} {E : ι → Type}
    (I : WordInterface E) (lim : ℕ)
    (oracle : I.Channel × List Bool → Flat → ProbComp (List Bool × Flat))
    (M : Machine OracleSpec.empty E) (toFlat : M.State → Flat) (s0 : M.State)
    (hinit : M.init = pure s0)
    (hstep : ∀ q s,
      ProbOracleComp.runWith (fun cw g => ProbComp.eval (oracle cw g))
          (I.lowerQuery lim q) (toFlat s) =
        (Machine.closeEval ((M.handle q).run s)).map (Prod.map id toFlat))
    (zProg : ProbOracleComp E α) :
    (Prod.fst <$> ProbOracleComp.runState
        (ProbOracleComp.lowerWith I lim zProg) oracle (toFlat s0)).eval =
      (M.run zProg).eval := by
  rw [ProbComp.eval_map]
  change PMF.map Prod.fst ((ProbOracleComp.runState (ProbOracleComp.lowerWith I lim zProg)
      oracle).run (toFlat s0)).eval = (M.run zProg).eval
  rw [ProbOracleComp.eval_runState,
    ProbOracleComp.runWith_lowerWith_eq_map_closeEval_runFrom I lim _ M toFlat hstep zProg s0,
    PMF.map_comp]
  change (Machine.closeEval (M.runFrom zProg s0)).map Prod.fst = (M.run zProg).eval
  rw [Machine.run, Machine.link, hinit, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_map, ProbComp.eval_map, ← Machine.closeEval]

/-- Every `WordPort`'s reply decoder satisfies a uniform polynomial length bound in the truncated
reply-word length `lim`. -/
theorem WordPort.exists_decodeReply_length_bound {Q R : Type} (port : WordPort Q R) :
    ∃ cR dR : ℕ, ∀ (lim : ℕ) (u : List Bool), u.length ≤ lim →
      (port.reply (port.replyDecoder.decode u)).length ≤ cR * (lim + 1) ^ dR := by
  obtain ⟨gR, hgR_poly, hgR⟩ := port.replyDecoder.computableInPolyTime.polyBounded_length
  obtain ⟨cR, dR, hcR⟩ := polynomiallyBounded_iff_le.mp hgR_poly
  exact ⟨cR, dR, fun lim u hu => (hgR u).trans ((hcR u.length).trans
    (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR)))⟩

/-- Any element in the support of a lowered `pure` program equals the pure value. -/
theorem WordInterface.eq_of_mem_lowerWith_pure {ι : Type} {E : ι → Type} {I : WordInterface E}
    {α : Type} {lim : ℕ} {a b : α}
    (h : b ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (pure a))) : b = a := by
  rw [ProbOracleComp.lowerWith_pure] at h
  exact OracleComp.eq_of_mem_supportWith_pure h

/-- Support characterization for `bind` lowered over a `WordInterface`. -/
theorem WordInterface.mem_lowerWith_bind_iff {ι : Type} {E : ι → Type} {I : WordInterface E}
    {α β : Type} {lim : ℕ} {p : ProbOracleComp E α}
    {k : α → ProbOracleComp E β} {b : β} :
    b ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (p >>= k)) ↔
      ∃ a ∈ OracleComp.support (ProbOracleComp.lowerWith I lim p),
        b ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (k a)) := by
  rw [ProbOracleComp.lowerWith_bind]
  exact OracleComp.mem_supportWith_bind_iff

/-- Support characterization for `ite` lowered over a `WordInterface`, retaining the branch
predicate in each disjunct. -/
theorem WordInterface.mem_lowerWith_ite {ι : Type} {E : ι → Type} {I : WordInterface E}
    {α : Type} {lim : ℕ} {P : Prop} [Decidable P]
    {a b : ProbOracleComp E α} {y : α}
    (h : y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim (if P then a else b))) :
    (P ∧ y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim a)) ∨
      (¬ P ∧ y ∈ OracleComp.support (ProbOracleComp.lowerWith I lim b)) := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h
    exact .inl ⟨hp, h⟩
  · rw [ite_eq_right hp] at h
    exact .inr ⟨hp, h⟩

end Cslib.Crypto.Protocols.UC

end

public meta section

namespace Cslib.Crypto.Protocols.UC.PortCodec
open Lean

/-- One bidirectional pattern arm `| lhs <=> rhs` of `port_equiv` / `port_equiv%`. -/
syntax portEquivArm := " | " term " <=> " term
/-- Construct an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivTerm) "port_equiv%" "(" term:26 " ≃ " term ")" portEquivArm+ : term
/-- Macro expander for `port_equiv%`. -/
@[macro portEquivTerm] def expandPortEquivTerm : Macro := fun stx => do
  let `(port_equiv% ($A ≃ $B) $arms:portEquivArm*) := stx | Macro.throwUnsupported
  let mut (lhss, rhss) := ((#[] : Array Term), (#[] : Array Term))
  for arm in arms do
    let `(portEquivArm| | $l <=> $r) := arm | Macro.throwUnsupported
    lhss := lhss.push l; rhss := rhss.push r
  let toAlts ← lhss.zipWithM (fun l r => `(Lean.Parser.Term.matchAltExpr| | $l => $r)) rhss
  let invAlts ← rhss.zipWithM (fun r l => `(Lean.Parser.Term.matchAltExpr| | $r => $l)) lhss
  let leftAlts ← lhss.mapM fun l => `(Lean.Parser.Term.matchAltExpr| | $l => (rfl : ($l : $A) = _))
  let rightAlts ← rhss.mapM fun r => `(Lean.Parser.Term.matchAltExpr| | $r => (rfl : ($r : $B) = _))
  `(({ toFun := fun $toAlts:matchAlt*, invFun := fun $invAlts:matchAlt*,
       left_inv := fun $leftAlts:matchAlt*, right_inv := fun $rightAlts:matchAlt* } : $A ≃ $B))

/-- Declare an `Equiv` from a bijective pattern table `| lhs <=> rhs`. -/
syntax (name := portEquivCmd) declModifiers "port_equiv " ident " : " term:26 " ≃ " term " where"
  portEquivArm+ : command
/-- Macro expander for `port_equiv`. -/
@[macro portEquivCmd] def expandPortEquivCmd : Macro := fun stx => do
  let `($mods:declModifiers port_equiv $name:ident : $A ≃ $B where $arms:portEquivArm*) := stx |
    Macro.throwUnsupported
  `($mods:declModifiers def $name : $A ≃ $B := port_equiv% ($A ≃ $B) $arms:portEquivArm*)

end Cslib.Crypto.Protocols.UC.PortCodec
end
