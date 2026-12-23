/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.System

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridPPT.WordMachinery
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT certification of `composeRoundEnv` and asymptotic fixed-schedule composition

`CslibFrontier/Crypto/Protocols/MPC/Composition/HybridGame.lean` defines the `j`-th hybrid round
environment `composeRoundEnv` for composing an outer `m`-party protocol `P` with subprotocols `Sub`,
and bounds the composed semi-honest advantage by the outer protocol advantage against
`composeDistinguisher` plus the sum over oracle rounds `j` of the ideal-vs-real round-game
advantage of `composeRoundEnv … j` (`advantage_bind_compose_le_add_sum_roundGame`).

This module certifies `composeRoundEnv` as a uniform strict-PPT `ProtocolFamily` environment
(`CompositionSystem.composeRoundEnvToSubEnv`, `CompositionSystem.isPPT_composeRoundEnvToSubEnv`),
proves the exact distribution equality linking it to `composeRoundEnv` across any subprotocol kernel
`κ` (covering both the real and ideal worlds simultaneously,
`CompositionSystem.eval_composeRoundEnvToSubEnv_eq`), certifies the outer reduction
`CompositionSystem.composeEnvToOuterEnv` (`CompositionSystem.isPPT_composeEnvToOuterEnv`,
`CompositionSystem.eval_composeEnvToOuterEnv_eq`) and composed simulator
`CompositionSystem.composeSimFamily` (`CompositionSystem.isPPT_composeSimFamily`), and derives the
asymptotic semi-honest composition theorem `ProtocolFamily.SemiHonestSecure.compose_fixedSchedule`
for fixed-shape outer schedules (`ScheduleFamily`).

## Scope and relation to Goldreich Theorem 7.5.7

`ProtocolFamily.SemiHonestSecure.compose_fixedSchedule` is a step toward [Goldreich2004], Section
7.5.2.1, Theorem 7.5.7 (pp. 702–703; locator inherited from `Composition.lean`, not re-verified
against the print copy here), not the full theorem (#6045):

* **Fixed schedule shape:** `ScheduleFamily` fixes the outer round skeleton (message sender/receiver
  pairs and oracle operations/party embeddings, hence a constant number of oracle rounds independent
  of the security parameter `n`), while permitting every party input, coin, message, query, answer,
  output, and subprotocol type to depend on `(n, d)`. Polynomially growing sequential batched OT is
  left to future work (#6045).
* **Uniform strict-PPT stand-alone model:** security uses `ProtocolFamily.SemiHonestSecure` (uniform
  strict-PPT two-stage environments choosing inputs after setup) rather than non-uniform PPT
  distinguishers.
* **Explicit component efficiency:** honest execution of the outer protocol (`OuterStepsPPT` and
  PPT coin samplers), the ideal sub-functionalities, and the subprotocols' real executions are
  supplied as explicit uniform strict-PPT hypotheses (`CompositionSystem.ComponentsPPT`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.ParamValue`, `Cslib.Crypto.Protocols.MPC.encParamValue`: dependent
  `(n, d, val)` record and its structural word encoding.
* `Cslib.Crypto.Protocols.MPC.ScheduleFamily`: fixed round skeleton with `(n, d)`-dependent message,
  query, and answer types.
* `Cslib.Crypto.Protocols.MPC.SubViewWords`, `Cslib.Crypto.Protocols.MPC.encSubViewWords`,
  `Cslib.Crypto.Protocols.MPC.SubProtocolEncoding`: decomposed word-level subprotocol view
  encodings supporting arbitrary (possibly oracle-hybrid) subprotocols.
* `Cslib.Crypto.Protocols.MPC.OuterStepsPPT`, `Cslib.Crypto.Protocols.MPC.CompositionSystem`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composedFamily`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.Encoding.composedEncoding`: composed protocol
  family, structural composed-view encoding, and step-by-step polynomial-time outer-protocol
  witness.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeSimFamily`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeEnvToOuterEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.composeRoundEnvToSubEnv`: certified composed
  simulator, outer-protocol reduction environment, and `j`-th subprotocol hybrid environment.

## Main results

* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeSimFamily`: uniform strict-PPT
  certificate for `composeSimFamily`.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeEnvToOuterEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.eval_composeEnvToOuterEnv_eq`: uniform strict-PPT
  certificate and exact distribution equality for the outer-protocol reduction.
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.isPPT_composeRoundEnvToSubEnv`,
  `Cslib.Crypto.Protocols.MPC.CompositionSystem.eval_composeRoundEnvToSubEnv_eq`: uniform strict-PPT
  certificate and exact distribution equality linking `composeRoundEnvToSubEnv` to
  `composeRoundEnv` across every subprotocol kernel (both real and ideal worlds).
* `Cslib.Crypto.Protocols.MPC.CompositionSystem.advantage_compose_le_add_sum_subEnv`,
  `Cslib.Crypto.Protocols.MPC.ProtocolFamily.SemiHonestSecure.compose_fixedSchedule`: concrete
  hybrid advantage bound and asymptotic semi-honest composition theorem for fixed-shape outer
  protocol families.

## References

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Section 7.5.2.1 (Definitions 7.5.5–7.5.6 and Theorem 7.5.7,
  pp. 701–703, locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Probability Cslib.ProbComp Cslib.Crypto
open _root_.Cslib.Crypto.Protocols.MPC.Composition Turing.MultiTapeTM
open scoped NNReal


open Detail

/-- Transport `IsPPTOn` across pointwise-equal output encodings. -/
private theorem isPPTOn_of_enc_eq {α β : Type} {encIn : α ↪ List Bool}
    {encOut₁ encOut₂ : β ↪ List Bool} {f : α → ProbComp β}
    (h : IsPPTOn encIn encOut₁ f) (heq : ∀ b, encOut₁ b = encOut₂ b) :
    IsPPTOn encIn encOut₂ f := by
  cases Function.Embedding.ext heq; exact h

/-- Dependent table encoding with a constant element encoding equals `encPi`. -/
private theorem encDPi_const_eq_encPi {Index α : Type} [Fintype Index] (e : α ↪ List Bool)
    (f : Index → α) :
    encDPi (fun _ : Index => e) f = encPi e f := by
  rw [encDPi_apply, encPi_apply, encPi_apply, encList_eq_encList_bits_map e, List.map_ofFn]
  rfl

/-- Remaining schedule after the `j`-th oracle round (`j < sc.oracleRounds`). -/
@[reducible] private def ScheduleFamily.nthRest {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type} :
    (sc : ScheduleFamily m Desc Op arity Query Answer) →
    (j : ℕ) → j < sc.oracleRounds → ScheduleFamily m Desc Op arity Query Answer
  | .nil, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ rest, j, hj => rest.nthRest j hj
  | .oracle _ _ rest, 0, _ => rest
  | .oracle _ _ rest, j + 1, hj => rest.nthRest j (Nat.lt_of_succ_lt_succ hj)

/-- Bundled continuation state, encoding, steps, and `OuterStepsPPT` witness for a suffix. -/
private structure OuterStepsPPT.SuffixSteps {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {Out : ℕ → Desc → Fin m → Type}
    (encDesc : Desc ↪ List Bool)
    (qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op))
    (aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op))
    (outEnc : PartyEncoding Desc m Out)
    (rest : ScheduleFamily m Desc Op arity Query Answer) : Type 1 where
  State : ℕ → Desc → Fin m → Type
  encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool
  steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (rest.atParam n d)
  witness : OuterStepsPPT encDesc qEnc aEnc outEnc rest State encState steps

/-- Continuation witness immediately after the `j`-th oracle round (`j < sc.oracleRounds`). -/
private noncomputable def OuterStepsPPT.nthSuffix {m : ℕ} {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    {encDesc : Desc ↪ List Bool}
    {qEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Query n d op)}
    {aEnc : (op : Op) → PartyEncoding Desc (arity op) (fun n d => Answer n d op)}
    {Out : ℕ → Desc → Fin m → Type} {outEnc : PartyEncoding Desc m Out} :
    {sc : ScheduleFamily m Desc Op arity Query Answer} →
    {State : ℕ → Desc → Fin m → Type} →
    {encState : (n : ℕ) → (d : Desc) → (i : Fin m) → State n d i ↪ List Bool} →
    {steps : (n : ℕ) → (d : Desc) → Steps (State n d) (Out n d) (sc.atParam n d)} →
    OuterStepsPPT encDesc qEnc aEnc outEnc sc State encState steps →
    (j : ℕ) → (hj : j < sc.oracleRounds) →
    OuterStepsPPT.SuffixSteps encDesc qEnc aEnc outEnc (sc.nthRest j hj)
  | .nil, _, _, _, .done _ _, _, hj => absurd hj (Nat.not_lt_zero _)
  | .message _ _ _ _, _, _, _, .message _ _ _ next, j, hj => next.nthSuffix j hj
  | .oracle _ _ _, _, _, _, .oracle _ _ next, 0, _ => ⟨_, _, _, next⟩
  | .oracle _ _ _, _, _, _, .oracle _ _ next, j + 1, hj =>
    next.nthSuffix j (Nat.lt_of_succ_lt_succ hj)

namespace CompositionSystem

variable {m : ℕ} (S : CompositionSystem m)

noncomputable section WordMachinery

/-- Assemble a framed coalition view word `encPi encSubViewWords` from encoded coalition inputs,
encoded coalition outer coins, and composed sub-view words. -/
private def buildViewsWord (I : Finset (Fin m)) (inIWords c₁IWords : List Bool)
    (subViews : (i : I) → List Bool) : List Bool :=
  encPi encSubViewWords fun i : I =>
    ⟨(Decoder.pi (Index := I) Decoder.bits).decode inIWords i,
     (Decoder.pi (Index := I) Decoder.bits).decode c₁IWords i, subViews i⟩

@[local fun_prop]
private theorem buildViewsWord_polyTime {α : Type} {enc : α ↪ List Bool} (I : Finset (Fin m))
    {inW c₁W : α → List Bool} {subW : α → (i : I) → List Bool}
    (hin : ComputableInPolyTime inW enc encBits)
    (hc₁ : ComputableInPolyTime c₁W enc encBits)
    (hsub : ComputableInPolyTime subW enc (encPi (Index := I) encBits)) :
    ComputableInPolyTime (fun a => buildViewsWord I (inW a) (c₁W a) (subW a)) enc encBits :=
  (ComputableInPolyTime.pi fun i => by
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp
      ((Decoder.pi (Index := I) Decoder.bits).computableInPolyTime.comp hin)
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp
      ((Decoder.pi (Index := I) Decoder.bits).computableInPolyTime.comp hc₁)
    have _ := (ComputableInPolyTime.pi_apply encBits i).comp hsub
    polytime).encoding_comp


/-! ### Certified composed simulator and outer-protocol reduction -/

/-- The composed simulator family `composeSim (S.outer n d) (S₁ n d) (fun op J => S₂ op J n d)`
for `S.composedFamily`. -/
@[expose] def composeSimFamily (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators) :
    SimulatorFamily S.composedFamily I :=
  fun n d => composeSim (S.outer n d) (S₁ n d) (fun op J => S₂ op J n d)

private theorem mkExpandSimInput_polyTime {α Desc : Type} {encIn : α ↪ List Bool}
    {encDesc : Desc ↪ List Bool} (I : Finset (Fin m))
    {sec : α → ℕ} {desc : α → Desc} {inI : α → List Bool} {v : α → I → SubViewWords}
    (hsec : ComputableInPolyTime sec encIn encUnary)
    (hdesc : ComputableInPolyTime desc encIn encDesc)
    (hinI : ComputableInPolyTime inI encIn encBits)
    (hv : ComputableInPolyTime v encIn (encPi (Index := I) encSubViewWords)) :
    ComputableInPolyTime
      (fun a => ExpandSimInput.mk (sec a) (desc a)
        (fun i : I => encProd encBits encBits
          ((Decoder.pi (Index := I) Decoder.bits).decode (inI a) i, (v a i).coins))
        (fun i : I => (v a i).received))
      encIn (encExpandSimInput Desc encDesc I) := by
  have hst : ComputableInPolyTime
      (fun a => fun i : I => encProd encBits encBits
        ((Decoder.pi (Index := I) Decoder.bits).decode (inI a) i, (v a i).coins))
      encIn (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ : ComputableInPolyTime
          (fun a => (Decoder.pi (Index := I) Decoder.bits).decode (inI a) i) encIn encBits :=
        (ComputableInPolyTime.pi_apply encBits i).comp
          ((Decoder.pi (Index := I) Decoder.bits).computableInPolyTime.comp hinI)
      have _ : ComputableInPolyTime (fun a => v a i) encIn encSubViewWords :=
        (ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hv
      polytime
  have hrv : ComputableInPolyTime (fun a => fun i : I => (v a i).received)
      encIn (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ : ComputableInPolyTime (fun a => v a i) encIn encSubViewWords :=
        (ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i).comp hv
      polytime
  exact encExpandSimInput_mk_polyTime Desc encDesc I hsec hdesc hst hrv

private theorem subViewCoins_polyTime (I : Finset (Fin m)) :
    ComputableInPolyTime (fun v : I → SubViewWords => fun i : I => (v i).coins)
      (encPi (Index := I) encSubViewWords) (encPi (Index := I) encBits) :=
  ComputableInPolyTime.pi fun i => by
    have _ := ComputableInPolyTime.pi_apply (Index := I) encSubViewWords i
    polytime

/-- Composed simulator family using optional subprotocol simulators `S₂` defined on occurring
`(op, J)` pairs along `S.sc₁`. -/
private def composeSimFamilyOpt (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hSome : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj)).isSome) :
    SimulatorFamily S.composedFamily I :=
  fun n d xI yI => do
    let v₁ ← S₁ n d xI yI
    let sub ← S.expandSimStepsOpt I S₂ n d hSome (S.outer n d).steps
      (fun i => (xI i, (v₁ i).coins)) (fun i => (v₁ i).received)
    return fun i => ⟨xI i, ((v₁ i).coins, (sub i).1), (sub i).2⟩

private theorem composeSimFamilyOpt_some (I : Finset (Fin m))
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators) :
    S.composeSimFamilyOpt I S₁ (fun op J => some (S₂ op J)) (fun _ _ => rfl) =
      S.composeSimFamily I S₁ S₂ := by
  funext n d xI yI
  simp only [composeSimFamilyOpt, composeSimFamily, composeSim, expandSimStepsOpt_some]

private theorem isPPT_composeSimFamilyOpt (E : S.Encoding) (I : Finset (Fin m))
    {S₁ : SimulatorFamily S.outerFamily I}
    {S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J)}
    (hS₁ : S₁.IsPPT E.outerEncoding) (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂) :
    (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome).IsPPT E.composedEncoding := by
  have hS₁C : IsPPTOn (encSimInput E.composedEncoding) (encPi (Index := I) encSubViewWords)
      (fun y => (fun v i => E.outerEncoding.view.rep y.secParam y.desc i.val (v i)) <$>
        S₁ y.secParam y.desc y.inputs y.outputs) :=
    (isPPTOn_of_enc_eq (encOut₂ := encPi (Index := I) encSubViewWords) hS₁ fun v =>
      encDPi_const_eq_encPi encSubViewWords v).preprocess
      (input := encSimInput E.composedEncoding)
      (prepare := fun y : SimInput S.composedFamily I =>
        (⟨y.secParam, y.desc, y.inputs, y.outputs⟩ : SimInput S.outerFamily I))
      (ComputableInPolyTime.of_eq (encIn := encSimInput E.composedEncoding)
        (encOut := encSimInput E.outerEncoding) fun _ => rfl)
  have hSimIn : ComputableInPolyTime
      (fun y : SimInput S.composedFamily I => E.input.encCoalition y.secParam y.desc I y.inputs)
      (encSimInput E.composedEncoding) encBits :=
    encSimInput_inputs_polyTime (I := I) E.composedEncoding ComputableInPolyTime.id'
  have hfst := ComputableInPolyTime.fst (encSimInput (I := I) E.composedEncoding)
    (encPi (Index := I) encSubViewWords)
  have _ := (isPPTOn_expandSimWord I (S.subSimWord E S₂)
    (S.isPPTOn_subSimWord E S₂) E.stepsPPT).preprocess
    (mkExpandSimInput_polyTime I
      (encSimInput_secParam_polyTime (I := I) E.composedEncoding hfst)
      (encSimInput_desc_polyTime (I := I) E.composedEncoding hfst) (hSimIn.comp hfst)
      (ComputableInPolyTime.snd (encSimInput (I := I) E.composedEncoding)
        (encPi (Index := I) encSubViewWords)))
  have _ := (subViewCoins_polyTime I).encoding_comp
  have hmain : IsPPTOn (encSimInput E.composedEncoding) encBits (fun y => do
      let v ← (fun v i => E.outerEncoding.view.rep y.secParam y.desc i.val (v i)) <$>
        S₁ y.secParam y.desc y.inputs y.outputs
      let sub ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT
        ⟨y.secParam, y.desc,
          fun i => encProd encBits encBits
            ((Decoder.pi (Index := I) Decoder.bits).decode
              (E.input.encCoalition y.secParam y.desc I y.inputs) i, (v i).coins),
          fun i => (v i).received⟩
      return buildViewsWord I (E.input.encCoalition y.secParam y.desc I y.inputs)
        (encPi (Index := I) encBits fun i : I => (v i).coins) sub) := by
    realize_ppt
  refine isPPTOn_iff_encoded.mpr (hmain.congr fun y => ?_)
  simp only [composeSimFamilyOpt, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun v₁ => ?_)
  have hin : (fun i : I => (Decoder.pi (Index := I) Decoder.bits).decode
        (E.input.encCoalition y.secParam y.desc I y.inputs) i) =
      fun i : I => E.input.enc i.val (E.input.rep y.secParam y.desc i.val (y.inputs i)) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply,
      (Decoder.pi Decoder.bits).decode_enc]
  have hst : (fun i : I => encProd encBits encBits
      ((Decoder.pi (Index := I) Decoder.bits).decode
        (E.input.encCoalition y.secParam y.desc I y.inputs) i,
       (E.outerEncoding.view.rep y.secParam y.desc i.val (v₁ i)).coins)) =
      fun i : I => encProd ((E.input.rep y.secParam y.desc i.val).trans (E.input.enc i.val))
        ((E.coins₁.rep y.secParam y.desc i.val).trans (E.coins₁.enc i.val))
        (y.inputs i, (v₁ i).coins) := by simp only [hin]; rfl
  have hrv : (fun i : I => (E.outerEncoding.view.rep y.secParam y.desc i.val (v₁ i)).received) =
      fun i : I => E.stepsPPT.encOuterReceived y.secParam y.desc i.val (v₁ i).received := rfl
  rw [hst, hrv, S.eval_expandSimWord_eq E I S₂ E.stepsPPT hS₂ y.secParam y.desc
    (fun i => (y.inputs i, (v₁ i).coins)) (fun i => (v₁ i).received)]
  simp only [pmf_norm, buildViewsWord, hin, (Decoder.pi Decoder.bits).decode_enc]
  refine congrArg (PMF.bind _) (funext fun sub => congrArg PMF.pure ?_)
  simp only [encDPi_const_eq_encPi]
  rfl

/-- **`composeSimFamily` is uniform strict PPT** whenever `S₁` is uniform strict PPT for
`E.outerEncoding` and `S₂` is uniform strict PPT along `S.sc₁`. -/
theorem isPPT_composeSimFamily (E : S.Encoding) (I : Finset (Fin m))
    {S₁ : SimulatorFamily S.outerFamily I} {S₂ : S.SubSimulators}
    (hS₁ : S₁.IsPPT E.outerEncoding) (hS₂ : S.SubSimulatorsIsPPT E I S₂) :
    (S.composeSimFamily I S₁ S₂).IsPPT E.composedEncoding := by
  rw [← S.composeSimFamilyOpt_some I S₁ S₂]
  exact S.isPPT_composeSimFamilyOpt E I hS₁ (S.partialSubSimIsPPT_some E I hS₂)

/-- Saved state carried from `composeEnvToOuterEnv.choose` to `composeEnvToOuterEnv.guess`. -/
private structure OuterSavedState where
  zState : List Bool
  inIWords : List Bool

private dec_structure encOuterSavedState decOuterSavedState : OuterSavedState where
  zState : Decoder.bits, inIWords : Decoder.bits

/-- Build an environment against `S.outerFamily` from a PPT environment `Z` against
`S.composedFamily` and an optional subprotocol simulator collection `S₂`. Missing or non-PPT
entries default to `fun _ => pure []`, so efficiency (`isPPT_composeEnvToOuterEnv`) holds
unconditionally for every `S₂`. For a total `S₂ : S.SubSimulators` satisfying
`S.SubSimulatorsIsPPT E I S₂`, wrapping `S₂` as `fun op J => some (S₂ op J)` matches
`composeDistinguisher` in both the real and ideal outer games (`eval_composeEnvToOuterEnv_eq`). -/
def composeEnvToOuterEnv (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) :
    Environment S.outerFamily setup I where
  choose n d hd := do
    let ch ← Z.choose n d hd
    return ⟨ch.inputs, encOuterSavedState
      ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs)⟩⟩
  guess n d state r := do
    let saved := decOuterSavedState.decode state
    let inI := (Decoder.pi (Index := I) Decoder.bits).decode saved.inIWords
    let coinsI := fun i : I => E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins)
    let stI := fun i : I => encProd encBits encBits (inI i, coinsI i)
    let recvI := fun i : I => E.stepsPPT.encOuterReceived n d i.val (r.1 i).received
    let subWords ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT ⟨n, d, stI, recvI⟩
    let viewsWord := buildViewsWord I saved.inIWords (encPi encBits coinsI) subWords
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, saved.zState, viewsWord, E.output.encAll n d r.2))

/-- **`composeEnvToOuterEnv` is uniform strict PPT** for `E.outerEncoding`. -/
theorem isPPT_composeEnvToOuterEnv (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) :
    (S.composeEnvToOuterEnv E I S₂ Z hZ).IsPPT E.outerEncoding where
  choose := by
    have hch := hZ.choose
    have hrestrict : ComputableInPolyTime
        (fun p : ((i : Fin m) → E.input.Rep i) × List Bool =>
          (p.1, encOuterSavedState
            ⟨p.2, encDPi (fun i : I => E.input.enc i.val) fun i => p.1 i.val⟩))
        (encProd (encDPi E.input.enc) encBits) (encProd (encDPi E.input.enc) encBits) := by
      have _ : ComputableInPolyTime
          (fun p : ((i : Fin m) → E.input.Rep i) × List Bool => fun i : I => p.1 i.val)
          (encProd (encDPi E.input.enc) encBits) (encDPi fun i : I => E.input.enc i.val) :=
        ComputableInPolyTime.dpi fun i =>
          (ComputableInPolyTime.dpi_apply E.input.enc i.val).comp
            (ComputableInPolyTime.fst (encDPi E.input.enc) encBits)
      polytime
    exact (hch.map hrestrict).congr fun ⟨⟨n, d⟩, hd⟩ => by
      simp only [composeEnvToOuterEnv, ProbComp.eval_map, pmf_norm, PartyEncoding.encCoalition,
        Finset.restrict_def]
      rfl
  guess := by
    let Eout := E.outerEncoding
    let vw (y : GuessInput S.outerFamily I) :=
      (Decoder.pi (Index := I) decSubViewWords).decode
        (Eout.view.encCoalition y.secParam y.desc I y.views)
    have hsec := encGuessInput_secParam_polyTime (I := I) Eout .id'
    have hdesc := encGuessInput_desc_polyTime (I := I) Eout .id'
    have hst := encGuessInput_state_polyTime (I := I) Eout .id'
    have _ := encGuessInput_outputs_polyTime (I := I) Eout .id'
    have hdecSt := decOuterSavedState.computableInPolyTime
    have hvw : ComputableInPolyTime vw (encGuessInput Eout) (encPi (Index := I) encSubViewWords) :=
      (Decoder.pi (Index := I) decSubViewWords).computableInPolyTime.comp
        (encGuessInput_views_polyTime Eout .id')
    have _ := (isPPTOn_expandSimWord I (S.subSimWord E S₂)
      (S.isPPTOn_subSimWord E S₂) E.stepsPPT).preprocess
      (mkExpandSimInput_polyTime I hsec hdesc
        (encOuterSavedState_inIWords_polyTime (hdecSt.comp hst)) hvw)
    have _ := ((subViewCoins_polyTime I).comp hvw).encoding_comp
    have _ := isPPTOn_pptBoolExt hZ.guess
    have hmain : IsPPTOn (encGuessInput Eout) encBool (fun y => do
        let sub ← expandSimWord I (S.subSimWord E S₂) E.stepsPPT
          ⟨y.secParam, y.desc,
            fun i => encProd encBits encBits
              ((Decoder.pi (Index := I) Decoder.bits).decode
                (decOuterSavedState.decode y.state).inIWords i, (vw y i).coins),
            fun i => (vw y i).received⟩
        pptBoolExt hZ.guess
          (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
            (y.secParam, y.desc, (decOuterSavedState.decode y.state).zState,
              buildViewsWord I (decOuterSavedState.decode y.state).inIWords
                (encPi (Index := I) encBits fun i : I => (vw y i).coins) sub,
              E.output.encAll y.secParam y.desc y.outputs))) := by realize_ppt
    refine hmain.congr fun y => ?_
    have hdec : vw y = fun j : I =>
        ⟨E.input.enc j.val (E.input.rep y.secParam y.desc j.val (y.views j).input),
         E.coins₁.enc j.val (E.coins₁.rep y.secParam y.desc j.val (y.views j).coins),
         E.stepsPPT.encOuterReceived y.secParam y.desc j.val (y.views j).received⟩ := by
      simp only [vw, Eout, Encoding.outerEncoding, SubProtocolEncoding.toEncoding,
        PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_const_eq_encPi]
      exact (Decoder.pi decSubViewWords).decode_enc _
    simp only [composeEnvToOuterEnv, hdec]

private theorem encGuessInput_composed_eq (E : S.Encoding) (I : Finset (Fin m)) (n : ℕ)
    (d : S.Desc) (state : List Bool) (x : (i : Fin m) → S.In n d i)
    (c₁ : (i : I) → S.Coins₁ n d i.val)
    (sub : (i : I) → Schedule.SubCoins (fun op => S.Coins₂ op n d) (S.sc₁.atParam n d) i.val ×
      (Schedule.compose (fun op => S.sc₂ op n d) (S.sc₁.atParam n d)).Received i.val)
    (out : (i : Fin m) → S.Out n d i) :
    encGuessInput E.composedEncoding
        ⟨n, d, state, fun i => ⟨x i.val, (c₁ i, (sub i).1), (sub i).2⟩, out⟩ =
      encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, state, buildViewsWord I (E.input.encCoalition n d I (I.restrict x))
          (E.coins₁.encCoalition n d I c₁)
          (fun i => E.stepsPPT.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val
            (sub i)),
          E.output.encAll n d out) := by
  simp only [encGuessInput_apply, encGuessInputFields, Encoding.composedEncoding, buildViewsWord,
    decodePi_bits_encCoalition, Finset.restrict_def]
  simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_const_eq_encPi]
  rfl

private theorem eval_composeEnvToOuterEnv_eq_opt (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (setup : ℕ → PMF S.Desc) (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (n : ℕ)
    (μ : (d : S.Desc) → ((i : Fin m) → S.In n d i) →
      PMF (((i : I) → PartyView (S.In n d) (S.Coins₁ n d) (S.sc₁.atParam n d) i) ×
        ((i : Fin m) → S.Out n d i))) :
    ((setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval ((S.composeEnvToOuterEnv E I S₂ Z hZ).choose n d hd)).bind fun ch =>
            (μ d ch.inputs).bind fun r =>
              ProbComp.eval ((S.composeEnvToOuterEnv E I S₂ Z hZ).guess n d ch.state r)
        else PMF.pure false) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (μ d ch.inputs).bind fun r =>
              (ProbComp.eval (S.expandSimStepsOpt I S₂ n d hS₂.isSome (S.outer n d).steps
                (fun i => (ch.inputs i.val, (r.1 i).coins)) (fun i => (r.1 i).received))).bind
                fun sub => ProbComp.eval (Z.guess n d ch.state
                  (fun i => ⟨ch.inputs i.val, ((r.1 i).coins, (sub i).1), (sub i).2⟩, r.2))
        else PMF.pure false := by
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte]
  simp only [composeEnvToOuterEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun r => ?_))
  rw [decOuterSavedState.decode_enc]
  have hin : (Decoder.pi (Index := I) Decoder.bits).decode
        (E.input.encCoalition n d I (I.restrict ch.inputs)) =
      fun i : I => E.input.enc i.val (E.input.rep n d i.val (ch.inputs i.val)) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply,
      (Decoder.pi Decoder.bits).decode_enc, Finset.restrict_def]
  have hst : (fun i : I => encProd encBits encBits
      (E.input.enc i.val (E.input.rep n d i.val (ch.inputs i.val)),
       E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins))) =
      fun i : I => encProd ((E.input.rep n d i.val).trans (E.input.enc i.val))
        ((E.coins₁.rep n d i.val).trans (E.coins₁.enc i.val))
        (ch.inputs i.val, (r.1 i).coins) := rfl
  simp only [hin, hst, pmf_norm,
    S.eval_expandSimWord_eq E I S₂ E.stepsPPT hS₂ n d
      (fun i => (ch.inputs i.val, (r.1 i).coins)) (fun i => (r.1 i).received)]
  refine congrArg (PMF.bind _) (funext fun sub => ?_)
  have hc₁ : E.coins₁.encCoalition n d I (fun i => (r.1 i).coins) =
      encPi encBits fun i : I => E.coins₁.enc i.val (E.coins₁.rep n d i.val (r.1 i).coins) := by
    simp only [PartyEncoding.encCoalition, Function.Embedding.coeFn_mk, encDPi_apply]
  rw [← hc₁, ← S.encGuessInput_composed_eq E I n d ch.state ch.inputs (fun i => (r.1 i).coins)
    sub r.2, eval_pptBoolExt hZ.guess]

/-- **Exact game equality for `composeEnvToOuterEnv`.** Against any outer joint distribution `μ`
(in particular both `(S.outer n d).realJoint` and `idealJoint`), `composeEnvToOuterEnv` on
`fun op J => some (S₂ op J)` plays the exact distribution of `composeDistinguisher` on `Z`. -/
theorem eval_composeEnvToOuterEnv_eq (E : S.Encoding) (I : Finset (Fin m))
    (S₂ : S.SubSimulators) (hS₂ : S.SubSimulatorsIsPPT E I S₂)
    (setup : ℕ → PMF S.Desc) (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (n : ℕ)
    (μ : (d : S.Desc) → ((i : Fin m) → S.In n d i) →
      PMF (((i : I) → PartyView (S.In n d) (S.Coins₁ n d) (S.sc₁.atParam n d) i) ×
        ((i : Fin m) → S.Out n d i))) :
    ((setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval ((S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ).choose
            n d hd)).bind fun ch => (μ d ch.inputs).bind fun r =>
              ProbComp.eval ((S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ).guess
                n d ch.state r)
        else PMF.pure false) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (μ d ch.inputs).bind fun r =>
              ProbComp.eval (composeDistinguisher (S.outer n d) (fun op J => S₂ op J n d) I
                ch.inputs (Z.guess n d ch.state) r)
        else PMF.pure false := by
  rw [S.eval_composeEnvToOuterEnv_eq_opt E I (fun op J => some (S₂ op J))
    (S.partialSubSimIsPPT_some E I hS₂) setup Z hZ n μ]
  simp only [composeDistinguisher, expandSimStepsOpt_some, ProbComp.eval_bind]

/-! ### Certified `j`-th round hybrid environment (`composeRoundEnvToSubEnv`) -/

/-- Wrap saved prefix round words (messages and real earlier subprotocol views) onto the composed
sub-view words produced from round `j` onward. -/
private def wrapPrefixWord {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (I : Finset (Fin m)) :
    (sc : ScheduleFamily m Desc Op arity Query Answer) → (j : ℕ) → j < sc.oracleRounds →
    List Bool → ((i : I) → List Bool) → (i : I) → List Bool
  | .nil, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | .message _ r₀ _ rest, j, hj, pref, tail =>
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode pref
    prependMsgSubViewWord r₀ I dec.1 (wrapPrefixWord I rest j hj dec.2 tail)
  | .oracle _ _ _, 0, _, _, tail => tail
  | .oracle _ parties rest, j + 1, hj, pref, tail =>
    let dec := (Decoder.pair Decoder.bits Decoder.bits).decode pref
    prependSubViewWord parties I dec.1
      (wrapPrefixWord I rest j (Nat.lt_of_succ_lt_succ hj) dec.2 tail)

private theorem wrapPrefixWord_polyTime {Desc Op : Type} {arity : Op → ℕ}
    {Query Answer : ℕ → Desc → (op : Op) → Fin (arity op) → Type}
    (I : Finset (Fin m))
    (sc : ScheduleFamily m Desc Op arity Query Answer) (j : ℕ) (hj : j < sc.oracleRounds) :
    ComputableInPolyTime
      (fun p : List Bool × ((i : I) → List Bool) => wrapPrefixWord I sc j hj p.1 p.2)
      (encProd encBits (encPi encBits)) (encPi encBits) := by
  have _ := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  induction sc generalizing j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | message _ r₀ _ rest ih =>
    have _ := prependMsgSubViewWord_polyTime r₀ I
    have _ := ih j hj
    dsimp only [wrapPrefixWord]
    polytime
  | oracle _ parties rest ih =>
    cases j with
    | zero => exact ComputableInPolyTime.snd encBits (encPi encBits)
    | succ j =>
      have _ := prependSubViewWord_polyTime parties I
      have _ := ih j (Nat.lt_of_succ_lt_succ hj)
      dsimp only [wrapPrefixWord]
      polytime

namespace Detail

/-- Execute `steps` from `st` drawing oracle rounds `< j` from `ν`, oracle round `j` from `κ`,
and oracle rounds `> j` from `μ`. -/
noncomputable def hybridKernelRunAt {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i) :
    PMF (((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i)) :=
  match steps, j with
  | .done output, _ => PMF.pure (fun _ => ((), ()), fun i => output i (st i))
  | .message (sender := s₀) (receiver := r₀) send next, j =>
    (hybridKernelRunAt μ ν κ I next j (fun i => (st i, Round.deliverMessage (send (st s₀)) i))).map
      fun res => (fun i : I => ((res.1 i).1,
        (Round.deliverMessage (spec := spec₂) (sender := s₀) (receiver := r₀)
          (send (st s₀)) i.val, (res.1 i).2)), res.2)
  | .oracle (op := op) (parties := parties) query next, 0 =>
    (κ op (subCoalition parties I) fun s => query s (st (parties s))).bind fun ⟨v_sub, ans⟩ =>
      (kernelRun μ I next (fun i => (st i, Round.deliverOracle parties ans i))).map
        fun ⟨sub_tail, y⟩ =>
          (fun i : I =>
            ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (sub_tail i).1),
              Schedule.Received.append
                (pushScheduleReceivedRestrict parties I (sc₂ op)
                  (fun s => (v_sub s).received) i)
                (sub_tail i).2), y)
  | .oracle (op := op) (parties := parties) query next, j + 1 =>
    (ν op (subCoalition parties I) fun s => query s (st (parties s))).bind fun ⟨v_sub, ans⟩ =>
      (hybridKernelRunAt μ ν κ I next j (fun i => (st i, Round.deliverOracle parties ans i))).map
        fun ⟨sub_tail, y⟩ =>
          (fun i : I =>
            ((pushTupleRestrict parties I (fun s => (v_sub s).coins) i, (sub_tail i).1),
              Schedule.Received.append
                (pushScheduleReceivedRestrict parties I (sc₂ op)
                  (fun s => (v_sub s).received) i)
                (sub_tail i).2), y)

/-- At `j = 0` with `κ = μ`, `hybridKernelRunAt μ ν μ` agrees with `kernelRun μ`. -/
theorem hybridKernelRunAt_zero {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν μ I steps 0 st = kernelRun μ I steps st := by
  induction steps with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, kernelRun, ih]
  | oracle => rfl

/-- Advancing the hybrid index `j + 1` with `κ = μ` shifts one oracle call from `μ` to `ν`. -/
theorem hybridKernelRunAt_succ {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν μ I steps (j + 1) st = hybridKernelRunAt μ ν ν I steps j st := by
  induction steps generalizing j with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, ih]
  | oracle _ _ ih =>
    cases j with
    | zero => simp only [hybridKernelRunAt, hybridKernelRunAt_zero]
    | succ j => simp only [hybridKernelRunAt, ih]

/-- Beyond `sc₁.oracleRounds`, `hybridKernelRunAt μ ν κ` runs all oracle calls with `ν`. -/
theorem hybridKernelRunAt_of_oracleRounds_le {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (μ ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) {j : ℕ} (hj : sc₁.oracleRounds ≤ j)
    (st : (i : Fin m) → State i) :
    hybridKernelRunAt μ ν κ I steps j st = kernelRun ν I steps st := by
  induction steps generalizing j with
  | done => rfl
  | message _ _ ih => simp only [hybridKernelRunAt, kernelRun, ih hj]
  | oracle _ _ ih =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by rw [Schedule.oracleRounds] at hj; omega⟩
    simp only [hybridKernelRunAt, kernelRun, ih (Nat.le_of_succ_le_succ hj)]

/-- Binding `roundEnv` with `roundGame κ` evaluates `D` on `hybridKernelRunAt`. -/
theorem roundEnv_bind_roundGame_eq_hybridKernelRunAt {m : ℕ}
    {spec₁ spec₂ : MultiOracleSpec}
    {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    (W₁ : MultiOracleWorld spec₁)
    (S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J)
    (ν κ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      ((s : Fin (spec₁.arity op)) → spec₁.Query op s) →
      PMF (((s : J) → PartyView (spec₁.Query op) (Coins₂ op) (sc₂ op) s) ×
        ((s : Fin (spec₁.arity op)) → spec₁.Answer op s)))
    (I : Finset (Fin m)) {State Out : Fin m → Type} {sc₁ : Schedule m spec₁}
    (steps : Steps State Out sc₁) (j : ℕ) (st : (i : Fin m) → State i)
    (D : ((i : I) → Schedule.SubCoins Coins₂ sc₁ i.val ×
      Schedule.Received (Schedule.compose sc₂ sc₁) i.val) × ((i : Fin m) → Out i) → ProbComp Bool) :
    (roundEnv W₁ S₂ ν I steps j st D).bind (roundGame κ) =
      (hybridKernelRunAt (fun op J q => ProbComp.eval (idealJoint (W₁ op) J (S₂ op J) q)) ν κ I
        steps j st).bind fun res => ProbComp.eval (D res) := by
  induction steps generalizing j with
  | done => simp only [roundEnv, roundGame, hybridKernelRunAt, Sum.elim_inl, pmf_norm]
  | message _ _ ih => rw [roundEnv, ih, hybridKernelRunAt, PMF.bind_map]; rfl
  | oracle _ _ ih =>
    cases j with
    | zero =>
      simp only [roundEnv, roundGame, Sum.elim_inr, roundDistinguisher, hybridKernelRunAt,
        eval_kernelProg, pmf_norm]
    | succ j =>
      rw [roundEnv, hybridKernelRunAt, PMF.bind_bind, PMF.bind_bind]
      exact congrArg _ (funext fun _ => by rw [ih, PMF.bind_map]; rfl)

end Detail

open Detail

private theorem eval_choosePrefix_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {sc : ScheduleFamily m S.Desc S.Op S.arity S.Query S.Answer}
    {State : ℕ → S.Desc → Fin m → Type}
    {encState : (n : ℕ) → (d : S.Desc) → (i : Fin m) → State n d i ↪ List Bool}
    {steps : (n : ℕ) → (d : S.Desc) → Steps (State n d) (S.Out n d) (sc.atParam n d)}
    (w : OuterStepsPPT E.desc E.query E.answer E.output sc State encState steps)
    (hSub : S.PartialSubSimIsPPT E I sc S₂)
    (j : ℕ) (hj : j < sc.oracleRounds) (n : ℕ) (d : S.Desc)
    (μ κ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (k : ℕ) (hk : k < sc.oracleRounds)
        (q : (s : Fin (S.arity (sc.nthOp k hk))) → S.Query n d (sc.nthOp k hk) s),
      μ (sc.nthOp k hk) (sc.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (sc.nthOp k hk) n d) (sc.nthSubCoalition I k hk)
          ((S₂ (sc.nthOp k hk) (sc.nthSubCoalition I k hk)).get (hSub.isSome k hk) n d) q))
    (st : (i : Fin m) → State n d i)
    (DW : ((i : I) → List Bool) × (Fin m → List Bool) → ProbComp Bool) :
    ((ProbComp.eval (S.choosePrefix E W₂ I w j hj n d st)).bind fun pref =>
      (κ (sc.nthOp j hj) (sc.nthSubCoalition I j hj) pref.query).bind fun r =>
        (ProbComp.eval (kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
            (S.subSimWord E S₂) (w.nthSuffix j hj).witness
            ⟨n, d, deliverOracleStateWord (sc.nthParties j hj) pref.stWords
              ((E.answer (sc.nthOp j hj)).encAll n d r.2)⟩)).bind fun res =>
          ProbComp.eval (DW (wrapPrefixWord I sc j hj pref.prefWord
            (prependSubViewWord (sc.nthParties j hj) I
              ((E.subEncoding (sc.nthOp j hj)).view.encCoalition n d
                (sc.nthSubCoalition I j hj) r.1)
              res.subViews), res.outputs))) =
    (hybridKernelRunAt μ (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) κ I (steps n d) j
      st).bind fun res => ProbComp.eval (DW (fun i =>
        w.encComposedSubView S.sc₂ S.Coins₂ E.coins₂ E.received₂ n d i.val (res.1 i),
        fun i => E.output.enc i (E.output.rep n d i (res.2 i)))) := by
  induction w generalizing j DW with
  | done _ _ => exact absurd hj (Nat.not_lt_zero _)
  | @message s₀ r₀ Msg rest State encState encMsg send _ hsend next ih =>
    simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp, ScheduleFamily.nthParties,
      ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm,
      (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
    refine (ih hSub j hj hμ _ fun p =>
      DW (prependMsgSubViewWord r₀ I (encMsg n d (send n d (st s₀))) p.1, p.2)).trans ?_
    exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
      (Prod.ext (funext fun i => (prependMsgSubViewWord_eq (encMsg n d) I (send n d (st s₀)) _
        i).trans (OuterStepsPPT.encComposedSubView_message ..).symm) rfl))
  | @oracle op parties rest State encState query _ hquery next ih =>
    cases j with
    | zero =>
      simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp, ScheduleFamily.nthParties,
        ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hker := (congrArg (fun x => ProbComp.eval (kernelSuffixWord I
          (S.idealFuncWord E W₂ f₂ hComp) (S.subSimWord E S₂) next ⟨n, d, x⟩))
          (S.deliverOracleStateWord_eq' E op parties (encState n d) n d st r.2)).trans
        (S.eval_kernelSuffixWord_eq E W₂ f₂ S₂ I hComp next
          (fun k hk => hSub (k + 1) (Nat.succ_lt_succ hk)) n d μ
          (fun k hk => hμ (k + 1) (Nat.succ_lt_succ hk)) _)
      refine (congrArg (PMF.bind · _) hker).trans ?_
      rw [PMF.bind_map]
      exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
        (Prod.ext (S.prependSubViewWord_oracle_eq E op parties I next n d r.1 res.1) rfl))
    | succ j =>
      simp only [choosePrefix, wrapPrefixWord, ScheduleFamily.nthOp,
        ScheduleFamily.nthParties, ScheduleFamily.nthSubCoalition, hybridKernelRunAt, pmf_norm,
        Protocol.eval_realJointProg]
      rw [← realJoint_univ_map_restrict (S.sub op n d) (W₂ n d) (subCoalition parties I)]
      simp only [pmf_norm]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      have hdec (w : List Bool) := (Decoder.pair Decoder.bits Decoder.bits).decode_enc
        ((E.subEncoding op).view.encCoalition n d (subCoalition parties I)
          (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩), w)
      simp only [pmf_norm, hdec]
      refine (ih (fun k hk => hSub (k + 1) (Nat.succ_lt_succ hk)) j (Nat.lt_of_succ_lt_succ hj)
        (fun k hk => hμ (k + 1) (Nat.succ_lt_succ hk)) _
        fun p => DW (prependSubViewWord parties I ((E.subEncoding op).view.encCoalition n d
          (subCoalition parties I) (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩)) p.1, p.2)).trans ?_
      exact congrArg (PMF.bind _) (funext fun res => congrArg (ProbComp.eval ∘ DW)
        (Prod.ext (S.prependSubViewWord_oracle_eq E op parties I next n d
          (fun s => r.1 ⟨s.val, Finset.mem_univ _⟩) res.1) rfl))

/-- Saved state carried from `composeRoundEnvToSubEnv.choose` to `composeRoundEnvToSubEnv.guess`. -/
private structure RoundSavedState where
  zState : List Bool
  inIWords : List Bool
  c₁IWords : List Bool
  stWords : List Bool
  prefWord : List Bool

private dec_structure encRoundSavedState decRoundSavedState : RoundSavedState where
  zState : Decoder.bits, inIWords : Decoder.bits, c₁IWords : Decoder.bits,
  stWords : Decoder.bits, prefWord : Decoder.bits

/-- **Certified `j`-th round hybrid environment** for `S.subFamily (S.sc₁.nthOp j hj)` with
coalition `S.sc₁.nthSubCoalition I j hj` (`j < S.sc₁.oracleRounds`), derived from a PPT
environment `Z` against `S.composedFamily` and an optional subprotocol simulator collection `S₂`.
Missing or non-PPT entries in `S₂` default to `fun _ => pure []`, so efficiency
(`isPPT_composeRoundEnvToSubEnv`) holds unconditionally for every `S₂`. For a total
`S₂ : S.SubSimulators` satisfying `S.SubSimulatorsIsPPT E I S₂` and `j < S.sc₁.oracleRounds`,
wrapping `S₂` as `fun op J => some (S₂ op J)` gives exact distribution equality with
`composeRoundEnv` across any subprotocol kernel (both real and ideal worlds) via
`eval_composeRoundEnvToSubEnv_eq`. -/
def composeRoundEnvToSubEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    Environment (S.subFamily (S.sc₁.nthOp j hj)) setup (S.sc₁.nthSubCoalition I j hj) where
  choose n d hd := do
    let ch ← Z.choose n d hd
    let c₁ ← OracleComp.pi (S.outer n d).sampleCoins
    let pref ← S.choosePrefix E W₂ I E.stepsPPT j hj n d (fun i => (ch.inputs i, c₁ i))
    return ⟨pref.query, encRoundSavedState
      ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs),
       E.coins₁.encCoalition n d I (I.restrict c₁), encPi encBits pref.stWords, pref.prefWord⟩⟩
  guess n d state r := do
    let saved := decRoundSavedState.decode state
    let stWords := deliverOracleStateWord (S.sc₁.nthParties j hj)
      ((Decoder.pi (Index := Fin m) Decoder.bits).decode saved.stWords)
      ((E.answer (S.sc₁.nthOp j hj)).encAll n d r.2)
    let res ← kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp) (S.subSimWord E S₂)
      (E.stepsPPT.nthSuffix j hj).witness ⟨n, d, stWords⟩
    let subViews := wrapPrefixWord I S.sc₁ j hj saved.prefWord
      (prependSubViewWord (S.sc₁.nthParties j hj) I
        ((E.subEncoding (S.sc₁.nthOp j hj)).view.encCoalition n d
          (S.sc₁.nthSubCoalition I j hj) r.1) res.subViews)
    let viewsWord := buildViewsWord I saved.inIWords saved.c₁IWords subViews
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, saved.zState, viewsWord, encPi encBits res.outputs))

private theorem isPPT_composeRoundEnvToSubEnv_choose (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    IsPPTOn (encSupportedDesc (E.subEncoding (S.sc₁.nthOp j hj)) setup)
      (encProd (encDPi (E.query (S.sc₁.nthOp j hj)).enc) encBits)
      (fun p => (fun c =>
        ((fun s => (E.query (S.sc₁.nthOp j hj)).rep p.val.1 p.val.2 s (c.inputs s)), c.state)) <$>
        (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).choose p.val.1 p.val.2
          p.property) := by
  have _ := hZ.choose
  have _ : ComputableInPolyTime
      (fun p : SupportedDesc S.composedFamily setup => p.val)
      (encSupportedDesc E.composedEncoding setup) (encProd encUnary E.desc) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ := isPPTOn_of_enc_eq (IsPPTOn.dpi hComp.outerCoins) (encDPi_const_eq_encPi encBits)
  have _ := isPPTOn_choosePrefixWord I (S.subRealWord E W₂ f₂ hComp)
    (S.isPPTOn_subRealWord E W₂ f₂ hComp) E.stepsPPT j hj
  let pairSt (p : ((i : Fin m) → E.input.Rep i) × (Fin m → List Bool)) (i : Fin m) :=
    encProd encBits encBits (E.input.enc i (p.1 i), p.2 i)
  have _ : ComputableInPolyTime pairSt
      (encProd (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      (encPi (Index := Fin m) encBits) :=
    ComputableInPolyTime.pi fun i => by
      have _ := (ComputableInPolyTime.dpi_apply E.input.enc i).encoding_comp.comp
        (.fst (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      have _ := (ComputableInPolyTime.pi_apply encBits i).comp
        (.snd (encDPi E.input.enc) (encPi (Index := Fin m) encBits))
      polytime
  have _ : ComputableInPolyTime (fun (x : (i : Fin m) → E.input.Rep i) (i : I) =>
      E.input.enc i.val (x i.val)) (encDPi E.input.enc) (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i =>
      (ComputableInPolyTime.dpi_apply E.input.enc i.val).encoding_comp
  have _ : ComputableInPolyTime (fun (c : Fin m → List Bool) (i : I) => c i.val)
      (encPi (Index := Fin m) encBits) (encPi (Index := I) encBits) :=
    ComputableInPolyTime.pi fun i => ComputableInPolyTime.pi_apply encBits i.val
  have hrun : IsPPTOn (encSupportedDesc E.composedEncoding setup) encBits (fun p => do
      let ch ← (fun c => ((fun i => E.input.rep p.val.1 p.val.2 i (c.inputs i)), c.state)) <$>
        Z.choose p.val.1 p.val.2 p.property
      let c₁ ← OracleComp.pi fun i =>
        (fun c => E.coins₁.enc i (E.coins₁.rep p.val.1 p.val.2 i c)) <$>
          (S.outer p.val.1 p.val.2).sampleCoins i
      let pr ← choosePrefixWord I (S.subRealWord E W₂ f₂ hComp) E.stepsPPT j hj
        ⟨p.val.1, p.val.2, pairSt (ch.1, c₁)⟩
      return encProd encBits encBits (pr.queryWord, encRoundSavedState
        ⟨ch.2, encPi (Index := I) encBits (fun i => E.input.enc i.val (ch.1 i.val)),
         encPi (Index := I) encBits (fun i => c₁ i.val),
         encPi (Index := Fin m) encBits pr.stWords, pr.prefWord⟩)) := by realize_ppt
  refine isPPTOn_iff_encoded.mpr (hrun.congr fun ⟨⟨n, d⟩, hd⟩ => ?_)
  simp only [composeRoundEnvToSubEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  rw [ProbComp.eval_pi_map]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun c₁ => ?_)
  have hst : pairSt (fun i => E.input.rep n d i (ch.inputs i),
      fun i => E.coins₁.enc i (E.coins₁.rep n d i (c₁ i))) =
      fun i : Fin m => encProd ((E.input.rep n d i).trans (E.input.enc i))
        ((E.coins₁.rep n d i).trans (E.coins₁.enc i)) (ch.inputs i, c₁ i) := rfl
  rw [hst, S.eval_choosePrefixWord_eq E W₂ f₂ hComp I E.stepsPPT j hj n d]
  simp only [pmf_norm, PartyEncoding.encAll, PartyEncoding.encCoalition,
    Function.Embedding.coeFn_mk, encDPi_apply, Finset.restrict_def]
  rfl

private theorem isPPT_composeRoundEnvToSubEnv_guess (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    IsPPTOn (encGuessInput (E.subEncoding (S.sc₁.nthOp j hj))) encBool
      (fun y => (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).guess
        y.secParam y.desc y.state (y.views, y.outputs)) := by
  let J := S.sc₁.nthSubCoalition I j hj
  let Es := E.subEncoding (S.sc₁.nthOp j hj)
  have _ := encGuessInput_secParam_polyTime (I := J) Es .id'
  have _ := encGuessInput_desc_polyTime (I := J) Es .id'
  have _ := encGuessInput_state_polyTime (I := J) Es .id'
  have _ := encGuessInput_views_polyTime (I := J) Es .id'
  have _ := encGuessInput_outputs_polyTime (I := J) Es .id'
  have _ := decRoundSavedState.computableInPolyTime
  have _ := (Decoder.pi (Index := Fin m) Decoder.bits).computableInPolyTime
  have _ := deliverOracleStateWord_polyTime (S.sc₁.nthParties j hj)
  have _ := wrapPrefixWord_polyTime I S.sc₁ j hj
  have _ := prependSubViewWord_polyTime (S.sc₁.nthParties j hj) I
  have _ := isPPTOn_kernelSuffixWord I (S.idealFuncWord E W₂ f₂ hComp)
    (S.subSimWord E S₂) (S.isPPTOn_idealFuncWord E W₂ f₂ hComp)
    (S.isPPTOn_subSimWord E S₂) (E.stepsPPT.nthSuffix j hj).witness
  have _ := isPPTOn_pptBoolExt hZ.guess
  dsimp only [composeRoundEnvToSubEnv]
  realize_ppt

/-- **`composeRoundEnvToSubEnv` is uniform strict PPT** for `E.subEncoding (S.sc₁.nthOp j hj)`. -/
theorem isPPT_composeRoundEnvToSubEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hComp : S.ComponentsPPT E W₂ f₂)
    {setup : ℕ → PMF S.Desc} (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
    (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).IsPPT
      (E.subEncoding (S.sc₁.nthOp j hj)) where
  choose := S.isPPT_composeRoundEnvToSubEnv_choose E W₂ f₂ S₂ I hComp Z hZ j hj
  guess := S.isPPT_composeRoundEnvToSubEnv_guess E W₂ f₂ S₂ I hComp Z hZ j hj

private theorem eval_composeRoundEnvToSubEnv_eq_hybrid (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (I : Finset (Fin m)) (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (hComp : S.ComponentsPPT E W₂ f₂)
    (setup : ℕ → PMF S.Desc) (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) (n : ℕ)
    (μ κ : (d : S.Desc) → (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s)))
    (hμ : ∀ (d : S.Desc) (k : ℕ) (hk : k < S.sc₁.oracleRounds)
        (q : (s : Fin (S.arity (S.sc₁.nthOp k hk))) → S.Query n d (S.sc₁.nthOp k hk) s),
      μ d (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (S.sc₁.nthOp k hk) n d) (S.sc₁.nthSubCoalition I k hk)
          ((S₂ (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk)).get (hS₂.isSome k hk) n d) q)) :
    ((setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval
            ((S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).choose n d hd)).bind
            fun ch => (κ d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind
              fun r =>
              ProbComp.eval ((S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j hj).guess
                n d ch.state r)
        else PMF.pure false) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (ProbComp.eval (OracleComp.pi (S.outer n d).sampleCoins)).bind fun c₁ =>
              (hybridKernelRunAt (μ d) (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) (κ d)
                I (S.outer n d).steps j (fun i => (ch.inputs i, c₁ i))).bind fun res =>
                ProbComp.eval (Z.guess n d ch.state
                  (fun i : I => ⟨ch.inputs i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))
        else PMF.pure false := by
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte]
  simp only [composeRoundEnvToSubEnv, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ch => congrArg (PMF.bind _) (funext fun c₁ => ?_))
  have hdec (stW : Fin m → List Bool) (prefW : List Bool) := decRoundSavedState.decode_enc
    ⟨ch.state, E.input.encCoalition n d I (I.restrict ch.inputs),
     E.coins₁.encCoalition n d I (I.restrict c₁), encPi encBits stW, prefW⟩
  simp only [hdec, (Decoder.pi Decoder.bits).decode_enc]
  let DW : ((i : I) → List Bool) × (Fin m → List Bool) → ProbComp Bool := fun p =>
    pptBoolExt hZ.guess
      (encProd encUnary (encProd E.desc (encProd encBits (encProd encBits encBits)))
        (n, d, ch.state, buildViewsWord I (E.input.encCoalition n d I (I.restrict ch.inputs))
          (E.coins₁.encCoalition n d I (I.restrict c₁)) p.1, encPi encBits p.2))
  refine (S.eval_choosePrefix_eq E W₂ f₂ S₂ I hComp E.stepsPPT hS₂ j hj n d (μ d) (κ d) (hμ d)
    (fun i => (ch.inputs i, c₁ i)) DW).trans ?_
  refine congrArg (PMF.bind _) (funext fun res => ?_)
  dsimp only [DW]
  rw [← encAll_eq_encPi E.output,
    ← S.encGuessInput_composed_eq E I n d ch.state ch.inputs (I.restrict c₁) res.1 res.2,
    eval_pptBoolExt hZ.guess]
  rfl

/-- **Exact game equality linking `composeRoundEnvToSubEnv` to `composeRoundEnv`.**
For every security parameter `n`, setup law `setup`, and subprotocol kernel family `κ` (covering
both the real execution `(S.sub op n d).realJoint (W₂ n d)` and the ideal joint distribution
`ProbComp.eval (idealJoint (f₂ op n d) J (S₂ op J n d) q)`), the game of
`composeRoundEnvToSubEnv … (fun op J => some (S₂ op J)) … j hj` on `κ` equals
`composeRoundEnv … j` followed by `roundGame (κ d)`. -/
theorem eval_composeRoundEnvToSubEnv_eq (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (S₂ : S.SubSimulators) (I : Finset (Fin m))
    (hS₂ : S.SubSimulatorsIsPPT E I S₂) (hComp : S.ComponentsPPT E W₂ f₂)
    (setup : ℕ → PMF S.Desc) (Z : Environment S.composedFamily setup I)
    (hZ : Z.IsPPT E.composedEncoding) (j : ℕ) (hj : j < S.sc₁.oracleRounds) (n : ℕ)
    (κ : (d : S.Desc) → (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      ((s : Fin (S.arity op)) → S.Query n d op s) →
      PMF (((s : J) → PartyView (S.Query n d op) (S.Coins₂ op n d) (S.sc₂ op n d) s) ×
        ((s : Fin (S.arity op)) → S.Answer n d op s))) :
    ((setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval
            ((S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j
              hj).choose n d hd)).bind
            fun ch => (κ d (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) ch.inputs).bind
              fun r =>
              ProbComp.eval ((S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I
                hComp Z hZ j hj).guess n d ch.state r)
        else PMF.pure false) =
      (setup n).bind fun d => open scoped Classical in
        if hd : d ∈ (setup n).support then
          (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
            (composeRoundEnv (S.outer n d) (S.idealWorld f₂ n d) (W₂ n d) (fun op => S.sub op n d)
              (fun op J => S₂ op J n d) I ch.inputs (Z.guess n d ch.state) j).bind
              (roundGame (κ d))
        else PMF.pure false := by
  refine (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ (fun op J => some (S₂ op J)) I
    (S.partialSubSimIsPPT_some E I hS₂) hComp setup Z hZ j hj n
    (fun d op J q => ProbComp.eval (idealJoint (f₂ op n d) J (S₂ op J n d) q)) κ
    (fun _ _ _ _ => rfl)).trans ?_
  refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
  simp only [hd, ↓reduceDIte]
  refine congrArg (PMF.bind _) (funext fun ch => ?_)
  simp only [composeRoundEnv, PMF.bind_bind]
  exact congrArg (PMF.bind _) (funext fun c₁ =>
    (roundEnv_bind_roundGame_eq_hybridKernelRunAt (S.idealWorld f₂ n d) (fun op J => S₂ op J n d)
      (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q) (κ d) I (S.outer n d).steps j
      (fun i => (ch.inputs i, c₁ i)) _).symm)

end WordMachinery

open Detail

/-! ### Asymptotic semi-honest composition theorem -/

private theorem advantage_compose_opt (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (S₁ : SimulatorFamily S.outerFamily I)
    (S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J))
    (hS₂ : S.PartialSubSimIsPPT E I S.sc₁ S₂)
    (Z : Environment S.composedFamily setup I) (hZ : Z.IsPPT E.composedEncoding) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
      (S.composedFamily.idealGame f setup I (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome) Z n) ≤
    Game.advantage (S.outerFamily.realGame (S.idealWorld f₂) setup I
        (S.composeEnvToOuterEnv E I S₂ Z hZ) n)
      (S.outerFamily.idealGame f setup I S₁ (S.composeEnvToOuterEnv E I S₂ Z hZ) n) +
    ∑ j : Fin S.sc₁.oracleRounds,
      Game.advantage
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          ((S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt)).get
            (hS₂.isSome j.val j.isLt))
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n) := by
  let μ_ideal (d : S.Desc) (op : S.Op) (J : Finset (Fin (S.arity op))) q :=
    match S₂ op J with
    | some sim => ProbComp.eval (idealJoint (f₂ op n d) J (sim n d) q)
    | none => (S.sub op n d).realJoint (W₂ n d) J q
  have hμ (d : S.Desc) (k : ℕ) (hk : k < S.sc₁.oracleRounds) q :
      μ_ideal d (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk) q =
        ProbComp.eval (idealJoint (f₂ (S.sc₁.nthOp k hk) n d) (S.sc₁.nthSubCoalition I k hk)
          ((S₂ (S.sc₁.nthOp k hk) (S.sc₁.nthSubCoalition I k hk)).get (hS₂.isSome k hk) n d)
          q) := by
    rcases hS₂ k hk with ⟨sim, hsim, _⟩
    rw [Option.get_of_eq_some _ hsim]
    simp only [μ_ideal, hsim]
  let hyb (j : ℕ) : Game := (setup n).bind fun d => open scoped Classical in
    if hd : d ∈ (setup n).support then
      (ProbComp.eval (Z.choose n d hd)).bind fun ch =>
        (ProbComp.eval (OracleComp.pi (S.outer n d).sampleCoins)).bind fun c₁ =>
          (hybridKernelRunAt (μ_ideal d) (fun op J q => (S.sub op n d).realJoint (W₂ n d) J q)
            (μ_ideal d) I (S.outer n d).steps j (fun i => (ch.inputs i, c₁ i))).bind fun res =>
            ProbComp.eval (Z.guess n d ch.state
              (fun i : I => ⟨ch.inputs i.val, (c₁ i.val, (res.1 i).1), (res.1 i).2⟩, res.2))
    else PMF.pure false
  have h0 : hyb 0 = S.outerFamily.realGame (S.idealWorld f₂) setup I
      (S.composeEnvToOuterEnv E I S₂ Z hZ) n := by
    simp only [ProtocolFamily.realGame]
    rw [S.eval_composeEnvToOuterEnv_eq_opt E I S₂ hS₂ setup Z hZ n]
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    simp only [hybridKernelRunAt_zero, Protocol.realJoint, Protocol.evalWith_eq,
      Protocol.outputOfView, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun c₁ => by
      rw [← S.evalWith_bind_expandSimStepsOpt_eq_kernelRun (S.idealWorld f₂ n d) S₂ I hS₂.isSome
        (μ_ideal d) (hμ d) (S.outer n d).steps (fun i => (ch.inputs i, c₁ i))]
      simp only [pmf_norm, Finset.restrict_def, Prod.map_apply, id_eq])
  have hN : hyb S.sc₁.oracleRounds = S.composedFamily.realGame W₂ setup I Z n := by
    simp only [ProtocolFamily.realGame]
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte]
    refine congrArg (PMF.bind _) (funext fun ch => ?_)
    simp only [composedFamily, Protocol.realJoint_compose_eq_kernelRun, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun c₁ => by
      rw [hybridKernelRunAt_of_oracleRounds_le _ _ _ _ _ (S.sc₁.oracleRounds_atParam n d).le])
  have hideal : S.composedFamily.idealGame f setup I
        (S.composeSimFamilyOpt I S₁ S₂ hS₂.isSome) Z n =
      S.outerFamily.idealGame f setup I S₁ (S.composeEnvToOuterEnv E I S₂ Z hZ) n := by
    simp only [ProtocolFamily.idealGame]
    rw [S.eval_composeEnvToOuterEnv_eq_opt E I S₂ hS₂ setup Z hZ n
      (fun d x => ProbComp.eval (idealJoint (f n d) I (S₁ n d) x))]
    refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
    simp only [hd, ↓reduceDIte]
    exact congrArg (PMF.bind _) (funext fun ch => by
      simp only [composeSimFamilyOpt, idealJoint, pmf_norm, Finset.restrict_def])
  rw [hideal, ← hN, add_comm]
  game_trans [hyb 0]
  · hybrid_step
  · exact le_of_eq (congrArg (Game.advantage · _) h0)
  · refine add_le_add (Finset.sum_le_sum fun j _ => le_of_eq ?_) le_rfl
    rw [Game.advantage_comm]
    simp only [ProtocolFamily.idealGame, ProtocolFamily.realGame]
    congr 1
    · refine Eq.trans ?_
        (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ S₂ I hS₂ hComp setup Z hZ j.val j.isLt
          n μ_ideal (fun d op J q => (S.sub op n d).realJoint (W₂ n d) J q) hμ).symm
      refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
      simp only [hd, ↓reduceDIte]
      exact congrArg (PMF.bind _) (funext fun ch =>
        congrArg (PMF.bind _) (funext fun c₁ => by rw [hybridKernelRunAt_succ]))
    · refine (S.eval_composeRoundEnvToSubEnv_eq_hybrid E W₂ f₂ S₂ I hS₂ hComp setup Z hZ j.val
        j.isLt n μ_ideal μ_ideal hμ).symm.trans ?_
      refine PMF.bind_congr_on_support (setup n) _ _ fun d hd => ?_
      simp only [hd, ↓reduceDIte]
      exact congrArg (PMF.bind _) (funext fun ch => by rw [hμ d j.val j.isLt ch.inputs])

/-- **Concrete per-security-parameter hybrid bound** for `S.composedFamily`: the advantage of `Z`
between the real and ideal composed games at security parameter `n` is bounded by the advantage of
`composeEnvToOuterEnv` on `S.outerFamily` plus the sum over oracle rounds `j` of the advantage of
`composeRoundEnvToSubEnv … j` on `S.subFamily (S.sc₁.nthOp j hj)`. -/
theorem advantage_compose_le_add_sum_subEnv (E : S.Encoding)
    (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (S₁ : SimulatorFamily S.outerFamily I) (S₂ : S.SubSimulators)
    (hS₂ : S.SubSimulatorsIsPPT E I S₂)
    (Z : Environment S.composedFamily setup I) (hZ : Z.IsPPT E.composedEncoding) (n : ℕ) :
    Game.advantage (S.composedFamily.realGame W₂ setup I Z n)
      (S.composedFamily.idealGame f setup I (S.composeSimFamily I S₁ S₂) Z n) ≤
    Game.advantage (S.outerFamily.realGame (S.idealWorld f₂) setup I
        (S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ) n)
      (S.outerFamily.idealGame f setup I S₁
        (S.composeEnvToOuterEnv E I (fun op J => some (S₂ op J)) Z hZ) n) +
    ∑ j : Fin S.sc₁.oracleRounds,
      Game.advantage
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j.val
            j.isLt) n)
        ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
          (S.sc₁.nthSubCoalition I j.val j.isLt)
          (S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt))
          (S.composeRoundEnvToSubEnv E W₂ f₂ (fun op J => some (S₂ op J)) I hComp Z hZ j.val
            j.isLt) n) := by
  simpa only [composeSimFamilyOpt_some, Option.get_some] using
    S.advantage_compose_opt E W₂ f f₂ setup I hComp S₁ (fun op J => some (S₂ op J))
      (S.partialSubSimIsPPT_some E I hS₂) Z hZ n

end CompositionSystem

/-- Step toward [Goldreich2004], Section 7.5.2.1, Theorem 7.5.7 (pp. 702–703; locator inherited from
`Composition.lean`, not re-verified against the print copy here), not the full theorem (#6045):
fixes the outer round skeleton (`ScheduleFamily`), uses uniform strict-PPT two-stage environments
(`ProtocolFamily.SemiHonestSecure`), and takes explicit honest-component PPT witnesses
(`CompositionSystem.ComponentsPPT`).

**Asymptotic semi-honest composition theorem for fixed-shape outer schedules.** If `S.outerFamily`
is semi-honest secure in the ideal world of `f₂` realizing `f`, every subprotocol invoked at an
oracle round `j` of `S.sc₁` is semi-honest secure in `W₂` realizing `f₂ (S.sc₁.nthOp j hj)` for its
induced corrupted sub-coalition `S.sc₁.nthSubCoalition I j hj`, and the honest components are
uniform strict PPT, then `S.composedFamily` is semi-honest secure in `W₂` realizing `f` for
`E.composedEncoding`. -/
theorem ProtocolFamily.SemiHonestSecure.compose_fixedSchedule {m : ℕ} (S : CompositionSystem m)
    (E : S.Encoding) (W₂ : (n : ℕ) → (d : S.Desc) → MultiOracleWorld (S.spec₂ n d))
    (f : FunctionalityFamily S.outerFamily)
    (f₂ : (op : S.Op) → FunctionalityFamily (S.subFamily op))
    (setup : ℕ → PMF S.Desc) (I : Finset (Fin m))
    (hComp : S.ComponentsPPT E W₂ f₂)
    (hOuter : S.outerFamily.SemiHonestSecure (S.idealWorld f₂) f setup I E.outerEncoding)
    (hSub : ∀ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      (S.subFamily (S.sc₁.nthOp j hj)).SemiHonestSecure W₂ (f₂ (S.sc₁.nthOp j hj)) setup
        (S.sc₁.nthSubCoalition I j hj) (E.subEncoding (S.sc₁.nthOp j hj))) :
    S.composedFamily.SemiHonestSecure W₂ f setup I E.composedEncoding := by
  obtain ⟨S₁, hS₁, hOuterInd⟩ := hOuter
  let Occ (op : S.Op) (J : Finset (Fin (S.arity op))) : Prop :=
    ∃ (j : ℕ) (hj : j < S.sc₁.oracleRounds),
      S.sc₁.nthOp j hj = op ∧ HEq (S.sc₁.nthSubCoalition I j hj) J
  have hOccSec : ∀ (op : S.Op) (J : Finset (Fin (S.arity op))), Occ op J →
      (S.subFamily op).SemiHonestSecure W₂ (f₂ op) setup J (E.subEncoding op) := by
    rintro op J ⟨j, hj, rfl, hJ⟩
    cases eq_of_heq hJ
    exact hSub j hj
  let S₂ : (op : S.Op) → (J : Finset (Fin (S.arity op))) →
      Option (SimulatorFamily (S.subFamily op) J) :=
    open Classical in
    fun op J => if h : Occ op J then some (Classical.choose (hOccSec op J h)) else none
  have hS₂At (j : ℕ) (hj : j < S.sc₁.oracleRounds) :
      S₂ (S.sc₁.nthOp j hj) (S.sc₁.nthSubCoalition I j hj) =
        some (Classical.choose (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩)) := by
    classical exact dite_eq_left ⟨j, hj, rfl, HEq.rfl⟩
  have hS₂PPT : S.PartialSubSimIsPPT E I S.sc₁ S₂ := fun j hj =>
    ⟨Classical.choose (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩), hS₂At j hj,
      (Classical.choose_spec (hOccSec _ _ ⟨j, hj, rfl, HEq.rfl⟩)).1⟩
  refine ⟨S.composeSimFamilyOpt I S₁ S₂ hS₂PPT.isSome,
    S.isPPT_composeSimFamilyOpt E I hS₁ hS₂PPT, ?_⟩
  intro Z hZ
  have _ := hOuterInd (S.composeEnvToOuterEnv E I S₂ Z hZ)
    (S.isPPT_composeEnvToOuterEnv E I S₂ Z hZ)
  let ε (j : Fin S.sc₁.oracleRounds) (n : ℕ) : ℝ≥0 :=
    Game.advantage
      ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).realGame W₂ setup
        (S.sc₁.nthSubCoalition I j.val j.isLt)
        (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
      ((S.subFamily (S.sc₁.nthOp j.val j.isLt)).idealGame (f₂ (S.sc₁.nthOp j.val j.isLt)) setup
        (S.sc₁.nthSubCoalition I j.val j.isLt)
        ((S₂ (S.sc₁.nthOp j.val j.isLt) (S.sc₁.nthSubCoalition I j.val j.isLt)).get
          (hS₂PPT.isSome j.val j.isLt))
        (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt) n)
  have _ : Negligible fun n => ∑ j : Fin S.sc₁.oracleRounds, ε j n := by
    have h := Negligible.sum (Finset.univ : Finset (Fin S.sc₁.oracleRounds)) (ε := ε)
      fun j _ => by
        dsimp only [ε]
        rw [Option.get_of_eq_some _ (hS₂At j.val j.isLt)]
        exact (Classical.choose_spec (hOccSec _ _ ⟨j.val, j.isLt, rfl, HEq.rfl⟩)).2
          (S.composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt)
          (S.isPPT_composeRoundEnvToSubEnv E W₂ f₂ S₂ I hComp Z hZ j.val j.isLt)
    exact h.congr' (Filter.Eventually.of_forall fun n => Finset.sum_apply n _ _)
  negligible using
    S.advantage_compose_opt E W₂ f f₂ setup I hComp S₁ S₂ hS₂PPT Z hZ

end Cslib.Crypto.Protocols.MPC
