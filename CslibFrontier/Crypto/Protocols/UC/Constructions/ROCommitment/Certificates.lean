/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.SimStep
import CslibFrontier.Languages.Probabilistic.Oracle.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Certificates for UC Random-Oracle Commitment

Certifies uniform strict PPT for `roCommitSim` and `compSim (roCommitSim saltBits outBits) A`
over admissible adversaries `A` (unconditionally admitting `dummyAdversary`) in the
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).

Framing `simCommit`/`recState` at weight `4` (`simOpen = none`) vs. `2` (`simOpen = some o`) with
unframed `cache` cancels the `2 * (encNat h).length` cache-insertion copy cost on all decoded
states. Because off-invariant `readCommit` echoes arbitrary `simCommit`, `roCommitSim` is not
universally `Machine.IsReplyBounded`, so simulator composition uses
`PPTCertificate.isPPT_comp_of_steady` under `SteadyAdversaryAdmissible`. Protocol-side
strict-PPT certification (`roCommitProtocol.IsPPT` and `froDyadic.IsPPT`) is not certified here
(tracked in #5293); `Computational.EmulatesOn` does not require it.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ROCommitParamsEfficient`: unary-polytime efficiency hypotheses on
  `saltBits` and `outBits`.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_roCommitSim`: uniform strict-PPT certificate for `roCommitSim`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_roCommitSim`: uniform strict-PPT certificate for
  `compSim (roCommitSim saltBits outBits) A` over any `SteadyAdversaryAdmissible` adversary `A`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020].
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime (fst snd const sumElim sumInl sumInr optionSome)
open ROCommitmentInternal (lt_two_pow_dyadic roCommitSim_step_cases)

/-- Uniform strict-PPT length-parameter hypotheses: `saltBits` and `outBits` are unary polytime. -/
structure ROCommitParamsEfficient (saltBits outBits : ℕ → ℕ) : Prop where
  /-- Salt bit-width `saltBits κ` is computable in polynomial time from unary `κ` to unary. -/
  saltBits_poly : ComputableInPolyTime saltBits encUnary encUnary
  /-- Digest bit-width `outBits κ` is computable in polynomial time from unary `κ` to unary. -/
  outBits_poly : ComputableInPolyTime outBits encUnary encUnary

private abbrev CPT := @ComputableInPolyTime

private noncomputable abbrev encP : PPTParam 2 ↪ List Bool := encPPTParam 2

private abbrev encQ := encROCommitQuery

private abbrev encN := encSilentOption encNat

private abbrev encO := encSilentOption encQ

private abbrev encB := encSilentOption encBool

private abbrev encC := encMemoCache encQ encNat

private abbrev idealIf := WordInterface.net fcomIdealNetPort

private abbrev IdProg := ProbOracleComp (netSpec ComIdealNetQ ComIdealNetR)

private abbrev OPPT {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (f : α → FunctionOracleComp Unit β) := IsOraclePPTOn ea eb f

private abbrev low {α : Type} (b : ℕ) (p : IdProg α) : FunctionOracleComp Unit α :=
  ProbOracleComp.lowerWith idealIf b p

private abbrev rlen (r : ROCommitRoutedR) := (roCommitRealNetPort.reply r).length

private abbrev qlen (q : ROCommitRoutedQ) := (roCommitRealNetPort.query q).length

private abbrev mkS := ROCommitSimState.mk

private abbrev ackR : ROCommitRoutedR := .inr (.inl .ack)

section PrivateCerts

variable {α β γ δ : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {ec : γ ↪ List Bool}
  {ed : δ ↪ List Bool}

private theorem eval_dyadicSample_eq_sampleBinaryNat (bits : ℕ → ℕ) (κ : ℕ) :
    (dyadicSample bits κ).eval = (ProbComp.sampleBinaryNat (bits κ)).eval := by
  ext y
  rw [eval_dyadicSample_apply, ProbComp.eval_sampleBinaryNat]
  split_ifs with hy
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨y, hy⟩) rfl fun _ _ h => Fin.ext h,
      PMF.uniformOfFintype_apply]
    simp
  · exact (PMF.map_apply_eq_zero_of_forall_ne _ fun x _ h => by omega).symm

@[local fun_prop] private theorem isPPTOn_dyadicSample {bits : ℕ → ℕ} {f : α → ℕ}
    (hb : CPT bits encUnary encUnary) (hf : CPT f ea encUnary) :
    IsPPTOn ea encNat fun a => dyadicSample bits (f a) :=
  (ComputableInPolyTime.sampleBinaryNat (hb.comp hf)).congr fun a =>
    (eval_dyadicSample_eq_sampleBinaryNat bits (f a)).symm

private theorem oppt_net {lim : α → ℕ} {q : α → ComIdealNetQ} {k : α → ComIdealNetR → IdProg γ}
    (hlim : CPT lim ea encUnary) (hq : CPT q ea fcomIdealNetPort.query)
    (hk : ∀ r, OPPT ea ec fun x => low (lim x) (k x r)) :
    OPPT ea ec fun x => low (lim x) (queryNet (q x) >>= k x) := by
  have : Finite CommitmentOutput := finite_commitmentOutput
  exact fcomIdealNetPort.lowerWith_bind (fcomIdealNetPort.isOraclePPTOn_netCall hq hlim)
    (IsOraclePPTOn.finite_cases (tagEncoding := fcomIdealNetPort.reply) (snd ea _)
      (branch := fun r z => low (lim z.1) (k z.1 r)) fun r => (hk r).preprocess (fst ea _))

private port_equiv simRecEquiv : ROCommitSimRec ≃ Option (Option ℕ) where
  | .waiting <=> none
  | .opened <=> some none
  | .committed h <=> some (some h)

private abbrev encR : ROCommitSimRec ↪ List Bool := simRecEquiv.toEmbedding.trans
  (encSilentOption encN)

private theorem len_encR_waiting : (encR .waiting).length = 0 := rfl

private theorem len_encR_opened : (encR .opened).length = 1 := rfl

private theorem len_encR_committed (h : ℕ) :
    (encR (.committed h)).length = (encNat h).length + 2 := by
  change (true :: true :: encNat h).length = _
  simp only [List.length_cons]

private abbrev NoneRep := (Option ℕ × (ROCommitSimRec × Option Bool)) × List (ROCommitQuery × ℕ)

private abbrev SomeRep :=
  ROCommitQuery × (Option ℕ × (ROCommitSimRec × (Option Bool × List (ROCommitQuery × ℕ))))

private port_equiv simStateEquiv : ROCommitSimState ≃ NoneRep ⊕ SomeRep where
  | ⟨ca, sc, none, rs, ex⟩ <=> .inl ((sc, (rs, ex)), ca)
  | ⟨ca, sc, some o, rs, ex⟩ <=> .inr (o, (sc, (rs, (ex, ca))))

private abbrev encNone : NoneRep ↪ List Bool := encProd (encProd encN (encProd encR encB)) encC

private abbrev encSome : SomeRep ↪ List Bool :=
  encProd encQ (encProd encN (encProd encR (encProd encB encC)))

private abbrev encS : ROCommitSimState ↪ List Bool :=
  simStateEquiv.toEmbedding.trans (encSum encNone encSome)

private abbrev slen (s : ROCommitSimState) := (encS s).length

private def decSimState : Decoder encS :=
  let dR : Decoder encR := (Decoder.option (Decoder.option Decoder.nat)).mapEquiv simRecEquiv
  let dQ : Decoder encQ := Decoder.pair Decoder.bool Decoder.nat
  let dC : Decoder encC := Decoder.list (Decoder.pair dQ Decoder.nat)
  (Decoder.sum (Decoder.pair (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.pair dR (Decoder.option Decoder.bool))) dC)
    (Decoder.pair dQ (Decoder.pair (Decoder.option Decoder.nat)
      (Decoder.pair dR (Decoder.pair (Decoder.option Decoder.bool) dC))))).mapEquiv simStateEquiv

private abbrev simCodec : WordCodec ROCommitSimState := WordCodec.ofDecoder decSimState

private theorem len_simNone {s : ROCommitSimState} (h : s.simOpen = none) :
    slen s = 4 * (encN s.simCommit).length + 4 * (encR s.recState).length +
      2 * (encB s.extracted).length + (encC s.cache).length + 6 := by
  have heq : encS s = false :: encNone ((s.simCommit, (s.recState, s.extracted)), s.cache) := by
    cases s; cases h; rfl
  change (encS s).length = _
  rw [heq]
  enc_len [encNone]

private theorem len_simSome {s : ROCommitSimState} {o : ROCommitQuery} (h : s.simOpen = some o) :
    slen s = 2 * (encQ o).length + 2 * (encN s.simCommit).length + 2 * (encR s.recState).length +
      2 * (encB s.extracted).length + (encC s.cache).length + 5 := by
  have heq : encS s = true :: encSome (o, (s.simCommit, (s.recState, (s.extracted, s.cache)))) := by
    cases s; cases h; rfl
  change (encS s).length = _
  rw [heq]
  enc_len [encSome]

private theorem poly_simField {f : α → ROCommitSimState} {g : ROCommitSimState → β}
    {hL : NoneRep → β} {hR : SomeRep → β} (hf : CPT f ea encS) (h1 : CPT hL encNone eb)
    (h2 : CPT hR encSome eb) (he : ∀ s, g s = Sum.elim hL hR (simStateEquiv s)) :
    CPT (fun x => g (f x)) ea eb :=
  let hrep : CPT simStateEquiv encS (encSum encNone encSome) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  (((sumElim h1 h2).comp hrep).of_enc_eq fun s => congrArg eb (he s)).comp hf

@[local fun_prop] private theorem poly_simCache {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).cache) ea encC :=
  poly_simField hf (snd _ _) (snd _ _).snd'.snd'.snd' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simCommit {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).simCommit) ea encN :=
  poly_simField hf (fst _ _).fst' (snd _ _).fst' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simOpen {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).simOpen) ea encO :=
  poly_simField hf (const none) ((optionSome encQ).comp (fst _ _))
    (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simRec {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).recState) ea encR :=
  poly_simField hf (fst _ _).snd'.fst' (snd _ _).snd'.fst' (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simEx {f : α → ROCommitSimState} (hf : CPT f ea encS) :
    CPT (fun x => (f x).extracted) ea encB :=
  poly_simField hf (fst _ _).snd'.snd' (snd _ _).snd'.snd'.fst'
    (by rintro ⟨_, _, _ | _, _, _⟩ <;> rfl)

@[local fun_prop] private theorem poly_simMk {ca : α → List (ROCommitQuery × ℕ)} {sc : α → Option ℕ}
    {so : α → Option ROCommitQuery} {rs : α → ROCommitSimRec} {ex : α → Option Bool}
    (hca : CPT ca ea encC) (hsc : CPT sc ea encN) (hso : CPT so ea encO) (hrs : CPT rs ea encR)
    (hex : CPT ex ea encB) : CPT (fun x => mkS (ca x) (sc x) (so x) (rs x) (ex x)) ea encS :=
  (show CPT (fun x => match so x with
      | none => (Sum.inl ((sc x, (rs x, ex x)), ca x) : NoneRep ⊕ SomeRep)
      | some o => Sum.inr (o, (sc x, (rs x, (ex x, ca x)))))
      ea (encSum encNone encSome) by realize_ppt).of_enc_eq fun x => by
    dsimp only [encS, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    cases so x <;> rfl

@[local fun_prop] private theorem poly_simRecC {f : α → ℕ} (hf : CPT f ea encNat) :
    CPT (fun x => ROCommitSimRec.committed (f x)) ea encR :=
  (((optionSome encN).comp (optionSome encNat)).of_enc_eq (fun _ => rfl) :
    CPT ROCommitSimRec.committed encNat encR).comp hf

@[local fun_prop] private theorem poly_commitMsg {f : α → Option ℕ} (hf : CPT f ea encN) :
    CPT (fun x => (PlainNetR.commitMsg (f x) : ROCommitNetR)) ea roCommitRawNetPort.reply :=
  (((optionSome _).comp (sumInl encN encO)).of_enc_eq (fun _ => rfl) :
    CPT PlainNetR.commitMsg encN roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem poly_openMsg {f : α → Option ROCommitQuery} (hf : CPT f ea encO) :
    CPT (fun x => (PlainNetR.openMsg (f x) : ROCommitNetR)) ea roCommitRawNetPort.reply :=
  (((optionSome _).comp (sumInr encN encO)).of_enc_eq (fun _ => rfl) :
    CPT PlainNetR.openMsg encO roCommitRawNetPort.reply).comp hf

@[local fun_prop] private theorem poly_findPreimageBit {ca : α → List (ROCommitQuery × ℕ)}
    {h : α → ℕ} (hca : CPT ca ea encC) (hh : CPT h ea encNat) :
    CPT (fun x => findPreimageBit (ca x) (h x)) ea encB := by
  realize_ppt [findPreimageBit]

@[local fun_prop] private theorem oppt_simROEval {ob : ℕ → ℕ} (hout : CPT ob encUnary encUnary)
    {p : α → PPTParam 2} {q : α → ROCommitQuery} {s : α → ROCommitSimState}
    (hp : CPT p ea encP) (hq : CPT q ea encQ) (hs : CPT s ea encS) :
    IsOraclePPTOn (Operation := Unit) ea (encProd encNat encS) fun x =>
      ProbOracleComp.lowerWith idealIf (p x).replyBound
        ((simROEval ob (p x).secParam (q x)).run (s x)) := by
  dsimp only [simROEval, StateT.run]
  simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.lowerWith_pure]
  unfold encP at hp
  realize_ppt

/-! ### Branch-level strict-PPT certificates for `roCommitSim` -/

/-- Simulator execution context `(param, state)` pairing the uniform PPT parameters with the
current simulator state. -/
private structure SimCtx where
  /-- Uniform strict-PPT parameter bundle. -/
  param : PPTParam 2
  /-- Current commitment-simulator state. -/
  state : ROCommitSimState

noncomputable section

private enc_structure encCtx : SimCtx where
  param : encP,
  state : encS

end

attribute [local fun_prop] encCtx_param_polyTime encCtx_state_polyTime encCtx_mk_polyTime

private abbrev encOut := encProd roCommitRealNetPort.reply encS

private abbrev hStep (sb ob : ℕ → ℕ) (C : Finset (Fin 2)) (x : SimCtx) (q : ROCommitRoutedQ) :
    FunctionOracleComp Unit (ROCommitRoutedR × ROCommitSimState) :=
  low x.param.replyBound (((roCommitSim sb ob x.param.secParam C).handle q).run x.state)

attribute [local fun_prop] WordPort.lowerWith_pure

private theorem oppt_simReadCommit {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT encCtx encOut fun x => hStep sb ob C x (.inr (.inl .readCommit)) := by
  have := hp.outBits_poly
  dsimp only [hStep, roCommitSim, StateT.run]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    realize_ppt
  · simp only [h0, ↓reduceIte, low]
    option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_pure]
    refine IsOraclePPTOn.optionElim (by realize_ppt) ?_ (by realize_ppt)
    refine oppt_net (by realize_ppt) (by realize_ppt) fun
      | .inl _ | .inr none => fcomIdealNetPort.lowerWith_pure (by realize_ppt)
      | .inr (some _) => by
        simp only [low, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
          ProbOracleComp.lowerWith_pure]
        realize_ppt

private theorem oppt_simReadOpen {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT encCtx encOut fun x => hStep sb ob C x (.inr (.inl .readOpen)) := by
  have := hp.saltBits_poly
  have := hp.outBits_poly
  dsimp only [hStep, roCommitSim, StateT.run]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    realize_ppt
  · simp only [h0, ↓reduceIte, low]
    option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_pure]
    refine IsOraclePPTOn.optionElim (by realize_ppt) ?_ (by realize_ppt)
    refine oppt_net (by realize_ppt) (by realize_ppt) fun
      | .inl _ | .inr none | .inr (some .receipt) =>
          fcomIdealNetPort.lowerWith_pure (by realize_ppt)
      | .inr (some (.opened b)) => by
        simp only [low, ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_bind,
          ProbOracleComp.lowerWith_sample, ProbOracleComp.lowerWith_pure]
        realize_ppt

private theorem oppt_simDeliverCommit_wait {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) :
    OPPT (encProd encCtx encNat) encOut fun z =>
      hStep sb ob C ⟨z.1.param, { z.1.state with recState := .waiting }⟩
        (.inr (.inl (.deliverCommit z.2))) := by
  have := hp.outBits_poly
  have : Finite CommitmentInput := finite_commitmentInput
  dsimp only [hStep, roCommitSim, StateT.run]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h1, h0, ↓reduceIte, low, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure]
    realize_ppt
  · simp only [h1, h0, ↓reduceIte, low]
    option_match_to_elim
    simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_ite,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
    refine IsOraclePPTOn.optionElim (by realize_ppt) ?_ (by realize_ppt)
    refine oppt_net (by realize_ppt) (by realize_ppt) fun
      | .inl _ | .inr none => fcomIdealNetPort.lowerWith_pure (by realize_ppt)
      | .inr (some _) => by
        simp only [low, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
          ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
        realize_ppt

private theorem oppt_simDeliverCommit {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx encNat) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (.deliverCommit z.2))) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte]
    exact fcomIdealNetPort.lowerWith_pure (by realize_ppt)
  have hrec : CPT (fun z : SimCtx × ℕ => simRecEquiv z.1.state.recState)
      (encProd encCtx encNat) (encSilentOption encN) :=
    (ComputableInPolyTime.of_eq (fun _ => rfl) : CPT simRecEquiv encR _).comp (by realize_ppt)
  exact (IsOraclePPTOn.optionElim
    (onSome := fun z _ => low z.1.param.replyBound (pure (ackR, z.1.state)))
    hrec (oppt_simDeliverCommit_wait hp h1) (by realize_ppt)).of_eq
    fun ⟨⟨_, ⟨_, _, _, rs, _⟩⟩, _⟩ => by
      dsimp only [hStep, roCommitSim, StateT.run, simRecEquiv, Function.comp_apply]
      simp only [h1, ↓reduceIte]
      cases rs <;> rfl

private theorem oppt_simDeliverOpen_h0 {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∉ C) :
    OPPT (encProd (encProd encCtx encQ) encNat) encOut fun w =>
      hStep sb ob C ⟨w.1.1.param, { w.1.1.state with recState := .committed w.2 }⟩
        (.inr (.inl (.deliverOpen w.1.2))) := by
  have := hp.saltBits_poly
  dsimp only [hStep, roCommitSim, StateT.run]
  simp only [h1, h0, ↓reduceIte, low]
  option_match_to_elim
  simp only [ProbOracleComp.lowerWith_option_elim, ProbOracleComp.lowerWith_ite,
    ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
  refine IsOraclePPTOn.optionElim (by realize_ppt) ?_ (by realize_ppt)
  refine oppt_net (by realize_ppt) (by realize_ppt) fun
    | .inl _ | .inr none | .inr (some .receipt) => fcomIdealNetPort.lowerWith_pure (by realize_ppt)
    | .inr (some (.opened b)) => by
      simp only [low, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
        ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure]
      realize_ppt

private theorem oppt_simDeliverOpen_c0 {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) (h0 : (0 : Fin 2) ∈ C) :
    OPPT (encProd (encProd encCtx encQ) encNat) encOut fun w =>
      hStep sb ob C ⟨w.1.1.param, { w.1.1.state with recState := .committed w.2 }⟩
        (.inr (.inl (.deliverOpen w.1.2))) := by
  have := hp.outBits_poly
  have : Finite CommitmentInput := finite_commitmentInput
  dsimp only [hStep, roCommitSim, StateT.run]
  simp only [h1, h0, ↓reduceIte, low, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_ite,
    ProbOracleComp.lowerWith_pure]
  realize_ppt

private theorem oppt_simDeliverOpen {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx encQ) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (.deliverOpen z.2))) := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte]
    exact fcomIdealNetPort.lowerWith_pure (by realize_ppt)
  have hrecH : CPT (fun z : SimCtx × ROCommitQuery =>
      match z.1.state.recState with | .committed h => some h | _ => none)
      (encProd encCtx encQ) encN := by
    have hsim : CPT (fun z : SimCtx × ROCommitQuery => simRecEquiv z.1.state.recState)
        (encProd encCtx encQ) (encSilentOption encN) :=
      (ComputableInPolyTime.of_eq fun _ => rfl : CPT simRecEquiv encR _).comp (by realize_ppt)
    exact (show CPT (fun z : SimCtx × ROCommitQuery =>
        Option.elim (simRecEquiv z.1.state.recState) none id)
        (encProd encCtx encQ) encN by realize_ppt).of_enc_eq fun z => by
      cases z.1.state.recState <;> rfl
  have hComm := if h0 : (0 : Fin 2) ∈ C then oppt_simDeliverOpen_c0 hp h1 h0
    else oppt_simDeliverOpen_h0 hp h1 h0
  exact (IsOraclePPTOn.optionElim
    (onNone := fun z => low z.1.param.replyBound (pure (ackR, z.1.state)))
    (onSome := fun z h => hStep sb ob C ⟨z.1.param, { z.1.state with recState := .committed h }⟩
      (.inr (.inl (.deliverOpen z.2)))) hrecH (by realize_ppt) hComm).of_eq
    fun ⟨⟨_, ⟨_, _, _, rs, _⟩⟩, _⟩ => by
      cases rs with
      | waiting | opened => simp only [hStep, roCommitSim, StateT.run, h1, ↓reduceIte]; rfl
      | committed _ => rfl

private theorem oppt_simROStep {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx roIdealNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr z.2)) := by
  have := hp.outBits_poly
  have hroP : OPPT (encProd encCtx roPartyPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr (.inl z.2))) := by
    dsimp only [hStep, roCommitSim, StateT.run]
    simp only [low, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_bind,
      ProbOracleComp.lowerWith_pure]
    unfold encOut roCommitRealNetPort roCommitFullNetPort roIdealNetPort roPartyPort
      WordPort.sum WordPort.party roQueryPort
    realize_ppt
  have hroB : OPPT (encProd encCtx encQ) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inr (.inr z.2))) := by
    dsimp only [hStep, roCommitSim, StateT.run]
    simp only [low, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure]
    unfold encOut roCommitRealNetPort roCommitFullNetPort roIdealNetPort WordPort.sum roQueryPort
    realize_ppt
  exact (IsOraclePPTOn.sumElimSnd hroP hroB).of_eq fun ⟨_, v⟩ => by cases v <;> rfl

private theorem oppt_roCommitSim_step {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob)
    (C : Finset (Fin 2)) :
    OPPT (encProd encCtx roCommitRealNetPort.query) encOut fun z => hStep sb ob C z.1 z.2 := by
  have hread : OPPT (encProd encCtx encBool) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl (if z.2 then .readOpen else .readCommit))) :=
    (IsOraclePPTOn.cond (snd encCtx encBool)
      ((oppt_simReadOpen hp C).preprocess (fst encCtx encBool))
      ((oppt_simReadCommit hp C).preprocess (fst encCtx encBool))).of_eq
      fun z => by cases z.2 <;> rfl
  have hraw : OPPT (encProd encCtx roCommitRawNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr (.inl z.2)) :=
    ((IsOraclePPTOn.sumElimSnd hread
      (IsOraclePPTOn.sumElimSnd (oppt_simDeliverCommit hp C)
        (oppt_simDeliverOpen hp C))).preprocess
      ((fst encCtx roCommitRawNetPort.query).prod
        ((ComputableInPolyTime.of_eq (fun _ => rfl) : CPT ROCommitNetQ.equivSum
          roCommitRawNetPort.query _).comp (snd encCtx roCommitRawNetPort.query)))).of_eq
      fun ⟨_, q⟩ => by cases q <;> rfl
  have hfull : OPPT (encProd encCtx roCommitFullNetPort.query) encOut fun z =>
      hStep sb ob C z.1 (.inr z.2) :=
    (IsOraclePPTOn.sumElimSnd hraw (oppt_simROStep hp C)).of_eq fun ⟨_, v⟩ => by cases v <;> rfl
  have hinl : OPPT (encProd encCtx fcomPartyPort.query) encOut fun z =>
      low z.1.param.replyBound (pure ((.inl none : ROCommitRoutedR), z.1.state)) := by
    realize_ppt
  exact (IsOraclePPTOn.sumElimSnd hinl hfull).of_eq fun ⟨_, v⟩ => by cases v <;> rfl

private theorem oppt_roCommitSim_handle {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    OPPT (encHandlerCall encP (encFinite Unit) encBits) (encProd encBits encBits) fun x =>
      wordHandle (roCommitSim sb ob) idealIf (WordInterface.net roCommitRealNetPort)
        (fun _ _ => simCodec) x.1 x.2.1 x.2.2 := by
  let eX := encHandlerCall encP (encFinite Unit) encBits
  have hC : CPT (fun x : PPTParam 2 × (Unit × List Bool) × List Bool => x.1.corrupted)
      eX (encFinite (Finset (Fin 2))) := by
    unfold eX encHandlerCall encP; realize_ppt
  have harg : CPT (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
      (SimCtx.mk x.1 (decSimState.decode x.2.2), roCommitRealNetPort.queryDecoder.decode x.2.1.2))
      eX (encProd encCtx roCommitRealNetPort.query) := by
    unfold eX encHandlerCall encP; realize_ppt
  exact ((IsOraclePPTOn.finite_cases hC fun C => (oppt_roCommitSim_step hp C).preprocess harg).map
    ((fst _ _).encoding_comp.prod (snd _ _).encoding_comp)).congr fun _ _ _ _ => rfl

end PrivateCerts

@[local grind =]
private def simRate (sb ob : ℕ → ℕ) (p : PPTParam 2) : ℕ :=
  6 * sb p.secParam + 4 * ob p.secParam + 25

private theorem len_sim_sameOpen {s s' : ROCommitSimState} {dc dr de dca : ℕ}
    (ho : s'.simOpen = s.simOpen)
    (hsc : (encN s'.simCommit).length ≤ (encN s.simCommit).length + dc)
    (hrs : (encR s'.recState).length ≤ (encR s.recState).length + dr)
    (hex : (encB s'.extracted).length ≤ (encB s.extracted).length + de)
    (hca : (encC s'.cache).length ≤ (encC s.cache).length + dca) :
    slen s' ≤ slen s + 4 * dc + 4 * dr + 2 * de + dca := by
  cases h : s.simOpen with
  | none => rw [len_simNone h, len_simNone (ho.trans h)]; omega
  | some _ => rw [len_simSome h, len_simSome (ho.trans h)]; omega

private theorem len_of_lookup {cache : List (ROCommitQuery × ℕ)} {q : ROCommitQuery} {v : ℕ}
    (h : cache.lookup q = some v) : (encNat v).length ≤ (encC cache).length := by
  obtain ⟨l₁, l₂, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  clear h
  induction l₁ with
  | nil =>
    rw [List.nil_append]
    enc_len [encC, encMemoCache]
  | cons hd tl ih =>
    rw [List.cons_append]
    have htl : (encC (tl ++ (q, v) :: l₂)).length ≤ (encC (hd :: (tl ++ (q, v) :: l₂))).length := by
      enc_len [encC, encMemoCache]
    exact ih.trans htl

private theorem simState_growth_newOpen (sb ob : ℕ → ℕ) (p : PPTParam 2) {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {b : Bool} {rv h : ℕ} (hso : s.simOpen = none)
    (hrv : rv < 2 ^ sb p.secParam)
    (hh : s.simCommit = some h ∨ s.simCommit = none ∧ h < 2 ^ ob p.secParam) :
    rlen (.inr (.inl (.openMsg (some (b, rv))))) ≤ slen s + simRate sb ob p ∧
      slen ⟨((b, rv), h) :: s.cache, some h, some (b, rv), s.recState, s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have := length_encNat_le_of_lt_two_pow hrv
  refine ⟨by grind, ?_⟩
  rw [len_simNone hso, len_simSome rfl]
  rcases hh with hsc | ⟨hsc, hlt⟩
  · rw [hsc]
    enc_len [encC, encMemoCache, simRate]
  · have := length_encNat_le_of_lt_two_pow hlt
    rw [hsc]
    enc_len [encC, encMemoCache, simRate]

private theorem simState_growth_delOpenReveal (sb ob : ℕ → ℕ) (p : PPTParam 2)
    {q : ROCommitRoutedQ} {s : ROCommitSimState} {b : Bool} {rv hRec : ℕ} {rs' : ROCommitSimRec}
    (hrec : s.recState = .committed hRec) (hso : s.simOpen = none)
    (hrv : rv < 2 ^ sb p.secParam) (hrs : rs' = .committed hRec ∨ rs' = .opened) :
    rlen ackR ≤ slen s + simRate sb ob p ∧
      slen ⟨((b, rv), hRec) :: s.cache, s.simCommit, some (b, rv), rs', s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have := length_encNat_le_of_lt_two_pow hrv
  have hrsL : (encR rs').length ≤ (encNat hRec).length + 2 := by
    rcases hrs with rfl | rfl <;> simp only [len_encR_committed, len_encR_opened] <;> omega
  refine ⟨by simp only [rlen, ackR, ro_commit_simps]; grind, ?_⟩
  rw [len_simNone hso, len_simSome rfl]
  simp only [hrec, len_encR_committed]
  enc_len [encC, encMemoCache, simRate]

private theorem simState_growth_ro (sb ob : ℕ → ℕ) (p : PPTParam 2) {q : ROCommitRoutedQ}
    {s : ROCommitSimState} {rq : ROCommitQuery} {v : ℕ} {ca' : List (ROCommitQuery × ℕ)}
    {rs' : ROCommitSimRec} {r : ROCommitRoutedR} (hqL : (encNat rq.2).length ≤ qlen q)
    (hm : (v, ca') ∈ (memoize (fun _ => (dyadicSample ob p.secParam).eval) rq s.cache).support)
    (hrs : rs' = s.recState ∨ (∃ hRec, s.recState = .committed hRec) ∧ rs' = .opened)
    (hr : r = .inr (.inl .ack) ∨ r = .inr (.inr (.inl (some v))) ∨ r = .inr (.inr (.inr v))) :
    rlen r ≤ slen s + simRate sb ob p ∧ slen ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩ ≤
        slen s + 4 * qlen q + simRate sb ob p := by
  have hcaLe : (encC s.cache).length ≤ slen s := by
    cases ho : s.simOpen with
    | none => rw [len_simNone ho]; omega
    | some _ => rw [len_simSome ho]; omega
  have hval : ∀ y ∈ (dyadicSample ob p.secParam).eval.support,
      (encNat y).length ≤ ob p.secParam :=
    fun _ hy => length_encNat_le_of_lt_two_pow (lt_two_pow_dyadic hy)
  have hgrowth : (encC ca').length ≤
      (encC s.cache).length + 4 * (encROCommitQuery rq).length + 2 * ob p.secParam + 3 :=
    memoize_cache_growth_le encROCommitQuery encNat
      (fun _ => (dyadicSample ob p.secParam).eval) rq s.cache (ob p.secParam) hval (v, ca') hm
  have hvLe : (encNat v).length ≤ (encC s.cache).length + ob p.secParam := by
    rcases (RandomOracle.mem_support_memoize_iff _ rq s.cache (v, ca')).mp hm with
      ⟨hl, -⟩ | ⟨-, hv, -⟩
    · exact (len_of_lookup hl).trans (Nat.le_add_right _ _)
    · exact (hval v hv).trans (Nat.le_add_left _ _)
  have hdrs : (encR rs').length ≤ (encR s.recState).length + 0 := by
    rcases hrs with rfl | ⟨⟨h, he⟩, rfl⟩
    · exact le_rfl
    · simp only [he, len_encR_opened, len_encR_committed]; omega
  have := len_sim_sameOpen (s := s) (s' := ⟨ca', s.simCommit, s.simOpen, rs', s.extracted⟩)
    (dc := 0) (dr := 0) (de := 0) (dca := 4 * (encNat rq.2).length + 2 * ob p.secParam + 15)
    rfl le_rfl hdrs le_rfl (by simp only [ro_commit_simps] at hgrowth; grind)
  refine ⟨?_, by grind⟩
  rcases hr with rfl | rfl | rfl <;> simp only [rlen, ro_commit_simps] <;> grind

private theorem simState_growth_delCommit (sb ob : ℕ → ℕ) (p : PPTParam 2) {c : ℕ}
    {s : ROCommitSimState} {sc' : Option ℕ} {rs' : ROCommitSimRec} {ex' : Option Bool}
    (hwait : s.recState = .waiting)
    (hsc : sc' = s.simCommit ∨ s.simCommit = none ∧ ∃ h < 2 ^ ob p.secParam, sc' = some h)
    (hrs : rs' = .waiting ∨ rs' = .committed c ∧ ((0 : Fin 2) ∈ p.corrupted ∨ sc' = some c)) :
    rlen ackR ≤ slen s + simRate sb ob p ∧ slen ⟨s.cache, sc', s.simOpen, rs', ex'⟩ ≤
        slen s + 4 * qlen (.inr (.inl (.deliverCommit c))) + simRate sb ob p := by
  have hdsc : (encN sc').length ≤ (encN s.simCommit).length + (ob p.secParam + 1) :=
    hsc.elim (fun e => e ▸ Nat.le_add_right _ _) fun ⟨hs0, h, hlt, e⟩ => by
      have := length_encNat_le_of_lt_two_pow hlt
      enc_len [e, hs0, encN]
  have hdrs : (encR rs').length ≤ (encR s.recState).length + ((encNat c).length + 2) := by
    rcases hrs with rfl | ⟨rfl, _⟩ <;> simp only [hwait, len_encR_waiting, len_encR_committed] <;>
      omega
  have hdex : (encB ex').length ≤ (encB s.extracted).length + 2 := by
    cases ex' <;> enc_len [encB]
  have := len_sim_sameOpen (s := s) (s' := ⟨s.cache, sc', s.simOpen, rs', ex'⟩)
    (dca := 0) rfl hdsc hdrs hdex le_rfl
  simp only [rlen, ackR, ro_commit_simps]
  grind

private theorem simState_growth_raw (sb ob : ℕ → ℕ) (p : PPTParam 2) (q : ROCommitRoutedQ)
    (s : ROCommitSimState) {y : ROCommitRoutedR × ROCommitSimState}
    (hy : y ∈ OracleComp.support (low p.replyBound
      (((roCommitSim sb ob p.secParam p.corrupted).handle q).run s))) :
    rlen y.1 ≤ slen s + simRate sb ob p ∧ slen y.2 ≤ slen s + 4 * qlen q + simRate sb ob p := by
  rcases roCommitSim_step_cases sb ob p.secParam p.corrupted q s
      (ProbOracleComp.support_lowerWith_subset idealIf p.replyBound _ hy) with
    ⟨hr, hs⟩ | ⟨h, hsc, hr, hs⟩ | ⟨h, hsc, hh, hr, hs⟩ | ⟨o, hso, hr, hs⟩ |
    ⟨_, _, _, hso, hrv, hh, hr, hs⟩ | ⟨_, rfl, hwait, _, _, _, hsc, hrs, hr, hs⟩ |
    ⟨_, _, _, _, hrec, hso, hrv, _, hrs, hr, hs⟩ | ⟨hRec, hrec, hr, hs⟩ |
    ⟨_, _, _, _, hqL, hm, hrs, hr, hs⟩
  · have hr' : rlen y.1 ≤ 4 := hr
    grind
  · have hscL : (encN (some h)).length ≤ slen s := by
      cases ho : s.simOpen with
      | none => rw [len_simNone ho, hsc]; omega
      | some _ => rw [len_simSome ho, hsc]; omega
    have hns : (encN (some h)).length = (encNat h).length + 1 := by enc_len [encN]
    rw [hr, hs]
    grind
  · have := length_encNat_le_of_lt_two_pow hh
    have := len_sim_sameOpen (s := s) (s' := { s with simCommit := some h })
      (dc := ob p.secParam + 1) (dr := 0) (de := 0) (dca := 0) rfl
      (by enc_len [hsc, encN]) le_rfl le_rfl le_rfl
    rw [hr, hs]
    grind
  · have := len_simSome hso
    rw [hr, hs]
    simp only [ro_commit_simps] at this
    grind
  · rw [hr, hs]
    exact simState_growth_newOpen sb ob p hso hrv hh
  · rw [hr, hs]
    exact simState_growth_delCommit sb ob p hwait hsc hrs
  · rw [hr, hs]
    exact simState_growth_delOpenReveal sb ob p hrec hso hrv hrs
  · have := len_sim_sameOpen (s := s) (s' := { s with recState := .opened })
      (dc := 0) (dr := 0) (de := 0) (dca := 0) rfl le_rfl
      (by simp only [hrec, len_encR_opened, len_encR_committed]; omega) le_rfl le_rfl
    rw [hr, hs]
    simp only [rlen, ro_commit_simps]
    grind
  · rw [hs]
    exact simState_growth_ro sb ob p hqL hm hrs hr

private theorem poly_rate {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    CPT (simRate sb ob) encP encUnary := by
  have := hp.saltBits_poly; have := hp.outBits_poly
  unfold encP; realize_ppt [simRate]

private def roCommitSimCert {sb ob : ℕ → ℕ} (hp : ROCommitParamsEfficient sb ob) :
    PPTCertificate (roCommitSim sb ob) idealIf (WordInterface.net roCommitRealNetPort) :=
  let g (p : PPTParam 2) (w : List Bool) :=
    4 * qlen (roCommitRealNetPort.queryDecoder.decode w) + simRate sb ob p
  have hg : CPT (fun z : PPTParam 2 × List Bool => g z.1 z.2) (encProd encP encBits) encUnary := by
    have := poly_rate hp
    realize_ppt [g, qlen]
  ⟨fun _ _ => simCodec, (const (encIn := encP) (encOut := encBits) (simCodec.enc {})).isPPTOn,
    oppt_roCommitSim_handle hp, WordCodec.computable_normalize_ofDecoder decSimState,
    g, hg.polyBounded_length.mono fun _ => by simp, fun p req s _ hr => by
      simp only [wordHandle] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      let s₀ : ROCommitSimState := s
      change y ∈ OracleComp.support (low p.replyBound
        (((roCommitSim sb ob p.secParam p.corrupted).handle
          (roCommitRealNetPort.queryDecoder.decode req.2)).run
            (decSimState.decode (encS s₀)))) at hy
      rw [decSimState.decode_enc] at hy
      dsimp only [g, simCodec]
      rw [← Nat.add_assoc]
      exact (simState_growth_raw sb ob p (roCommitRealNetPort.queryDecoder.decode req.2) s₀ hy).2⟩

/-- `roCommitSim saltBits outBits` is uniform strict PPT over `fcomIdealNetPort` and
`roCommitRealNetPort` whenever `saltBits`, `outBits` are unary polytime (#8377 / #5293;
not ITM UC [Canetti2020]). -/
theorem isPPT_roCommitSim {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) :
    (roCommitSim saltBits outBits).IsPPT fcomIdealNetPort roCommitRealNetPort :=
  ⟨roCommitSimCert hp⟩

/-- Composing `roCommitSim saltBits outBits` with any `SteadyAdversaryAdmissible` adversary `A`
yields a uniform strict-PPT ideal adversary (#8377 / #5293; not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_roCommitSim {saltBits outBits : ℕ → ℕ}
    (hp : ROCommitParamsEfficient saltBits outBits) {AdvQ AdvR : Type}
    {control : WordPort AdvQ AdvR}
    {A : ExecAdversary 2 CommitmentInput CommitmentOutput ROCommitFullNetQ ROCommitFullNetR
      AdvQ AdvR}
    (hA : SteadyAdversaryAdmissible roCommitRealNetPort control A) :
    (compSim (roCommitSim saltBits outBits) A).IsPPT fcomIdealNetPort control := by
  obtain ⟨a, hsteady⟩ := hA.steady
  obtain ⟨budget, hbudget, hsends⟩ := hA.sends
  refine a.isPPT_comp_of_steady (roCommitSimCert hp) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (simRate saltBits outBits) (poly_rate hp)
    fun p q s y hy => ?_
  obtain ⟨hr, hs⟩ := simState_growth_raw saltBits outBits p q s hy
  have hmul := Nat.mul_le_mul_right (qlen q) (show 4 ≤ simRate saltBits outBits p by grind)
  change rlen y.1 ≤ slen s + simRate saltBits outBits p * (qlen q + 1) ∧
    slen y.2 ≤ slen s + simRate saltBits outBits p * (qlen q + 1)
  rw [Nat.mul_add, Nat.mul_one]
  omega

end Cslib.Crypto.Protocols.UC

end
