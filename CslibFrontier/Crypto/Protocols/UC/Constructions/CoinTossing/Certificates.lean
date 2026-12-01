/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Sampling

/-!
# Strict-PPT Simulator and Exact Computational UC Emulation for Coin Tossing

Upgrades the commitment-hybrid Blum coin-tossing protocol ([Blum1983])
`coinTossProtocol := compose coinTossHybrid fcom.toProtocol` from the call-bounded model to full
uniform strict-PPT `Computational.EmulatesOn` against `fcoin` with zero hardness assumption and
completely unrestricted adversary and tester profiles (`adversary := fun _ => True`,
`tester := fun _ _ _ => True`).

The protocol and simulator's built-in message types and `CoinTossSimState` are finite (the external
control port `ctl : WordPort Q R` need not be finite), so `coinTossSim` has constant-bounded
exported real-network replies (`1` to `6` bits; imported ideal-port replies reach `10` bits) and
constant-bounded encoded state (`≤ 25` bits). The strict-PPT certificate `coinTossSimCertificate`
composes with every strict-PPT adversary via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState`. Pointwise output-law equality for every
adversary (`eval_exec_coinToss_compSim_eq`) reuses `eval_exec_coinToss_eq`, `exec_eq_exec_dummy`,
and `exec_compSim` with no repeated probability proof; `coinToss_witness` and `coinToss_emulatesOn`
derive the weaker `Computational.Close` component (sampled indistinguishability for strict-PPT
auxiliary-input samplers) via `Computational.Close.of_eval_eq`.

Scoped to this library's static-corruption, two-party, single-session, pull-based word model with
uniform strict-PPT certificates covering the simulator, composed adversary, and admitted testers
(not strict-PPT certificates for the honest protocol or a commitment realization; ideal `fcom` and
selective delivery/abort are model assumptions, with zero computational hardness assumption; #8377,
#5293). No equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.coinTossSimCertificate`: uniform strict-PPT `PPTCertificate` for
  `coinTossSim` across `coinTossIdealNetPort` and `coinTossRealNetPort`.
* `Cslib.Crypto.Protocols.UC.coinTossSource`: unrestricted real-world `Computational.Profile` at
  `coinTossRealNetPort`.
* `Cslib.Crypto.Protocols.UC.coinTossTarget`: unrestricted ideal-world `Computational.Profile` at
  `coinTossIdealNetPort`.

## Main results

* `Cslib.Crypto.Protocols.UC.coinTossSim_isReplyBounded`: global constant-bounded exported
  real-network reply bound (witnessed at `6` bits) for `coinTossSim`.
* `Cslib.Crypto.Protocols.UC.coinTossSim_boundedState`: global constant-bounded encoded-state bound
  (`≤ 25` bits) for `coinTossSimCertificate.codec`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_coinTossSim`: composing `coinTossSim` with any
  strict-PPT adversary yields a strict-PPT ideal adversary with no extra admission restriction.
* `Cslib.Crypto.Protocols.UC.eval_exec_coinToss_compSim_eq`: exact pointwise `PMF` equality between
  real and black-box simulated executions for arbitrary `A`, `C`, `Z`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.coinToss_witness`: `Computational.Witness` for `compSim coinTossSim`
  (deriving `Computational.Close` from `eval_exec_coinToss_compSim_eq`).
* `Cslib.Crypto.Protocols.UC.coinToss_emulatesOn`: headline uniform strict-PPT
  `Computational.EmulatesOn` theorem for arbitrary control port `ctl : WordPort Q R`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private abbrev IdealNetQ := RoutedNetQ 2 CoinTossInput CoinTossBackdoor
private abbrev IdealNetR := RoutedNetR CoinTossOutput (Option CoinTossStatus)
private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

private abbrev ComStateRep := Option (Bool × Bool × Bool × Bool)
private abbrev SimStateRep := Bool × Bool × Bool × Option Bool × ComStateRep

private def comStateToRep : CommitmentState → ComStateRep
  | .idle => none
  | .active b ph => some (b, ph.opened, ph.recDelivered, ph.openDelivered)

private def comStateOfRep : ComStateRep → CommitmentState
  | none => .idle
  | some (b, op, rd, od) => .active b ⟨op, rd, od⟩

private def simStateToRep (s : CoinTossSimState) : SimStateRep :=
  (s.commDone, s.aborted0, s.aborted1, s.simBit, comStateToRep s.fcom)

private def simStateOfRep : SimStateRep → CoinTossSimState
  | (commDone, aborted0, aborted1, simBit, fcom) =>
    { fcom := comStateOfRep fcom
      simBit := simBit
      commDone := commDone
      aborted0 := aborted0
      aborted1 := aborted1 }

private def encSimStateRep : SimStateRep ↪ List Bool :=
  encPair encBool
    (encPair encBool
      (encPair encBool
        (encPair (encOption encBool)
          (encOption (encPair encBool (encPair encBool (encPair encBool encBool)))))))

private def decSimStateRep : Decoder encSimStateRep :=
  Decoder.pair Decoder.bool
    (Decoder.pair Decoder.bool
      (Decoder.pair Decoder.bool
        (Decoder.pair (Decoder.option Decoder.bool)
          (Decoder.option
            (Decoder.pair Decoder.bool
              (Decoder.pair Decoder.bool (Decoder.pair Decoder.bool Decoder.bool)))))))

private theorem simStateOfRep_toRep (s : CoinTossSimState) :
    simStateOfRep (simStateToRep s) = s := by
  rcases s with ⟨_ | ⟨_, ⟨_, _, _⟩⟩, _, _, _, _⟩ <;> rfl

private theorem simStateToRep_injective : Function.Injective simStateToRep :=
  Function.LeftInverse.injective simStateOfRep_toRep

private def simStateEnc : CoinTossSimState ↪ List Bool :=
  ⟨fun s => encSimStateRep (simStateToRep s),
    encSimStateRep.injective.comp simStateToRep_injective⟩

private def simStateDecoder : Decoder simStateEnc :=
  decSimStateRep.map simStateOfRep simStateToRep simStateOfRep_toRep
    (fun r => by
      rcases r with ⟨_, _, _, _, _ | ⟨_, _, _, _⟩⟩ <;>
        rfl)

private def simStateCodec : StateCodec coinTossSim := fun _ _ =>
  { enc := simStateEnc
    decode := simStateDecoder.decode
    decode_enc := simStateDecoder.decode_enc }

private theorem length_simStateEnc_le (s : CoinTossSimState) : (simStateEnc s).length ≤ 25 := by
  rcases s with ⟨fc, sb, _, _, _⟩
  have hsb : (encOption encBool sb).length ≤ 2 := by cases sb <;> simp
  have hfc : (encOption (encPair encBool (encPair encBool (encPair encBool encBool)))
      (comStateToRep fc)).length ≤ 11 := by
    rcases fc with _ | ⟨_, ⟨_, _, _⟩⟩ <;> simp [comStateToRep]
  change (encSimStateRep (simStateToRep _)).length ≤ 25
  simp only [encSimStateRep, simStateToRep, length_encPair, encBool_apply, List.length_singleton]
  omega

private theorem length_realNetReply_le (r : RealNetR) :
    (coinTossRealNetPort.reply r).length ≤ 6 := by
  rcases r with (_ | (_ | _) | _) | ((_ | (_ | _)) | _) | (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;>
    decide

private theorem finite_simState : Finite CoinTossSimState :=
  Finite.of_injective simStateToRep simStateToRep_injective

private theorem lower_pure {α : Type} {out : α ↪ List Bool} (a : α) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (pure a)) := by
  have h := (ComputableInPolyTime.const (encIn := encUnary) (encOut := out) a).isPPTOn.isOraclePPTOn
    (Operation := Unit)
  exact h.congr fun _ _ _ _ => rfl

private theorem lower_ite {α : Type} {out : α ↪ List Bool} {c : Prop} [Decidable c]
    {a b : ProbOracleComp FcoinRoutedSpec α}
    (ha : IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit a))
    (hb : IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit b)) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (if c then a else b)) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem lower_bind {α β : Type} [Finite α] {mid : α ↪ List Bool} {out : β ↪ List Bool}
    {p : ProbOracleComp FcoinRoutedSpec α} {k : α → ProbOracleComp FcoinRoutedSpec β}
    (hp : IsOraclePPTOn (Operation := Unit) encUnary mid
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit p))
    (hk : ∀ a, IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (k a))) :
    IsOraclePPTOn (Operation := Unit) encUnary out
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (p >>= k)) := by
  have hcont : IsOraclePPTOn (Operation := Unit) (encPair encUnary mid) out
      (fun pair => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) pair.1
        (k pair.2)) :=
    IsOraclePPTOn.finite_cases (tagEncoding := mid) (tag := Prod.snd)
      (branch := fun a pair =>
        ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) pair.1 (k a))
      (ComputableInPolyTime.snd encUnary mid)
      (fun a => (hk a).preprocess (ComputableInPolyTime.fst encUnary mid))
  have h := hp.bind_with (second := fun limit a =>
    ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit (k a)) hcont
  refine h.congr fun _ _ _ _ => ?_
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind]

private theorem lower_queryNet (q : IdealNetQ) :
    IsOraclePPTOn (Operation := Unit) encUnary coinTossIdealNetPort.reply
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (queryNet q)) := by
  have h := (IsOraclePPTOn.query_take ()
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits)
      (coinTossIdealNetPort.query q))
    ComputableInPolyTime.id').map coinTossIdealNetPort.replyDecoder.computableInPolyTime
  exact h.congr fun _ _ _ _ => rfl

private theorem lower_unifBool :
    IsOraclePPTOn (Operation := Unit) encUnary encBool
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (ProbOracleComp.sample unifBool)) := by
  have hClosed : IsPPTOn encUnary encBool (fun _ => unifBool) :=
    (isPPTOn_uniform_bool encUnary).congr fun _ => by simp [eval_unifBool]
  refine (hClosed.isOraclePPTOn (Operation := Unit)).congr fun _ _ _ _ => ?_
  simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_sample]
  rfl

private theorem lower_pollFcoin :
    IsOraclePPTOn (Operation := Unit) encUnary coinTossBackPort.reply
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        pollFcoin) := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossStatus := finite_coinTossStatus
  exact lower_bind (lower_queryNet (.inr .query)) fun r => by
    cases r with
    | inl _ => exact lower_pure none
    | inr st => exact lower_pure st

private theorem lower_simFinishOpen (b : Bool) (ph : CommitmentPhase) (s : CoinTossSimState) :
    IsOraclePPTOn (Operation := Unit) encUnary (encPair coinTossRealNetPort.reply simStateEnc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (simFinishOpen b ph s)) := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossStatus := finite_coinTossStatus
  exact lower_bind (lower_queryNet (.inr .deliver0)) fun _ =>
    lower_bind lower_pollFcoin fun _ => lower_pure _

private theorem lower_simEnsureReceiverBit (C : Finset (Fin 2)) (s : CoinTossSimState) :
    IsOraclePPTOn (Operation := Unit) encUnary (encPair (encOption encBool) simStateEnc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (simEnsureReceiverBit C s)) := by
  have : Finite CoinTossStatus := finite_coinTossStatus
  dsimp only [simEnsureReceiverBit]
  cases s.simBit with
  | some _ => exact lower_pure _
  | none =>
    refine lower_ite (lower_pure _) ?_
    cases s.fcom with
    | idle => exact lower_pure _
    | active _ _ =>
      refine lower_ite (lower_pure _) (lower_bind lower_pollFcoin fun st => ?_)
      cases st with
      | none => exact lower_pure _
      | some info =>
        exact lower_ite
          (lower_ite (by cases info.coin <;> exact lower_pure _)
            (lower_bind lower_unifBool fun _ => lower_pure _))
          (lower_pure _)

private theorem lower_simStep (C : Finset (Fin 2)) (q : RealNetQ) (s : CoinTossSimState) :
    IsOraclePPTOn (Operation := Unit) encUnary (encPair coinTossRealNetPort.reply simStateEnc)
      (fun limit => ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) limit
        (((coinTossSim 0 C).handle q).run s)) := by
  have : Finite CoinTossOutput := finite_coinTossOutput
  have : Finite CoinTossStatus := finite_coinTossStatus
  have : Finite CoinTossSimState := finite_simState
  rcases q with _ | nq | ⟨_, x⟩ | bq <;> dsimp only [coinTossSim, StateT.run]
  · exact lower_pure _
  · cases nq with
    | readBit =>
      exact lower_ite (lower_pure _)
        (lower_bind (lower_simEnsureReceiverBit C s) fun _ => lower_pure _)
    | deliverBit b =>
      exact lower_ite (lower_pure _) (lower_ite
        (lower_bind lower_pollFcoin fun st => by
          cases (syncHonestCommitter st s).fcom with
          | idle => exact lower_pure _
          | active _ ph =>
            exact lower_bind (lower_queryNet (.inl (1, .toss))) fun _ =>
              lower_simFinishOpen b ph _)
        (lower_bind (lower_simEnsureReceiverBit C s) fun ⟨mb, s₁⟩ => by
          rcases mb with _ | _ <;> rcases s₁.fcom with _ | ⟨_, ph⟩ <;>
            first
            | exact lower_ite (lower_simFinishOpen b ph s₁) (lower_pure _)
            | exact lower_pure _))
    | abort0 =>
      exact lower_ite (lower_pure _)
        (lower_bind lower_pollFcoin fun _ =>
          lower_bind (lower_queryNet (.inr .abort0)) fun _ => lower_pure _)
    | abort1 =>
      exact lower_ite (lower_pure _) (lower_ite (lower_pure _)
        (lower_bind (lower_queryNet (.inr .abort1)) fun _ => lower_pure _))
  · exact lower_ite (lower_pure _) (lower_ite
      (by
        cases x <;> cases s.fcom <;>
          first
          | exact lower_ite (lower_pure _)
              (lower_bind (lower_queryNet (.inl (0, .toss))) fun _ => lower_pure _)
          | exact lower_pure _)
      (by cases x <;> exact lower_pure _))
  · cases bq with
    | query | deliverCommit =>
      exact lower_ite (lower_bind lower_pollFcoin fun _ => lower_pure _) (lower_pure _)
    | deliverOpen =>
      cases s.fcom.applyDeliverOpen with
      | none => exact lower_pure _
      | some _ =>
        exact lower_ite (lower_pure _)
          (lower_bind (lower_queryNet (.inr .deliver1)) fun _ => lower_pure _)

/-- Uniform strict-PPT `PPTCertificate` for the straight-line commitment-hybrid coin-tossing
simulator `coinTossSim` over `coinTossIdealNetPort` and `coinTossRealNetPort` in the
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).
Uses a constant-bounded finite-state codec (`≤ 25` bits) and finite branch dispatch over
`(C, q, s)`. -/
def coinTossSimCertificate :
    PPTCertificate coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) where
  codec := simStateCodec
  init :=
    (ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encBits)
      (simStateEnc {})).isPPTOn
  normalize :=
    simStateDecoder.computableInPolyTime.encoding_comp.comp
      (ComputableInPolyTime.snd (encPPTParam 2) encBits)
  handle := by
    have : Finite CoinTossInput := finite_coinTossInput
    have : Finite CoinTossNetQ := finite_coinTossNetQ
    have : Finite CommitmentInput := finite_commitmentInput
    have : Finite CommitmentBackdoor := finite_commitmentBackdoor
    have : Finite CoinTossSimState := finite_simState
    let CallT := PPTParam 2 × (Unit × List Bool) × List Bool
    let encCall := encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
    let tag : CallT → Finset (Fin 2) × RealNetQ × CoinTossSimState := fun x =>
      (x.1.corrupted, coinTossRealNetPort.queryDecoder.decode x.2.1.2,
        simStateDecoder.decode x.2.2)
    let encTag :=
      encPair (encFinite (Finset (Fin 2))) (encPair coinTossRealNetPort.query simStateEnc)
    have hC : ComputableInPolyTime (fun x : CallT => x.1.corrupted)
        encCall (encFinite (Finset (Fin 2))) := by
      unfold CallT encCall encHandlerCall; fun_prop
    have hQ : ComputableInPolyTime
        (fun x : CallT => coinTossRealNetPort.queryDecoder.decode x.2.1.2)
        encCall coinTossRealNetPort.query :=
      coinTossRealNetPort.queryDecoder.computableInPolyTime.comp
        (by unfold CallT encCall encHandlerCall; fun_prop)
    have hS : ComputableInPolyTime (fun x : CallT => simStateDecoder.decode x.2.2)
        encCall simStateEnc :=
      simStateDecoder.computableInPolyTime.comp
        (by unfold CallT encCall encHandlerCall; fun_prop)
    have hlimit : ComputableInPolyTime (fun x : CallT => x.1.replyBound) encCall encUnary := by
      unfold CallT encCall encHandlerCall; fun_prop
    have hpost : ComputableInPolyTime
        (fun r : RealNetR × CoinTossSimState => (coinTossRealNetPort.reply r.1, simStateEnc r.2))
        (encPair coinTossRealNetPort.reply simStateEnc) (encPair encBits encBits) :=
      (ComputableInPolyTime.fst coinTossRealNetPort.reply simStateEnc).encoding_comp.prod
        (ComputableInPolyTime.snd coinTossRealNetPort.reply simStateEnc).encoding_comp
    let branch : Finset (Fin 2) × RealNetQ × CoinTossSimState → CallT →
        WordOracleComp Unit (List Bool × List Bool) :=
      fun ⟨C, q, s⟩ x =>
        (fun r : RealNetR × CoinTossSimState =>
          (coinTossRealNetPort.reply r.1, simStateEnc r.2)) <$>
        ProbOracleComp.lowerWith (WordInterface.net coinTossIdealNetPort) x.1.replyBound
          (((coinTossSim 0 C).handle q).run s)
    have hcases : IsOraclePPTOn encCall (encPair encBits encBits) (fun x => branch (tag x) x) :=
      IsOraclePPTOn.finite_cases (tagEncoding := encTag) (tag := tag) (branch := branch)
        (hC.prod (hQ.prod hS))
        (fun ⟨C, q, s⟩ => ((lower_simStep C q s).map hpost).preprocess hlimit)
    exact hcases.congr fun _ _ _ _ => rfl
  growth _ _ := 25
  growth_poly := PolyBounded.const 25
  preserve p req s r hr := by
    obtain ⟨v, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
    exact (length_simStateEnc_le v.2).trans (Nat.le_add_left _ _)

/-- Every encoded reply exported by `coinTossSim` on `coinTossRealNetPort` has length at most `6`
bits, yielding a global constant `Machine.IsReplyBounded` witness in the static-corruption,
two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]). -/
theorem coinTossSim_isReplyBounded :
    Machine.IsReplyBounded coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) :=
  ⟨fun _ => 6, PolyBounded.const 6, fun _ _ _ x _ => length_realNetReply_le x.1⟩

/-- Every encoded internal state under `coinTossSimCertificate.codec` fits in at most `25` bits,
independent of `κ`, `C`, and prior activations (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). -/
theorem coinTossSim_boundedState (κ : ℕ) (C : Finset (Fin 2)) (s : CoinTossSimState) :
    ((coinTossSimCertificate.codec κ C).enc s).length ≤ 25 :=
  length_simStateEnc_le s

/-- Composing `coinTossSim` with any uniform strict-PPT real adversary `A` yields a uniform
strict-PPT ideal adversary `compSim coinTossSim A` with zero extra admissibility restriction, via
`PPTCertificate.isPPT_comp_of_replyBounded_boundedState` (#8377, #5293; static-corruption,
two-party, pull-based word model, not ITM UC [Canetti2020]). -/
theorem isPPT_compSim_coinTossSim {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : A.IsPPT coinTossRealNetPort ctl) :
    (compSim coinTossSim A).IsPPT coinTossIdealNetPort ctl := by
  obtain ⟨certA⟩ := hA
  exact certA.isPPT_comp_of_replyBounded_boundedState coinTossSimCertificate
    coinTossSim_isReplyBounded (fun _ => 25) (PolyBounded.const 25)
    (fun p _ _ y _ => (coinTossSim_boundedState p.secParam p.corrupted y.2).trans (le_max_left _ _))

/-- Unrestricted real-world `Computational.Profile` for `coinTossProtocol` at
`coinTossRealNetPort`: every uniform strict-PPT adversary and tester is admitted (#8377, #5293;
static-corruption, two-party, pull-based word model, not ITM UC [Canetti2020]). -/
@[expose] def coinTossSource (Q R : Type) :
    Computational.Profile 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R where
  network := coinTossRealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- Unrestricted ideal-world `Computational.Profile` for `fcoin` at `coinTossIdealNetPort`: every
uniform strict-PPT simulator and tester is admitted (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). -/
@[expose] def coinTossTarget (Q R : Type) :
    Computational.Profile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R where
  network := coinTossIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-- Exact pointwise output-law equality between `coinTossProtocol` with any adversary `A` and
`fcoin.toProtocol` with `compSim coinTossSim A`, for every static corruption set `C ⊆ Fin 2`,
environment `Z`, security parameter `κ`, and auxiliary input word `z` (#8377, #5293; pull-based
word model, not ITM UC [Canetti2020]). Strictly stronger than `Computational.Close`, which follows
via `Computational.Close.of_eval_eq`; proved directly from `eval_exec_coinToss_eq`,
`exec_eq_exec_dummy`, and `exec_compSim` with no repeated probability proof. -/
theorem eval_exec_coinToss_compSim_eq {Q R : Type}
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R)
    (κ : ℕ) (z : List Bool) :
    (exec coinTossProtocol A C Z κ z).eval =
      (exec fcoin.toProtocol (compSim coinTossSim A) C Z κ z).eval := by
  rw [exec_eq_exec_dummy coinTossProtocol A, exec_compSim]
  exact eval_exec_coinToss_eq C (absorbAdversary C A Z) κ z

/-- Explicit uniform strict-PPT `Computational.Witness` certifying `compSim coinTossSim A` for any
eligible adversary `A` over arbitrary control port `ctl : WordPort Q R`, with zero hardness
assumption and unrestricted admission profiles (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). Its `Computational.Close` field is discharged via
`Computational.Close.of_eval_eq` from the stronger pointwise equality
`eval_exec_coinToss_compSim_eq`. -/
theorem coinToss_witness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossSource Q R).Eligible ctl A) :
    Computational.Witness coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) :=
  ⟨⟨isPPT_compSim_coinTossSim ctl hA.1, trivial⟩,
    fun _ _ hZ => ⟨hZ.1, trivial⟩,
    fun C Z _ => Computational.Close.of_eval_eq (eval_exec_coinToss_compSim_eq A C Z)⟩

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`, proved via exact
pointwise equality `eval_exec_coinToss_compSim_eq`) of `fcoin.toProtocol` by the commitment-hybrid
Blum coin-tossing protocol `coinTossProtocol` over an arbitrary control port `ctl : WordPort Q R`
(including `coinTossRealNetPort`), with zero computational hardness assumption and unrestricted
profiles `coinTossSource` / `coinTossTarget` (#8377, #5293). Holds in this library's
static-corruption, two-party, single-session, pull-based word model (certifying the simulator,
composed adversary, and testers; ideal `fcom` and selective delivery/abort are model assumptions);
no equivalence with polynomial-time ITM UC ([Canetti2020]) is claimed. -/
theorem coinToss_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol :=
  fun A hA => ⟨compSim coinTossSim A, coinToss_witness ctl hA⟩

end Cslib.Crypto.Protocols.UC

end
