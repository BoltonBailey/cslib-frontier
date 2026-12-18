/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.RuntimeConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Crypto.Protocols.UC.Realization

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
and `exec_compSim` with no repeated probability proof; `coinToss_concreteWitness` and
`coinToss_concreteEmulates` package this as zero-error concrete runtime security via
`Computational.ConcreteWitness.of_eval_eq`, from which `coinToss_witness` and `coinToss_emulatesOn`
recover asymptotic security via `toWitness_runtime` / `toEmulatesOn_runtime`.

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
* `Cslib.Crypto.Protocols.UC.coinTossRuntimeSource`,
  `Cslib.Crypto.Protocols.UC.coinTossRuntimeTarget`: `RuntimeBudget`-indexed concrete profiles.

## Main results

* `Cslib.Crypto.Protocols.UC.coinTossSim_isReplyBounded`: global constant-bounded exported
  real-network reply bound (witnessed at `6` bits) for `coinTossSim`.
* `Cslib.Crypto.Protocols.UC.coinTossSim_boundedState`: global constant-bounded encoded-state bound
  (`≤ 25` bits) for `coinTossSimCertificate.codec`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_coinTossSim`: composing `coinTossSim` with any
  strict-PPT adversary yields a strict-PPT ideal adversary with no extra admission restriction.
* `Cslib.Crypto.Protocols.UC.eval_exec_coinToss_compSim_eq`: exact pointwise `PMF` equality between
  real and black-box simulated executions for arbitrary `A`, `C`, `Z`, `κ`, and `z`.
* `Cslib.Crypto.Protocols.UC.coinToss_concreteWitness`,
  `Cslib.Crypto.Protocols.UC.coinToss_concreteEmulates`: zero-error `RuntimeBudget`-indexed
  `Computational.ConcreteWitness` and `Computational.ConcreteEmulates` for `coinTossProtocol`.
* `Cslib.Crypto.Protocols.UC.coinToss_witness`: `Computational.Witness` for `compSim coinTossSim`
  (derived from `coinToss_concreteWitness` via `Computational.ConcreteWitness.toWitness_runtime`).
* `Cslib.Crypto.Protocols.UC.coinToss_emulatesOn`: headline uniform strict-PPT
  `Computational.EmulatesOn` theorem for arbitrary control port `ctl : WordPort Q R`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private abbrev IdealNetQ := RoutedNetQ 2 CoinTossInput CoinTossBackdoor
private abbrev RealNetQ := RoutedNetQ 2 CoinTossInput CoinTossFullNetQ
private abbrev RealNetR := RoutedNetR CoinTossOutput CoinTossFullNetR

private abbrev ComStateRep := Option (Bool × Bool × Bool × Bool)
private abbrev SimStateRep := Bool × Bool × Bool × Option Bool × ComStateRep

private port_equiv simStateEquiv : CoinTossSimState ≃ SimStateRep where
  | ⟨.idle, simBit, commDone, aborted0, aborted1⟩ <=>
      (commDone, aborted0, aborted1, simBit, none)
  | ⟨.active b ⟨op, rd, od⟩, simBit, commDone, aborted0, aborted1⟩ <=>
      (commDone, aborted0, aborted1, simBit, some (b, op, rd, od))

private def simStateDecoder :=
  (Decoder.bool.pair (Decoder.bool.pair (Decoder.bool.pair
    ((Decoder.option .bool).pair (.option (Decoder.bool.pair
      (Decoder.bool.pair (Decoder.bool.pair .bool)))))))).mapEquiv simStateEquiv

private abbrev simStateEnc : CoinTossSimState ↪ List Bool := dec_enc% simStateDecoder

private theorem length_simStateEnc_le (s : CoinTossSimState) : (simStateEnc s).length ≤ 25 := by
  rcases s with ⟨_ | ⟨_, ⟨_, _, _⟩⟩, _ | _, _, _, _⟩ <;>
    simp only [simStateEnc, simStateEquiv, Equiv.coe_toEmbedding, Function.Embedding.trans_apply,
      Equiv.coe_fn_mk, length_encProd, encSilentOption_none, encSilentOption_some, encBool_apply,
      List.length_cons, List.length_nil] <;>
    omega

private theorem length_realNetReply_le (r : RealNetR) :
    (coinTossRealNetPort.reply r).length ≤ 6 := by
  rcases r with (_ | (_ | _) | _) | ((_ | (_ | _)) | _) | (_ | _ | (_ | _)) | (_ | _ | (_ | _)) <;>
    decide

private theorem finite_simState : Finite CoinTossSimState :=
  Finite.of_equiv _ simStateEquiv.symm

private abbrev FairCoinOnly : ℕ ⊕ IdealNetQ → Prop := Sum.elim (· = 1) (fun _ => True)

private theorem fairCoins_ite {α : Type} {c : Prop} [Decidable c]
    {a b : ProbOracleComp FcoinRoutedSpec α}
    (ha : OracleComp.QueriesSatisfy FairCoinOnly a)
    (hb : OracleComp.QueriesSatisfy FairCoinOnly b) :
    OracleComp.QueriesSatisfy FairCoinOnly (if c then a else b) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

private theorem fairCoins_pollFcoin : OracleComp.QueriesSatisfy FairCoinOnly pollFcoin :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun r => by cases r <;> exact .pure _

private theorem fairCoins_simFinishOpen (b : Bool) (ph : CommitmentPhase) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (simFinishOpen b ph s) :=
  (OracleComp.QueriesSatisfy.query trivial).bind fun _ => fairCoins_pollFcoin.bind fun _ => .pure _

local macro "fair_coins" : tactic => `(tactic|
  repeat first
    | exact OracleComp.QueriesSatisfy.pure _
    | exact OracleComp.QueriesSatisfy.query (p := FairCoinOnly) trivial
    | exact OracleComp.QueriesSatisfy.query (p := FairCoinOnly) (q := Sum.inl 1) rfl
    | exact fairCoins_pollFcoin
    | exact fairCoins_simFinishOpen _ _ _
    | refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => ?_)
    | refine fairCoins_ite ?_ ?_)

private theorem fairCoins_simEnsureReceiverBit (C : Finset (Fin 2)) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (simEnsureReceiverBit C s) := by
  dsimp only [simEnsureReceiverBit]
  rcases s.simBit with _ | _ <;> [skip; exact .pure _]
  refine fairCoins_ite (.pure _) ?_
  rcases s.fcom with _ | ⟨_, _⟩ <;> [exact .pure _; skip]
  refine fairCoins_ite (.pure _) (fairCoins_pollFcoin.bind fun st => ?_)
  rcases st with _ | info <;> [exact .pure _; skip]
  refine fairCoins_ite (fairCoins_ite ?_ (by fair_coins)) (.pure _)
  cases info.coin <;> exact .pure _

private theorem fairCoins_simStep (C : Finset (Fin 2)) (q : RealNetQ) (s : CoinTossSimState) :
    OracleComp.QueriesSatisfy FairCoinOnly (((coinTossSim 0 C).handle q).run s) := by
  have hrec := fairCoins_simEnsureReceiverBit C s
  rcases q with _ | (_ | b | _ | _) | ⟨_, x⟩ | (_ | _ | _) <;>
    dsimp only [coinTossSim, StateT.run]
  · exact .pure _
  · exact fairCoins_ite (.pure _) (hrec.bind fun _ => .pure _)
  · refine fairCoins_ite (.pure _) (fairCoins_ite
      (fairCoins_pollFcoin.bind fun st => ?_) (hrec.bind fun ⟨mb, s₁⟩ => ?_))
    · cases (syncHonestCommitter st s).fcom <;> fair_coins
    · rcases mb with _ | _ <;> rcases s₁.fcom with _ | ⟨_, _⟩ <;> fair_coins
  · fair_coins
  · fair_coins
  · refine fairCoins_ite (.pure _) (fairCoins_ite ?_ (by cases x <;> exact .pure _))
    cases x <;> cases s.fcom <;> fair_coins
  · fair_coins
  · fair_coins
  · cases s.fcom.applyDeliverOpen <;> fair_coins

/-- Uniform strict-PPT `PPTCertificate` for the straight-line commitment-hybrid coin-tossing
simulator `coinTossSim` over `coinTossIdealNetPort` and `coinTossRealNetPort` in the
static-corruption, two-party, pull-based word model (#8377, #5293; not ITM UC [Canetti2020]).
Uses a constant-bounded finite-state codec (`≤ 25` bits) and finite branch dispatch over
`(C, q, s)`. -/
def coinTossSimCertificate :
    PPTCertificate coinTossSim
      (WordInterface.net coinTossIdealNetPort) (WordInterface.net coinTossRealNetPort) :=
  let _ : Finite CoinTossInput := finite_coinTossInput
  let _ : Finite CoinTossOutput := finite_coinTossOutput
  let _ : Finite CoinTossStatus := finite_coinTossStatus
  let _ : Finite CoinTossNetQ := finite_coinTossNetQ
  let _ : Finite CommitmentInput := finite_commitmentInput
  let _ : Finite CommitmentBackdoor := finite_commitmentBackdoor
  let _ : Finite CoinTossSimState := finite_simState
  PPTCertificate.ofFiniteNetwork ({} : CoinTossSimState)
    (fun C q => (coinTossSim 0 C).handle q) coinTossIdealNetPort coinTossRealNetPort
    simStateEnc simStateDecoder 25 length_simStateEnc_le
    fun C q s => coinTossIdealNetPort.isOraclePPTOn_lowerWith_of_fairCoins _
      (fairCoins_simStep C q s)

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
    Computational.Profile 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R :=
  Computational.Profile.all coinTossRealNetPort

/-- Unrestricted ideal-world `Computational.Profile` for `fcoin` at `coinTossIdealNetPort`: every
uniform strict-PPT simulator and tester is admitted (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). -/
@[expose] def coinTossTarget (Q R : Type) :
    Computational.Profile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R :=
  Computational.Profile.all coinTossIdealNetPort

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

/-- Concrete `RuntimeBudget`-indexed real-world profile for `coinTossProtocol` over control port
`ctl : WordPort Q R`. -/
@[expose] def coinTossRuntimeSource {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR
      Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime coinTossPartyPort ctl (coinTossSource Q R) (fun _ => 0)

/-- Concrete `RuntimeBudget`-indexed ideal-world profile for `fcoin` over control port
`ctl : WordPort Q R`. -/
@[expose] def coinTossRuntimeTarget {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteProfile 2 CoinTossInput CoinTossOutput
      CoinTossBackdoor (Option CoinTossStatus) Q R Computational.RuntimeBudget :=
  Computational.ConcreteProfile.ofRuntime coinTossPartyPort ctl (coinTossTarget Q R) (fun _ => 0)

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteWitness` certifying
`compSim coinTossSim A` for any eligible adversary `A` over arbitrary control port
`ctl : WordPort Q R`, with identity cost transformer (#11047, #8377). -/
theorem coinToss_concreteWitness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossSource Q R).Eligible ctl A) :
    Computational.ConcreteWitness (coinTossRuntimeSource ctl) (coinTossRuntimeTarget ctl)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A)
      (fun _ b => b) (fun _ _ => 0) :=
  Computational.ConcreteWitness.of_eval_eq ⟨isPPT_compSim_coinTossSim ctl hA.1, trivial⟩
    (fun _ _ _ _ _ h => h) (eval_exec_coinToss_compSim_eq A)

/-- Zero-error `RuntimeBudget`-indexed `Computational.ConcreteEmulates` of `fcoin.toProtocol` by
`coinTossProtocol` over arbitrary control port `ctl : WordPort Q R`, with identity cost
transformer (#11047, #8377). -/
theorem coinToss_concreteEmulates {Q R : Type} (ctl : WordPort Q R) :
    Computational.ConcreteEmulates (coinTossRuntimeSource ctl) (coinTossRuntimeTarget ctl)
      coinTossProtocol fcoin.toProtocol (fun _ b => b) (fun _ _ => 0) :=
  fun _ hA => ⟨compSim coinTossSim _, coinToss_concreteWitness ctl hA⟩

/-- Explicit uniform strict-PPT `Computational.Witness` certifying `compSim coinTossSim A` for any
eligible adversary `A` over arbitrary control port `ctl : WordPort Q R`, with zero hardness
assumption and unrestricted admission profiles (#8377, #5293; static-corruption, two-party,
pull-based word model, not ITM UC [Canetti2020]). Derived from `coinToss_concreteWitness` via
`Computational.ConcreteWitness.toWitness_runtime`. -/
theorem coinToss_witness {Q R : Type} (ctl : WordPort Q R)
    {A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R}
    (hA : (coinTossSource Q R).Eligible ctl A) :
    Computational.Witness coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol A (compSim coinTossSim A) :=
  (coinToss_concreteWitness ctl hA).toWitness_runtime (.const 0) fun _ _ =>
    Cslib.Crypto.negligible_zero

/-- Uniform strict-PPT computational UC emulation (`Computational.EmulatesOn`, derived from
`coinToss_concreteEmulates` via `Computational.ConcreteEmulates.toEmulatesOn_runtime`) of
`fcoin.toProtocol` by the commitment-hybrid Blum coin-tossing protocol `coinTossProtocol` over an
arbitrary control port `ctl : WordPort Q R` (including `coinTossRealNetPort`), with zero
computational hardness assumption and unrestricted profiles `coinTossSource` / `coinTossTarget`
(#8377, #5293). Holds in this library's static-corruption, two-party, single-session, pull-based
word model (certifying the simulator, composed adversary, and testers; ideal `fcom` and selective
delivery/abort are model assumptions); no equivalence with polynomial-time ITM UC ([Canetti2020])
is claimed. -/
theorem coinToss_emulatesOn {Q R : Type} (ctl : WordPort Q R) :
    Computational.EmulatesOn coinTossPartyPort ctl (coinTossSource Q R) (coinTossTarget Q R)
      coinTossProtocol fcoin.toProtocol :=
  (coinToss_concreteEmulates ctl).toEmulatesOn_runtime (.const 0) fun _ _ =>
    Cslib.Crypto.negligible_zero

-- Read the sampled security guarantee for coin tossing directly from unrestricted emulation.
private example {Q R : Type} (ctl : WordPort Q R)
    (A : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR Q R)
    (hA : A.IsPPT coinTossRealNetPort ctl) :
    ∃ S : ExecAdversary 2 CoinTossInput CoinTossOutput CoinTossBackdoor (Option CoinTossStatus) Q R,
      S.IsPPT coinTossIdealNetPort ctl ∧
        ∀ (C : Finset (Fin 2)) (Z : Environment 2 CoinTossInput CoinTossOutput Q R),
          Z.IsPPT coinTossPartyPort ctl →
            ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
              Negligible (fun κ => Game.advantage
                (Computational.sampled (exec coinTossProtocol A C Z) draw κ)
                (Computational.sampled (exec fcoin.toProtocol S C Z) draw κ)) := by
  obtain ⟨S, hS, close⟩ := (Computational.EmulatesOn.all_iff coinTossPartyPort ctl
    coinTossRealNetPort coinTossIdealNetPort coinTossProtocol fcoin.toProtocol).mp
      (coinToss_emulatesOn ctl) A hA
  exact ⟨S, hS, fun C Z hZ draw hdraw => close C Z hZ draw hdraw⟩

end Cslib.Crypto.Protocols.UC

end
