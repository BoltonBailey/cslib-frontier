/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP.OptimalProver
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.Transcript
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Replay
import CslibFrontier.Computability.Probabilistic.Retry
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Analysis.ENNRealNatDiv
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.NormNum

/-!
# Honest-verifier statistical zero knowledge

An interactive proof is **honest-verifier statistical zero knowledge** when the view of the honest
verifier interacting with the honest prover on every yes-instance is statistically close, within an
error negligible in the encoded instance length, to the output of a single efficient simulator that
receives only the instance [GoldwasserMicaliRackoff1989], [SahaiVadhan2003].

This module is an independent formulation in the library's native multi-tape Turing-machine and
interactive-proof model (`Cslib.Complexity.IP`), rather than a registered correspondence to a
specific textbook definition. It defines the honest-verifier classes `PromiseHVSZK` and `HVSZK`
only; malicious-verifier `PromiseSZK` and `SZK`, their equivalence with `PromiseHVSZK` and `HVSZK`,
and `StatisticalDifference`-hardness of `PromiseHVSZK` remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).

## Model choices

* **Explicit-coin verifiers (`ExplicitCoinVerifier`):** To make the honest verifier's private
  random tape an unambiguous part of its view, a verifier specifies a polynomial coin length
  `coinLength : Polynomial ℕ` and a deterministic word-query program
  `run : α × List Bool → WordQueryComp Unit Bool` certified by `IsOraclePolyTimeOn`. Because
  `WordQueryComp` carries no sampling operation, every random bit used by the verifier appears in
  its coin tape. Sampling uniform coins and lifting `run` into `FunctionOracleComp` yields a strict
  oracle-PPT verifier (`ExplicitCoinVerifier.toIP`, `ExplicitCoinVerifier.isOraclePPTOn_toIP`), and
  saved-coin replay shows that this captures the exact same class `IP`
  (`mem_IP_iff_exists_explicitCoinVerifier`).
* **Honest-verifier view (`VerifierView`, `ExplicitCoinVerifier.view`):** At a fixed instance `a`,
  the view records the verifier's full private coin tape, the chronological list of all
  `(message, reply)` pairs exchanged with the prover (including each full untruncated reply of the
  prover, via `OracleComp.withTranscript`), and the verifier's final acceptance bit. Because the
  instance indexes the experiment, it is omitted from the record, as in `CRSTranscript`. Every
  supported view has the declared coin length and replays to `Interaction.Outcome.done` of its
  recorded acceptance bit (`ExplicitCoinVerifier.outcome_of_mem_support_view`).
* **Provers and thresholds:** Provers are computationally unbounded, possibly randomized (`PMF`)
  and stateful (`Cslib.Complexity.Prover Unit`). One honest prover family `P` serves both
  completeness (`≥ 2 / 3`) and simulation; soundness (`≤ 1 / 3`) holds against all provers,
  matching `IP`, `PromiseCZK`, and `PromiseNISZK`.
* **Strict PPT simulation:** `HasHonestVerifierSimulation` asks for one abort-free uniform strict
  PPT simulator (`IsPPTOn enc encVerifierView`) and one negligible error function
  (`Cslib.Crypto.Negligible`) holding uniformly across all yes-instances of each encoded length.
  Allowing a strict PPT simulator to abort (`none`) with probability at most `1 / 2` and
  conditioning on non-failure gives the exact same predicate by repeating `|enc a|` times
  (`hasHonestVerifierSimulation_iff_aborting`). Expected polynomial-time simulation is not modeled
  here.

## Main definitions

* `Cslib.Complexity.VerifierView`, `Cslib.Complexity.encVerifierView`: the view of an explicit-coin
  verifier and its binary encoding.
* `Cslib.Complexity.ExplicitCoinVerifier`: a deterministic polynomial-time oracle verifier driven
  by a polynomial-length uniform private coin tape, with `ExplicitCoinVerifier.toIP` and
  `ExplicitCoinVerifier.view`.
* `Cslib.Complexity.HasHonestVerifierSimulation`: uniform strict-PPT statistical simulation of the
  honest verifier's view on a set of instances.
* `Cslib.Complexity.PromiseHVSZK`, `Cslib.Complexity.HVSZK`: honest-verifier statistical zero
  knowledge for promise problems and for languages.

## Main results

* `Cslib.Complexity.ExplicitCoinVerifier.isOraclePPTOn_toIP`: every explicit-coin verifier lifts to
  a strict oracle-PPT `IP` verifier.
* `Cslib.Complexity.ExplicitCoinVerifier.map_coins_view`,
  `Cslib.Complexity.ExplicitCoinVerifier.map_accepted_view`,
  `Cslib.Complexity.ExplicitCoinVerifier.outcome_of_mem_support_view`: coin marginal, acceptance
  marginal, and chronological replay consistency of the honest-verifier view.
* `Cslib.Complexity.mem_IP_iff_exists_explicitCoinVerifier`: explicit-coin verifiers characterize
  `IP`.
* `Cslib.Complexity.hasHonestVerifierSimulation_iff_aborting`: abort-free strict-PPT simulation is
  equivalent to strict-PPT simulation aborting with probability at most `1 / 2`.
* `Cslib.Complexity.HVSZK_subset_IP`: `HVSZK ⊆ IP`.
* `Cslib.Complexity.PromiseBPP_subset_PromiseHVSZK`, `Cslib.Complexity.BPP_subset_HVSZK`:
  `PromiseBPP ⊆ PromiseHVSZK` and `BPP ⊆ HVSZK`.

## References

* [S. Goldwasser, S. Micali, C. Rackoff, *The knowledge complexity of interactive proof
  systems*][GoldwasserMicaliRackoff1989]
* [A. Sahai, S. Vadhan, *A Complete Problem for Statistical Zero Knowledge*][SahaiVadhan2003]
-/

public section

namespace Cslib.Complexity

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- The view of an explicit-coin honest verifier at a fixed instance: its complete private coin
tape, the chronological list of `(message, reply)` pairs exchanged with the prover, and its final
acceptance bit. -/
@[ext]
structure VerifierView where
  /-- The verifier's complete private coin tape. -/
  coins : List Bool
  /-- The verifier messages and full prover replies, in chronological order. -/
  history : Interaction.History
  /-- The verifier's final acceptance bit. -/
  accepted : Bool
  deriving DecidableEq

/-- Encode a `VerifierView` as the framed coin tape (`encBits`), the framed chronological
interaction history (a list of framed-message, reply pairs, matching `Interaction.encHistory`), and
the final acceptance bit (`encBool`). -/
enc_structure encVerifierView : VerifierView where
  coins : encBits, history : (encList (encProd encBits encBits)), accepted : encBool

/-- An interactive-proof verifier with an explicit private coin tape: a polynomial number of fair
bits `coinLength` and a deterministic word-query program `run` reading `(instance, coins)` in
strict deterministic oracle polynomial time. Because `WordQueryComp` cannot draw randomness, `run`
has no private coins beyond its second argument. -/
structure ExplicitCoinVerifier {α : Type} (enc : α ↪ List Bool) where
  /-- Number of uniformly random private coin bits, as a polynomial in the encoded input length. -/
  coinLength : Polynomial ℕ
  /-- Deterministic interactive verifier taking `(instance, coins)` and querying the prover. -/
  run : α × List Bool → WordQueryComp Unit Bool
  /-- `run` is realized by one finite-control deterministic multi-tape oracle Turing machine under
  a strict polynomial clock in the encoded `(instance, coins)` pair. -/
  isOraclePolyTimeOn_run : IsOraclePolyTimeOn (encProd enc encBits) encBool run

namespace ExplicitCoinVerifier

variable {α : Type} {enc : α ↪ List Bool}

/-- Lift an explicit-coin verifier to a `FunctionOracleComp` verifier by sampling a uniform private
coin tape of length `V.coinLength.eval (enc a).length` and running `V.run (a, r)`. -/
@[expose] noncomputable def toIP (V : ExplicitCoinVerifier enc) (a : α) :
    FunctionOracleComp Unit Bool := do
  let r ← ProbOracleComp.sample (BitString.sampleList (V.coinLength.eval (enc a).length))
  OracleComp.interpret ProbOracleComp.query (V.run (a, r))

/-- Every explicit-coin verifier is strict oracle PPT when its coin tape is sampled uniformly. -/
theorem isOraclePPTOn_toIP (V : ExplicitCoinVerifier enc) :
    IsOraclePPTOn enc encBool V.toIP := by
  have hlen : ComputableInPolyTime (fun a => V.coinLength.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval V.coinLength).comp
      (ComputableInPolyTime.encoding_length enc)
  exact (hlen.sampleList.isOraclePPTOn (Operation := Unit)).bind_with
    V.isOraclePolyTimeOn_run.isOraclePPTOn

/-- The honest verifier's view distribution when `V` interacts with `P` on instance `a`: sample a
uniform coin tape `r` of length `V.coinLength.eval (enc a).length`, run `V.run (a, r)` against `P`
from `P.init` while recording every query and full reply with `OracleComp.withTranscript`, and
reverse the newest-first log into chronological order. -/
@[expose] noncomputable def view (V : ExplicitCoinVerifier enc) (a : α) (P : Prover Unit) :
    PMF VerifierView :=
  (BitString.uniformList (V.coinLength.eval (enc a).length)).bind fun r =>
    ((OracleComp.interpret (OracleComp.withTranscript P.respond) (V.run (a, r))).run
      (P.init, [])).map fun (accepted, _, tr) =>
        ⟨r, (tr.map fun ⟨(_, m), y⟩ => (m, y)).reverse, accepted⟩

/-- Running a lifted deterministic word-query program against `P` agrees with interpreting it
directly with `P.respond`. -/
private theorem run_interpret_query {β : Type} (P : Prover Unit) (prog : WordQueryComp Unit β)
    (s : P.State) :
    P.run (OracleComp.interpret ProbOracleComp.query prog) s =
      (OracleComp.interpret P.respond prog).run s := by
  rw [Prover.run_eq_runWith, ProbOracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]

/-- The coin-tape marginal of the honest-verifier view is uniform of length
`V.coinLength.eval (enc a).length`. -/
theorem map_coins_view (V : ExplicitCoinVerifier enc) (a : α) (P : Prover Unit) :
    (V.view a P).map VerifierView.coins =
      BitString.uniformList (V.coinLength.eval (enc a).length) := by
  rw [view, PMF.map_bind]
  refine (congrArg (PMF.bind _) (funext fun r => ?_)).trans (PMF.bind_pure _)
  rw [PMF.map_comp]
  exact PMF.map_const _ r

/-- The acceptance-bit marginal of the honest-verifier view equals the output law of `V.toIP a`
interacting with `P`. -/
theorem map_accepted_view (V : ExplicitCoinVerifier enc) (a : α) (P : Prover Unit) :
    (V.view a P).map VerifierView.accepted = (P.run (V.toIP a) P.init).map Prod.fst := by
  rw [view, toIP, Prover.run_bind, Prover.run_sample, BitString.eval_sampleList, PMF.bind_map,
    PMF.map_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  dsimp only [Function.comp_apply]
  rw [run_interpret_query, ← OracleComp.run_interpret_withTranscript P.respond (V.run (a, r))
    P.init [], PMF.map_comp, PMF.map_comp]
  rfl

/-- Every view in the support of `V.view a P` has the declared coin length, and replaying
`V.run (a, v.coins)` against `v.history` in chronological order ends in `.done v.accepted`. -/
theorem outcome_of_mem_support_view {V : ExplicitCoinVerifier enc} {a : α} {P : Prover Unit}
    {v : VerifierView} (hv : v ∈ (V.view a P).support) :
    v.coins.length = V.coinLength.eval (enc a).length ∧
      Interaction.outcome (V.run (a, v.coins)) v.history = .done v.accepted := by
  supp_cases hv [view] with ⟨r, hr, ⟨b, s', tr⟩, htr, rfl⟩
  refine ⟨BitString.length_of_mem_support_uniformList hr, ?_⟩
  rw [Interaction.outcome,
    Interaction.after_of_mem_support_withTranscript P.respond (V.run (a, r)) P.init htr]

/-- Every strict oracle-PPT Boolean verifier is simulated by an `ExplicitCoinVerifier` with the
same acceptance probability against every stateful prover, via saved-coin replay. -/
theorem exists_of_isOraclePPTOn {verifier : α → FunctionOracleComp Unit Bool}
    (hV : IsOraclePPTOn enc encBool verifier) :
    ∃ V : ExplicitCoinVerifier enc, ∀ a (P : Prover Unit),
      acceptProb (V.toIP a) P = acceptProb (verifier a) P := by
  obtain ⟨k, Control, hfin, machine, c, d, hreplay, hlaw⟩ := hV.exists_savedCoins
  let _ := hfin
  let prog : α × List Bool → WordQueryComp Unit Bool := fun p =>
    (fun w => decide (w = [true])) <$>
      machine.runCoins (fun op word => OracleComp.query (op, word)) p.2 (enc p.1)
  have hswap : ComputableInPolyTime (fun p : α × List Bool => (p.2, enc p.1))
      (encProd enc encBits) (encProd encBits encBits) :=
    (ComputableInPolyTime.snd enc encBits).prod
      ((ComputableInPolyTime.of_eq (f := enc) (encOut := encBits) fun _ => rfl).comp
        (ComputableInPolyTime.fst enc encBits))
  have hdec : ComputableInPolyTime (fun w : List Bool => decide (w = [true])) encBits encBool := by
    polytime
  have hprog : IsOraclePolyTimeOn (encProd enc encBits) encBool prog := by
    apply IsOraclePPTOn.isOraclePolyTimeOn
    simpa only [prog, OracleComp.interpret_map, Turing.MultiTapePTM.interpret_runCoins,
      OracleComp.interpret_query] using (hreplay.preprocess hswap).map hdec
  refine ⟨⟨Polynomial.C c * (Polynomial.X + 1) ^ d, prog, hprog⟩, fun a P => ?_⟩
  have heval : (Polynomial.C c * (Polynomial.X + 1) ^ d).eval (enc a).length =
      c * ((enc a).length + 1) ^ d := by simp
  have h := congrArg (fun μ => μ.map (fun z => decide (z.1 = [true])) true)
    (hlaw a P.State P.respond P.init)
  simp only [acceptProb, toIP, heval, prog, OracleComp.interpret_map,
    Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query, Prover.run_eq_runWith,
    ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList, ProbOracleComp.runWith_map,
    PMF.map_bind, PMF.map_comp] at h ⊢
  refine h.symm.trans ?_
  congr 2 with z : 1
  obtain ⟨_ | _, _⟩ := z <;> rfl

end ExplicitCoinVerifier

/-- Explicit-coin verifiers capture `IP` with no loss of generality. -/
theorem mem_IP_iff_exists_explicitCoinVerifier {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ IP enc ↔ ∃ V : ExplicitCoinVerifier enc, IsInteractiveProof V.toIP A (2 / 3) (1 / 3) := by
  constructor
  · rintro ⟨verifier, hV, hproof⟩
    obtain ⟨V, hacc⟩ := ExplicitCoinVerifier.exists_of_isOraclePPTOn hV
    exact ⟨V, fun a ha => (hproof.complete a ha).imp fun P hP => (hacc a P).symm ▸ hP,
      fun a ha P => (hacc a P).symm ▸ hproof.sound a ha P⟩
  · rintro ⟨V, hproof⟩
    exact ⟨V.toIP, V.isOraclePPTOn_toIP, hproof⟩

/-- The verifier–prover pair `(V, P)` satisfies **honest-verifier statistical zero knowledge** on
`yes` with respect to `enc`: one uniform strict PPT simulator `S` and one negligible function
`error` bound the statistical distance between `ProbComp.eval (S a)` and `V.view a (P a)` by
`error (enc a).length` for every `a ∈ yes`. -/
@[expose] def HasHonestVerifierSimulation {α : Type} (enc : α ↪ List Bool) (yes : Set α)
    (V : ExplicitCoinVerifier enc) (P : α → Prover Unit) : Prop :=
  ∃ (S : α → ProbComp VerifierView) (error : ℕ → ℝ≥0),
    IsPPTOn enc encVerifierView S ∧
    Crypto.Negligible error ∧
    ∀ a ∈ yes, CloseTo (ProbComp.eval (S a)) (V.view a (P a)) (error (enc a).length)

/-- Permitting a strict PPT simulator to abort (`none`) with probability at most `1 / 2` and
conditioning on non-failure (`OracleComp.totalConditionedSome`) is equivalent to abort-free strict
PPT simulation: repeating the aborting simulator `(enc a).length` times reduces the failure
probability to at most `(1 / 2) ^ (enc a).length`. -/
theorem hasHonestVerifierSimulation_iff_aborting {α : Type} (enc : α ↪ List Bool) (yes : Set α)
    (V : ExplicitCoinVerifier enc) (P : α → Prover Unit) :
    HasHonestVerifierSimulation enc yes V P ↔
      ∃ (S : α → ProbComp (Option VerifierView)) (error : ℕ → ℝ≥0),
        IsPPTOn enc (encSilentOption encVerifierView) S ∧
        Crypto.Negligible error ∧
        ∀ a ∈ yes, ProbComp.eval (S a) none ≤ 1 / 2 ∧
          CloseTo (OracleComp.totalConditionedSome (S a))
            ((V.view a (P a)).map some) (error (enc a).length) := by
  constructor
  · rintro ⟨S, error, hS, hneg, hsim⟩
    refine ⟨fun a => some <$> S a, error,
      hS.map (ComputableInPolyTime.optionSome encVerifierView), hneg, fun a ha => ⟨?_, ?_⟩⟩
    · rw [ProbComp.eval_map, PMF.map_apply, tsum_eq_zero_iff.mpr fun _ => by simp]
      exact zero_le
    · rw [OracleComp.totalConditionedSome_map_some]
      exact (hsim a ha).map some
  · rintro ⟨S, error, hS, hneg, hsim⟩
    let fallback : VerifierView := ⟨[], [], false⟩
    let unwrap : Option (Option VerifierView) → VerifierView := fun oo =>
      oo.elim fallback fun o => o.getD fallback
    have hunwrap : ComputableInPolyTime unwrap
        (encSilentOption (encSilentOption encVerifierView)) encVerifierView :=
      ComputableInPolyTime.optionElimWithInput .id' (.const fallback)
        ((ComputableInPolyTime.snd _ _).optionGetDWithInput (.const fallback))
    have hretry := (hS.retry (ComputableInPolyTime.optionIsSome .id')
      (ComputableInPolyTime.encoding_length enc)).map hunwrap
    refine ⟨fun a => unwrap <$> OracleComp.retry (fun o : Option VerifierView => o.isSome = true)
        (S a) (enc a).length,
      fun n => (1 / 2 : ℝ≥0) ^ n + error n, hretry,
      (Crypto.negligible_geometric (by norm_num)).add hneg, fun a ha => ?_⟩
    obtain ⟨habort, hclose⟩ := hsim a ha
    have h1 := OracleComp.closeTo_retrySome_totalConditionedSome (S a) (enc a).length habort
    have hmap := (h1.trans hclose).map fun o : Option VerifierView => o.getD fallback
    have hlhs : ProbComp.eval (unwrap <$> OracleComp.retry
        (fun o : Option VerifierView => o.isSome = true) (S a) (enc a).length) =
        (ProbComp.eval (OracleComp.retrySome (S a) (enc a).length)).map
          (fun o => o.getD fallback) := by
      rw [OracleComp.retrySome, ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
      congr 1 with oo : 1
      cases oo <;> rfl
    have hrhs : ((V.view a (P a)).map some).map (fun o => o.getD fallback) = V.view a (P a) := by
      rw [PMF.map_comp]
      exact PMF.map_id _
    rw [← hlhs, hrhs] at hmap
    refine hmap.mono (le_of_eq ?_)
    push_cast
    rfl

/-- **Honest-verifier statistical zero knowledge for promise problems**: the promise problems with
an explicit-coin polynomial-time interactive verifier `V` and an honest prover family `P` having
completeness `2 / 3`, soundness error `1 / 3` against all provers, and honest-verifier statistical
simulation on all yes-instances (`HasHonestVerifierSimulation`). One honest prover per instance
both convinces `V` and is simulated. -/
@[expose] def PromiseHVSZK {α : Type} (enc : α ↪ List Bool) : Set (PromiseProblem α) :=
  {X | ∃ (V : ExplicitCoinVerifier enc) (P : α → Prover Unit),
    (∀ a ∈ X.yes, 2 / 3 ≤ acceptProb (V.toIP a) (P a)) ∧
    (∀ a ∈ X.no, ∀ P', acceptProb (V.toIP a) P' ≤ 1 / 3) ∧
    HasHonestVerifierSimulation enc X.yes V P}

/-- **Honest-verifier statistical zero knowledge for languages**: the decision problems whose total
promise belongs to `PromiseHVSZK`. -/
@[expose] def HVSZK {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | PromiseProblem.ofSet A ∈ PromiseHVSZK enc}

/-- Forgetting the simulator yields an interactive proof: `HVSZK ⊆ IP`. -/
theorem HVSZK_subset_IP {α : Type} (enc : α ↪ List Bool) : HVSZK enc ⊆ IP enc := by
  rintro A ⟨V, P, hc, hs, -⟩
  exact ⟨V.toIP, V.isOraclePPTOn_toIP, ⟨fun a ha => ⟨P a, hc a ha⟩, hs⟩⟩

/-- **`PromiseBPP ⊆ PromiseHVSZK`**: a bounded-error decider runs with no prover messages, and the
simulator samples the same uniform coin tape and evaluates the decider with zero error. -/
theorem PromiseBPP_subset_PromiseHVSZK {α : Type} (enc : α ↪ List Bool) :
    PromiseBPP enc ⊆ PromiseHVSZK enc := by
  rintro X ⟨p, dec, hdec, hX⟩
  let V : ExplicitCoinVerifier enc := ⟨p, fun x => pure (dec x), hdec.isOraclePolyTimeOn⟩
  have hlen : ComputableInPolyTime (fun a => p.eval (enc a).length) enc encUnary :=
    (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length enc)
  have hmk : ComputableInPolyTime (fun x : α × List Bool => VerifierView.mk x.2 [] (dec x))
      (encProd enc encBits) encVerifierView := by
    polytime
  have hacc (a : α) (P : Prover Unit) :
      acceptProb (V.toIP a) P =
        acceptCount dec a (p.eval (enc a).length) / 2 ^ p.eval (enc a).length := by
    simp only [acceptProb, ExplicitCoinVerifier.toIP, V, OracleComp.interpret_pure,
      Prover.run_bind, Prover.run_sample, Prover.run_pure, BitString.eval_sampleList,
      PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    exact BitString.uniformList_map_apply _ _ true
  refine ⟨V, fun _ => Prover.const [], fun a ha => ?_, fun a ha P => ?_,
    fun a => (fun r => VerifierView.mk r [] (dec (a, r))) <$>
      BitString.sampleList (p.eval (enc a).length),
    fun _ => 0, IsPPTOn.of_seeded hlen hmk, Crypto.negligible_zero, fun a _ => ?_⟩
  · rw [hacc]
    have h := boundedErrorAt_true_iff.1 ((hX a).1 ha)
    exact_mod_cast (ENNReal.natCast_div_le_natCast_div_iff (a := 2) (b := 3)
      (d := 2 ^ p.eval (enc a).length) three_ne_zero (pow_pos two_pos _).ne').mpr (by omega)
  · rw [hacc]
    have h := boundedErrorAt_false_iff.1 ((hX a).2 ha)
    exact_mod_cast (ENNReal.natCast_div_le_natCast_div_iff (c := 1) (d := 3)
      (b := 2 ^ p.eval (enc a).length) (pow_pos two_pos _).ne' three_ne_zero).mpr (by omega)
  · have heq : ProbComp.eval ((fun r => VerifierView.mk r [] (dec (a, r))) <$>
        BitString.sampleList (p.eval (enc a).length)) = V.view a (Prover.const []) := by
      rw [ProbComp.eval_map, BitString.eval_sampleList, ExplicitCoinVerifier.view]
      simp only [V, OracleComp.interpret_pure, StateT.run_pure,
        Probability.PMF.monad_pure_eq_pure, PMF.pure_map, List.map_nil, List.reverse_nil]
      rfl
    rw [heq, ENNReal.coe_zero]
    exact CloseTo.refl _

/-- **`BPP ⊆ HVSZK`**: specializing `PromiseBPP_subset_PromiseHVSZK` to total languages. -/
theorem BPP_subset_HVSZK {α : Type} (enc : α ↪ List Bool) : BPP enc ⊆ HVSZK enc :=
  fun _ hA => PromiseBPP_subset_PromiseHVSZK enc hA

end Cslib.Complexity
