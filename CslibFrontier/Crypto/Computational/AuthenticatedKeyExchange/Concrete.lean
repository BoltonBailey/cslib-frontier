/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.AuthenticatedKeyExchange.Static
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Complexity.Classes.AverageCase.Ensemble
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete security bounds and separations for authenticated key exchange

Packages `Cslib.Crypto.AKE` (`Protocol.run`, `Protocol.staticAdvantage`,
`Protocol.StaticallySecure`) into `Game.IndistinguishableWithin` bounds, concrete-to-asymptotic
bridges, guard-isolation and query-threshold theorems, and parametric `3`-query `IsOraclePPT`
attacks in the guarded, bounded-message word model ([BonehShoup2023], §21.9, pp. 885–888; remaining
a milestone toward Definition 21.1 since §18.1.1 round bounds and unguarded security remain open,
#5670):

* **Concrete predicates and asymptotic bridges:** `Protocol.idealAdvantage`,
  `Protocol.IdealSecureWithin`, `Protocol.StaticallySecureWithin`, and zero-loss recovery of
  `Protocol.StaticallySecure` from `Game.WithinQueries` (`Protocol.StaticallySecureWith` follows
  directly from `Game.Indistinguishable.of_queryBounded`). While
  `Protocol.IdealSecureWithin` and `Protocol.StaticallySecureWithin` quantify over arbitrary
  `{Within}`, the positive theorems here are purely query-bounded or hold uniformly for all
  `{Within}`; callers instantiating `{Within}` with time-based predicates such as
  `Game.WithinOracleTime` or `Game.WithinTimeAndQueries` inherit `ComputesOracleInTime`'s
  unbounded control-state, work-tape, and description-size caveat (#5285) and empty-auxiliary
  restriction (`aux = []`, #11287).
* **Guard isolation (`Protocol.TooLong`):** `challenger_preserves_boundedLengths` proves that
  `Protocol.run` only queries protocol algorithms on `Protocol.AdmissibleStepInput` inputs, so
  concrete security transfers across arbitrary changes on `TooLong` words
  (`eval_run_eq_of_step_eq_admissible`), and `idealSecureWithin_zero_of_no_finished_admissible`
  gives `0` advantage whenever no admissible step finishes, even if the unguarded step leaks on
  `TooLong` inputs.
* **Sharp `q ≤ 2` vs `q = 3` query threshold:** `idealSecureWithin_two_queries` proves exact
  `0` advantage for every protocol, idealization, and `2`-query adversary (`Game.WithinQueries`),
  contrasted with `3`-query `IsOraclePPT` attacks achieving exact `1` and `1 - 2 ^ (-m)`.
* **Self-partner finishing security and singleton key spaces:**
  `staticAdvantage_fresh_eq_zero_of_freshUserKey` and
  `staticallySecureWithin_zero_of_freshUserKey` give `0` advantage over arbitrary `{Within}` for
  `Protocol.OutputsFreshUserKey` protocols (a degenerate self-partner class where finishing steps
  name `input.user`, rather than a distinct registered peer), and
  `staticAdvantage_fresh_eq_zero_of_keyLength_zero` handles arbitrary self-partner
  (`out.partner = input.user`) steps at `keyLength n = 0`.
* **Parametric `3`-query attacks and `Idealization.exposed` separation:** `singleDeliverAdv`,
  `singleDeliverErrorAdv`, and `singleDeliverPredictAdv` yield exact `= 1` unregistered-partner
  refutations, exact `= 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` predictable-key breaks, and an exact
  `1` vs `0` separation for `Idealization.exposed`.

## Main definitions

* `Cslib.Crypto.AKE.Protocol.idealAdvantage`: distinguishing advantage against arbitrary
  `Idealization` schedules.
* `Cslib.Crypto.AKE.Protocol.realExperiment`, `Cslib.Crypto.AKE.Protocol.idealExperiment`: game
  views passed to `Game.IndistinguishableWithin`.
* `Cslib.Crypto.AKE.Protocol.IdealSecureWithin`, `Cslib.Crypto.AKE.Protocol.StaticallySecureWithin`:
  resource-indexed concrete security predicates over arbitrary `{Within}`.
* `Cslib.Crypto.AKE.Protocol.AdmissibleStepInput`, `Cslib.Crypto.AKE.Challenger.BoundedLengths`:
  `Protocol.TooLong` input admissibility and challenger reachability invariant.
* `Cslib.Crypto.AKE.Protocol.OutputsFreshUserKey`: self-partnered uniform-key protocol property.
* `Cslib.Crypto.AKE.singleDeliverAdv`, `Cslib.Crypto.AKE.singleDeliverErrorAdv`,
  `Cslib.Crypto.AKE.singleDeliverPredictAdv`: parametric `3`-query active AKE distinguishers.

## Main results

* `Cslib.Crypto.AKE.Protocol.staticallySecure_of_queryBounded`: concrete-to-asymptotic bridge.
* `Cslib.Crypto.AKE.challenger_preserves_boundedLengths`,
  `Cslib.Crypto.AKE.eval_run_eq_of_step_eq_admissible`,
  `Cslib.Crypto.AKE.idealSecureWithin_zero_of_no_finished_admissible`: guard-isolation invariance.
* `Cslib.Crypto.AKE.idealSecureWithin_two_queries`: unconditional `q ≤ 2` zero advantage.
* `Cslib.Crypto.AKE.staticAdvantage_fresh_eq_zero_of_freshUserKey`,
  `Cslib.Crypto.AKE.staticallySecureWithin_zero_of_freshUserKey`,
  `Cslib.Crypto.AKE.staticAdvantage_fresh_eq_zero_of_keyLength_zero`: zero advantage for
  self-partnered fresh or `0`-bit-key steps.
* `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_unregistered_eq_one`,
  `Cslib.Crypto.AKE.not_staticallySecureWithin_of_unregisteredPartner`,
  `Cslib.Crypto.AKE.not_staticallySecure_of_unregisteredPartner`,
  `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_predictableKey_fresh_eq`,
  `Cslib.Crypto.AKE.staticAdvantage_singleDeliver_predictableKey_ge`,
  `Cslib.Crypto.AKE.not_staticallySecureWithin_of_predictableKey`,
  `Cslib.Crypto.AKE.not_staticallySecure_of_predictableKey`: concrete and asymptotic refutations.
* `Cslib.Crypto.AKE.idealSecureWithin_vulnerable_exposed`,
  `Cslib.Crypto.AKE.idealAdvantage_vulnerable_unexposed_eq_one`: `Idealization.exposed`
  separation.

## Implementation notes

`Protocol.AdmissibleStepInput` and `Challenger.BoundedLengths` are `Prop`-valued structures with
named fields describing the `Protocol.TooLong` guard invariant. Zero-advantage theorems share the
`Challenger.stripIdeal` state abstraction (`eval_run_stripIdeal_eq_none`), which erases
Experiment 1 classification, effective-key, and finished-key fields so both experiments match
`strippedChallenger`. All parametric `3`-query attacks are written through the reducible
abbreviations `singleDeliverErrorAdv` and `singleDeliverPredictAdv` and evaluated once via
`eval_singleDeliverAdv`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 21.9, Definition 21.1, pp. 885–888.
-/

public section

namespace Cslib.Crypto.AKE

open Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete advantage and resource-indexed security predicates -/

section ConcretePredicates

variable (P : Protocol)

/-- Distinguishing advantage between Experiment 0 (`ideal = none`) and Experiment 1
(`ideal = some (idl n)`) for an arbitrary idealization schedule `idl`. -/
@[expose] noncomputable def Protocol.idealAdvantage (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (P.run none adversary n))
    (ProbComp.eval (P.run (some (idl n)) adversary n))

/-- `Protocol.idealAdvantage` at `{ partner := pf n }` reduces definitionally to
`Protocol.staticAdvantage`. -/
@[simp] theorem Protocol.idealAdvantage_partner_eq_staticAdvantage
    (pf : PartnerFunction) (adversary : Adversary) (n : ℕ) :
    P.idealAdvantage (fun k => { partner := pf k }) adversary n =
      P.staticAdvantage pf adversary n :=
  rfl

/-- Real-world experiment distribution of AKE protocol `P` (evaluated at `n`). -/
noncomputable abbrev Protocol.realExperiment (adversary : Adversary) (n : ℕ) : Game :=
  ProbComp.eval (P.run none adversary n)

/-- Ideal-world experiment distribution of AKE protocol `P` under schedule `idl` at `n`. -/
noncomputable abbrev Protocol.idealExperiment (idl : ℕ → Idealization)
    (adversary : Adversary) (n : ℕ) : Game :=
  ProbComp.eval (P.run (some (idl n)) adversary n)

/-- Concrete `(Within, ε)` security of `P` against idealization schedule `idl`. -/
abbrev Protocol.IdealSecureWithin (idl : ℕ → Idealization)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment (P.idealExperiment idl) Within ε

/-- Concrete `(Within, ε)` static security of `P` with respect to partner function `pf` (leaving
`Idealization.exposed` at its default `false`). -/
abbrev Protocol.StaticallySecureWithin (pf : PartnerFunction)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop)
    (ε : ℕ → Resource → ℝ≥0) : Prop :=
  Game.IndistinguishableWithin P.realExperiment
    (P.idealExperiment fun k => { partner := pf k }) Within ε

end ConcretePredicates

/-! ### Concrete-to-asymptotic recovery (`StaticallySecure`) -/

/-- Query-bounded concrete security with a polynomial-time partner function recovers
`Protocol.StaticallySecure`. -/
theorem Protocol.staticallySecure_of_queryBounded {P : Protocol} (pf : PartnerFunction)
    (hpf : ComputableInPolyTime (fun input : ℕ × List LogEntry => pf input.1 input.2)
      (encProd encUnary encLog) encClassification)
    {ε : ℕ → ℕ → ℝ≥0}
    (h : Game.IndistinguishableWithin P.realExperiment
      (P.idealExperiment fun k => { partner := pf k }) Game.WithinQueries ε)
    (hneg : ∀ Q : ℕ → ℕ, PolynomiallyBounded Q → Negligible (fun n => ε n (Q n))) :
    P.StaticallySecure :=
  ⟨pf, hpf, Game.Indistinguishable.of_queryBounded ε h hneg⟩

/-! ### Stateful run bridge and challenger invariant helpers -/

private theorem eval_protocol_run_eq_bind_runWith (P : Protocol) (ideal : Option Idealization)
    (adversary : Adversary) (n : ℕ) :
    ProbComp.eval (P.run ideal adversary n) =
      (ProbComp.eval (P.ttpInit n)).bind fun ttp =>
        (ProbOracleComp.runWith (fun q s => ProbComp.eval (challenger P n ideal q s))
          (adversary n []) { ttp }).map Prod.fst := by
  simp only [Protocol.run, pmf_norm, ← PMF.bind_pure_comp,
    ProbOracleComp.eval_run_interpret_eq_runWith]

private theorem eval_runWith_handler_eq {P₁ P₂ : Protocol} {n : ℕ}
    (h₁ h₂ : Op × List Bool → Challenger → PMF (List Bool × Challenger))
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (represent : Challenger → Challenger)
    (hrep_init : ∀ ttp : List Bool, represent { ttp } = { ttp })
    (invariant : Challenger → Prop)
    (hinv_init : ∀ ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support, invariant { ttp })
    (hpreserve : ∀ q s, invariant s → ∀ ans s', (ans, s') ∈ (h₁ q s).support → invariant s')
    (hstep : ∀ q s, invariant s →
      (h₁ q s).map (fun (a, s') => (a, represent s')) = h₂ q (represent s))
    (adversary : Adversary) :
    (ProbComp.eval (P₁.ttpInit n)).bind (fun ttp =>
      (ProbOracleComp.runWith h₁ (adversary n []) { ttp }).map Prod.fst) =
    (ProbComp.eval (P₂.ttpInit n)).bind (fun ttp =>
      (ProbOracleComp.runWith h₂ (adversary n []) { ttp }).map Prod.fst) := by
  rw [htp]
  refine PMF.bind_congr_on_support _ _ _ fun ttp htt => ?_
  simpa [hrep_init] using ProbOracleComp.runWith_map_fst_of_invariant h₁ h₂ represent
    invariant hpreserve hstep (adversary n []) { ttp } (hinv_init ttp (htp ▸ htt))

private theorem eval_run_eq_of_challenger_invariant {P₁ P₂ : Protocol}
    {ideal₁ ideal₂ : Option Idealization} {n : ℕ}
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (invariant : Challenger → Prop)
    (hinv_init : ∀ ttp ∈ (ProbComp.eval (P₁.ttpInit n)).support, invariant { ttp })
    (hpreserve : ∀ q s, invariant s → ∀ ans s',
      (ans, s') ∈ (ProbComp.eval (challenger P₁ n ideal₁ q s)).support → invariant s')
    (hstep : ∀ q s, invariant s →
      ProbComp.eval (challenger P₁ n ideal₁ q s) = ProbComp.eval (challenger P₂ n ideal₂ q s))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal₁ adversary n) = ProbComp.eval (P₂.run ideal₂ adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  exact eval_runWith_handler_eq _ _ htp id (fun _ => rfl) invariant hinv_init hpreserve
    (fun q s hs => (PMF.map_id _).trans (hstep q s hs)) adversary

/-! ### Bounded-input invariant and `Protocol.TooLong` guard isolation -/

/-- A `StepInput` whose parameter matches `n` and whose identities, long-term key, instance state,
and incoming message satisfy `P.sizeBound n`. Every `P.step` call performed by `challenger` lies
within `AdmissibleStepInput`. -/
structure Protocol.AdmissibleStepInput (P : Protocol) (n : ℕ) (input : StepInput) : Prop where
  /-- The step input carries security parameter `n`. -/
  parameter_eq : input.parameter = n
  /-- The owning user identity fits within `P.sizeBound n`. -/
  not_tooLong_user : ¬ P.TooLong n input.user
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : input.longTermKey.length ≤ P.sizeBound n
  /-- The local instance state fits within `P.sizeBound n`. -/
  state_length_le : input.state.length ≤ P.sizeBound n
  /-- The incoming message fits within `P.sizeBound n`. -/
  not_tooLong_message : ¬ P.TooLong n input.message

/-- Reachability invariant for a single honest user record in `Challenger.BoundedLengths`: its
identity and long-term key both fit within `P.sizeBound n`. -/
structure HonestUser.BoundedLengths (P : Protocol) (n : ℕ) (u : HonestUser) : Prop where
  /-- The user identity fits within `P.sizeBound n`. -/
  not_tooLong_id : ¬ P.TooLong n u.id
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : u.longTermKey.length ≤ P.sizeBound n

/-- Reachability invariant for a single session instance in `Challenger.BoundedLengths`: its owning
user identity, long-term key, and local state fit within `P.sizeBound n`. -/
structure Instance.BoundedLengths (P : Protocol) (n : ℕ) (inst : Instance) : Prop where
  /-- The owning user identity fits within `P.sizeBound n`. -/
  not_tooLong_user : ¬ P.TooLong n inst.user
  /-- The long-term key fits within `P.sizeBound n`. -/
  longTermKey_length_le : inst.longTermKey.length ≤ P.sizeBound n
  /-- The local instance state fits within `P.sizeBound n`. -/
  state_length_le : inst.state.length ≤ P.sizeBound n

/-- Reachability invariant maintained by `challenger P n ideal`: every honest user record and every
created instance carries identities, long-term keys, and local state within `P.sizeBound n`, and
every instance belongs to a registered user. -/
structure Challenger.BoundedLengths (P : Protocol) (n : ℕ) (s : Challenger) : Prop where
  /-- Every registered honest user satisfies `HonestUser.BoundedLengths`. -/
  honest : ∀ u ∈ s.honest, u.BoundedLengths P n
  /-- Every created instance satisfies `Instance.BoundedLengths`. -/
  instances : ∀ inst ∈ s.instances, inst.BoundedLengths P n
  /-- Every created instance belongs to a registered user in `s`. -/
  instance_isRegistered : ∀ inst ∈ s.instances, s.isRegistered inst.user = true

private theorem Challenger.BoundedLengths.init (P : Protocol) (n : ℕ) (ttp : List Bool) :
    Challenger.BoundedLengths P n { ttp } := by
  constructor <;> simp

private theorem Challenger.BoundedLengths.admissibleStepInput {P : Protocol} {n : ℕ}
    {s : Challenger} (hs : Challenger.BoundedLengths P n s) {i : ℕ} {inst : Instance}
    {msg : List Bool} (hget : s.instances[i]? = some inst) (hlong : ¬ P.TooLong n msg) :
    P.AdmissibleStepInput n ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩ :=
  let hi := hs.instances inst (List.mem_of_getElem? hget)
  ⟨rfl, hi.not_tooLong_user, hi.longTermKey_length_le, hi.state_length_le, hlong⟩

private theorem Challenger.BoundedLengths.set_instance {P : Protocol} {n : ℕ} {s : Challenger}
    (hs : Challenger.BoundedLengths P n s) {i : ℕ} {inst inst' : Instance} {l : List LogEntry}
    (hget : s.instances[i]? = some inst) (hu : inst'.user = inst.user)
    (hk : inst'.longTermKey = inst.longTermKey) (hst : inst'.state.length ≤ P.sizeBound n) :
    Challenger.BoundedLengths P n ⟨s.ttp, s.honest, s.corrupt, s.instances.set i inst', l⟩ :=
  let hmem := List.mem_of_getElem? hget
  let hi := hs.instances inst hmem
  ⟨hs.honest, fun j hj => (List.mem_or_eq_of_mem_set hj).elim (hs.instances j)
    (· ▸ ⟨hu ▸ hi.not_tooLong_user, hk ▸ hi.longTermKey_length_le, hst⟩),
    fun j hj => (List.mem_or_eq_of_mem_set hj).elim (hs.instance_isRegistered j) fun h =>
      h ▸ (hu ▸ hs.instance_isRegistered inst hmem : s.isRegistered inst'.user = true)⟩

section GuardIsolation

variable (P : Protocol) (n : ℕ)

private theorem challenger_deliver_of_not_running_admissible {P : Protocol} {n : ℕ}
    {ideal : Option Idealization} {req : List Bool} {s : Challenger}
    (h : ¬ ∃ inst, s.instances[(undelimit req).length]? = some inst ∧
      inst.phase = .running ∧ ¬ P.TooLong n (dropDelimited req)) :
    challenger P n ideal (.deliver, req) s = pure ([], s) := by
  cases hget : s.instances[(undelimit req).length]? with
  | none => exact challenger_deliver_of_getElem?_eq_none P n ideal req s hget
  | some inst =>
    by_cases hrun : inst.phase = .running
    · exact challenger_deliver_of_tooLong P n ideal req s
        (by_contra fun hl => h ⟨inst, hget, hrun, hl⟩)
    · exact challenger_deliver_of_not_running P n ideal req s inst hget hrun

/-- `challenger P n ideal` preserves `Challenger.BoundedLengths P n` on every transition. -/
theorem challenger_preserves_boundedLengths (ideal : Option Idealization)
    (q : Op × List Bool) (s : Challenger) (hs : Challenger.BoundedLengths P n s)
    (ans : List Bool) (s' : Challenger)
    (hmem : (ans, s') ∈ (ProbComp.eval (challenger P n ideal q s)).support) :
    Challenger.BoundedLengths P n s' := by
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest =>
    supp_cases hmem [challenger_registerHonest, apply_ite ProbComp.eval] with
      ⟨_, rfl, rfl⟩ | ⟨hbad, out, hout, _, rfl⟩
    · exact hs
    · exact ⟨fun u hu => (List.mem_append.mp hu).elim (hs.honest u) fun hnew =>
        List.mem_singleton.mp hnew ▸ ⟨fun hl => hbad (.inr hl),
          P.registerHonest_output_length ⟨n, s.ttp, req, []⟩ _ hout⟩,
        hs.instances, fun inst hi => by
          have := hs.instance_isRegistered inst hi
          simp only [Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
            Challenger.isCorrupt, Bool.or_eq_true, List.contains_iff_mem, List.find?_isSome,
            List.mem_append] at this ⊢
          grind⟩
  | registerCorrupt =>
    supp_cases hmem [challenger_registerCorrupt, apply_ite ProbComp.eval] with
      ⟨_, rfl, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact hs
    · exact ⟨hs.honest, hs.instances, fun inst hi => by
        have := hs.instance_isRegistered inst hi
        simp only [Challenger.isRegistered, Challenger.isCorrupt, Challenger.isHonest,
          Challenger.findHonest, Bool.or_eq_true, List.contains_iff_mem, List.mem_append] at this ⊢
        exact this.imp_right Or.inl⟩
  | init role =>
    cases hfind : s.findHonest req <;> supp_cases hmem [challenger_init, hfind]
    · exact hs
    · rename_i u
      have huB := hs.honest u (List.mem_of_find?_eq_some hfind)
      exact ⟨hs.honest,
        fun inst hi => (List.mem_append.mp hi).elim (hs.instances inst) fun hnew =>
          List.mem_singleton.mp hnew ▸ ⟨huB.not_tooLong_id, huB.longTermKey_length_le, by simp⟩,
        fun inst hi => (List.mem_append.mp hi).elim (hs.instance_isRegistered inst) fun hnew => by
          rw [List.mem_singleton.mp hnew]
          change s.isRegistered u.id = true
          simp [Challenger.isRegistered, Challenger.isHonest,
            show u.id = req by simpa [Challenger.findHonest] using List.find?_some hfind, hfind]⟩
  | deliverTTP =>
    supp_cases hmem [challenger_deliverTTP, apply_ite ProbComp.eval] <;>
      exact ⟨hs.honest, hs.instances, hs.instance_isRegistered⟩
  | deliver =>
    by_cases h : ∃ inst, s.instances[(undelimit req).length]? = some inst ∧
        inst.phase = .running ∧ ¬ P.TooLong n (dropDelimited req)
    · obtain ⟨inst, hget, hrun, hlong⟩ := h
      supp_cases hmem [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong] with
        ⟨out, hout, hmem'⟩
      split_ifs at hmem' <;> [cases ideal; skip] <;> supp_cases hmem'
      all_goals try rw [List.set_set]
      all_goals exact hs.set_instance hget rfl rfl (by simpa using P.step_state_length _ out hout)
    · supp_cases hmem [challenger_deliver_of_not_running_admissible h]
      exact hs

end GuardIsolation

/-- **Guard-isolation equivalence:** two protocols whose `ttpInit`, `sizeBound`, and guarded
oracle algorithms (`¬ TooLong` / `AdmissibleStepInput`, on the active `TTPInput` fields) agree
induce identical `Protocol.run` distributions for every adversary, regardless of arbitrary
divergence on `Protocol.TooLong` inputs or `keyLength` when no admissible step finishes. -/
theorem eval_run_eq_of_step_eq_admissible (P₁ P₂ : Protocol) (ideal : Option Idealization)
    (n : ℕ) (hsb : P₁.sizeBound n = P₂.sizeBound n)
    (htp : ProbComp.eval (P₁.ttpInit n) = ProbComp.eval (P₂.ttpInit n))
    (hregH : ∀ input : TTPInput, input.parameter = n → ¬ P₁.TooLong n input.user →
      input.message = [] →
      ProbComp.eval (P₁.registerHonest input) = ProbComp.eval (P₂.registerHonest input))
    (hregC : ∀ input : TTPInput, input.parameter = n →
      ¬ P₁.TooLong n input.user → ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.registerCorrupt input) = ProbComp.eval (P₂.registerCorrupt input))
    (http : ∀ input : TTPInput, input.parameter = n → input.user = [] →
      ¬ P₁.TooLong n input.message →
      ProbComp.eval (P₁.ttpStep input) = ProbComp.eval (P₂.ttpStep input))
    (hstep : ∀ input : StepInput, P₁.AdmissibleStepInput n input →
      ProbComp.eval (P₁.step input) = ProbComp.eval (P₂.step input))
    (adversary : Adversary) :
    ProbComp.eval (P₁.run ideal adversary n) = ProbComp.eval (P₂.run ideal adversary n) := by
  refine eval_run_eq_of_challenger_invariant htp (Challenger.BoundedLengths P₁ n)
    (fun ttp _ => Challenger.BoundedLengths.init P₁ n ttp)
    (challenger_preserves_boundedLengths P₁ n ideal) (fun q s hs => ?_) adversary
  have htl (w : List Bool) : P₁.TooLong n w ↔ P₂.TooLong n w := by simp only [Protocol.TooLong, hsb]
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest =>
    simp only [challenger_registerHonest, htl]
    by_cases hbad : s.isRegistered req = true ∨ P₂.TooLong n req <;> simp only [hbad, ↓reduceIte]
    simp only [ProbComp.eval_bind,
      hregH ⟨n, s.ttp, req, []⟩ rfl (fun h => hbad (.inr ((htl _).mp h))) rfl]
  | registerCorrupt =>
    simp only [challenger_registerCorrupt, htl]
    by_cases hbad : s.isHonest (undelimit req) = true ∨ P₂.TooLong n (undelimit req) ∨
        P₂.TooLong n (dropDelimited req) <;> simp only [hbad, ↓reduceIte]
    simp only [ProbComp.eval_bind, hregC ⟨n, s.ttp, undelimit req, dropDelimited req⟩ rfl
      (fun h => hbad (.inr (.inl ((htl _).mp h)))) (fun h => hbad (.inr (.inr ((htl _).mp h))))]
  | init role => simp [challenger_init]
  | deliverTTP =>
    simp only [challenger_deliverTTP, htl]
    by_cases hbad : P₂.TooLong n req <;> simp only [hbad, ↓reduceIte]
    simp only [ProbComp.eval_bind, http ⟨n, s.ttp, [], req⟩ rfl rfl (by rwa [htl])]
  | deliver =>
    by_cases h : ∃ inst, s.instances[(undelimit req).length]? = some inst ∧
        inst.phase = .running ∧ ¬ P₁.TooLong n (dropDelimited req)
    · obtain ⟨inst, hget, hrun, hlong⟩ := h
      have hseq := hstep _ (hs.admissibleStepInput hget hlong)
      simp only [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong,
        challenger_deliver_of_running _ _ _ _ _ inst hget hrun (by rwa [← htl]),
        ProbComp.eval_bind, hseq]
      refine PMF.bind_congr_on_support _ _ _ fun out hout2 => by
        by_cases hfin : out.phase = .finished
        · cases ideal <;> simp [hfin, effectiveKey,
            (P₁.key_length _ out (hseq.symm ▸ hout2) hfin).symm.trans
              (P₂.key_length _ out hout2 hfin)]
        · simp [hfin]
    · rw [challenger_deliver_of_not_running_admissible h,
        challenger_deliver_of_not_running_admissible (by simpa only [htl] using h)]

/-! ### Sharp `q ≤ 2` unconditional zero-advantage query threshold -/

private structure TwoQueryInv (rem : ℕ) (s : Challenger) : Prop where
  rem_le : rem ≤ 2
  honest_eq_nil : 2 ≤ rem → s.honest = []
  instances_eq_nil : 1 ≤ rem → s.instances = []

private theorem challenger_twoQueryInv_step (P : Protocol) (n : ℕ) (idl : Idealization)
    (rem : ℕ) (q : Op × List Bool) (s : Challenger) (h : TwoQueryInv (rem + 1) s) :
    challenger P n none q s = challenger P n (some idl) q s ∧
      ∀ ans s', (ans, s') ∈ (ProbComp.eval (challenger P n none q s)).support →
        TwoQueryInv rem s' := by
  have hnone : ∀ i : ℕ, s.instances[i]? = none := fun i => by simp [h.instances_eq_nil (by omega)]
  have hrem_le : rem + 1 ≤ 2 := h.rem_le
  refine ⟨by rcases q with ⟨_ | _ | _ | _ | _, req⟩ <;>
      simp [challenger_registerHonest, challenger_registerCorrupt, challenger_init,
        challenger_deliverTTP, challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _)],
    fun ans s' hm => ⟨by omega, fun _ => by omega, fun h1 => ?_⟩⟩
  have hhon : s.honest = [] := h.honest_eq_nil (by omega)
  rcases q with ⟨_ | _ | _ | _ | _, req⟩ <;>
    supp_cases hm [challenger_registerHonest, challenger_registerCorrupt, challenger_init,
      challenger_deliverTTP, challenger_deliver_of_getElem?_eq_none _ _ _ _ _ (hnone _),
      Challenger.findHonest, hhon, List.find?_nil, apply_ite ProbComp.eval] <;>
    exact h.instances_eq_nil (by omega)

/-- Every adversary making at most `2` oracle queries induces identical distributions in
Experiment 0 and Experiment 1 for every protocol `P` and idealization `idl`, because at least `3`
queries (`.registerHonest`, `.init`, `.deliver`) are needed to finish any honest instance. -/
theorem eval_run_eq_of_isQueryBounded_two (P : Protocol) (idl : Idealization)
    (adversary : Adversary) (n : ℕ) (hq : (adversary n []).IsQueryBounded 2) :
    ProbComp.eval (P.run none adversary n) = ProbComp.eval (P.run (some idl) adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  refine congrArg (PMF.bind _) (funext fun ttp => ?_)
  rw [ProbOracleComp.runWith_eq_run_interpret, ProbOracleComp.runWith_eq_run_interpret]
  simpa only [pmf_norm, ← PMF.bind_pure_comp, id_eq] using
    congrArg (PMF.map fun ((_, b, _) : Unit × Bool × Challenger) => b)
      (hq.run_interpret_bind_comm_of_invariant
        (fun q s => ProbComp.eval (challenger P n none q s))
        (fun _ q s => ProbComp.eval (challenger P n (some idl) q s))
        (fun _ => PMF.pure ()) id TwoQueryInv
        (fun _ _ h => ⟨Nat.le_of_succ_le h.rem_le, fun _ => h.honest_eq_nil (by omega),
          fun _ => h.instances_eq_nil (by omega)⟩)
        (fun rem q s hs => let ⟨heq, hpres⟩ := challenger_twoQueryInv_step P n idl rem q s hs
          ⟨by simp only [heq, PMF.map, PMF.pure_bind, Function.comp_def, id_eq], hpres⟩)
        (s := { ttp }) ⟨le_rfl, fun _ => rfl, fun _ => rfl⟩).1

/-- Concrete `0`-advantage security against arbitrary `2`-query adversaries (`Game.WithinQueries`),
for every protocol `P` and idealization `idl`. -/
theorem idealSecureWithin_two_queries (P : Protocol) (idl : ℕ → Idealization) :
    P.IdealSecureWithin idl (fun n (_ : Unit) adv => Game.WithinQueries n 2 adv)
      (fun _ _ => 0) := fun n _ adv hq => by
  simp [Protocol.realExperiment, Protocol.idealExperiment,
    eval_run_eq_of_isQueryBounded_two P (idl n) adv n hq]

/-! ### Shared `stripIdeal` equivalence, session-finishing security, and `keyLength n = 0` -/

section StripIdealEquivalence

private def stripIdeal (I : Instance) : Instance :=
  if I.phase = .finished then
    { I with key := [], classification := none, effectiveKey := none }
  else
    { I with classification := none, effectiveKey := none }

@[simp] private theorem stripIdeal_phase (I : Instance) : (AKE.stripIdeal I).phase = I.phase := by
  unfold AKE.stripIdeal
  split_ifs <;> rfl

private def Challenger.stripIdeal (s : Challenger) : Challenger :=
  { s with instances := s.instances.map AKE.stripIdeal }

private def deliverStepInst (inst : Instance) (out : StepOutput) : Instance :=
  ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner, out.key,
    inst.classification, inst.effectiveKey⟩

private def deliverNextState (s : Challenger) (i : ℕ) (msg : List Bool) (inst : Instance)
    (out : StepOutput) : Challenger :=
  ⟨s.ttp, s.honest, s.corrupt, s.instances.set i (deliverStepInst inst out),
    s.log ++ [.deliver i msg out.message out.phase]⟩

@[simp] private theorem deliverNextState_isRegistered (s : Challenger) (i : ℕ) (msg : List Bool)
    (inst : Instance) (out : StepOutput) (u : List Bool) :
    (deliverNextState s i msg inst out).isRegistered u = s.isRegistered u :=
  rfl

@[simp] private theorem deliverNextState_stripIdeal_finished (s : Challenger) (i : ℕ)
    (msg : List Bool) (inst : Instance) (st msgOut partner key : List Bool) :
    (deliverNextState s i msg inst ⟨st, msgOut, .finished, partner, key⟩).stripIdeal =
      ⟨s.ttp, s.honest, s.corrupt,
        (s.instances.map AKE.stripIdeal).set i
          ⟨inst.user, inst.longTermKey, inst.role, st, .finished, partner, [], none, none⟩,
        s.log ++ [.deliver i msg msgOut .finished]⟩ := by
  simp [deliverNextState, deliverStepInst, Challenger.stripIdeal, AKE.stripIdeal, List.map_set]

variable (P : Protocol)

private noncomputable def strippedChallenger (n : ℕ) (q : Op × List Bool)
    (s : Challenger) : ProbComp (List Bool × Challenger) :=
  match q with
  | (.deliver, req) =>
    let i := (undelimit req).length
    let msg := dropDelimited req
    match s.instances[i]? with
    | none => pure ([], s)
    | some inst =>
      if P.TooLong n msg then pure ([], s)
      else if inst.phase = .running then do
        let out ← P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩
        let keyField := if out.phase = .finished then [] else out.key
        let stepInst : Instance :=
          ⟨inst.user, inst.longTermKey, inst.role, out.state, out.phase, out.partner,
            keyField, inst.classification, inst.effectiveKey⟩
        let s' : Challenger :=
          ⟨s.ttp, s.honest, s.corrupt, s.instances.set i stepInst,
            s.log ++ [.deliver i msg out.message out.phase]⟩
        if out.phase = .finished then
          pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩, s')
        else
          pure (encDeliverReply ⟨out.message, out.phase, [], none⟩, s')
      else pure ([], s)
  | other => challenger P n none other s

private theorem stripIdeal_step (n : ℕ) (ideal : Option Idealization) (q : Op × List Bool)
    (s : Challenger)
    (hfin : ∀ idl, ideal = some idl → ∀ req inst, q = (.deliver, req) →
      s.instances[(undelimit req).length]? = some inst → inst.phase = .running →
      ¬ P.TooLong n (dropDelimited req) →
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state,
          dropDelimited req⟩)).bind
        (fun out =>
          if out.phase = .finished then
            (ProbComp.eval (effectiveKey P n
              (idl.partner
                (deliverNextState s (undelimit req).length (dropDelimited req) inst out).log)
              (idl.exposed (deliverNextState s (undelimit req).length (dropDelimited req) inst out)
                (undelimit req).length)
              (deliverStepInst inst out)
              (deliverNextState s (undelimit req).length (dropDelimited req) inst out))).bind
              fun esk => PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, esk⟩,
                (deliverNextState s (undelimit req).length (dropDelimited req) inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s (undelimit req).length (dropDelimited req) inst out).stripIdeal))
        =
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state,
          dropDelimited req⟩)).bind
        (fun out =>
          if out.phase = .finished then
            PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩,
              (deliverNextState s (undelimit req).length (dropDelimited req) inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s (undelimit req).length
                (dropDelimited req) inst out).stripIdeal))) :
    (ProbComp.eval (challenger P n ideal q s)).map (fun (a, s') => (a, s'.stripIdeal)) =
      ProbComp.eval (strippedChallenger P n q s.stripIdeal) := by
  rcases q with ⟨op, req⟩
  cases op with
  | registerHonest | registerCorrupt | deliverTTP =>
    simp only [strippedChallenger, challenger_registerHonest, challenger_registerCorrupt,
      challenger_deliverTTP, Challenger.stripIdeal, Challenger.isRegistered, Challenger.isHonest,
      Challenger.findHonest, Challenger.isCorrupt]
    split_ifs with h <;> simp only [h, ↓reduceIte, pmf_norm]
  | init role =>
    simp only [strippedChallenger, challenger_init, Challenger.stripIdeal, Challenger.findHonest]
    cases s.honest.find? (·.id == req) <;> simp [AKE.stripIdeal, pmf_norm]
  | deliver =>
    by_cases h : ∃ inst, s.instances[(undelimit req).length]? = some inst ∧
        inst.phase = .running ∧ ¬ P.TooLong n (dropDelimited req)
    · obtain ⟨inst, hget, hrun, hlong⟩ := h
      rw [challenger_deliver_of_running _ _ _ _ _ inst hget hrun hlong]
      simp only [strippedChallenger, Challenger.stripIdeal, AKE.stripIdeal, List.getElem?_map, hget,
        Option.map_some, hrun, hlong, reduceCtorEq, ↓reduceIte, ProbComp.eval_bind, PMF.map_bind]
      cases ideal with
      | none =>
        exact congrArg (PMF.bind _) (funext fun out => by
          split_ifs with hf <;> simp [hf, AKE.stripIdeal, pmf_norm, List.map_set])
      | some idl =>
        refine (congrArg (PMF.bind _) (funext fun out => ?_)).trans
          ((hfin idl rfl req inst rfl hget hrun hlong).trans
            (congrArg (PMF.bind _) (funext fun out => ?_))) <;>
          (split_ifs with hf <;>
            simp [hf, deliverNextState, deliverStepInst, Challenger.stripIdeal, AKE.stripIdeal,
              List.set_set, List.map_set, PMF.map, pmf_norm])
    · rw [challenger_deliver_of_not_running_admissible h]
      cases hget : s.instances[(undelimit req).length]? <;>
        simp only [strippedChallenger, Challenger.stripIdeal, List.getElem?_map, hget,
          Option.map_none, Option.map_some, stripIdeal_phase, pmf_norm]
      split_ifs with h1 h2 <;> first | exact (h ⟨_, hget, h2, h1⟩).elim | simp [pmf_norm]

private theorem eval_run_stripIdeal_eq_none (n : ℕ) (idl : Idealization)
    (hfin : ∀ s inst i msg, Challenger.BoundedLengths P n s → s.instances[i]? = some inst →
      inst.phase = .running → ¬ P.TooLong n msg →
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          if out.phase = .finished then
            (ProbComp.eval (effectiveKey P n
              (idl.partner (deliverNextState s i msg inst out).log)
              (idl.exposed (deliverNextState s i msg inst out) i)
              (deliverStepInst inst out) (deliverNextState s i msg inst out))).bind fun esk =>
              PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, esk⟩,
                (deliverNextState s i msg inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s i msg inst out).stripIdeal)) =
      (ProbComp.eval (P.step ⟨n, inst.user, inst.longTermKey, inst.role, inst.state, msg⟩)).bind
        (fun out =>
          if out.phase = .finished then
            PMF.pure (encDeliverReply ⟨out.message, .finished, out.partner, some out.key⟩,
              (deliverNextState s i msg inst out).stripIdeal)
          else
            PMF.pure (encDeliverReply ⟨out.message, out.phase, [], none⟩,
              (deliverNextState s i msg inst out).stripIdeal)))
    (adversary : Adversary) :
    ProbComp.eval (P.run (some idl) adversary n) = ProbComp.eval (P.run none adversary n) := by
  rw [eval_protocol_run_eq_bind_runWith, eval_protocol_run_eq_bind_runWith]
  have go (ideal : Option Idealization) (h) := eval_runWith_handler_eq (P₁ := P) (P₂ := P) (n := n)
    (h₁ := fun q s => ProbComp.eval (challenger P n ideal q s))
    (h₂ := fun q s => ProbComp.eval (strippedChallenger P n q s))
    rfl Challenger.stripIdeal (fun _ => rfl) (Challenger.BoundedLengths P n)
    (fun ttp _ => Challenger.BoundedLengths.init P n ttp)
    (challenger_preserves_boundedLengths P n ideal) h adversary
  exact (go (some idl) fun q s hs => stripIdeal_step P n (some idl) q s
    fun _ hidl _ _ _ hget hrun hlong =>
      Option.some.inj hidl ▸ hfin s _ _ _ hs hget hrun hlong).trans
    (go none fun q s _ => stripIdeal_step P n none q s fun _ h => by cases h).symm

/-- If `P.step` never outputs `.finished` on admissible bounded inputs
(`Protocol.AdmissibleStepInput`), then `P` achieves exact `0` advantage for every idealization and
resource predicate `{Within}`, even if `P.step` finishes or leaks on `Protocol.TooLong` inputs. -/
theorem idealSecureWithin_zero_of_no_finished_admissible (idl : ℕ → Idealization)
    (hnofin : ∀ n input, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.IdealSecureWithin idl Within (fun _ _ => 0) := fun n _ adv _ => by
  have heq := eval_run_stripIdeal_eq_none P n (idl n) (fun s inst i msg hs hget _ hlong =>
    PMF.bind_congr_on_support _ _ _ fun out hout => by
      simp [hnofin n _ (hs.admissibleStepInput hget hlong) out hout]) adv
  simp [Protocol.realExperiment, Protocol.idealExperiment, heq]

/-- Degenerate self-partner protocol property: on every admissible input
(`Protocol.AdmissibleStepInput P n`), `P.step` either never finishes or samples a uniform
`P.keyLength n`-bit session key while naming `input.user` (itself) as partner rather than a
distinct registered peer. -/
@[expose] def Protocol.OutputsFreshUserKey (n : ℕ) : Prop :=
  ∀ input : StepInput, P.AdmissibleStepInput n input →
    (∀ out ∈ (ProbComp.eval (P.step input)).support, out.phase ≠ .finished) ∨
      ∃ st msg, ProbComp.eval (P.step input) =
        (BitString.uniformList (P.keyLength n)).map fun k => ⟨st, msg, .finished, input.user, k⟩

/-- Any self-partnered `OutputsFreshUserKey` protocol achieves `0` static advantage under the
constant `.fresh` partner function against arbitrary adversaries at parameter `n`. -/
theorem staticAdvantage_fresh_eq_zero_of_freshUserKey (n : ℕ)
    (hf : P.OutputsFreshUserKey n) (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  simp only [Protocol.staticAdvantage,
    eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
      (fun s inst i msg hs hget _ hlong => by
        rcases hf _ (hs.admissibleStepInput hget hlong) with hnofin | ⟨st, msgOut, hstep⟩
        · exact PMF.bind_congr_on_support _ _ _ fun out hout => by simp [hnofin out hout]
        · simp [hstep, effectiveKey, deliverStepInst,
            hs.instance_isRegistered inst (List.mem_of_getElem? hget), BitString.eval_sampleList,
            PMF.bind_const, Function.comp_def]) adversary, Game.advantage_self]

/-- Any self-partnered `OutputsFreshUserKey` protocol satisfies concrete `0`-error static security
under the constant `.fresh` partner function over arbitrary `{Within}`. -/
theorem staticallySecureWithin_zero_of_freshUserKey
    (hf : ∀ n, P.OutputsFreshUserKey n)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.StaticallySecureWithin (fun _ _ => .fresh) Within (fun _ _ => 0) :=
  fun n _ adv _ => (staticAdvantage_fresh_eq_zero_of_freshUserKey P n (hf n) adv).le

/-- When `P.keyLength n = 0` (singleton key space `{0, 1}⁰ = {[]}`) and every finishing step is
self-partnered (`out.partner = input.user`), `P.staticAdvantage (fun _ _ => .fresh) adversary n = 0`
for every `adversary`, handling arbitrary self-partner steps with `0`-bit keys beyond
constant-key protocols. -/
theorem staticAdvantage_fresh_eq_zero_of_keyLength_zero (n : ℕ)
    (hzero : P.keyLength n = 0)
    (hpartner : ∀ input : StepInput, P.AdmissibleStepInput n input →
      ∀ out ∈ (ProbComp.eval (P.step input)).support,
        out.phase = .finished → out.partner = input.user)
    (adversary : Adversary) :
    P.staticAdvantage (fun _ _ => .fresh) adversary n = 0 := by
  rw [Protocol.staticAdvantage, eval_run_stripIdeal_eq_none P n { partner := fun _ => .fresh }
    (fun s inst i msg hs hget _ hlong => PMF.bind_congr_on_support _ _ _ fun out hout => by
      by_cases hfin : out.phase = .finished
      · have hp : out.partner = inst.user :=
          hpartner _ (hs.admissibleStepInput hget hlong) out hout hfin
        simp [hfin, List.eq_nil_of_length_eq_zero ((P.key_length _ out hout hfin).trans hzero),
          effectiveKey, deliverStepInst,
          hp ▸ hs.instance_isRegistered inst (List.mem_of_getElem? hget), hzero]
      · simp [hfin]) adversary, Game.advantage_self]

end StripIdealEquivalence

/-! ### Parametric `3`-query `IsOraclePPT` attacks and exact advantages -/

section SingleDeliverAdversary

variable (user msg : List Bool)

/-- Parametric `3`-query active AKE distinguisher: registers `user`, initializes instance `0` as
`.left`, delivers `msg`, truncates the reply to `prefixLen n` bits, and evaluates `pred n`. -/
@[expose] def singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) : Adversary := fun n _ => do
  let _ ← List.take 0 <$> ProbOracleComp.query (.registerHonest, user)
  let _ ← List.take 0 <$> ProbOracleComp.query (.init .left, user)
  let reply ← List.take (prefixLen n) <$>
    ProbOracleComp.query (.deliver, encProd encBits encBits ([], msg))
  pure (pred n reply)

/-- Three-query distinguisher that registers `user`, initializes instance `0` as `.left`, delivers
`msg`, and tests whether the reply strictly extends the `error` (`none`) reply prefix for
`(msgOut, partner)`. -/
abbrev singleDeliverErrorAdv (partner msgOut : List Bool) : Adversary :=
  singleDeliverAdv user msg
    (fun _ => (encDeliverReply ⟨msgOut, .finished, partner, none⟩).length + 1)
    (fun _ r => r != encDeliverReply ⟨msgOut, .finished, partner, none⟩)

/-- Three-query distinguisher that registers `user`, initializes instance `0` as `.left`, delivers
`msg`, and tests whether the reply matches the encoded reply for `(msgOut, partner, some (k₀ n))`.
-/
abbrev singleDeliverPredictAdv (partner msgOut : List Bool) (k₀ : ℕ → List Bool) : Adversary :=
  singleDeliverAdv user msg
    (fun m => (encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩).length + 1)
    (fun m r => r == encDeliverReply ⟨msgOut, .finished, partner, some (k₀ m)⟩)

/-- `singleDeliverAdv` makes at most `3` oracle queries (`Game.WithinQueries n 3`), matching the
sharp threshold above `idealSecureWithin_two_queries`. -/
theorem withinQueries_singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool) (n : ℕ) :
    Game.WithinQueries n 3 (singleDeliverAdv user msg prefixLen pred) := by
  have hq (q : Op × List Bool) (m : ℕ) :
      (List.take m <$>
        (ProbOracleComp.query q : FunctionOracleComp Op (List Bool))).IsQueryBounded 1 :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  exact (hq _ _).bind fun _ => (hq _ _).bind fun _ => (hq _ _).bind fun _ =>
    OracleComp.IsCostBounded.pure _ 0

/-- `singleDeliverAdv` is uniformly strict oracle-PPT whenever `prefixLen` and `pred` are
polynomial-time computable. -/
theorem isOraclePPT_singleDeliverAdv (prefixLen : ℕ → ℕ)
    (pred : ℕ → List Bool → Bool)
    (hpre : ComputableInPolyTime prefixLen encUnary encUnary)
    (hpred : ComputableInPolyTime (fun x : ℕ × List Bool => pred x.1 x.2)
      (encProd encUnary encBits) encBool) :
    IsOraclePPT encBool (singleDeliverAdv user msg prefixLen pred) := by
  realize_ppt [singleDeliverAdv]

end SingleDeliverAdversary

private def singleDeliverStepInst (user ltk : List Bool) (out : StepOutput) : Instance :=
  ⟨user, ltk, .left, out.state, out.phase, out.partner, out.key, none, none⟩

private def singleDeliverState (user msg : List Bool) (rh : TTPOutput) (out : StepOutput) :
    Challenger :=
  ⟨rh.ttp, [⟨user, rh.output⟩], [], [singleDeliverStepInst user rh.output out],
    [.init 0 .left, .deliver 0 msg out.message out.phase]⟩

private theorem eval_singleDeliverAdv (P : Protocol) {n : ℕ} (user msg : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (prefixLen : ℕ → ℕ) (pred : ℕ → List Bool → Bool) (ideal : Option Idealization) :
    ProbComp.eval (P.run ideal (singleDeliverAdv user msg prefixLen pred) n) =
      (ProbComp.eval (P.ttpInit n)).bind fun ttp =>
        (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).bind fun rh =>
          (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).bind fun out =>
            if out.phase = .finished then
              match ideal with
              | none =>
                PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                  some out.key⟩).take (prefixLen n)))
              | some idl =>
                (ProbComp.eval (effectiveKey P n
                  (idl.partner (singleDeliverState user msg rh out).log)
                  (idl.exposed (singleDeliverState user msg rh out) 0)
                  (singleDeliverStepInst user rh.output out)
                  (singleDeliverState user msg rh out))).bind fun esk =>
                  PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                    esk⟩).take (prefixLen n)))
            else
              PMF.pure (pred n ((encDeliverReply ⟨out.message, out.phase, [],
                none⟩).take (prefixLen n))) := by
  simp only [Protocol.run, singleDeliverAdv, interp_norm]
  dsimp only [StateT.run]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ttp => ?_)
  simp only [challenger_registerHonest, Challenger.isRegistered, Challenger.isHonest,
    Challenger.findHonest, Challenger.isCorrupt, List.find?_nil, Option.isSome_none,
    List.contains_nil, Bool.or_self, Bool.false_eq_true, huser, or_self, ↓reduceIte,
    List.nil_append, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun rh => ?_)
  simp only [challenger_init, Challenger.findHonest, List.find?_cons, beq_self_eq_true,
    List.nil_append, List.length_nil, pmf_norm]
  rw [challenger_deliver_of_running _ _ _ _ _
    ⟨user, rh.output, .left, [], .running, [], [], none, none⟩
    (by simp) rfl (by simpa [dropDelimited_encProd_encBits] using hmsg)]
  simp only [undelimit_encProd_encBits, dropDelimited_encProd_encBits, List.length_nil, pmf_norm]
  exact congrArg (PMF.bind _) (funext fun out => by
    split_ifs <;> [cases ideal <;> simp [singleDeliverState, singleDeliverStepInst, pmf_norm];
      simp [pmf_norm]])

private theorem eval_singleDeliverAdv_eq (P : Protocol) {n : ℕ} (user msg : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (prefixLen : ℕ → ℕ) (pred : ℕ → List Bool → Bool) (ideal : Option Idealization)
    (target : PMF Bool)
    (h : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        (if out.phase = .finished then
          match ideal with
          | none => PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
              some out.key⟩).take (prefixLen n)))
          | some idl =>
            (ProbComp.eval (effectiveKey P n
              (idl.partner (singleDeliverState user msg rh out).log)
              (idl.exposed (singleDeliverState user msg rh out) 0)
              (singleDeliverStepInst user rh.output out)
              (singleDeliverState user msg rh out))).bind fun esk =>
              PMF.pure (pred n ((encDeliverReply ⟨out.message, .finished, out.partner,
                esk⟩).take (prefixLen n)))
        else PMF.pure (pred n ((encDeliverReply ⟨out.message, out.phase, [],
            none⟩).take (prefixLen n)))) = target) :
    ProbComp.eval (P.run ideal (singleDeliverAdv user msg prefixLen pred) n) = target := by
  rw [eval_singleDeliverAdv P user msg huser hmsg]
  refine (PMF.bind_congr_on_support _ _ (fun _ => target) fun ttp htt =>
    (PMF.bind_congr_on_support _ _ (fun _ => target) fun rh hrh =>
      (PMF.bind_congr_on_support _ _ (fun _ => target) fun out hout =>
        h ttp htt rh hrh out hout).trans (PMF.bind_const _ _)).trans
      (PMF.bind_const _ _)).trans (PMF.bind_const _ _)

private theorem eval_singleDeliverAdv_ideal_none (P : Protocol) (n : ℕ) (idl : Idealization)
    (user partner msg msgOut : List Bool) (prefixLen : ℕ → ℕ) (pred : ℕ → List Bool → Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hexp : ∀ s i, idl.exposed s i = false)
    (hc : idl.partner [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨ partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    ProbComp.eval (P.run (some idl) (singleDeliverAdv user msg prefixLen pred) n) =
      PMF.pure (pred n ((encDeliverReply ⟨msgOut, .finished, partner, none⟩).take (prefixLen n))) :=
  eval_singleDeliverAdv_eq P user msg huser hmsg _ _ (some idl) _ fun ttp htt rh hrh out hout => by
    obtain ⟨hfin, hmsgOut, hpart⟩ := hstep ttp htt rh hrh out hout
    simp only [hfin, singleDeliverState, singleDeliverStepInst, hmsgOut, hpart, ↓reduceIte, hexp]
    cases hcl : idl.partner [.init 0 .left, .deliver 0 msg msgOut .finished] with
    | vulnerable => simp [effectiveKey, Challenger.isCorrupt, pmf_norm]
    | fresh =>
      simp [effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
        Challenger.isCorrupt, (hc.resolve_left (not_not.mpr hcl)).symm, pmf_norm]
    | connected peer => cases peer <;> simp [effectiveKey, pmf_norm]

private theorem idealAdvantage_singleDeliver_error_eq_one (P : Protocol) (n : ℕ)
    (idl : Idealization) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hexp : ∀ s i, idl.exposed s i = false)
    (hcf : idl.partner [.init 0 .left, .deliver 0 msg msgOut .finished] ≠ .fresh ∨
      partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.idealAdvantage (fun _ => idl) (singleDeliverErrorAdv user msg partner msgOut) n = 1 := by
  rw [Protocol.idealAdvantage,
    eval_singleDeliverAdv_eq P user msg huser hmsg _ _ none (PMF.pure true)
      fun ttp htt rh hrh out hout => by
        obtain ⟨hfin, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
        simp only [hfin, ↓reduceIte, encDeliverReply_some]
        exact congrArg PMF.pure (bne_iff_ne.mpr fun heq => by simpa using congrArg List.length heq),
    eval_singleDeliverAdv_ideal_none P n idl user partner msg msgOut _ _ huser hmsg hexp hcf hstep,
    List.take_of_length_le (Nat.le_succ _), bne_self_eq_false,
    Game.advantage_pure_of_ne Bool.false_ne_true.symm]

/-- Exact `= 1` distinguishing advantage achieved by `singleDeliverErrorAdv` whenever a bounded
`(user, msg)` execution always finishes with an unregistered partner (`partner ≠ user`) and reply
message `msgOut`. -/
theorem staticAdvantage_singleDeliver_unregistered_eq_one (P : Protocol) (n : ℕ)
    (pf : PartnerFunction) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg) (hne : partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.staticAdvantage pf (singleDeliverErrorAdv user msg partner msgOut) n = 1 :=
  idealAdvantage_singleDeliver_error_eq_one P n { partner := pf n } user partner msg msgOut huser
    hmsg (fun _ _ => rfl) (Or.inr hne) hstep

/-- Any protocol satisfying `staticAdvantage_singleDeliver_unregistered_eq_one` at an admitted
`(n, r)` with `ε n r < 1` refutes `P.StaticallySecureWithin pf Within ε` over arbitrary
`{Within}`. -/
theorem not_staticallySecureWithin_of_unregisteredPartner (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg) (hne : partner ≠ user)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner)
    (hw : Within n r (singleDeliverErrorAdv user msg partner msgOut)) (hlt : ε n r < 1) :
    ¬ P.StaticallySecureWithin pf Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    change ε n r < P.staticAdvantage pf _ n
    rwa [staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg msgOut
      huser hmsg hne hstep])

/-- Asymptotic `¬ P.StaticallySecure` from an unregistered-partner witness occurring infinitely
often (`∃ᶠ n in Filter.atTop`). -/
theorem not_staticallySecure_of_unregisteredPartner (P : Protocol)
    (user partner msg msgOut : List Bool) (hne : partner ≠ user)
    (hbound : ∃ᶠ n in Filter.atTop, ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  obtain ⟨n, hlt, huser, hmsg, hstep⟩ :=
    ((((hsec (singleDeliverErrorAdv user msg partner msgOut)
      (by realize_ppt [singleDeliverErrorAdv, singleDeliverAdv])) 0).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))).and_frequently hbound).exists
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge (staticAdvantage_singleDeliver_unregistered_eq_one P n pf user partner msg
    msgOut huser hmsg hne hstep).ge hlt

/-! ### Exact `1 - 2 ^ (-keyLength n)` predictable-key separations over arbitrary `{Within}` -/

section PredictableKeyAttacks

variable (P : Protocol) (n : ℕ)

private theorem eval_predictable_real
    (user partner msg msgOut k₀ : List Bool) (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    ProbComp.eval
        (P.run none (singleDeliverPredictAdv user msg partner msgOut (fun _ => k₀)) n) =
      PMF.pure true :=
  eval_singleDeliverAdv_eq P user msg huser hmsg _ _ none _ fun ttp htt rh hrh out hout => by
    obtain ⟨hfin, rfl, rfl, rfl⟩ := hstep ttp htt rh hrh out hout
    simp [hfin, List.take_of_length_le]

/-- Exact distinguishing advantage `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (`0` at `keyLength n = 0`,
`1/2` at `1`, `3/4` at `2`, ...) when a protocol outputs a predictable key `k₀` for partner `user`
and `pf` classifies the run as `.fresh`. -/
theorem staticAdvantage_singleDeliver_predictableKey_fresh_eq
    (pf : PartnerFunction) (user msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = user ∧ out.key = k₀)
    (hfresh : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh) :
    P.staticAdvantage pf (singleDeliverPredictAdv user msg user msgOut (fun _ => k₀)) n =
      1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ := by
  have ⟨ttp, htt⟩ := PMF.support_nonempty (ProbComp.eval (P.ttpInit n))
  have ⟨rh, hrh⟩ := PMF.support_nonempty (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩))
  have ⟨out, hout⟩ :=
    PMF.support_nonempty (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩))
  have hk₀ : k₀.length = P.keyLength n := (hstep ttp htt rh hrh out hout).2.2.2 ▸
    P.key_length _ out hout (hstep ttp htt rh hrh out hout).1
  rw [Protocol.staticAdvantage, eval_predictable_real P n user user msg msgOut k₀ huser hmsg hstep,
    eval_singleDeliverAdv_eq P user msg huser hmsg _ _ (some { partner := pf n })
      ((BitString.uniformList (P.keyLength n)).map fun k => decide (k = k₀))
      fun ttp htt rh hrh out hout => by
        obtain ⟨hfin, hmsgOut, hpart, _⟩ := hstep ttp htt rh hrh out hout
        rw [← PMF.bind_pure_comp]
        simp only [hfin, singleDeliverState, singleDeliverStepInst, hmsgOut, hpart, hfresh,
          effectiveKey, Challenger.isRegistered, Challenger.isHonest, Challenger.findHonest,
          List.find?_cons, beq_self_eq_true, Option.isSome_some, Bool.true_or, ↓reduceIte,
          BitString.eval_sampleList, pmf_norm]
        exact PMF.bind_congr_on_support _ _ _ fun k hk => congrArg PMF.pure (by
          rw [List.take_of_length_le
            (by simp [BitString.length_of_mem_support_uniformList hk, hk₀]), Bool.eq_iff_iff]
          simp),
    Game.advantage_pure_true_left, Game.failProbability_eq,
    (Game.succProbability_eq_iff_apply_true_eq (c := (2 ^ P.keyLength n : ℝ≥0)⁻¹)).mpr (by
      rw [PMF.map_decide_eq_apply_true]
      simpa [hk₀, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)] using
        Cslib.Complexity.Ensemble.uniform_apply k₀)]

/-- Across every partner function `pf`, a predictable-key session step on `(user, msg)` admits
a `3`-query distinguisher achieving advantage at least `1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` (exact
`1` unless `partner = user` and `pf` classifies `.fresh`). -/
theorem staticAdvantage_singleDeliver_predictableKey_ge
    (pf : PartnerFunction) (user partner msg msgOut k₀ : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀) :
    1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹ ≤
      P.staticAdvantage pf (singleDeliverPredictAdv user msg partner msgOut (fun _ => k₀)) n := by
  by_cases hfp : pf n [.init 0 .left, .deliver 0 msg msgOut .finished] = .fresh ∧ partner = user
  · obtain ⟨hf, rfl⟩ := hfp
    exact (staticAdvantage_singleDeliver_predictableKey_fresh_eq P n pf partner msg msgOut k₀
      huser hmsg hstep hf).ge
  · rw [Protocol.staticAdvantage,
      eval_predictable_real P n user partner msg msgOut k₀ huser hmsg hstep,
      eval_singleDeliverAdv_ideal_none P n { partner := pf n } user partner msg msgOut _ _ huser
        hmsg (fun _ _ => rfl) (not_and_or.mp hfp) fun ttp htt rh hrh out hout => by
          obtain ⟨h1, h2, h3, _⟩ := hstep ttp htt rh hrh out hout
          exact ⟨h1, h2, h3⟩,
      List.take_of_length_le (by simp; omega),
      beq_eq_false_iff_ne.mpr (fun h => by
        have := encDeliverReply.injective h
        simp at this),
      Game.advantage_pure_of_ne Bool.false_ne_true.symm]
    exact tsub_le_self

end PredictableKeyAttacks

/-- Any predictable-key execution witness at `(n, r)` with
`ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹` refutes `P.StaticallySecureWithin pf Within ε` over
arbitrary `{Within}`. -/
theorem not_staticallySecureWithin_of_predictableKey (P : Protocol) (pf : PartnerFunction)
    {Resource : Type*} {Within : ℕ → Resource → Adversary → Prop} {ε : ℕ → Resource → ℝ≥0}
    (n : ℕ) (r : Resource) (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n)
    (hw : Within n r (singleDeliverPredictAdv user msg partner msgOut k₀))
    (hlt : ε n r < 1 - (2 ^ (P.keyLength n) : ℝ≥0)⁻¹) :
    ¬ P.StaticallySecureWithin pf Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (lt_of_lt_of_le hlt
    (staticAdvantage_singleDeliver_predictableKey_ge P n pf user partner msg msgOut (k₀ n)
      huser hmsg hstep))

/-- Asymptotic `¬ P.StaticallySecure` from a polynomial-time predictable key family `k₀` with
`1 ≤ P.keyLength n` holding infinitely often (`∃ᶠ n in Filter.atTop`), yielding advantage
`≥ 1 / 2` across all `pf`. -/
theorem not_staticallySecure_of_predictableKey (P : Protocol)
    (user partner msg msgOut : List Bool) (k₀ : ℕ → List Bool)
    (hk₀_ppt : ComputableInPolyTime k₀ encUnary encBits)
    (hbound : ∃ᶠ n in Filter.atTop, 1 ≤ P.keyLength n ∧ ¬ P.TooLong n user ∧ ¬ P.TooLong n msg ∧
      ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
        ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
        ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
          out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner ∧ out.key = k₀ n) :
    ¬ P.StaticallySecure := by
  rintro ⟨pf, _, hsec⟩
  obtain ⟨n, hlt, hn, huser, hmsg, hstep⟩ :=
    ((((hsec (singleDeliverPredictAdv user msg partner msgOut k₀)
      (by realize_ppt [singleDeliverPredictAdv, singleDeliverAdv])) 0).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 2))).and_frequently hbound).exists
  have hhalf : (1 / 2 : ℝ≥0) ≤ 1 - (2 ^ P.keyLength n : ℝ≥0)⁻¹ :=
    (NNReal.eq (by rw [NNReal.coe_sub (by norm_num)]; norm_num) :
        (1 / 2 : ℝ≥0) = 1 - 2⁻¹).le.trans
      (tsub_le_tsub_left (inv_anti₀ (by norm_num)
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2) hn)) 1)
  simp only [pow_zero, one_mul] at hlt
  exact not_lt_of_ge (hhalf.trans (staticAdvantage_singleDeliver_predictableKey_ge P n pf user
    partner msg msgOut (k₀ n) huser hmsg hstep)) hlt

/-! ### Exact `1` vs `0` separation for `Idealization.exposed` -/

/-- When `idl` marks every session `.vulnerable` AND `exposed := fun _ _ => true`, Experiment 1
reconstructs `some stepInst.key` for every finished step, giving `0` advantage for EVERY protocol
`P`, every `{Within}`, and every adversary. -/
theorem idealSecureWithin_vulnerable_exposed (P : Protocol)
    {Resource : Type*} (Within : ℕ → Resource → Adversary → Prop) :
    P.IdealSecureWithin (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => true })
      Within (fun _ _ => 0) := fun n _ adv _ => by
  simp only [Protocol.realExperiment, Protocol.idealExperiment,
    eval_run_stripIdeal_eq_none P n { partner := fun _ => .vulnerable, exposed := fun _ _ => true }
      (fun s inst i msg _ _ _ _ => PMF.bind_congr_on_support _ _ _ fun out _ => by
        by_cases hfin : out.phase = .finished <;>
          simp [hfin, effectiveKey, deliverStepInst, pmf_norm]) adv,
    Game.advantage_self, le_rfl]

/-- Contrast to `idealSecureWithin_vulnerable_exposed`: keeping `exposed = false` under
`.vulnerable` yields exact advantage `1` on any finishing step `(user, msg)` where the honest
instance finishes uncorrupted. -/
theorem idealAdvantage_vulnerable_unexposed_eq_one (P : Protocol) (n : ℕ)
    (user partner msg msgOut : List Bool)
    (huser : ¬ P.TooLong n user) (hmsg : ¬ P.TooLong n msg)
    (hstep : ∀ ttp ∈ (ProbComp.eval (P.ttpInit n)).support,
      ∀ rh ∈ (ProbComp.eval (P.registerHonest ⟨n, ttp, user, []⟩)).support,
      ∀ out ∈ (ProbComp.eval (P.step ⟨n, user, rh.output, .left, [], msg⟩)).support,
        out.phase = .finished ∧ out.message = msgOut ∧ out.partner = partner) :
    P.idealAdvantage (fun _ => { partner := fun _ => .vulnerable, exposed := fun _ _ => false })
      (singleDeliverErrorAdv user msg partner msgOut) n = 1 :=
  idealAdvantage_singleDeliver_error_eq_one P n
    { partner := fun _ => .vulnerable, exposed := fun _ _ => false }
    user partner msg msgOut huser hmsg (fun _ _ => rfl) (Or.inl (by simp)) hstep

end Cslib.Crypto.AKE
