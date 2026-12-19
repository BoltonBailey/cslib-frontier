/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.Channel
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Zero-Error Security and Minimal-Query Breaks for `fauth` and `fsmt`

This module is **original library infrastructure (no cited theorem)** giving concrete-security
characterizations (`Game.IndistinguishableWithin` and `Game.SuccWithin`) and minimal `q = 1` vs.
`q = 2` sharpness witnesses for the ideal authenticated channel `fauth` and secure message
transmission functionality `fsmt` of `CslibFrontier.Crypto.Protocols.UC.Functionality.Channel`, in
the static-corruption, call-bounded pull-port model of
`CslibFrontier.Crypto.Protocols.UC.Execution`.

* **Unconditional `0`-error confidentiality of `fsmt` (`exec_fsmt_mapSmtEnv_eq`,
  `fsmt_confidentiality_indistinguishableWithin`):** When both sender `0` and receiver `1` are
  honest (`0 ∉ C ∧ 1 ∉ C`), any domain-preserving sender message map `f` paired with a
  domain-valid left-inverse `g` on receiver `1` outputs (`mapSmtEnv f g Z`) leaves the execution
  distribution of `fsmt dom` identical for every adversary `A`, environment `Z`, security parameter
  `κ`, and auxiliary input `z`, yielding `0`-error `Game.IndistinguishableWithin` over arbitrary
  `{Resource : Type*}` and `Within`. Both `0 ∉ C` and `1 ∉ C` are tight: `0 ∈ C` corrupts sender
  inputs under `g`, while `1 ∈ C` lets `A` poll `f w` directly.
* **Shared-slot `0`-error authenticity / sender integrity (`fauth_authenticity_succWithin`,
  `fsmt_authenticity_succWithin`):** Wrapping any single-slot channel with `channelForgeMonitor`
  tracks words submitted on honest sender `0` and raises `forged` if receiver `1` ever outputs an
  unsubmitted word. Via one shared slot-preservation invariant (`channelForgeGame_eq_pure_false`),
  both `fauth dom` and `fsmt dom` achieve `0`-error `Game.SuccWithin` for every adversary `A` and
  environment predicate `Within` whenever both sender `0` and receiver `1` are honest
  (`0 ∉ C ∧ 1 ∉ C`).
* **Sharp `q = 1` vs. `q = 2` separations:**
  * *Confidentiality (`fauth` leak):* Any `1`-query environment against `fauth dom` cannot
    distinguish `mapAuthEnv f g Z` from `Z` for any corruption set `C` (`advantage = 0`), whereas
    `2`-query `authLeakAttack` at `C = ∅` reads `AuthBackdoor.leak` and achieves advantage `1`
    whenever `dom κ w₀ = true` and `f w₀ ≠ w₀` (composing directly with
    `Game.IndistinguishableWithin.not_of_lt`).
  * *Authenticity (`spoofableAuth` injection):* Any `1`-query environment against `spoofableAuth`
    forges with probability `0`, whereas `2`-query `authSpoofAttack` injects `[true]` via
    `SpoofBackdoor.inject` and polls receiver `1` to win with probability `1` (composing directly
    with `Game.SuccWithin.not_of_lt`).

## Model and scope

The zero-error theorems quantify over arbitrary adversaries `A`, environments `Z`, `{Resource}`, and
`Within` with no call-budget or asymptotic `IsPPT` / `IsOraclePPT` assumptions. Query bounds on the
`1`- vs. `2`-query separations use `ProbOracleComp.IsQueryBounded` (charging `0` for private coin
samples and `1` for external oracle queries while leaving local computation unbounded, #6043).

## Main definitions

* `Cslib.Crypto.Protocols.UC.mapChannelQuery`, `Cslib.Crypto.Protocols.UC.mapSmtEnv`,
  `Cslib.Crypto.Protocols.UC.mapAuthEnv`: shared query transform and `ProbOracleComp.simulate`-based
  sender/receiver message transforms for `fsmt` and `fauth` environments.
* `Cslib.Crypto.Protocols.UC.ChannelForgeState`, `Cslib.Crypto.Protocols.UC.channelForgeMonitor`,
  `Cslib.Crypto.Protocols.UC.channelForgeGame`: instrumented authenticity/forgery monitor for
  `2`-party channel functionalities.
* `Cslib.Crypto.Protocols.UC.authLeakAttack`, `Cslib.Crypto.Protocols.UC.SpoofBackdoor`,
  `Cslib.Crypto.Protocols.UC.spoofableAuth`, `Cslib.Crypto.Protocols.UC.authSpoofAttack`:
  minimal `2`-query confidentiality and authenticity attack witnesses.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsmt_mapSmtEnv_eq`,
  `Cslib.Crypto.Protocols.UC.fsmt_confidentiality_indistinguishableWithin`
* `Cslib.Crypto.Protocols.UC.fauth_authenticity_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsmt_authenticity_succWithin`
* `Cslib.Crypto.Protocols.UC.exec_fauth_mapAuthEnv_within_one_eq`,
  `Cslib.Crypto.Protocols.UC.authLeakAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.advantage_authLeakAttack_eq_one`
* `Cslib.Crypto.Protocols.UC.succProbability_spoofableAuth_within_one_eq_zero`,
  `Cslib.Crypto.Protocols.UC.authSpoofAttack_isQueryBounded`,
  `Cslib.Crypto.Protocols.UC.succProbability_authSpoofAttack_eq_one`

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: background UC channel context
  ("Authenticated Communication" and "Secure Communication").
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Shared environment message transforms and `0`-error confidentiality of `fsmt` -/

/-- Rewrite queries issued to an ideal channel execution oracle by mapping honest sender `0` inputs
with `onSend0` and mapping honest receiver `1` outputs with `onRecv1`. -/
@[expose] def mapChannelQuery {In Out AdvQ AdvR : Type} (onSend0 : In → In)
    (onRecv1 : Option Out → Option Out) :
    (q : (Fin 2 × In) ⊕ AdvQ) →
      ProbOracleComp (execSpec 2 In Out AdvQ AdvR) (execSpec 2 In Out AdvQ AdvR q)
  | .inl (i, x) =>
    if i = 0 then ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inl (0, onSend0 x))
    else onRecv1 <$> ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inl (i, x))
  | .inr a => ProbOracleComp.query (spec := execSpec 2 In Out AdvQ AdvR) (.inr a)

/-- Transform an `fsmt` environment by mapping sender `0`'s `.send w` inputs through `f` and
mapping receiver `1`'s `Option (List Bool)` outputs through `g`. -/
@[expose] def mapSmtEnv {AdvQ AdvR : Type} (f g : List Bool → List Bool)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) :
    Environment 2 SmtInput (List Bool) AdvQ AdvR :=
  fun κ z => ProbOracleComp.simulate
    (mapChannelQuery (fun | .send w => .send (f w) | .recv => .recv) (Option.map g)) (Z κ z)

/-- Transform an `fauth` environment by mapping sender `0`'s `.send w` inputs through `f` and
mapping receiver `1`'s `Option (List Bool)` outputs through `g`. -/
@[expose] def mapAuthEnv {AdvQ AdvR : Type} (f g : List Bool → List Bool)
    (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => ProbOracleComp.simulate
    (mapChannelQuery (fun | .send w => .send (f w) | .recv => .recv) (Option.map g)) (Z κ z)

private theorem absorbAdversary_mapChannelQuery {In Out NetQ NetR AdvQ AdvR : Type}
    (onSend0 : In → In) (onRecv1 : Option Out → Option Out)
    (C : Finset (Fin 2)) (A : Adversary 2 AdvQ AdvR NetQ NetR)
    (Z : Environment 2 In Out AdvQ AdvR) (κ : ℕ) (z : List Bool) :
    absorbAdversary C A
      (fun κ z => ProbOracleComp.simulate (mapChannelQuery onSend0 onRecv1) (Z κ z)) κ z =
      ProbOracleComp.simulate (mapChannelQuery onSend0 onRecv1) (absorbAdversary C A Z κ z) := by
  simp only [absorbAdversary, Machine.link, ProbOracleComp.simulate_bind,
    ProbOracleComp.simulate_sample, ProbOracleComp.simulate_map]
  refine bind_congr fun s => congrArg (Prod.fst <$> ·) ?_
  simpa only [Prod.map_id, id_map, id_eq] using
    Machine.runFrom_simulate_left (liftAdversary (A κ C)) (liftAdversary (A κ C)) _root_.id
      (mapChannelQuery onSend0 onRecv1) (mapChannelQuery onSend0 onRecv1)
      (fun q s => by
        rcases q with ⟨i, x⟩ | a
        · by_cases hi : i = 0 <;> simp [hi, mapChannelQuery, liftAdversary, Machine.liftRight,
            StateT.lift, StateT.run, Machine.runFrom_map, Machine.runFrom_query, Functor.map_map,
            Prod.map_id] <;> rfl
        · simp [mapChannelQuery, liftAdversary, Machine.liftRight, StateT.run,
            Machine.liftRightProgram_eq_simulate, ProbOracleComp.simulate_simulate, Prod.map_id]
          rfl)
      (Z κ z) s

private def mapSmtState (f : List Bool → List Bool) (s : SmtState) : SmtState :=
  { s with msg := s.msg.map f }

private def SmtInv (dom : ℕ → List Bool → Bool) (κ : ℕ) (s : SmtState) : Prop :=
  s.secParam = κ ∧ ∀ w, s.msg = some w → dom κ w = true

private theorem smt_onInput_0 (dom : ℕ → List Bool → Bool) (f : List Bool → List Bool)
    (κ : ℕ) (hdom : ∀ w, dom κ (f w) = dom κ w) (x : SmtInput) (s : SmtState)
    (hs : SmtInv dom κ s) :
    (SmtState.input dom 0 x s).1 = none ∧
      SmtState.input dom 0 (match x with | .send w => .send (f w) | .recv => .recv)
        (mapSmtState f s) = (none, mapSmtState f (SmtState.input dom 0 x s).2) ∧
      SmtInv dom κ (SmtState.input dom 0 x s).2 := by
  rcases hs with ⟨rfl, hmsg⟩
  cases x with
  | recv => exact ⟨rfl, by cases ha : s.armed && s.msg.isSome <;>
      simp [SmtState.input, mapSmtState, Option.isSome_map, ha],
    by cases ha : s.armed && s.msg.isSome <;> simpa [SmtState.input, SmtInv, ha] using hmsg⟩
  | send w =>
    by_cases hv : (s.msg.isNone && dom s.secParam w) = true
    · exact ⟨rfl, by by_cases ha : s.armed <;>
          simp [SmtState.input, mapSmtState, hv, hdom, Option.isNone_map, ha],
        ⟨by by_cases ha : s.armed <;> simp [SmtState.input, hv, ha], fun u hu => by
          simp only [SmtState.input, hv, ↓reduceIte] at hu
          split_ifs at hu <;> cases hu <;> exact (Bool.and_eq_true_iff.mp hv).2⟩⟩
    · exact ⟨rfl, by by_cases ha : s.armed && s.msg.isSome <;> simp [SmtState.input, mapSmtState,
          hv, hdom, Option.isNone_map, Option.isSome_map, ha],
        by cases ha : s.armed && s.msg.isSome <;> simpa [SmtState.input, SmtInv, hv, ha] using hmsg⟩

private theorem smt_backdoor_inv (dom : ℕ → List Bool → Bool) (f : List Bool → List Bool)
    (κ : ℕ) (bq : SmtBackdoor) (s : SmtState) (hs : SmtInv dom κ s) :
    SmtState.backdoor bq (mapSmtState f s) =
      ((SmtState.backdoor bq s).1, mapSmtState f (SmtState.backdoor bq s).2) ∧
    SmtInv dom κ (SmtState.backdoor bq s).2 := by
  cases bq
  · exact ⟨by simp [SmtState.backdoor, mapSmtState, Option.isSome_map], hs⟩
  · exact ⟨by simp [SmtState.backdoor, mapSmtState, Option.isSome_map], hs⟩
  · by_cases hl : s.live <;> exact ⟨by simp [SmtState.backdoor, mapSmtState, hl],
      by simpa [SmtState.backdoor, SmtInv, hl] using hs⟩

/-- When both sender `0` and receiver `1` are honest (`0 ∉ C ∧ 1 ∉ C`), any domain-preserving
sender map `f` paired with a domain-valid left-inverse `g` on receiver `1` leaves `fsmt`'s UC
execution distribution unchanged for every adversary `A`, environment `Z`, security parameter `κ`,
and auxiliary input `z`. -/
theorem exec_fsmt_mapSmtEnv_eq {AdvQ AdvR : Type} (dom : ℕ → List Bool → Bool)
    (f g : List Bool → List Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Z : Environment 2 SmtInput (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hdom : ∀ w, dom κ (f w) = dom κ w)
    (hinv : ∀ w, dom κ w = true → g (f w) = w) :
    exec (fsmt dom).toProtocol A C (mapSmtEnv f g Z) κ z =
      exec (fsmt dom).toProtocol A C Z κ z := by
  rw [exec_eq_exec_dummy (fsmt dom).toProtocol A C (mapSmtEnv f g Z),
    exec_eq_exec_dummy (fsmt dom).toProtocol A C Z, exec_dummyAdversary, exec_dummyAdversary]
  unfold mapSmtEnv
  rw [absorbAdversary_mapChannelQuery]
  let σ := mapChannelQuery (AdvQ := RoutedNetQ 2 SmtInput SmtBackdoor)
    (AdvR := RoutedNetR (List Bool) SmtStatus)
    (fun (x : SmtInput) => match x with | .send w => .send (f w) | .recv => .recv) (Option.map g)
  have notC : ∀ i : Fin 2, i ∉ C := fun i => by fin_cases i <;> assumption
  have hinter := Machine.runFrom_interpret_intertwine
    (corruptRouter C ((fsmt dom).toProtocol κ C)) (corruptRouter C ((fsmt dom).toProtocol κ C))
    σ ProbOracleComp.query (fun _ => True)
    (fun s₁ s₂ => SmtInv dom κ s₂ ∧ s₁ = mapSmtState f s₂)
    (absorbAdversary C A Z κ z) (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) _)
    { secParam := κ } { secParam := κ } ⟨⟨rfl, fun _ h => by cases h⟩, rfl⟩
    (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl)
    fun q s₁ s₂ k₁ k₂ _ ⟨hs₂, heq⟩ hk => by
      rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | bq⟩ <;> dsimp only [σ, mapChannelQuery]
      · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
        · obtain ⟨h0out, h0eq, h0inv⟩ := smt_onInput_0 dom f κ hdom x s₂ hs₂
          uc_norm [↓reduceIte]
          simp only [corruptRouter_handle_inl_of_notMem C _ h0]
          subst heq
          uc_norm [IdealFunctionality.toProtocol, fsmt, StateT.run]
          rw [h0eq, show SmtState.input dom 0 x s₂ = (none, (SmtState.input dom 0 x s₂).2) from
            Prod.ext h0out rfl]
          exact hk none _ _ ⟨h0inv, rfl⟩
        · have hout : Option.map g (if s₂.delivered = true then Option.map f s₂.msg else none) =
              if s₂.delivered = true then s₂.msg else none := by
            cases hm : s₂.msg <;> [simp; simp [hinv _ (hs₂.2 _ hm)]]
          uc_norm [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          simp only [corruptRouter_handle_inl_of_notMem C _ h1]
          subst heq
          uc_norm [IdealFunctionality.toProtocol, fsmt, StateT.run, SmtState.input, mapSmtState,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hout]
          exact hk _ _ { s₂ with receiverActive := true } ⟨hs₂, rfl⟩
      · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ (notC i)]
        exact hk (.inl none) s₁ s₂ ⟨hs₂, heq⟩
      · obtain ⟨hbEq, hbInv⟩ := smt_backdoor_inv dom f κ bq s₂ hs₂
        uc_norm [corruptRouter_handle_inr_inr]
        subst heq
        uc_norm [IdealFunctionality.toProtocol, fsmt, StateT.run, hbEq]
        exact hk _ _ _ ⟨hbInv, rfl⟩
  have hsumL : OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) σ =
      OracleComp.sumHandler (fun k => OracleComp.query (.inl k)) σ :=
    funext fun q => by cases q <;> rfl
  have hsumR : OracleComp.sumHandler (fun k => OracleComp.query (.inl k))
      (ProbOracleComp.query (spec := protocolSpec 2 SmtInput (List Bool)
        (RoutedNetQ 2 SmtInput SmtBackdoor) (RoutedNetR (List Bool) SmtStatus))) =
      OracleComp.query := funext fun q => by cases q <;> rfl
  rw [hsumR, OracleComp.interpret_query_eq_self, ← hsumL] at hinter
  refine congrArg Machine.closeProgram ?_
  uc_norm [Machine.link, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret,
    show (corruptRouter C ((fsmt dom).toProtocol κ C)).init = pure { secParam := κ } from rfl,
    ← bind_pure_comp]
  exact hinter

/-- Unconditional `0`-error confidentiality of `fsmt` against arbitrary environments, adversaries,
and `{Resource}` predicates when both `0 ∉ C` and `1 ∉ C`. -/
theorem fsmt_confidentiality_indistinguishableWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool)
    (hdom : ∀ κ w, dom κ (f w) = dom κ w)
    (hinv : ∀ κ w, dom κ w = true → g (f w) = w) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (fsmt dom).toProtocol A C (mapSmtEnv f g Z) κ z).eval)
      (fun Z κ => (exec (fsmt dom).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) :=
  Game.indistinguishableWithin_zero_of_eq fun κ _ Z _ =>
    congrArg ProbComp.eval (exec_fsmt_mapSmtEnv_eq dom f g A C h0 h1 Z κ z (hdom κ) (hinv κ))

/-! ### Shared single-slot forge monitor and `0`-error authenticity for `fauth` and `fsmt` -/

/-- State of `channelForgeMonitor`: wraps the underlying execution machine's state together with the
list of words submitted by honest sender `0` and a latched forgery flag. -/
structure ChannelForgeState (S : Type) : Type where
  /-- Wrapped machine state. -/
  mach : S
  /-- Over-approximated list of `isSend` words submitted on party `0` so far (recorded regardless of
  `dom κ`, `0 ∈ C`, or whether a word is already in the slot). -/
  sent : List (List Bool) := []
  /-- Whether receiver `1` ever output a word not in `sent`. -/
  forged : Bool := false

/-- Instrument an execution machine `M` on `execSpec 2 In (List Bool) AdvQ AdvR` to record sender
`0` submissions (`isSend`) and latch `forged := true` whenever receiver `1` outputs an unsubmitted
word. Here `sent` over-approximates by recording every `isSend` word submitted to party `0` (even
when `dom κ w = false`, `0 ∈ C`, or the slot is already populated). -/
@[expose] def channelForgeMonitor {In AdvQ AdvR : Type}
    (M : Machine OracleSpec.empty (execSpec 2 In (List Bool) AdvQ AdvR))
    (isSend : In → Option (List Bool)) :
    Machine OracleSpec.empty (execSpec 2 In (List Bool) AdvQ AdvR) where
  State := ChannelForgeState M.State
  init := do
    let s ← M.init
    return { mach := s }
  handle
    | .inl (i, x) => StateT.mk fun st => do
      let sent' :=
        if i = 0 then match isSend x with | some w => w :: st.sent | none => st.sent
        else st.sent
      let (out, mach') ← (M.handle (.inl (i, x))).run st.mach
      let forged' := st.forged ||
        (i == 1 && match out with | some w => !(w ∈ sent') | none => false)
      return (out, { mach := mach', sent := sent', forged := forged' })
    | .inr a => StateT.mk fun st => do
      let (r, mach') ← (M.handle (.inr a)).run st.mach
      return (r, { st with mach := mach' })

/-- Authenticity / forgery game for `channelForgeMonitor` around `F.toProtocol` against adversary
`A`, corruption set `C`, and environment `Z`. -/
@[expose] noncomputable def channelForgeGame {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 In (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) : Game :=
  let M := channelForgeMonitor (execMachine F.toProtocol A κ C) isSend
  (M.init.eval.bind fun st₀ =>
    closeEval (M.runFrom (Z κ z) st₀)).map fun (_, st) => st.forged

private theorem channelForgeMonitor_step_inv {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool)) (slotMsg : F.State → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (hIn0 : ∀ x s r, r ∈ ((F.onInput 0 x).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → isSend x = some w ∨ slotMsg s = some w)
    (hIn1 : ∀ x s r, r ∈ ((F.onInput 1 x).run s).eval.support →
      (∀ w, r.1 = some w → slotMsg s = some w) ∧ (∀ w, slotMsg r.2 = some w → slotMsg s = some w))
    (hBack : ∀ bq s r, r ∈ ((F.onBackdoor bq).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → slotMsg s = some w)
    (q : (Fin 2 × In) ⊕ AdvQ)
    (st : ChannelForgeState (execMachine F.toProtocol A κ C).State)
    (y : execSpec 2 In (List Bool) AdvQ AdvR q ×
      ChannelForgeState (execMachine F.toProtocol A κ C).State)
    (hy : y ∈ (closeEval
      (((channelForgeMonitor (execMachine F.toProtocol A κ C) isSend).handle q).run st)).support)
    (hforged : st.forged = false) (hsent : ∀ w, slotMsg st.mach.2 = some w → w ∈ st.sent) :
    y.2.forged = false ∧ ∀ w, slotMsg y.2.mach.2 = some w → w ∈ y.2.sent := by
  rcases q with ⟨i, x⟩ | a <;>
    (supp_cases hy [channelForgeMonitor, StateT.run_mk, closeEval_bind, closeEval_pure] with
      ⟨⟨r, mach'⟩, hmach', hpair⟩
     cases hpair)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · obtain ⟨sF', hr, _, hst'⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem h0 hmach'
      rw [hst']
      refine ⟨by cases isSend x <;> simp [hforged], fun w hw => ?_⟩
      rcases hIn0 x st.mach.2 (r, sF') hr w hw with hsend | hold
      · simp [hsend]
      · cases isSend x <;> [exact hsent w hold; exact List.mem_cons_of_mem _ (hsent w hold)]
    · obtain ⟨sF', hr, _, hst'⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem h1 hmach'
      rw [hst']
      obtain ⟨h1a, h1b⟩ := hIn1 x st.mach.2 (r, sF') hr
      exact ⟨by cases hout : r <;> [simp [hforged]; simp [hforged, hsent _ (h1a _ hout)]],
        fun w hw => hsent w (h1b w hw)⟩
  · rw [execMachine_handle_inr, closeEval_map] at hmach'
    supp_cases hmach' with ⟨⟨⟨_, _⟩, sF'⟩, hz, hmk⟩
    cases hmk
    have hslot := corruptRouter_ideal_liftNet_invariant_of_mem_support_runFrom F κ C
      (fun t => ∀ w, slotMsg t = some w → slotMsg st.mach.2 = some w)
      (fun i _ _ hi => absurd hi (by fin_cases i <;> assumption))
      (fun bq t ht r hr w hw => ht w (hBack bq t r hr w hw))
      _ (fun _ hw => hw) hz
    exact ⟨hforged, fun w hw => hsent w (hslot w hw)⟩

/-- Shared single-slot invariant theorem: any `2`-party functionality whose initial slot is empty
and whose honest sender `0` input, honest receiver `1` output/state, and backdoor steps respect
`slotMsg` achieves `channelForgeGame = PMF.pure false` whenever `0 ∉ C ∧ 1 ∉ C`. -/
theorem channelForgeGame_eq_pure_false {In BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality 2 In (List Bool) BackQ BackR)
    (isSend : In → Option (List Bool)) (slotMsg : F.State → Option (List Bool))
    (A : ExecAdversary 2 In (List Bool) BackQ BackR AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Z : Environment 2 In (List Bool) AdvQ AdvR) (κ : ℕ) (z : List Bool)
    (hinit : ∀ s, s ∈ (F.init κ C).eval.support → slotMsg s = none)
    (hIn0 : ∀ x s r, r ∈ ((F.onInput 0 x).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → isSend x = some w ∨ slotMsg s = some w)
    (hIn1 : ∀ x s r, r ∈ ((F.onInput 1 x).run s).eval.support →
      (∀ w, r.1 = some w → slotMsg s = some w) ∧ (∀ w, slotMsg r.2 = some w → slotMsg s = some w))
    (hBack : ∀ bq s r, r ∈ ((F.onBackdoor bq).run s).eval.support →
      ∀ w, slotMsg r.2 = some w → slotMsg s = some w) :
    channelForgeGame F isSend A C Z κ z = PMF.pure false := by
  let M := channelForgeMonitor (execMachine F.toProtocol A κ C) isSend
  let Inv : M.State → Prop := fun st =>
    st.forged = false ∧ ∀ w, slotMsg st.mach.2 = some w → w ∈ st.sent
  refine PMF.map_eq_pure_iff.mpr fun ⟨res, st₁⟩ hx => ?_
  supp_cases hx [channelForgeGame] with ⟨st₀, hst₀, hrun⟩
  supp_cases hst₀ [M, channelForgeMonitor, ProbComp.eval_bind, ProbComp.eval_pure] with
    ⟨mach₀, hmach₀, rfl⟩
  refine (Machine.mem_support_closeEval_runFrom_invariant M (fun _ => True)
    (fun st₁ st₂ => Inv st₁ → Inv st₂) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) (Z κ z)
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) (Z κ z))
    { mach := mach₀ } hrun (fun q st y _ hy hst => channelForgeMonitor_step_inv F isSend slotMsg A
      κ C h0 h1 hIn0 hIn1 hBack q st y hy hst.1 hst.2)
    ⟨rfl, fun w hw => absurd hw (by simp [hinit _ (mem_support_execMachine_init hmach₀).2])⟩).1

/-- Unconditional `0`-error authenticity / sender-integrity of `fauth` when sender `0 ∉ C` and
receiver `1 ∉ C`. -/
theorem fauth_authenticity_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 AuthInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin
      (fun Z κ =>
        channelForgeGame (fauth dom) (fun | .send w => some w | .recv => none) A C Z κ z)
      Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ => ?_
  refine channelForgeGame_eq_pure_false (fauth dom) _ (fun s => s.slot.msg) A C h0 h1 Z κ z
    (fun s hs => by supp_cases hs [fauth]; rfl) ?_ ?_ ?_
  · intro x s r hr w hw
    supp_cases hr [fauth, StateT.run]
    rcases (AuthState.input_facts dom 0 x s).2.2.2 w hw with hold | ⟨_, hx, _⟩
    · exact Or.inr hold
    · exact Or.inl (by subst hx; rfl)
  · intro x s r hr
    supp_cases hr [fauth, StateT.run]
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · cases x with
      | send _ => cases hw
      | recv =>
        exact congrArg AuthSlot.msg (AuthSlot.eq_of_read (by simpa [AuthState.input] using hw))
    · rwa [(AuthState.input_facts dom 1 x s).2.2.1 (by decide)] at hw
  · intro bq s r hr w hw
    supp_cases hr [fauth, StateT.run]
    cases bq with
    | leak => exact hw
    | release => simpa [AuthState.backdoor, AuthSlot.release_msg] using hw

private theorem fsmt_in0_inv (dom : ℕ → List Bool → Bool) (x : SmtInput) (s : SmtState)
    (r : Option (List Bool) × SmtState) (hr : r ∈ (((fsmt dom).onInput 0 x).run s).eval.support)
    (w : List Bool) (hw : r.2.msg = some w) :
    (fun | .send m => some m | .recv => none) x = some w ∨ s.msg = some w := by
  supp_cases hr [fsmt, SmtState.input, StateT.run]
  cases x with
  | recv => split_ifs at hw <;> exact Or.inr hw
  | send m =>
    by_cases hv : (s.msg.isNone && dom s.secParam m) = true
    · simp only [hv, ↓reduceIte] at hw
      split_ifs at hw <;> cases hw <;> exact Or.inl rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hw
      split_ifs at hw <;> exact Or.inr hw

/-- Unconditional `0`-error authenticity / sender-integrity of `fsmt` when sender `0 ∉ C` and
receiver `1 ∉ C`. -/
theorem fsmt_authenticity_succWithin {AdvQ AdvR : Type} {Resource : Type*}
    (dom : ℕ → List Bool → Bool)
    (A : ExecAdversary 2 SmtInput (List Bool) SmtBackdoor SmtStatus AdvQ AdvR)
    (C : Finset (Fin 2)) (h0 : 0 ∉ C) (h1 : 1 ∉ C)
    (Within : ℕ → Resource → Environment 2 SmtInput (List Bool) AdvQ AdvR → Prop)
    (z : List Bool) :
    Game.SuccWithin
      (fun Z κ =>
        channelForgeGame (fsmt dom) (fun | .send m => some m | .recv => none) A C Z κ z)
      Within (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ => ?_
  refine channelForgeGame_eq_pure_false (fsmt dom) _ (fun s => s.msg) A C h0 h1 Z κ z
    (fun s hs => by supp_cases hs [fsmt]; rfl) (fsmt_in0_inv dom) ?_ ?_
  · intro x s r hr
    supp_cases hr [fsmt, SmtState.input, StateT.run]
    refine ⟨fun w hw => ?_, fun _ hw => by simpa [show (1 : Fin 2) ≠ 0 by decide] using hw⟩
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] at hw
    by_cases hdel : s.delivered <;> simp_all
  · intro bq s r hr w hw
    supp_cases hr [fsmt, SmtState.backdoor, StateT.run]
    cases bq with
    | deliver =>
      dsimp only [SmtState.backdoor] at hw
      by_cases hl : s.live <;> simpa [hl] using hw
    | _ => exact hw

/-! ### Sharp `q = 1` vs. `q = 2` confidentiality and authenticity separations -/

private theorem fauth_mapChannelQuery_step {AdvQ AdvR : Type}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ)
    (s₀ : (execMachine (fauth dom).toProtocol A κ C).State) (hs₀ : s₀.2 = { secParam := κ })
    (q : (Fin 2 × AuthInput) ⊕ AdvQ)
    (cont : execSpec 2 AuthInput (List Bool) AdvQ AdvR q →
      ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Bool)
    (hrem : ∀ a, (cont a).IsQueryBounded 0) :
    Prod.fst <$> (execMachine (fauth dom).toProtocol A κ C).runFrom
      (ProbOracleComp.simulate
        (mapChannelQuery
          (fun x : AuthInput => match x with | .send w => .send (f w) | .recv => .recv)
          (Option.map g))
        (ProbOracleComp.query q >>= cont)) s₀ =
      Prod.fst <$> (execMachine (fauth dom).toProtocol A κ C).runFrom
        (ProbOracleComp.query q >>= cont) s₀ := by
  let M := execMachine (fauth dom).toProtocol A κ C
  have hzero {α : Type} (σ : (q : _) → ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR)
      (execSpec 2 AuthInput (List Bool) AdvQ AdvR q)) (p : ProbOracleComp _ α)
      (hp : p.IsQueryBounded 0) : ProbOracleComp.simulate σ p = p := by
    conv_rhs => rw [← ProbOracleComp.simulate_query_self p]
    simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
    exact hp.queriesSatisfy_false.interpret_congr (m := ProbOracleComp _)
      fun | .inl _, _ => rfl | .inr _, h => h.elim
  rw [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]
  rcases q with ⟨i, x⟩ | a
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · simp only [mapChannelQuery, ↓reduceIte]
      uc_norm
      by_cases h0 : (0 : Fin 2) ∈ C
      · uc_norm [execMachine_handle_inl_of_mem _ A κ C h0, hzero _ _ (hrem none)]
      · have hs (y : AuthInput) := execMachine_ideal_handle_inl_of_pure (fauth dom) A κ C h0 y s₀
          (r := none) (s' := (AuthState.input dom 0 y s₀.2).2) (by cases y <;> rfl)
        uc_norm [hs, hzero _ _ (hrem none)]
        simpa only [bind_pure_comp] using Machine.runFrom_intertwine M M (fun _ => False)
          (fun _ _ => True) (cont none) (hrem none).queriesSatisfy_false _ _ trivial
          (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl) fun _ _ _ _ _ h => h.elim
    · simp only [mapChannelQuery, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      uc_norm
      by_cases h1 : (1 : Fin 2) ∈ C
      · uc_norm [execMachine_handle_inl_of_mem _ A κ C h1, Option.map_none, hzero _ _ (hrem none)]
      · have hs := execMachine_ideal_handle_inl_of_pure (fauth dom) A κ C h1 x s₀
          (r := none) (s' := s₀.2)
          (by cases x <;> simp [fauth, AuthState.input, AuthSlot.read, StateT.run, hs₀])
        uc_norm [hs, Option.map_none, hzero _ _ (hrem none)]
  · dsimp only [mapChannelQuery]
    uc_norm
    exact bind_congr fun ⟨r, _⟩ => by rw [hzero _ (cont r) (hrem r)]

/-- Any environment making at most `1` external query has identical `fauth` execution under
`mapAuthEnv f g Z` and `Z`, hence `0` advantage. -/
theorem exec_fauth_mapAuthEnv_within_one_eq {AdvQ AdvR : Type}
    (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (A : ExecAdversary 2 AuthInput (List Bool) AuthBackdoor (Option (List Bool)) AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : (Z κ z).IsQueryBounded 1) :
    exec (fauth dom).toProtocol A C (mapAuthEnv f g Z) κ z =
      exec (fauth dom).toProtocol A C Z κ z := by
  let M := execMachine (fauth dom).toProtocol A κ C
  have hinit := execMachine_ideal_init_of_pure (fauth dom) A κ C (sF := { secParam := κ }) rfl
  refine congrArg Machine.closeProgram ?_
  uc_norm [Machine.link, hinit]
  refine bind_congr fun sA₀ => ?_
  let s₀ : M.State := (sA₀, { secParam := κ })
  have haux : ∀ (prog : ProbOracleComp _ Bool) {r : ℕ}, r ≤ 1 → prog.IsQueryBounded r →
      Prod.fst <$> M.runFrom (ProbOracleComp.simulate (mapChannelQuery
        (fun | .send w => .send (f w) | .recv => .recv) (Option.map g)) prog) s₀ =
      Prod.fst <$> M.runFrom prog s₀ := by
    intro prog r hr hq
    induction hq with
    | pure b _ => rfl
    | liftBind q cont _ hrem ih =>
      rcases q with k | q
      · rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.simulate_bind,
          ProbOracleComp.simulate_sample]
        uc_norm
        exact bind_congr fun a => ih a (by simpa using hr)
      · exact fauth_mapChannelQuery_step dom f g A C κ s₀ rfl q cont
          (Nat.eq_zero_of_le_zero (Nat.succ_le_succ_iff.mp (by simpa using hr)) ▸ hrem)
  exact haux (Z κ z) le_rfl hZ

/-- Minimal `2`-query attack breaking `fauth` confidentiality via `AuthBackdoor.leak`: submits `w₀`
on sender `0` and queries the backdoor leak. -/
@[expose] def authLeakAttack (w₀ : List Bool) :
    Environment 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput AuthBackdoor) (RoutedNetR (List Bool) (Option (List Bool))) :=
  fun _ _ => do
    let _ ← queryParty 0 (.send w₀)
    let leaked ← queryAdv (.inr AuthBackdoor.leak)
    return match leaked with
      | .inr (some w) => decide (w = w₀)
      | _ => false

/-- `authLeakAttack w₀` makes at most `2` external queries. -/
theorem authLeakAttack_isQueryBounded (w₀ : List Bool) (κ : ℕ) (z : List Bool) :
    (authLeakAttack w₀ κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- When `dom κ w₀ = true` and `f w₀ ≠ w₀`, the `2`-query `authLeakAttack w₀` distinguishes
`mapAuthEnv f g (authLeakAttack w₀)` from `authLeakAttack w₀` against `fauth dom` at `C = ∅` with
advantage `1`. -/
theorem advantage_authLeakAttack_eq_one (dom : ℕ → List Bool → Bool) (f g : List Bool → List Bool)
    (w₀ : List Bool) (κ : ℕ) (z : List Bool)
    (hdom : dom κ w₀ = true) (hf : f w₀ ≠ w₀) :
    Game.advantage
      (exec (fauth dom).toProtocol (dummyAdversary 2 _ _) ∅
        (mapAuthEnv f g (authLeakAttack w₀)) κ z).eval
      (exec (fauth dom).toProtocol (dummyAdversary 2 _ _) ∅
        (authLeakAttack w₀) κ z).eval = 1 := by
  rw [exec_dummyAdversary, exec_dummyAdversary,
    Machine.eval_run_of_init_pure _ _ rfl, Machine.eval_run_of_init_pure _ _ rfl]
  have heval (w : List Bool) :
      (closeEval ((corruptRouter ∅ ((fauth dom).toProtocol κ ∅)).runFrom (do
        let _ ← queryParty 0 (.send w)
        let leaked ← queryAdv (.inr AuthBackdoor.leak)
        return match leaked with
          | .inr (some v) => decide (v = w₀)
          | _ => false) { secParam := κ })).map Prod.fst =
        PMF.pure (if dom κ w then decide (w = w₀) else false) := by
    uc_norm [queryParty, queryAdv, corruptRouter, routeNet, IdealFunctionality.toProtocol, fauth,
      AuthState.input, AuthState.backdoor, AuthSlot.submit, Finset.notMem_empty, ↓reduceIte,
      StateT.run]
    cases dom κ w <;> simp
  have hL : mapAuthEnv f g (authLeakAttack w₀) κ z = (do
      let _ ← queryParty 0 (.send (f w₀))
      let leaked ← queryAdv (.inr AuthBackdoor.leak)
      return match leaked with
        | .inr (some v) => decide (v = w₀)
        | _ => false) := by
    simp only [mapAuthEnv, authLeakAttack, queryParty, queryAdv, mapChannelQuery,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      ↓reduceIte]
    rfl
  rw [hL, heval (f w₀), show (closeEval ((corruptRouter ∅ ((fauth dom).toProtocol κ ∅)).runFrom
      (authLeakAttack w₀ κ z) { secParam := κ })).map Prod.fst = _ from heval w₀, hdom]
  simp only [↓reduceIte, decide_true, decide_eq_false hf, Bool.ite_false_right, Bool.and_false]
  exact Game.advantage_pure_of_ne (by decide)

/-- Minimal insecure backdoor allowing the adversary to inject a released word directly into the
channel slot without sender `0`'s involvement. -/
inductive SpoofBackdoor : Type where
  | inject (w : List Bool)
  deriving DecidableEq

/-- Counterexample channel extending single-slot delivery with `SpoofBackdoor.inject w`, violating
authenticity at `2` queries while remaining unforgeable at `q = 1`. -/
@[expose] def spoofableAuth :
    IdealFunctionality 2 AuthInput (List Bool) SpoofBackdoor Unit where
  State := AuthSlot
  init _ _ := pure {}
  onInput i x := StateT.mk fun s =>
    match x with
    | .send w => pure (none, if i = 0 then s.submit (fun _ => true) w else s)
    | .recv => pure (if i = 1 then s.read else none, s)
  onBackdoor
    | .inject w => StateT.mk fun _ => pure ((), { msg := some w, released := true })

private abbrev spoofMonitor {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin 2)) :=
  channelForgeMonitor (execMachine spoofableAuth.toProtocol A κ C)
    (fun | .send w => some w | .recv => none)

private theorem spoofableAuth_within_one_step {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) {st₀ st₁ : (spoofMonitor A κ C).State}
    (hmach₀ : st₀.mach.2 = {}) (hforged₀ : st₀.forged = false)
    {q : (Fin 2 × AuthInput) ⊕ AdvQ} {reply : execSpec 2 AuthInput (List Bool) AdvQ AdvR q}
    (hst₁ : (reply, st₁) ∈ (closeEval (((spoofMonitor A κ C).handle q).run st₀)).support) :
    st₁.forged = false := by
  rcases st₀ with ⟨mach₀, sent₀, forged₀⟩
  dsimp only at hmach₀ hforged₀
  rcases q with ⟨i, x⟩ | a <;>
    (supp_cases hst₁ [spoofMonitor, channelForgeMonitor, StateT.run_mk, closeEval_bind,
        closeEval_pure] with ⟨⟨out, mach'⟩, hmach', hpair⟩
     cases hpair)
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
    · simp [hforged₀]
    · by_cases h1 : (1 : Fin 2) ∈ C
      · supp_cases hmach' [execMachine_handle_inl_of_mem spoofableAuth.toProtocol A κ C h1,
          StateT.run_pure, closeEval_pure]
        simp [hforged₀]
      · obtain ⟨_, hout', _, _⟩ := mem_support_execMachine_ideal_handle_inl_of_notMem h1 hmach'
        cases x <;>
          supp_cases hout' [spoofableAuth, StateT.run_mk, AuthSlot.read, hmach₀,
            show (1 : Fin 2) ≠ 0 by decide, Bool.false_eq_true, ↓reduceIte]
        all_goals simp [hforged₀]
  · exact hforged₀

private theorem spoofableAuth_within_one_prog {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (κ : ℕ) {st₀ st' : (spoofMonitor A κ C).State}
    (hmach₀ : st₀.mach.2 = {}) (hforged₀ : st₀.forged = false)
    (prog : ProbOracleComp (execSpec 2 AuthInput (List Bool) AdvQ AdvR) Bool)
    {r : ℕ} (hr : r ≤ 1) (hq : prog.IsQueryBounded r) {res : Bool}
    (hx : (res, st') ∈ (closeEval ((spoofMonitor A κ C).runFrom prog st₀)).support) :
    st'.forged = false := by
  induction hq with
  | pure a _ =>
    supp_cases hx [Machine.runFrom_pure, closeEval_pure]
    exact hforged₀
  | liftBind q cont rem hrem ih =>
    rcases q with k | q
    · rw [Machine.runFrom_bind, Machine.runFrom_query_inl, bind_map_left, closeEval_bind] at hx
      supp_cases hx with ⟨a, -, hx'⟩
      exact ih a (by simpa using hr) hx'
    · have hrem0 : rem = 0 := by
        simp only [Sum.elim_inr] at hr
        omega
      rw [Machine.runFrom_bind, closeEval_bind] at hx
      change _ ∈ (closeEval ((spoofMonitor A κ C).runFrom (ProbOracleComp.query q) st₀) >>=
        _).support at hx
      supp_cases hx [Machine.runFrom_query] with ⟨⟨reply, st₁⟩, hst₁, hcont⟩
      have hst : st₁ = st' :=
        Machine.mem_support_closeEval_runFrom_invariant (spoofMonitor A κ C) (fun _ => False) Eq
          (fun _ => rfl) (fun h1 h2 => h1.trans h2) (cont reply)
          (ProbOracleComp.IsQueryBounded.queriesSatisfy_false (hrem0 ▸ hrem reply))
          st₁ hcont fun _ _ _ h => h.elim
      exact hst ▸ spoofableAuth_within_one_step A C κ hmach₀ hforged₀ hst₁

/-- Every `1`-query environment against `spoofableAuth` achieves forgery probability `0` for every
adversary `A` and corruption set `C`. -/
theorem succProbability_spoofableAuth_within_one_eq_zero {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) SpoofBackdoor Unit AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 AuthInput (List Bool) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) (hZ : (Z κ z).IsQueryBounded 1) :
    Game.succProbability
      (channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none) A C Z κ z) = 0 := by
  refine Game.succProbability_eq_zero_iff.mpr (PMF.map_eq_pure_iff.mpr fun ⟨_, _⟩ hx => ?_)
  supp_cases hx [channelForgeGame] with ⟨st₀, hst₀, hx'⟩
  supp_cases hst₀ [channelForgeMonitor, ProbComp.eval_bind, ProbComp.eval_pure] with
    ⟨_, hmach₀, rfl⟩
  exact spoofableAuth_within_one_prog A C κ (mem_support_execMachine_ideal_init_of_pure rfl hmach₀)
    rfl (Z κ z) le_rfl hZ hx'

/-- Minimal `2`-query forgery attack against `spoofableAuth`: injects `[true]` via
`SpoofBackdoor.inject` and polls receiver `1` with `.recv`. -/
@[expose] def authSpoofAttack :
    Environment 2 AuthInput (List Bool)
      (RoutedNetQ 2 AuthInput SpoofBackdoor) (RoutedNetR (List Bool) Unit) :=
  fun _ _ => do
    let _ ← queryAdv (.inr (SpoofBackdoor.inject [true]))
    let _ ← queryParty 1 .recv
    return true

/-- `authSpoofAttack` makes at most `2` external queries. -/
theorem authSpoofAttack_isQueryBounded (κ : ℕ) (z : List Bool) :
    (authSpoofAttack κ z).IsQueryBounded 2 :=
  (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)

/-- `authSpoofAttack` wins the `channelForgeGame` against `spoofableAuth` at `C = ∅` with
probability `1`. -/
theorem succProbability_authSpoofAttack_eq_one (κ : ℕ) (z : List Bool) :
    Game.succProbability
      (channelForgeGame spoofableAuth (fun | .send w => some w | .recv => none)
        (dummyAdversary 2 _ _) ∅ authSpoofAttack κ z) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  let M := channelForgeMonitor (execMachine spoofableAuth.toProtocol (dummyAdversary 2 _ _) κ ∅)
    (fun | .send w => some w | .recv => none)
  let s0 : M.State := { mach := (PUnit.unit, ({} : AuthSlot)) }
  let finalSlot : AuthSlot := { msg := some [true], released := true }
  have hinit : M.init = pure s0 := by
    uc_norm [M, s0, channelForgeMonitor,
      execMachine_ideal_init_of_pure_pair spoofableAuth (dummyAdversary 2 _ _) κ ∅
        (sA := PUnit.unit) (sF := ({} : AuthSlot)) rfl rfl]
  have h1 : (M.handle (.inr (.inr (SpoofBackdoor.inject [true])))).run s0 =
      pure (.inr (), { mach := (PUnit.unit, finalSlot), sent := [], forged := false }) := by
    uc_norm [M, s0, channelForgeMonitor, StateT.run_mk,
      execMachine_dummy_handle_inr_inr_of_pure spoofableAuth κ ∅ (.inject [true])
        (PUnit.unit, ({} : AuthSlot)) (r := ()) (s' := finalSlot) rfl]
  have h2 : (M.handle (.inl (1, .recv))).run
      { mach := (PUnit.unit, finalSlot), sent := [], forged := false } =
      pure (some [true], { mach := (PUnit.unit, finalSlot), sent := [], forged := true }) := by
    uc_norm [M, channelForgeMonitor, StateT.run_mk,
      execMachine_ideal_handle_inl_of_pure spoofableAuth (dummyAdversary 2 _ _) κ ∅
        (Finset.notMem_empty 1) .recv (PUnit.unit, finalSlot)
        (r := some [true]) (s' := finalSlot) rfl]
  dsimp only [channelForgeGame]
  change (M.init.eval.bind fun st₀ =>
    closeEval (M.runFrom (authSpoofAttack κ z) st₀)).map (fun (_, st) => st.forged) =
    PMF.pure true
  uc_norm [authSpoofAttack, queryParty, queryAdv, hinit, h1, h2]

end Cslib.Crypto.Protocols.UC
