/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.DuplexChannel
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Security Bounds and Tampering Breaks for `fauthDuplex`

This module is **original library infrastructure (no cited source)** complementing
`fauthDuplex` (`CslibFrontier/Crypto/Protocols/UC/Functionality/DuplexChannel.lean`, itself an
original pull-model adaptation after `[Canetti2020]`) with concrete-security `Game.SuccWithin`
bounds, a slot-preservation invariant (`execMachine_fauthDuplex_mem_support_slot_msg`), and a
sharp tampering separation (`malleableDuplex`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.DuplexInteract`,
  `Cslib.Crypto.Protocols.UC.duplexExecSpec`, `Cslib.Crypto.Protocols.UC.DuplexProtocol`:
  adversary/body pair and interface abbreviations for 2-party `fauthDuplex`-typed protocols.
* `Cslib.Crypto.Protocols.UC.DuplexProgNoSend`: query predicate asserting a UC execution program
  makes no direct `send` call on party `i`.
* `Cslib.Crypto.Protocols.UC.duplexIntegrityEnv`,
  `Cslib.Crypto.Protocols.UC.duplexIntegrityGame`: honest sender `i` submits `w κ`, the
  adversary and environment body interact freely, and receiver `1 - i` tests for delivery of any
  word `w' ≠ w κ`.
* `Cslib.Crypto.Protocols.UC.duplexUnauthForgeEnv`,
  `Cslib.Crypto.Protocols.UC.duplexUnauthForgeGame`: unauthenticated-forgery game in which
  honest sender `i` never sends and receiver `1 - i` checks for any `some _` output.
* `Cslib.Crypto.Protocols.UC.malleableDuplex`,
  `Cslib.Crypto.Protocols.UC.duplexTamperWitness`: non-authenticated duplex variant applying an
  arbitrary modifier `tamper : List Bool → List Bool` upon `DuplexBackdoor.release`, paired with
  an explicit `1`-query adversary/body witness.

## Main results

* `Cslib.Crypto.Protocols.UC.execMachine_fauthDuplex_mem_support_slot_msg`: running any program
  `prog` against `execMachine (fauthDuplex dom).toProtocol A κ C` preserves `(sD.get i).msg = w?`
  on every reachable state; when `w?.isSome`, first-valid-wins keeps `some w` even if `i ∈ C` or
  `prog` calls `send` on `i`, while when `w? = none`, preservation assumes `i ∉ C` and
  `DuplexProgNoSend i prog`.
* `Cslib.Crypto.Protocols.UC.duplexIntegrityGame_fauthDuplex_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.fauthDuplex_integrity_succWithin`: for any honest sender `i ∉ C`
  (allowing `1 - i ∈ C`) and `w : ℕ → List Bool` with `dom κ (w κ) = true`, `duplexIntegrityGame`
  evaluates to `PMF.pure false`, giving `Game.SuccWithin` error `0` over arbitrary `{Within}`.
* `Cslib.Crypto.Protocols.UC.fauthDuplex_unauthForge_succWithin`: when `i ∉ C` and
  `DuplexProgNoSend i (D.body κ z)`, `duplexUnauthForgeGame` achieves `Game.SuccWithin` error `0`.
* `Cslib.Crypto.Protocols.UC.succProbability_duplexIntegrityGame_malleable_eq_one`,
  `Cslib.Crypto.Protocols.UC.not_malleableDuplex_integrity_succWithin_lt`: when `dir ∉ C` and
  `1 - dir ∉ C` (forcing `C = ∅` on `Fin 2`), `dom κ (w κ) = true`, and `tamper (w κ) ≠ w κ`,
  `duplexTamperWitness dir` achieves exact success probability `1` against `malleableDuplex`,
  refuting `Game.SuccWithin` below `1` over any `{Within}` admitting `duplexTamperWitness dir`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: the section "Authenticated
  Communication".
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

section ConcreteDuplex

/-- Execution oracle interface for duplex channel environments. -/
abbrev duplexExecSpec (AdvQ AdvR : Type) :=
  execSpec 2 AuthInput (List Bool) AdvQ AdvR

/-- A `(ExecAdversary, Environment body)` pair interacting with a `fauthDuplex`-typed 2-party
protocol. -/
structure DuplexInteract (AdvQ AdvR : Type) : Type 1 where
  /-- The interactive adversary talking to the routed backdoor port. -/
  adv : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR
  /-- The environment interaction body executed between sending and receiving. -/
  body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit

/-- Type of 2-party protocols with the unrouted `DuplexBackdoor` interface of `fauthDuplex`. -/
abbrev DuplexProtocol :=
  Protocol 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool))

/-- Predicate asserting an execution program never sends on honest party `i` directly. -/
@[expose] def DuplexProgNoSend {AdvQ AdvR α : Type} (i : Fin 2)
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) fun q => match q with
    | Sum.inl (j, .send _) => j ≠ i
    | _ => True) prog

/-- Concrete integrity environment: honest sender `i` sends `w`, `body` interacts freely, and
honest receiver `1 - i` polls `recv`; outputs `true` iff `1 - i` receives some word `w' ≠ w`. -/
@[expose] def duplexIntegrityEnv {AdvQ AdvR : Type} (i : Fin 2) (w : List Bool)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send w)
    body κ z
    let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
    return match out with
      | none => false
      | some w' => decide (w' ≠ w)

/-- Concrete integrity game for duplex channel protocols over a `κ`-indexed message family
`w : ℕ → List Bool`. -/
@[expose] noncomputable def duplexIntegrityGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool)
    (D : DuplexInteract AdvQ AdvR) (κ : ℕ) : Game :=
  (exec π D.adv C (duplexIntegrityEnv i (w κ) D.body) κ z).eval

/-- Concrete unauthenticated-forgery environment: honest sender `i` never sends `w`, `body`
interacts freely, and receiver `1 - i` polls `recv`; outputs `true` iff `some _` is received. -/
@[expose] def duplexUnauthForgeEnv {AdvQ AdvR : Type} (i : Fin 2)
    (body : ℕ → List Bool → ProbOracleComp (duplexExecSpec AdvQ AdvR) Unit) :
    Environment 2 AuthInput (List Bool) AdvQ AdvR :=
  fun κ z => do
    body κ z
    let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
    return out.isSome

/-- Concrete unauthenticated-forgery game for duplex channel protocols. -/
@[expose] noncomputable def duplexUnauthForgeGame {AdvQ AdvR : Type} (π : DuplexProtocol)
    (i : Fin 2) (C : Finset (Fin 2)) (z : List Bool) (D : DuplexInteract AdvQ AdvR) (κ : ℕ) :
    Game :=
  (exec π D.adv C (duplexUnauthForgeEnv i D.body) κ z).eval

private theorem duplex_input_preserves_slot_msg (dom : ℕ → List Bool → Bool) (i j : Fin 2)
    (x : AuthInput) (s : DuplexState) (w? : Option (List Bool))
    (hs : (s.get i).msg = w?) (hnoSend : w? = none → ∀ v, x = .send v → j ≠ i) :
    ((DuplexState.input dom j x s).2.get i).msg = w? := by
  cases x with
  | recv => exact hs
  | send v =>
    by_cases hji : j = i
    · subst hji
      cases hw : w? with
      | none => exact False.elim (hnoSend hw v rfl rfl)
      | some w => simp [DuplexState.input, AuthSlot.submit, hs.trans hw]
    · simpa [DuplexState.input, DuplexState.get_set_of_ne _ (Ne.symm hji)] using hs

private theorem duplex_backdoor_preserves_slot_msg (i : Fin 2) (q : DuplexBackdoor)
    (s : DuplexState) : ((DuplexState.backdoor q s).2.get i).msg = (s.get i).msg := by
  cases q with
  | leak j => rfl
  | release j =>
    by_cases hji : j = i
    · subst hji
      simp only [DuplexState.backdoor, AuthSlot.release, DuplexState.get_set_self]
      split_ifs <;> rfl
    · simp only [DuplexState.backdoor, DuplexState.get_set_of_ne _ (Ne.symm hji)]

/-- Under `execMachine (fauthDuplex dom).toProtocol A κ C`, running `prog` from state `s`
preserves `(s.2.get i).msg = w?` across every reachable state: when `w?.isSome`, first-valid-wins
keeps `some w` even if `i ∈ C` or `prog` calls `send` on `i`; when `w? = none`, preservation
assumes honest `i ∉ C` and `DuplexProgNoSend i prog`. -/
theorem execMachine_fauthDuplex_mem_support_slot_msg {dom : ℕ → List Bool → Bool}
    {C : Finset (Fin 2)} {i : Fin 2} {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) AdvQ AdvR)
    (κ : ℕ) (w? : Option (List Bool)) {α : Type}
    (prog : ProbOracleComp (duplexExecSpec AdvQ AdvR) α)
    (s : (execMachine ((fauthDuplex dom).toProtocol) A κ C).State)
    (hs : (s.2.get i).msg = w?)
    (hnone : w? = none → i ∉ C ∧ DuplexProgNoSend i prog) :
    ∀ a sA sD, (a, sA, sD) ∈
      (closeEval ((execMachine ((fauthDuplex dom).toProtocol) A κ C).runFrom prog s)).support →
      (sD.get i).msg = w? := by
  intro a sA sD hp
  let Inv : (Fin 2 × AuthInput) ⊕ AdvQ → Prop := fun q =>
    w? = none → match q with | .inl (j, .send _) => j ≠ i | _ => True
  have hinv : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) prog := by
    by_cases hw : w? = none
    · exact (hnone hw).2.mono fun q hq => by
        rcases q with _ | _ <;> [exact trivial; exact fun _ => hq]
    · exact (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog).mono
        fun _ _ h' => absurd h' hw
  exact execMachine_ideal_invariant_of_mem_support_runFrom (fauthDuplex dom) A κ C Inv
    (fun t => (t.get i).msg = w?)
    (fun j x t hq _ ht r hr => by
      supp_cases hr [fauthDuplex, StateT.run]
      exact duplex_input_preserves_slot_msg dom i j x t w? ht fun hw _ hx => by
        subst hx
        exact hq hw)
    (fun j x t hj ht r hr => by
      supp_cases hr [fauthDuplex, StateT.run]
      exact duplex_input_preserves_slot_msg dom i j x t w? ht fun hw _ _ hji =>
        (hnone hw).1 (hji ▸ hj))
    (fun bq t ht r hr => by
      supp_cases hr [fauthDuplex, StateT.run]
      exact (duplex_backdoor_preserves_slot_msg i bq t).trans ht)
    prog hinv hs hp

private theorem fauthDuplex_body_recv_eq_pure_false (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (κ : ℕ) (w? : Option (List Bool)) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (z : List Bool)
    (hnone : w? = none → i ∉ C ∧ DuplexProgNoSend i (D.body κ z))
    (μ : PMF (execMachine (fauthDuplex dom).toProtocol D.adv κ C).State)
    (hμ : ∀ s ∈ μ.support, (s.2.get i).msg = w?) :
    (μ.bind fun s =>
      (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
        (do D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ w?))) s)).map Prod.fst) =
      PMF.pure false := by
  refine PMF.bind_eq_pure_of_forall_mem_support fun s hs => PMF.map_eq_pure_iff.mpr ?_
  rintro ⟨b, s_end⟩ hb
  supp_cases hb [Machine.runFrom_bind, closeEval_bind, Machine.runFrom_pure, closeEval_pure]
    with ⟨⟨_, sA_mid, sD_mid⟩, hmid, ⟨out, s_after⟩, hout, rfl, rfl⟩
  have hslot := execMachine_fauthDuplex_mem_support_slot_msg (dom := dom) D.adv κ w?
    (D.body κ z) s (hμ s hs) hnone () sA_mid sD_mid hmid
  by_cases hrec : 1 - i ∈ C
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_queryParty_of_mem hrec hout
    rfl
  · obtain ⟨rfl, _⟩ := mem_support_execMachine_ideal_queryParty_of_pure hrec rfl hout
    simp only [AuthSlot.read, sub_sub_cancel (1 : Fin 2) i, hslot]
    cases w? with
    | none => simp [Option.elim]
    | some w => by_cases hrel : (sD_mid.get i).released <;> simp [hrel]

/-- Honest `fauthDuplex` integrity game evaluates to `PMF.pure false` whenever `i ∉ C` and
`dom κ (w κ) = true` (including when `1 - i ∈ C`, where `corruptRouter` returns `none`). -/
theorem duplexIntegrityGame_fauthDuplex_eq_pure_false (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    (D : DuplexInteract AdvQ AdvR) (κ : ℕ) (hi : i ∉ C) (hdom : dom κ (w κ) = true) :
    duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z D κ = PMF.pure false := by
  have hprog :
      duplexIntegrityEnv i (w κ) D.body κ z =
        (do let _ ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))
            D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ some (w κ)))) :=
    bind_congr fun _ => bind_congr fun _ => bind_congr fun out => by cases out <;> simp
  change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
    (duplexIntegrityEnv i (w κ) D.body κ z)) = PMF.pure false
  rw [hprog]
  simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
  let μ := (execMachine (fauthDuplex dom).toProtocol D.adv κ C).init.eval.bind fun s0 =>
    (closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).runFrom
      (queryParty (AdvQ := AdvQ) (AdvR := AdvR) i (.send (w κ))) s0)).map Prod.snd
  refine Eq.trans (by uc_norm [μ])
    (fauthDuplex_body_recv_eq_pure_false dom i C κ (some (w κ)) D z (fun h => by cases h) μ
      fun s1 hs1 => ?_)
  supp_cases hs1 [μ] with ⟨s0, hs0, ⟨r, st'⟩, hx, rfl⟩
  obtain ⟨_, _, hst'⟩ := mem_support_execMachine_ideal_queryParty_of_pure hi rfl hx
  have hinit : s0.2 = { secParam := κ } := mem_support_execMachine_ideal_init_of_pure rfl hs0
  have hem : (({ secParam := κ } : DuplexState).get i) = {} := by fin_cases i <;> rfl
  simp [hst', AuthSlot.submit, hinit, hem, hdom]

/-- **Concrete authenticated integrity for `fauthDuplex`:** for any honest sender `i ∉ C` and valid
`κ`-indexed message family `w` (`∀ κ, dom κ (w κ) = true`), no computationally unbounded adversary
or environment can cause `1 - i` to output a different word `w' ≠ w κ` (`Game.SuccWithin` with `0`
error over any `{Within}`). -/
theorem fauthDuplex_integrity_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (w : ℕ → List Bool) (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type}
    {Resource : Type*} (Within : ℕ → Resource → DuplexInteract AdvQ AdvR → Prop)
    (hi : i ∉ C) (hdom : ∀ κ, dom κ (w κ) = true) :
    Game.SuccWithin (duplexIntegrityGame (fauthDuplex dom).toProtocol i w C z) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ D _ =>
    duplexIntegrityGame_fauthDuplex_eq_pure_false dom i w C z D κ hi (hdom κ)

/-- **Concrete unauthenticated-forgery impossibility for `fauthDuplex`:** when honest sender `i ∉ C`
never submits a word and the environment body satisfies `DuplexProgNoSend i (D.body κ z)`, no
adversarial interaction can forge a word on direction `i → 1 - i` (`Game.SuccWithin` with `0`
error against `fun κ (_ : Unit) D => DuplexProgNoSend i (D.body κ z)`). -/
theorem fauthDuplex_unauthForge_succWithin (dom : ℕ → List Bool → Bool) (i : Fin 2)
    (C : Finset (Fin 2)) (z : List Bool) {AdvQ AdvR : Type} (hi : i ∉ C) :
    Game.SuccWithin (duplexUnauthForgeGame (fauthDuplex dom).toProtocol i C z)
      (fun κ (_ : Unit) (D : DuplexInteract AdvQ AdvR) => DuplexProgNoSend i (D.body κ z))
      (fun _ _ => 0) := by
  refine Game.succWithin_zero_of_eq_pure_false fun κ _ D hno => ?_
  have hprog :
      duplexUnauthForgeEnv i D.body κ z =
        (do D.body κ z
            let out ← queryParty (AdvQ := AdvQ) (AdvR := AdvR) (1 - i) .recv
            return out.elim false (fun v => decide (some v ≠ none))) :=
    bind_congr fun _ => bind_congr fun out => by cases out <;> rfl
  simp only [duplexUnauthForgeGame, exec]
  change closeEval ((execMachine (fauthDuplex dom).toProtocol D.adv κ C).link
    (duplexUnauthForgeEnv i D.body κ z)) = PMF.pure false
  rw [hprog]
  simp only [Machine.link, closeEval_bind, closeEval_sample, closeEval_map]
  exact fauthDuplex_body_recv_eq_pure_false dom i C κ none D z (fun _ => ⟨hi, hno⟩) _
    fun s0 hs0 => by
      have hinit : s0.2 = { secParam := κ } := mem_support_execMachine_ideal_init_of_pure rfl hs0
      rw [hinit]
      fin_cases i <;> rfl

/-! ### Sharp unauthenticated/malleable tampering break (`= 1`) -/

/-- Unauthenticated/malleable variant of `fauthDuplex` whose `release` backdoor applies
`tamper` to the stored word while releasing it. -/
@[expose] def malleableDuplex (dom : ℕ → List Bool → Bool) (tamper : List Bool → List Bool) :
    IdealFunctionality 2 AuthInput (List Bool) DuplexBackdoor (Option (List Bool)) where
  State := DuplexState
  init κ _ := pure { secParam := κ }
  onInput i x s := pure (DuplexState.input dom i x s)
  onBackdoor q s := match q with
    | .leak _ => pure (DuplexState.backdoor q s)
    | .release j =>
      let t := s.get j
      let t' : AuthSlot :=
        if t.msg.isSome then { msg := t.msg.map tamper, released := true } else t
      pure (none, s.set j t')

/-- Packaged explicit `1`-query tampering witness against `malleableDuplex`, sending
`DuplexBackdoor.release dir` via its adversary and triggering it with `1` call in its body. -/
@[expose] def duplexTamperWitness (dir : Fin 2) :
    DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) where
  adv := fun _ _ => {
    State := Unit
    init := pure ()
    handle _ := StateT.lift (queryNet (NetQ := RoutedNetQ 2 AuthInput DuplexBackdoor)
      (NetR := RoutedNetR (List Bool) (Option (List Bool))) (.inr (.release dir))) }
  body := fun _ _ => do
    let _ ← queryAdv ()
    pure ()

private abbrev singleNetBackdoorAdv {BackQ BackR : Type} (bq : BackQ) :
    ExecAdversary 2 AuthInput (List Bool) BackQ BackR Unit (RoutedNetR (List Bool) BackR) :=
  fun _ _ => {
    State := Unit
    init := pure ()
    handle := fun _ => StateT.lift (queryNet (.inr bq)) }

private theorem execMachine_ideal_handle_singleNetBackdoor {BackQ BackR : Type}
    (F : IdealFunctionality 2 AuthInput (List Bool) BackQ BackR)
    (bq : BackQ) (κ : ℕ) (C : Finset (Fin 2)) (sF : F.State)
    {r : BackR} {sF' : F.State} (h : (F.onBackdoor bq).run sF = pure (r, sF')) :
    ((execMachine F.toProtocol (singleNetBackdoorAdv bq) κ C).handle (.inr ())).run
        (((), sF) : (execMachine F.toProtocol (singleNetBackdoorAdv bq) κ C).State) =
      pure (.inr r, (((), sF') :
        (execMachine F.toProtocol (singleNetBackdoorAdv bq) κ C).State)) := by
  refine (execMachine_handle_inr F.toProtocol (singleNetBackdoorAdv bq) κ C () ((), sF)).trans ?_
  uc_norm [singleNetBackdoorAdv, liftNet, queryNet, corruptRouter_handle_inr_inr]
  change (ProbOracleComp.sample ((F.onBackdoor bq).run sF) >>=
    fun a => pure ((Sum.inr a.1 : RoutedNetR (List Bool) BackR), ((), a.2))) = _
  rw [h]
  uc_norm

/-- Exact success probability `1` against `malleableDuplex dom tamper` for `duplexTamperWitness`
whenever `dir ∉ C` and `1 - dir ∉ C` (which together force `C = ∅` on `Fin 2`, where both sender
and receiver are honest), `dom κ (w κ) = true`, and `tamper (w κ) ≠ w κ`. -/
theorem succProbability_duplexIntegrityGame_malleable_eq_one (dom : ℕ → List Bool → Bool)
    (tamper : List Bool → List Bool) (dir : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2))
    (z : List Bool) (κ : ℕ) (hi : dir ∉ C) (hrec : 1 - dir ∉ C)
    (hdom : dom κ (w κ) = true) (htamper : tamper (w κ) ≠ w κ) :
    Game.succProbability (duplexIntegrityGame (malleableDuplex dom tamper).toProtocol
      dir w C z (duplexTamperWitness dir) κ) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  let F := malleableDuplex dom tamper
  let A := (duplexTamperWitness dir).adv
  have hem : (({ secParam := κ } : DuplexState).get dir) = {} := by fin_cases dir <;> rfl
  let s1 : DuplexState :=
    DuplexState.set { secParam := κ } dir { msg := some (w κ), released := false }
  let s2 : DuplexState :=
    DuplexState.set s1 dir { msg := some (tamper (w κ)), released := true }
  have hs1 : (F.onInput dir (.send (w κ))).run { secParam := κ } = pure (none, s1) := by
    simp [F, s1, malleableDuplex, DuplexState.input, AuthSlot.submit, hem, hdom, StateT.run]
  have hs2 : (F.onBackdoor (.release dir)).run s1 = pure (none, s2) := by
    simp [F, s1, s2, malleableDuplex, StateT.run]
  have hs3 : (F.onInput (1 - dir) .recv).run s2 = pure (some (tamper (w κ)), s2) := by
    simp [F, s2, malleableDuplex, DuplexState.input, AuthSlot.read, sub_sub_cancel (1 : Fin 2) dir,
      StateT.run]
  have hinit : (execMachine F.toProtocol A κ C).init =
      pure (((), { secParam := κ }) : (execMachine F.toProtocol A κ C).State) :=
    execMachine_ideal_init_of_pure_pair F A κ C rfl rfl
  have hstep1 := execMachine_ideal_handle_inl_of_pure F A κ C hi (.send (w κ))
    ((), { secParam := κ }) hs1
  have hstep2 := execMachine_ideal_handle_singleNetBackdoor F (.release dir) κ C s1 hs2
  have hstep3 := execMachine_ideal_handle_inl_of_pure F A κ C hrec .recv ((), s2) hs3
  dsimp only [F, A, duplexTamperWitness] at hinit hstep1 hstep2 hstep3
  uc_norm [duplexIntegrityGame, exec, Machine.run, Machine.link, duplexIntegrityEnv,
    duplexTamperWitness, queryParty, queryAdv, hinit, hstep1, hstep2, hstep3]
  simp [htamper]

/-- **Sharp counterexample against unauthenticated/malleable duplex channels:** over any `{Within}`
admitting `duplexTamperWitness dir`, `malleableDuplex dom tamper` refutes `Game.SuccWithin` at any
threshold `ε κ r < 1` whenever `dir ∉ C` and `1 - dir ∉ C` (which together force `C = ∅` on
`Fin 2`, where both sender and receiver are honest), `dom κ (w κ) = true`, and
`tamper (w κ) ≠ w κ`. -/
theorem not_malleableDuplex_integrity_succWithin_lt (dom : ℕ → List Bool → Bool)
    (tamper : List Bool → List Bool) (dir : Fin 2) (w : ℕ → List Bool) (C : Finset (Fin 2))
    (z : List Bool) {Resource : Type*}
    {Within : ℕ → Resource →
      DuplexInteract Unit (RoutedNetR (List Bool) (Option (List Bool))) → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource)
    (hi : dir ∉ C) (hrec : 1 - dir ∉ C) (hdom : dom κ (w κ) = true)
    (htamper : tamper (w κ) ≠ w κ) (hA : Within κ r (duplexTamperWitness dir)) (hε : ε κ r < 1) :
    ¬ Game.SuccWithin (duplexIntegrityGame (malleableDuplex dom tamper).toProtocol dir w C z)
      Within ε :=
  Game.SuccWithin.not_of_lt κ r (duplexTamperWitness dir) hA <| by
    rwa [succProbability_duplexIntegrityGame_malleable_eq_one dom tamper dir w C z κ hi hrec hdom
      htamper]

end ConcreteDuplex

end Cslib.Crypto.Protocols.UC
