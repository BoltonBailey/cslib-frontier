/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.Core
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Support

/-!
# Concrete UC Security Bounds and Passive Monitor Invariants for `fact`

This module is **original library infrastructure** (no cited theorem from a paper) equipping the
ideal anonymous credit token functionality `fact`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AnonymousCreditToken/Core.lean`) with concrete
UC security bounds in `Game.IndistinguishableWithin` and `Game.SuccWithin`:

1. **Passive invariant monitoring and conservation/range preservation:** `factMonitor` matches
   `fact` identically in closed UC execution (`eval_exec_factMonitor_eq_fact`,
   `factMonitor_indistinguishableWithin`) while recording any violation of credit conservation
   (`totalSpent ≤ totalGranted`, `totalSpent + totalOutstanding = totalGranted`), `(V4)` note range
   bounds (`< maxCredit κ`), unique note handles, or `deliverSpend` note consumption. Lifting
   `ACTState.Inv` through `execMachine` (`execMachine_fact_inv`) gives `0` violation probability
   (`factMonitor_safety_succWithin`).
2. **Concrete sequential post-finalization double-spend impossibility
   (`fact_doubleSpend_succWithin`):**
   for a 3-phase adversary (`ACTDoubleSpendAdv`) whose `prep` phase commits upfront to
   `(noteId, ctx₁, debit₁, ctx₂, debit₂)` and a single client `c` issuing the second `.spendReq`
   only after `.pollSpend sid₁` returns `some (.spendResult (some _))`, no execution against `fact`
   can finalize both spends with `some _` (`Game.SuccWithin` with error `0` over arbitrary
   `{Resource}`, `Within`, `A`, `C`, `c`, `z`; when `c ∈ C ∨ c = 0`, `.spendReq` returns `none` and
   the game returns `false` trivially). Concurrent live-note `.spendReq` races and multi-client
   spends are not modeled by this experiment.
3. **Issuer-authorized credit origin (`fact_unauthSpend_succWithin`):** when issuer `0 ∉ C` and
   `adv.prep κ z` never queries party `0` with `.issueDecide _ true` (`ACTProgNoIssueAccept`), no
   honest client `c` can finalize an accepted spend against `fact` (leaving `adv.settle`
   unconstrained; for `c ∈ C ∨ c = 0`, the game returns `false` trivially).

Broken-variant `succProbability = 1` separations live in
`CslibFrontierTests.Crypto.UCAnonymousCreditToken`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.ACTProtocol`,
  `Cslib.Crypto.Protocols.UC.actExecSpec`: protocol and execution-oracle abbreviations for `fact`.
* `Cslib.Crypto.Protocols.UC.ACTMonitorState`,
  `Cslib.Crypto.Protocols.UC.actStateSafe`,
  `Cslib.Crypto.Protocols.UC.deliverSpendConsumed`,
  `Cslib.Crypto.Protocols.UC.factMonitorOnInput`,
  `Cslib.Crypto.Protocols.UC.factMonitorOnBackdoor`,
  `Cslib.Crypto.Protocols.UC.factMonitor`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame`: passive invariant monitor and execution safety game.
* `Cslib.Crypto.Protocols.UC.ACTDoubleSpendParams`,
  `Cslib.Crypto.Protocols.UC.ACTDoubleSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actDoubleSpendGame`: 3-phase sequential post-finalization UC
  double-spend experiment with `prep`-committed parameters.
* `Cslib.Crypto.Protocols.UC.ACTNoIssueAcceptQuery`,
  `Cslib.Crypto.Protocols.UC.ACTProgNoIssueAccept`,
  `Cslib.Crypto.Protocols.UC.ACTUnauthSpendParams`,
  `Cslib.Crypto.Protocols.UC.ACTUnauthSpendAdv`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendProgram`,
  `Cslib.Crypto.Protocols.UC.actUnauthSpendGame`: issuer-authorization experiment.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_factMonitor_eq_fact`,
  `Cslib.Crypto.Protocols.UC.factMonitor_indistinguishableWithin`: exact passive-monitor
  execution equivalence and `0` distinguishing advantage over arbitrary `{Resource}` and `Within`.
* `Cslib.Crypto.Protocols.UC.execMachine_fact_inv`,
  `Cslib.Crypto.Protocols.UC.factMonitorGame_eq_pure_false`,
  `Cslib.Crypto.Protocols.UC.factMonitor_safety_succWithin`: `ACTState.Inv` propagation and `0`
  monitor-violation probability over arbitrary `A`, `C`, `z`, `{Resource}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.fact_doubleSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_doubleSpend_succWithin`: unconditional `0`-error double-spend
  prevention for `fact`.
* `Cslib.Crypto.Protocols.UC.fact_unauthSpend_support_false`,
  `Cslib.Crypto.Protocols.UC.fact_unauthSpend_succWithin`: `0`-error issuer-authorization
  soundness under honest issuer `0 ∉ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open Machine (closeEval closeEval_pure closeEval_bind closeEval_map closeEval_sample)
open scoped NNReal

/-! ### Common abbreviations and shared `execMachine` helpers -/

/-- Protocol signature of the `(n + 1)`-party ideal anonymous credit token functionality. -/
abbrev ACTProtocol (n : ℕ) :=
  Protocol (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n)

/-- Execution oracle interface seen by environments interacting with an `ACTProtocol n`. -/
abbrev actExecSpec (n : ℕ) (AdvQ AdvR : Type) :=
  execSpec (n + 1) ACTInput (ACTOutput n) AdvQ AdvR

private theorem execMachine_pureIdeal_preserves_of {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInStep : ∀ j x s, (F.onInput j x).run s = pure (stepIn j x s))
    (hBackStep : ∀ q s, (F.onBackdoor q).run s = pure (stepBack q s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (InvQ : (Fin n × In) ⊕ AdvQ → Prop) (Q : F.State → Prop)
    (hInHon : ∀ j x s, InvQ (.inl (j, x)) → Q s → Q (stepIn j x s).2)
    (hInCor : ∀ j x s, j ∈ C → Q s → Q (stepIn j x s).2)
    (hBack : ∀ q s, Q s → Q (stepBack q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    (hProg : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) InvQ) prog)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs : Q st₀.2)
    {a : α} {stFin : (execMachine F.toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) :
    Q stFin.2 := by
  refine Machine.mem_support_closeEval_runFrom_invariant (execMachine F.toProtocol A κ C) InvQ
    (fun a b => Q a.2 → Q b.2) (fun _ h => h) (fun h₁ h₂ h => h₂ (h₁ h)) prog hProg st₀ hx ?_ hs
  rintro (⟨i, inp⟩ | aq) st' ⟨r', st''⟩ hi hy hns
  · by_cases hiC : i ∈ C
    · rw [execMachine_handle_inl_of_mem F.toProtocol A κ C hiC] at hy
      uc_norm [PMF.mem_support_pure_iff] at hy
      cases (Prod.mk.inj hy).2
      exact hns
    · rw [execMachine_handle_inl_of_notMem F.toProtocol A κ C hiC, closeEval_map,
        closeEval_toProtocol_inl F κ C i inp st'.2, hInStep i inp st'.2, ProbComp.eval_pure] at hy
      uc_norm [PMF.mem_support_pure_iff] at hy
      cases (Prod.mk.inj hy).2
      exact hInHon i inp st'.2 hi hns
  · rw [execMachine_handle_inr, closeEval_map, closeEval_runFrom_liftNet] at hy
    rw [PMF.mem_support_map_iff] at hy
    rcases hy with ⟨⟨⟨ra, sA1⟩, sP1⟩, hz, heq⟩
    cases (Prod.mk.inj heq).2
    refine ProbOracleComp.runWith_invariant _ Q (fun q₀ s₀ h0s r₀ s₁ hr₀ => ?_)
      (((A κ C).handle aq).run st'.1) st'.2 hns (ra, sA1) sP1 hz
    rw [F.corruptRouter_handle_inr_run_pure κ C hInStep hBackStep] at hr₀
    change (r₀, s₁) ∈ (closeEval (pure (routedPure C stepIn stepBack q₀ s₀))).support at hr₀
    rw [closeEval_pure, PMF.mem_support_pure_iff] at hr₀
    rcases q₀ with ⟨j, x₀⟩ | bq
    · by_cases hj : j ∈ C
      · simp only [routedPure_inl_of_mem _ _ hj] at hr₀
        cases (Prod.mk.inj hr₀).2
        exact hInCor j x₀ s₀ hj h0s
      · simp only [routedPure_inl_of_notMem _ _ hj] at hr₀
        cases (Prod.mk.inj hr₀).2
        exact h0s
    · simp only [routedPure_inr] at hr₀
      cases (Prod.mk.inj hr₀).2
      exact hBack bq s₀ h0s

private theorem execMachine_pureIdeal_preserves {n : ℕ} {In Out BackQ BackR AdvQ AdvR α : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (stepBack : BackQ → F.State → BackR × F.State)
    (hInStep : ∀ j x s, (F.onInput j x).run s = pure (stepIn j x s))
    (hBackStep : ∀ q s, (F.onBackdoor q).run s = pure (stepBack q s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (Q : F.State → Prop)
    (hIn : ∀ j x s, Q s → Q (stepIn j x s).2)
    (hBack : ∀ q s, Q s → Q (stepBack q s).2)
    (prog : ProbOracleComp (execSpec n In Out AdvQ AdvR) α)
    {st₀ : (execMachine F.toProtocol A κ C).State} (hs : Q st₀.2)
    {a : α} {stFin : (execMachine F.toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval ((execMachine F.toProtocol A κ C).runFrom prog st₀)).support) :
    Q stFin.2 :=
  execMachine_pureIdeal_preserves_of F stepIn stepBack hInStep hBackStep A κ C
    (fun _ => True) Q (fun j x s _ hs => hIn j x s hs) (fun j x s _ hs => hIn j x s hs) hBack
    prog (OracleComp.QueriesSatisfy.of_forall (fun q => by rcases q <;> trivial) prog) hs hx

private theorem false_of_runFrom_pure_mem_support {n : ℕ}
    {In Out BackQ BackR AdvQ AdvR : Type}
    (π : Protocol n In Out BackQ BackR) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : (execMachine π A κ C).State) {b : Bool} {st' : (execMachine π A κ C).State}
    (h : (b, st') ∈ (closeEval ((execMachine π A κ C).runFrom (pure false) st)).support) :
    b = false := by
  uc_norm [PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem execMachine_fact_link_support {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (κ : ℕ)
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) Bool) {b : Bool}
    (hb : b ∈ ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).run prog).eval.support) :
    ∃ st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State,
      (st₀.2.Inv maxCredit ∧ st₀.2.secParam = κ) ∧
        st₀.2 = ({ secParam := κ, corrupt := C } : ACTState n) ∧
        ∃ stFin, (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ
          C).runFrom prog st₀)).support := by
  change b ∈ (closeEval ((execMachine _ A κ C).link _)).support at hb
  rw [Machine.link] at hb
  uc_norm [PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨st₀, hst₀, hmap⟩
  rw [PMF.mem_support_map_iff] at hmap
  rcases hmap with ⟨⟨b', stFin⟩, hprog, rfl⟩
  have hP := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, fact] at hP
  rw [ProbComp.eval_pure] at hP
  replace hP : st₀.2 = ({ secParam := κ, corrupt := C } : ACTState n) :=
    (PMF.mem_support_pure_iff _ _).mp hP
  exact ⟨st₀, ⟨hP ▸ ACTState.inv_init maxCredit κ C, hP ▸ rfl⟩, hP, stFin, hprog⟩

private theorem runFrom_queryParty_pure_ideal {n : ℕ} {In Out BackQ BackR AdvQ AdvR : Type}
    (F : IdealFunctionality n In Out BackQ BackR)
    (stepIn : Fin n → In → F.State → Option Out × F.State)
    (hStep : ∀ j x s, F.onInput j x s = pure (stepIn j x s))
    (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) {i : Fin n} (hi : i ∉ C) (x : In)
    (st : (execMachine F.toProtocol A κ C).State) :
    (execMachine F.toProtocol A κ C).runFrom (queryParty i x) st =
      pure ((stepIn i x st.2).1, (st.1, (stepIn i x st.2).2)) := by
  rw [Machine.runFrom_query, execMachine_handle_inl_of_notMem _ A κ C hi]
  dsimp only [IdealFunctionality.toProtocol, StateT.run]
  change ((fun p : Option Out × F.State => (p.1, st.1, p.2)) <$>
    ProbOracleComp.sample (F.onInput i x st.2)) = _
  rw [hStep i x st.2]
  uc_norm

private theorem succWithin_false_of_support {D : Type} {Resource : Type*}
    {game : D → ℕ → Game} {Within : ℕ → Resource → D → Prop}
    (hfalse : ∀ κ r d, Within κ r d → ∀ b, b ∈ (game d κ).support → b = false) :
    Game.SuccWithin game Within (fun _ _ => 0) := by
  intro κ r d hw
  have hzero : (game d κ) true = 0 :=
    (PMF.apply_eq_zero_iff _ true).mpr fun hmem =>
      Bool.false_ne_true (hfalse κ r d hw true hmem).symm
  simp only [Game.succProbability, hzero, ENNReal.toNNReal_zero, le_refl]

private structure ACTCoreStepInv {n : ℕ} (s s' : ACTState n) : Prop where
  secParam_eq : s'.secParam = s.secParam
  issueFinalized : ∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
    s.issueReqs[r]? = some e → e.phase = .finalized nid? → s'.issueReqs[r]? = some e
  spendFinalized : ∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
    s.spendReqs[k]? = some e → e.phase = .finalized res? → s'.spendReqs[k]? = some e

private theorem actCoreStepInv_refl {n : ℕ} (s : ACTState n) : ACTCoreStepInv s s where
  secParam_eq := rfl
  issueFinalized he _ := he
  spendFinalized he _ := he

private structure ACTInputZeroStepInv {n : ℕ} (x : ACTInput) (s s' : ACTState n) : Prop where
  core : ACTCoreStepInv s s'
  notes_eq : s'.notes = s.notes
  spendPending : ∀ (k nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
    s.spendReqs[k]? = some { phase := .pending nd ct db, client := c } →
    s'.spendReqs[k]? = some { phase := .pending nd ct db, client := c } ∨
      ∃ rf?, s'.spendReqs[k]? = some { phase := .decided rf? nd ct db, client := c }
  spendNonPending : ∀ k : ℕ, (∀ (nd : ℕ) (ct : List Bool) (db : ℕ) (c : Fin (n + 1)),
      s.spendReqs[k]? ≠ some { phase := .pending nd ct db, client := c }) →
    s'.spendReqs[k]? = s.spendReqs[k]?
  issueReqs_eq_of_ne : (∀ reqId acc, x ≠ .issueDecide reqId acc) → s'.issueReqs = s.issueReqs

private theorem actInputZeroStepInv_refl {n : ℕ} (x : ACTInput) (s : ACTState n) :
    ACTInputZeroStepInv x s s where
  core := actCoreStepInv_refl s
  notes_eq := rfl
  spendPending _ _ _ _ _ h := Or.inl h
  spendNonPending _ _ := rfl
  issueReqs_eq_of_ne _ := rfl

private theorem factOnInput_step_inv_zero {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (x : ACTInput) (s : ACTState n) :
    ACTInputZeroStepInv x s (factOnInput maxCredit ctxBound 0 x s).2 := by
  cases x with
  | issueDecide reqId _ =>
    dsimp only [factOnInput]
    cases hri : s.issueReqs[reqId]? with
    | none => exact actInputZeroStepInv_refl _ s
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | decided _ _ _ | finalized _ => exact actInputZeroStepInv_refl _ s
      | pending _ _ =>
        refine ⟨⟨rfl, fun {r e nid?} he hph => ?_, fun he _ => he⟩, rfl,
          fun _ _ _ _ _ h => Or.inl h, fun _ _ => rfl, fun h0 => False.elim (h0 reqId _ rfl)⟩
        have hne : reqId ≠ r := by
          rintro rfl
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (hri.symm.trans he))).trans hph
        simpa [List.getElem?_set_ne hne] using he
  | spendRefund sid rf? =>
    dsimp only [factOnInput]
    simp only [↓reduceIte]
    split_ifs
    · cases hrs : s.spendReqs[sid]? with
      | none => exact actInputZeroStepInv_refl _ s
      | some es =>
        rcases es with ⟨ps, cs⟩
        cases ps with
        | decided _ _ _ _ | finalized _ => exact actInputZeroStepInv_refl _ s
        | pending nd ct db =>
          refine ⟨⟨rfl, fun he _ => he, fun {k e res?} he hph => ?_⟩, rfl,
            fun k _ _ _ _ hk => ?_, fun k hnp => ?_, fun _ => rfl⟩
          · have hne : sid ≠ k := by
              rintro rfl
              cases (congrArg ACTSpendEntry.phase (Option.some.inj (hrs.symm.trans he))).trans hph
            simpa [List.getElem?_set_ne hne] using he
          · by_cases hEq : sid = k
            · subst k
              cases Option.some.inj (hrs.symm.trans hk)
              exact Or.inr ⟨rf?, by
                simp [List.getElem?_set_self (List.getElem?_eq_some_iff.1 hrs).1]⟩
            · exact Or.inl (by simpa [List.getElem?_set_ne hEq] using hk)
          · exact List.getElem?_set_ne fun h : sid = k => hnp nd ct db cs (h ▸ hrs)
    · exact actInputZeroStepInv_refl _ s
  | _ => exact actInputZeroStepInv_refl _ s

private structure ACTInputPosStepInv {n : ℕ} (x : ACTInput) (s s' : ACTState n) : Prop where
  core : ACTCoreStepInv s s'
  notes_eq : s'.notes = s.notes
  spendReqs_eq_of_lt : ∀ k : ℕ, k < s.spendReqs.length → s'.spendReqs[k]? = s.spendReqs[k]?
  issueReqs_eq_of_ne : (∀ ct amt, x ≠ .issueReq ct amt) → s'.issueReqs = s.issueReqs

private theorem actInputPosStepInv_refl {n : ℕ} (x : ACTInput) (s : ACTState n) :
    ACTInputPosStepInv x s s where
  core := actCoreStepInv_refl s
  notes_eq := rfl
  spendReqs_eq_of_lt _ _ := rfl
  issueReqs_eq_of_ne _ := rfl

private theorem factOnInput_step_inv_pos {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {j : Fin (n + 1)} (hj : j ≠ 0) (x : ACTInput) (s : ACTState n) :
    ACTInputPosStepInv x s (factOnInput maxCredit ctxBound j x s).2 := by
  simp only [factOnInput, hj, ↓reduceIte]
  cases x with
  | issueReq _ _ =>
    dsimp only
    split_ifs
    · exact ⟨⟨rfl,
        fun he _ => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he],
        fun he _ => he⟩, rfl, fun _ _ => rfl, fun hnz => False.elim (hnz _ _ rfl)⟩
    · exact actInputPosStepInv_refl _ s
  | pollIssue reqId =>
    dsimp only
    cases s.issueReqs[reqId]? with
    | none => exact actInputPosStepInv_refl _ s
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | pending _ _ | decided _ _ _ => exact actInputPosStepInv_refl _ s
      | finalized _ =>
        dsimp only
        split_ifs <;> exact actInputPosStepInv_refl _ s
  | spendReq _ _ _ =>
    dsimp only
    split_ifs
    · cases s.noteOf j _ _ with
      | none => exact actInputPosStepInv_refl _ s
      | some _ =>
        dsimp only
        split_ifs
        · exact ⟨⟨rfl, fun he _ => he,
            fun he _ => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he]⟩,
            rfl, fun _ hk => List.getElem?_append_left hk, fun _ => rfl⟩
        · exact actInputPosStepInv_refl _ s
    · exact actInputPosStepInv_refl _ s
  | pollSpend sid =>
    dsimp only
    cases s.spendReqs[sid]? with
    | none => exact actInputPosStepInv_refl _ s
    | some es =>
      rcases es with ⟨ps, _⟩
      cases ps with
      | pending _ _ _ | decided _ _ _ _ => exact actInputPosStepInv_refl _ s
      | finalized _ =>
        dsimp only
        split_ifs <;> exact actInputPosStepInv_refl _ s
  | _ => exact actInputPosStepInv_refl _ s

private structure ACTBackdoorStepInv {n : ℕ} (q : ACTBackQ) (s s' : ACTState n) : Prop where
  core : ACTCoreStepInv s s'
  spendReqs_eq_of_ne : ∀ sid₁ : ℕ, q ≠ .deliverSpend sid₁ → s'.spendReqs[sid₁]? = s.spendReqs[sid₁]?

private theorem actBackdoorStepInv_refl {n : ℕ} (q : ACTBackQ) (s : ACTState n) :
    ACTBackdoorStepInv q s s where
  core := actCoreStepInv_refl s
  spendReqs_eq_of_ne _ _ := rfl

private theorem factOnBackdoor_step_inv {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) :
    ACTBackdoorStepInv q s (factOnBackdoor maxCredit q s).2 := by
  cases q with
  | poll => exact actBackdoorStepInv_refl _ s
  | deliverIssue reqId =>
    dsimp only [factOnBackdoor]
    cases hri : s.issueReqs[reqId]? with
    | none => exact actBackdoorStepInv_refl _ s
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases pi with
      | pending _ _ | finalized _ => exact actBackdoorStepInv_refl _ s
      | decided _ _ _ =>
        have hne : ∀ {r : ℕ} {e : ACTIssueEntry n} {nid? : Option ℕ},
            s.issueReqs[r]? = some e → e.phase = .finalized nid? → reqId ≠ r := by
          rintro r e nid? he hph rfl
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (hri.symm.trans he))).trans hph
        dsimp only [ACTState.settleIssue]
        split_ifs <;> exact ⟨⟨rfl, fun he hph => by
          simpa [List.getElem?_set_ne (hne he hph)] using he, fun he _ => he⟩, fun _ _ => rfl⟩
  | deliverSpend sid' =>
    dsimp only [factOnBackdoor]
    cases hrs : s.spendReqs[sid']? with
    | none => exact actBackdoorStepInv_refl _ s
    | some es =>
      rcases es with ⟨ps, _⟩
      cases ps with
      | pending _ _ _ | finalized _ => exact actBackdoorStepInv_refl _ s
      | decided rf _ _ _ =>
        have hne : ∀ {k : ℕ} {e : ACTSpendEntry n} {res? : Option ACTSpendResult},
            s.spendReqs[k]? = some e → e.phase = .finalized res? → sid' ≠ k := by
          rintro k e res? he hph rfl
          cases (congrArg ACTSpendEntry.phase (Option.some.inj (hrs.symm.trans he))).trans hph
        cases rf with
        | none => exact ⟨⟨rfl, fun he _ => he, fun he hph => by
            simpa [ACTState.settleSpend, List.getElem?_set_ne (hne he hph)] using he⟩,
            fun sid₁ hq => by
              simp [ACTState.settleSpend,
                List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩
        | some _ =>
          dsimp only [ACTState.settleSpend]
          cases findACTNoteIdx _ _ _ _ with
          | none => exact ⟨⟨rfl, fun he _ => he, fun he hph => by
              simpa [List.getElem?_set_ne (hne he hph)] using he⟩, fun sid₁ hq => by
              simp [List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩
          | some _ =>
            dsimp only
            split_ifs <;> exact ⟨⟨rfl, fun he _ => he, fun he hph => by
              simpa [List.getElem?_set_ne (hne he hph)] using he⟩, fun sid₁ hq => by
              simp [List.getElem?_set_ne (fun h : sid' = sid₁ => hq (h ▸ rfl))]⟩

private theorem factOnBackdoor_mem_notes_id_of {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) {id : ℕ}
    (hMem : id ∈ (factOnBackdoor maxCredit q s).2.notes.map ACTNote.id) :
    id ∈ s.notes.map ACTNote.id ∨
      (∃ reqId e ctx amt, q = .deliverIssue reqId ∧ id = 2 * reqId ∧
        s.issueReqs[reqId]? = some e ∧ e.phase = .decided true ctx amt) ∨
      (∃ sid' e rf noteId' ctx' debit' p, q = .deliverSpend sid' ∧ id = 2 * sid' + 1 ∧
        s.spendReqs[sid']? = some e ∧ e.phase = .decided rf noteId' ctx' debit' ∧
        findACTNoteIdx s.notes noteId' (actOwnerOf s.corrupt e.client) ctx' = some p) := by
  dsimp only [factOnBackdoor] at hMem
  cases q with
  | poll => exact Or.inl hMem
  | deliverIssue reqId =>
    cases hri : s.issueReqs[reqId]? with
    | none =>
      simp only [hri] at hMem
      exact Or.inl hMem
    | some ei =>
      rcases ei with ⟨pi, _⟩
      cases hpi : pi with
      | pending _ _ | finalized _ =>
        simp only [hri, hpi] at hMem
        exact Or.inl hMem
      | decided acc ctx amt =>
        simp only [hri, hpi, ACTState.settleIssue] at hMem
        split_ifs at hMem with hcond
        · rcases List.mem_cons.1 hMem with rfl | hOld
          · obtain ⟨rfl, _⟩ := Bool.and_eq_true_iff.1 hcond
            exact Or.inr (Or.inl ⟨reqId, _, ctx, amt, rfl, rfl, hri, hpi⟩)
          · exact Or.inl hOld
        · exact Or.inl hMem
  | deliverSpend sid' =>
    cases hrs : s.spendReqs[sid']? with
    | none =>
      simp only [hrs] at hMem
      exact Or.inl hMem
    | some es =>
      rcases es with ⟨phs, cli⟩
      cases hps : phs with
      | pending _ _ _ | finalized _ =>
        simp only [hrs, hps] at hMem
        exact Or.inl hMem
      | decided rf noteId' ctx' debit' =>
        simp only [hrs, hps, ACTState.settleSpend] at hMem
        cases rf with
        | none => exact Or.inl hMem
        | some r =>
          cases hfn : findACTNoteIdx s.notes noteId' (actOwnerOf s.corrupt cli) ctx' with
          | none =>
            simp only [hfn] at hMem
            exact Or.inl hMem
          | some p =>
            simp only [hfn] at hMem
            split_ifs at hMem
            · rcases List.mem_map.1 hMem with ⟨nt, hnt, rfl⟩
              rcases List.mem_or_eq_of_mem_set hnt with hOld | rfl
              · exact Or.inl (List.mem_map.2 ⟨nt, hOld, rfl⟩)
              · exact Or.inr (Or.inr ⟨sid', _, some r, noteId', ctx', debit', p, rfl, rfl,
                  hrs, hps, hfn⟩)
            · exact Or.inl hMem

private theorem noteOf_eq_some_mem_ids {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} {nt : ACTNote n}
    (h : s.noteOf c noteId ctx = some nt) : noteId ∈ s.notes.map ACTNote.id := by
  obtain ⟨⟨nt', idx⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hget, rfl, -, -⟩ := findACTNoteIdx_eq_some_spec hf
  exact List.mem_map.2 ⟨nt', List.mem_of_getElem? hget, rfl⟩

private theorem not_mem_ids_noteOf_eq_none {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} (h : noteId ∉ s.notes.map ACTNote.id) :
    s.noteOf c noteId ctx = none := by
  cases hn : s.noteOf c noteId ctx with
  | none => rfl
  | some nt => exact False.elim (h (noteOf_eq_some_mem_ids hn))

/-! ### Passive invariant monitor for `fact` -/

/-- State of the passive invariant monitor `factMonitor` over `ACTState n`. -/
structure ACTMonitorState (n : ℕ) : Type where
  /-- Underlying `fact` state. -/
  act : ACTState n
  /-- Violation latch triggered if conservation, `(V4)` range bounds, handle uniqueness, or
  `deliverSpend` consumption fail on any step. -/
  violated : Bool := false

/-- Computable boolean invariant check corresponding to the conservation, `(V4)` range, and
handle-uniqueness fields of `ACTState.Inv`. -/
@[expose] def actStateSafe {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Bool :=
  decide (s.totalSpent + s.totalOutstanding = s.totalGranted) &&
    decide (s.totalSpent ≤ s.totalGranted) &&
    s.notes.all (fun note =>
      decide (note.credit < maxCredit s.secParam ∧ note.refund < maxCredit s.secParam)) &&
    decide (s.notes.map ACTNote.id).Nodup

/-- Computable post-step check ensuring `deliverSpend` consumes `noteId` when finalizing an
accepted spend. -/
@[expose] def deliverSpendConsumed {n : ℕ} (q : ACTBackQ) (s s' : ACTState n) : Bool :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]?, s'.spendReqs[sid]? with
    | some { phase := .decided (some _) noteId _ _, client := _ },
      some { phase := .finalized (some _), client := _ } =>
      decide (noteId ∉ s'.notes.map ACTNote.id)
    | _, _ => true
  | _ => true

/-- Party input step of `factMonitor`, running `factOnInput` identically while checking
`actStateSafe`. -/
@[expose] def factMonitorOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (st : ACTMonitorState n) :
    Option (ACTOutput n) × ACTMonitorState n :=
  let (out, act') := factOnInput maxCredit ctxBound i x st.act
  (out, { act := act', violated := st.violated || !actStateSafe maxCredit act' })

/-- Backdoor step of `factMonitor`, running `factOnBackdoor` identically while checking
`actStateSafe` and note consumption on `deliverSpend`. -/
@[expose] def factMonitorOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (st : ACTMonitorState n) : ACTBackR n × ACTMonitorState n :=
  let (resp, act') := factOnBackdoor maxCredit q st.act
  (resp, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !deliverSpendConsumed q st.act act' })

/-- Passive monitoring wrapper around `fact` recording any violation of conservation, `(V4)`
range bounds, handle uniqueness, or single-use `deliverSpend` consumption. -/
@[expose] def factMonitor (n : ℕ) (maxCredit ctxBound : ℕ → ℕ) :
    IdealFunctionality (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) where
  State := ACTMonitorState n
  init := fun κ C => pure { act := ({ secParam := κ, corrupt := C } : ACTState n) }
  onInput := fun i x => StateT.mk fun st => pure (factMonitorOnInput maxCredit ctxBound i x st)
  onBackdoor := fun q => StateT.mk fun st => pure (factMonitorOnBackdoor maxCredit q st)

/-- Exact execution equivalence between the passive monitor `factMonitor` and `fact` for all
adversaries `A`, corruption sets `C`, environments `Z`, security parameters `κ`, and inputs `z`. -/
theorem eval_exec_factMonitor_eq_fact {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (Z : Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval =
      (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval := by
  let M₁ := execMachine (fact n maxCredit ctxBound).toProtocol A κ C
  let M₂ := execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C
  let f : M₂.State → M₁.State := fun s => (s.1, s.2.act)
  have hinit : f <$> M₂.init = M₁.init := by
    dsimp only [f, M₁, M₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight,
      corruptRouter, factMonitor, fact, IdealFunctionality.toProtocol]
    simp only [map_bind, pure_bind]
    rfl
  have hCorrupt : ∀ q₀ s₀,
      ((corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C)).handle q₀).run s₀.act =
        Prod.map _root_.id ACTMonitorState.act <$>
          ((corruptRouter C ((factMonitor n maxCredit ctxBound).toProtocol κ C)).handle q₀).run
            s₀ :=
    handle_corruptRouter_map_state C
      ((fact n maxCredit ctxBound).toProtocol κ C)
      ((factMonitor n maxCredit ctxBound).toProtocol κ C)
      ACTMonitorState.act fun q₀ s₀ => by
        rcases q₀ with ⟨j, x⟩ | bq <;>
        · change ProbOracleComp.sample (pure _) =
              Prod.map _root_.id ACTMonitorState.act <$> ProbOracleComp.sample (pure _)
          rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, map_pure]
          rfl
  have hstep : ∀ q s, (M₁.handle q).run (f s) = Prod.map _root_.id f <$> (M₂.handle q).run s :=
    Machine.comp_handle_map_state (liftAdversary (A κ C))
      (corruptRouter C ((fact n maxCredit ctxBound).toProtocol κ C))
      (corruptRouter C ((factMonitor n maxCredit ctxBound).toProtocol κ C))
      ACTMonitorState.act hCorrupt
  dsimp only [exec]
  rw [Machine.eval_run_eq_bind_closeEval M₂, Machine.eval_run_eq_bind_closeEval M₁, ← hinit,
    ProbComp.eval_map, PMF.bind_map]
  congr 1 with s
  dsimp only [Function.comp_apply]
  rw [Machine.runFrom_map_state M₁ M₂ f hstep, closeEval_map, PMF.map_comp]
  rfl

/-- Zero distinguishing advantage between `factMonitor` and `fact` over arbitrary `{Resource}`
and `Within` in `Game.IndistinguishableWithin`. -/
theorem factMonitor_indistinguishableWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource → Environment (n + 1) ACTInput (ACTOutput n) AdvQ AdvR → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => (exec (factMonitor n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      (fun Z κ => (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  dsimp only
  rw [eval_exec_factMonitor_eq_fact maxCredit ctxBound A C Z κ z, Game.advantage_self]

private theorem execMachine_fact_preserves {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (Q : ACTState n → Prop)
    (hIn : ∀ j x s, Q s → Q (factOnInput maxCredit ctxBound j x s).2)
    (hBack : ∀ q s, Q s → Q (factOnBackdoor maxCredit q s).2)
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State} (hs : Q st₀.2)
    {a : α} {stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    Q stFin.2 :=
  execMachine_pureIdeal_preserves (fact n maxCredit ctxBound) (factOnInput maxCredit ctxBound)
    (factOnBackdoor maxCredit) (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C Q hIn hBack prog hs hx

/-- Lifting `ACTState.Inv` and `secParam = κ` through arbitrary `execMachine` executions against
`fact`. -/
theorem execMachine_fact_inv {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hs : st₀.2.Inv maxCredit ∧ st₀.2.secParam = κ)
    {a : α} {stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom prog st₀)).support) :
    stFin.2.Inv maxCredit ∧ stFin.2.secParam = κ := by
  refine execMachine_fact_preserves maxCredit ctxBound A κ C
    (fun s => s.Inv maxCredit ∧ s.secParam = κ)
    (fun j y s ⟨hInv, hsec⟩ =>
      ⟨hInv.onInput j y, by
        by_cases hj : j = 0
        · subst hj
          exact (factOnInput_step_inv_zero maxCredit ctxBound y s).core.secParam_eq.trans hsec
        · exact (factOnInput_step_inv_pos maxCredit ctxBound hj y s).core.secParam_eq.trans hsec⟩)
    (fun q s ⟨hInv, hsec⟩ =>
      ⟨hInv.onBackdoor q, (factOnBackdoor_step_inv maxCredit q s).core.secParam_eq.trans hsec⟩)
    prog hs hx

private theorem actStateSafe_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : actStateSafe maxCredit s = true := by
  simp only [actStateSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.conserves, h.spent_le_granted⟩, fun note hn => h.bounded note hn⟩, h.nodupIds⟩

private theorem deliverSpend_decided_sid_spec {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) {sid : ℕ} {rf? : Option ℕ} {nd : ℕ} {ct : List Bool} {db : ℕ}
    {c : Fin (n + 1)}
    (hreq : s.spendReqs[sid]? = some { phase := .decided rf? nd ct db, client := c }) :
    let s' := (factOnBackdoor maxCredit (.deliverSpend sid) s).2
    s'.spendReqs[sid]? = some { phase := .finalized none, client := c } ∨
      ∃ res, rf?.isSome = true ∧
        s'.spendReqs[sid]? = some { phase := .finalized (some res), client := c } ∧
        nd ∉ s'.notes.map ACTNote.id := by
  have hlt : sid < s.spendReqs.length := (List.getElem?_eq_some_iff.1 hreq).1
  simp only [factOnBackdoor, hreq, ACTState.settleSpend]
  cases rf? with
  | none => exact Or.inl (List.getElem?_set_self hlt)
  | some r =>
    rcases Option.eq_none_or_eq_some
        (findACTNoteIdx s.notes nd (actOwnerOf s.corrupt c) ct) with
      hfn | ⟨⟨old, idx⟩, hfn⟩
    · simp [hfn, List.getElem?_set_self hlt]
    · by_cases hcan : old.canSpend (maxCredit s.secParam) db = true <;>
        by_cases hr : r < maxCredit s.secParam
      · exact Or.inr ⟨⟨2 * sid + 1, r⟩, rfl, by simp [hfn, hcan, hr, List.getElem?_set_self hlt],
          by simpa [factOnBackdoor, hreq, ACTState.settleSpend, hfn, hcan, hr] using
            (h.deliverSpend_consumes_note hreq hfn hcan hr).1⟩
      · simp [hfn, hr, List.getElem?_set_self hlt]
      · simp [hfn, hcan, List.getElem?_set_self hlt]
      · simp [hfn, hcan, hr, List.getElem?_set_self hlt]

private theorem deliverSpendConsumed_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    deliverSpendConsumed q s (factOnBackdoor maxCredit q s).2 = true := by
  cases q with
  | poll | deliverIssue _ => rfl
  | deliverSpend sid =>
    dsimp only [deliverSpendConsumed]
    cases hreq : s.spendReqs[sid]? with
    | none => simp
    | some e =>
      rcases e with ⟨ph, client⟩
      cases ph with
      | pending _ _ _ | finalized _ => simp
      | decided refund? noteId ctx debit =>
        rcases deliverSpend_decided_sid_spec h hreq with hs' | ⟨_, _, hs', hnot⟩
        · cases refund? <;> simp [hs']
        · cases refund? <;> simp [hs', hnot]

/-- Concrete monitoring game running an arbitrary environment program against `factMonitor` and
returning whether any invariant violation occurred. -/
@[expose] noncomputable def factMonitorGame {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) : Game :=
  (closeEval (ProbOracleComp.sample
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).init >>= fun st₀ =>
    (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).runFrom
      (prog κ z) st₀)).map fun (_, _, st) => st.violated

private theorem factMonitor_preserves_safe {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR α : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1)))
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α)
    {st₀ : (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State}
    (hs : st₀.2.act.Inv maxCredit ∧ st₀.2.violated = false)
    {a : α} {stFin : (execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).State}
    (hx : (a, stFin) ∈ (closeEval
      ((execMachine (factMonitor n maxCredit ctxBound).toProtocol A κ C).runFrom
        prog st₀)).support) :
    stFin.2.act.Inv maxCredit ∧ stFin.2.violated = false := by
  refine execMachine_pureIdeal_preserves (factMonitor n maxCredit ctxBound)
    (factMonitorOnInput maxCredit ctxBound) (factMonitorOnBackdoor maxCredit)
    (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C
    (fun st => st.act.Inv maxCredit ∧ st.violated = false)
    (fun j y st ⟨hInv, hv⟩ => ?_) (fun q st ⟨hInv, hv⟩ => ?_) prog hs hx
  · have hInv' : (factOnInput maxCredit ctxBound j y st.act).2.Inv maxCredit := hInv.onInput j y
    exact ⟨hInv', by simp [factMonitorOnInput, hv, actStateSafe_of_inv hInv']⟩
  · have hInv' : (factOnBackdoor maxCredit q st.act).2.Inv maxCredit := hInv.onBackdoor q
    exact ⟨hInv', by
      simp [factMonitorOnBackdoor, hv, actStateSafe_of_inv hInv',
        deliverSpendConsumed_of_inv hInv q]⟩

/-- Passive monitoring over `fact` never observes a violation, evaluating identically to
`PMF.pure false` for every adversary `A`, corruption set `C`, and program `prog`. -/
theorem factMonitorGame_eq_pure_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) :
    factMonitorGame maxCredit ctxBound A C z prog κ = PMF.pure false := by
  dsimp only [factMonitorGame]
  refine Probability.PMF.map_eq_pure_iff.mpr fun ⟨_, stFin⟩ hp => ?_
  rw [closeEval_bind, PMF.mem_support_bind_iff] at hp
  rcases hp with ⟨st₀, hst₀, hprog⟩
  rw [closeEval_sample] at hst₀
  have hP := (mem_support_execMachine_init hst₀).2
  dsimp only [IdealFunctionality.toProtocol, factMonitor] at hP
  rw [ProbComp.eval_pure] at hP
  replace hP : st₀.2 = { act := ({ secParam := κ, corrupt := C } : ACTState n) } :=
    (PMF.mem_support_pure_iff _ _).mp hP
  have hs₀ : st₀.2.act.Inv maxCredit ∧ st₀.2.violated = false := by
    rw [hP]
    exact ⟨ACTState.inv_init maxCredit κ C, rfl⟩
  exact (factMonitor_preserves_safe maxCredit ctxBound A κ C (prog κ z) hs₀ hprog).2

/-- Zero invariant-violation probability for `factMonitor` over arbitrary `{Resource}`, `Within`,
`A`, `C`, and `z`. -/
theorem factMonitor_safety_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (Within : ℕ → Resource →
      (ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) → Prop) :
    Game.SuccWithin (factMonitorGame maxCredit ctxBound A C z) Within (fun _ _ => 0) := by
  intro κ _ prog _
  rw [factMonitorGame_eq_pure_false, Game.succProbability_pure_false]

/-! ### Concrete sequential post-finalization double-spend prevention -/

/-- First and second spend parameters committed upfront by `ACTDoubleSpendAdv.prep` before
sequential settlement. -/
structure ACTDoubleSpendParams : Type where
  /-- Handle of the target note in both spend attempts. -/
  noteId : ℕ
  /-- Context byte string for the first spend request. -/
  ctx₁ : List Bool
  /-- Debit amount for the first spend request. -/
  debit₁ : ℕ
  /-- Context byte string for the second spend request. -/
  ctx₂ : List Bool
  /-- Debit amount for the second spend request. -/
  debit₂ : ℕ

/-- Three-phase UC adversary for the sequential post-finalization re-spending experiment around
client `c`, committing `(noteId, ctx₁, debit₁, ctx₂, debit₂)` upfront in `prep` before driving
settlement of `sid₁` and `sid₂`. -/
structure ACTDoubleSpendAdv (n : ℕ) (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with the protocol and output `(noteId, ctx₁, debit₁, ctx₂, debit₂)`. -/
  prep : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) ACTDoubleSpendParams
  /-- Phase 2: settle or manipulate the first spend request `sid₁`. -/
  settle₁ : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit
  /-- Phase 3: settle or manipulate the second spend request `sid₂`. -/
  settle₂ : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- Sequential post-finalization UC double-spend experiment around client `c`: `c` submits the
first spend request from `adv.prep`, lets `adv.settle₁` run, polls `sid₁` until it finalizes with
`some _`, and only then issues the second `.spendReq` for the same `noteId`, succeeding iff both
finalize with `some _`. When `c ∈ C ∨ c = 0`, `.spendReq` returns `none` and the experiment outputs
`false` trivially. Concurrent overlapping `.spendReq` calls and multi-client spends are not modeled
by this game. -/
@[expose] def actDoubleSpendProgram {n : ℕ} {AdvQ AdvR : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTDoubleSpendAdv n AdvQ AdvR) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let params ← adv.prep κ z
  let out₁ ← queryParty c (.spendReq params.noteId params.ctx₁ params.debit₁)
  match out₁ with
  | some (.spendId sid₁) =>
    adv.settle₁ κ z sid₁
    let res₁ ← queryParty c (.pollSpend sid₁)
    match res₁ with
    | some (.spendResult (some _)) =>
      let out₂ ← queryParty c (.spendReq params.noteId params.ctx₂ params.debit₂)
      match out₂ with
      | some (.spendId sid₂) =>
        adv.settle₂ κ z sid₂
        let res₂ ← queryParty c (.pollSpend sid₂)
        match res₂ with
        | some (.spendResult (some _)) => return true
        | _ => return false
      | _ => return false
    | _ => return false
  | _ => return false

/-- Evaluated sequential post-finalization UC double-spend game for an arbitrary ACT protocol
`π`. -/
@[expose] noncomputable def actDoubleSpendGame {n : ℕ} {AdvQ AdvR : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actDoubleSpendProgram c κ z adv)).eval

private def DoubleSpendSidOk {n : ℕ} (noteId : ℕ) (c : Fin (n + 1)) (s : ACTState n) :
    Option (ACTSpendEntry n) → Prop
  | some { phase := .pending nd _ _, client := c' }
  | some { phase := .decided _ nd _ _, client := c' } => nd = noteId ∧ c' = c
  | some { phase := .finalized none, client := c' } => c' = c
  | some { phase := .finalized (some _), client := c' } =>
    c' = c ∧ noteId ∉ s.notes.map ACTNote.id
  | none => False

private def DoubleSpendTrack {n : ℕ} (maxCredit : ℕ → ℕ) (noteId sid₁ : ℕ)
    (c : Fin (n + 1)) (s : ACTState n) : Prop :=
  s.Inv maxCredit ∧
    (∀ r, noteId = 2 * r →
      ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?) ∧
    (∀ k, noteId = 2 * k + 1 →
      ∃ e res?, s.spendReqs[k]? = some e ∧ e.phase = .finalized res?) ∧
    DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?

private theorem factOnBackdoor_not_mem_notes_id_of {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) {id : ℕ}
    (hOld : id ∉ s.notes.map ACTNote.id)
    (hIss : ∀ r e ctx amt, id = 2 * r → s.issueReqs[r]? = some e →
      e.phase ≠ .decided true ctx amt)
    (hChg : ∀ k e rf nd ct db, id = 2 * k + 1 → s.spendReqs[k]? = some e →
      e.phase = .decided rf nd ct db →
      findACTNoteIdx s.notes nd (actOwnerOf s.corrupt e.client) ct = none) :
    id ∉ (factOnBackdoor maxCredit q s).2.notes.map ACTNote.id := by
  intro hMem
  rcases factOnBackdoor_mem_notes_id_of maxCredit q s hMem with
    hO | ⟨r, e, ctx, amt, _, hid, hri, hph⟩ | ⟨k, e, rf, nd, ct, db, _, _, hid, hrs, hph, hfn⟩
  · exact hOld hO
  · exact hIss r e ctx amt hid hri hph
  · cases (hChg k e rf nd ct db hid hrs hph).symm.trans hfn

private theorem doubleSpend_ids_step {n noteId : ℕ} {s s' : ACTState n}
    (hC : ACTCoreStepInv s s')
    (hIssFin : ∀ r, noteId = 2 * r →
      ∃ e nid?, s.issueReqs[r]? = some e ∧ e.phase = .finalized nid?)
    (hChgFin : ∀ k, noteId = 2 * k + 1 →
      ∃ e res?, s.spendReqs[k]? = some e ∧ e.phase = .finalized res?) :
    (∀ r, noteId = 2 * r → ∃ e nid?, s'.issueReqs[r]? = some e ∧ e.phase = .finalized nid?) ∧
      ∀ k, noteId = 2 * k + 1 →
        ∃ e res?, s'.spendReqs[k]? = some e ∧ e.phase = .finalized res? :=
  ⟨fun r hr => (hIssFin r hr).elim fun e ⟨n?, he, hph⟩ => ⟨e, n?, hC.issueFinalized he hph, hph⟩,
   fun k hk => (hChgFin k hk).elim fun e ⟨r?, he, hph⟩ => ⟨e, r?, hC.spendFinalized he hph, hph⟩⟩

private theorem doubleSpendTrack_onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (j : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnInput maxCredit ctxBound j x s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgFin, hSid⟩
  rcases hreq : s.spendReqs[sid₁]? with _ | ⟨ph, c'⟩
  · simp [hreq, DoubleSpendSidOk] at hSid
  · simp only [hreq, DoubleSpendSidOk] at hSid
    by_cases hj : j = 0
    · subst hj
      have hS := factOnInput_step_inv_zero maxCredit ctxBound x s
      refine ⟨hInv.onInput 0 x, (doubleSpend_ids_step hS.core hIssFin hChgFin).1,
        (doubleSpend_ids_step hS.core hIssFin hChgFin).2, ?_⟩
      cases ph with
      | pending nd ct db =>
        rcases hSid with ⟨rfl, rfl⟩
        rcases hS.spendPending sid₁ nd ct db c' hreq with h | ⟨rf?, h⟩ <;>
          simp [DoubleSpendSidOk, h]
      | decided _ _ _ _ | finalized _ =>
        rw [hS.spendNonPending sid₁ (fun _ _ _ _ h => by cases hreq.symm.trans h), hreq]
        simpa [hS.notes_eq, DoubleSpendSidOk] using hSid
    · have hS := factOnInput_step_inv_pos maxCredit ctxBound hj x s
      refine ⟨hInv.onInput j x, (doubleSpend_ids_step hS.core hIssFin hChgFin).1,
        (doubleSpend_ids_step hS.core hIssFin hChgFin).2, ?_⟩
      rw [hS.spendReqs_eq_of_lt sid₁ (List.getElem?_eq_some_iff.1 hreq).1]
      cases ph <;> simpa [hreq, hS.notes_eq, DoubleSpendSidOk] using hSid

private theorem doubleSpendTrack_onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (q : ACTBackQ) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgFin, hSid⟩
  have hS := factOnBackdoor_step_inv maxCredit q s
  refine ⟨hInv.onBackdoor q, (doubleSpend_ids_step hS.core hIssFin hChgFin).1,
    (doubleSpend_ids_step hS.core hIssFin hChgFin).2, ?_⟩
  rcases hreq : s.spendReqs[sid₁]? with _ | ⟨ph, c'⟩
  · simp [hreq, DoubleSpendSidOk] at hSid
  · simp only [hreq, DoubleSpendSidOk] at hSid
    cases ph with
    | pending _ _ _ =>
      by_cases hq : q = .deliverSpend sid₁
      · simp [hq, factOnBackdoor, hreq, DoubleSpendSidOk, hSid]
      · simpa [hS.spendReqs_eq_of_ne sid₁ hq, hreq, DoubleSpendSidOk] using hSid
    | finalized rf? =>
      simp only [hS.core.spendFinalized hreq rfl, DoubleSpendSidOk]
      cases rf? with
      | none => exact hSid
      | some _ => exact ⟨hSid.1, factOnBackdoor_not_mem_notes_id_of maxCredit q s hSid.2
          (fun r _ _ _ hr hri hph => (hIssFin r hr).elim fun _ ⟨_, he, hf⟩ => by
            cases hph.symm.trans ((Option.some.inj (hri.symm.trans he)) ▸ hf))
          (fun k _ _ _ _ _ hk hrs hph => (hChgFin k hk).elim fun _ ⟨_, he, hf⟩ => by
            cases hph.symm.trans ((Option.some.inj (hrs.symm.trans he)) ▸ hf))⟩
    | decided rf nd ct db =>
      by_cases hq : q = .deliverSpend sid₁
      · subst q
        obtain ⟨rfl, hc'⟩ := hSid
        subst c'
        rcases deliverSpend_decided_sid_spec hInv hreq with hs' | ⟨_, _, hs', hnot⟩
        · simp [DoubleSpendSidOk, hs']
        · simp [DoubleSpendSidOk, hs', hnot]
      · simpa [hS.spendReqs_eq_of_ne sid₁ hq, hreq, DoubleSpendSidOk] using hSid

private theorem spendReq_false_of_cont {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin (n + 1))) (c : Fin (n + 1))
    (noteId : ℕ) (ctx : List Bool) (debit : ℕ)
    (k : Option (ACTOutput n) → ProbOracleComp (actExecSpec n AdvQ AdvR) Bool)
    (st₁ stFin : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State)
    {b : Bool}
    (hb : (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (queryParty c (.spendReq noteId ctx debit) >>= k) st₁)).support)
    (hkNone : ∀ st', (b, stFin) ∈ (closeEval
      ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k none) st')).support → b = false)
    (hkSome : c ∉ C → c ≠ 0 → ctx.length ≤ ctxBound st₁.2.secParam →
      ∀ nt, st₁.2.noteOf c noteId ctx = some nt →
      nt.canSpend (maxCredit st₁.2.secParam) debit = true →
      ∀ st₂ : (execMachine (fact n maxCredit ctxBound).toProtocol A κ C).State,
      st₂ = (st₁.1, { st₁.2 with spendReqs := st₁.2.spendReqs ++
        [{ phase := .pending noteId ctx debit, client := c }] }) →
      (b, stFin) ∈ (closeEval ((execMachine (fact n maxCredit ctxBound).toProtocol A κ C).runFrom
        (k (some (.spendId st₁.2.spendReqs.length))) st₂)).support →
      b = false) : b = false := by
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hb
  rcases hb with ⟨⟨out, st₂⟩, hsp, hafter⟩
  dsimp only at hafter
  by_cases hc : c ∈ C
  · rw [Machine.runFrom_query, execMachine_handle_inl_of_mem _ A κ C hc] at hsp
    uc_norm [PMF.mem_support_pure_iff] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsp
    exact hkNone _ hafter
  · rw [runFrom_queryParty_pure_ideal (fact n maxCredit ctxBound) (factOnInput maxCredit ctxBound)
      (fun _ _ _ => rfl) A κ C hc (.spendReq noteId ctx debit) st₁] at hsp
    uc_norm at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsp)
    dsimp only [factOnInput] at hafter
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte] at hafter
      exact hkNone _ hafter
    · simp only [hc0, ↓reduceIte] at hafter
      split_ifs at hafter with hctx
      · cases hnote : st₁.2.noteOf c noteId ctx with
        | none =>
          simp only [hnote] at hafter
          exact hkNone _ hafter
        | some nt =>
          simp only [hnote] at hafter
          split_ifs at hafter with hcan
          · exact hkSome hc hc0 (of_decide_eq_true hctx) nt hnote hcan _ rfl hafter
          · exact hkNone _ hafter
      · exact hkNone _ hafter

/-- Every supported outcome of the sequential post-finalization `actDoubleSpendProgram` against
`fact` is `false`. -/
theorem fact_doubleSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  rcases execMachine_fact_link_support maxCredit ctxBound A C κ (actDoubleSpendProgram c κ z adv)
    hb with ⟨st₀, hs₀, _, stFin, hprog⟩
  dsimp only [actDoubleSpendProgram] at hprog
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨params, st₁⟩, hprep, hafter₁⟩
  dsimp only at hafter₁
  have hInv₁ := execMachine_fact_inv maxCredit ctxBound A κ C (adv.prep κ z) hs₀ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₁ params.debit₁ _
    st₁ stFin hafter₁ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun hc hc0 hctx nt hnote hcan st₂ hst₂ hcont₁ => ?_
  dsimp only at hcont₁
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hcont₁
  rcases hcont₁ with ⟨⟨_, st₃⟩, hset₁, hpoll₁⟩
  have hTrack₃ : DoubleSpendTrack maxCredit params.noteId st₁.2.spendReqs.length c st₃.2 := by
    refine execMachine_fact_preserves maxCredit ctxBound A κ C _
      (doubleSpendTrack_onInput · · ·) (doubleSpendTrack_onBackdoor · ·) _ ?_ hset₁
    rw [hst₂]
    exact ⟨by simpa [factOnInput, hc0, hctx, hnote, hcan] using (hInv₁.1.onInput
        (ctxBound := ctxBound) c (.spendReq params.noteId params.ctx₁ params.debit₁)),
      fun r hr => hInv₁.1.issuedFinalized r (hr ▸ noteOf_eq_some_mem_ids hnote),
      fun k hk => (hInv₁.1.changeFinalized k (hk ▸ noteOf_eq_some_mem_ids hnote)).elim fun e
        ⟨r?, he, hph⟩ => ⟨e, r?, by rw [List.getElem?_append_left
          (List.getElem?_eq_some_iff.1 he).1, he], hph⟩, by simp [DoubleSpendSidOk]⟩
  rw [Machine.runFrom_bind, runFrom_queryParty_pure_ideal (fact n maxCredit ctxBound)
    (factOnInput maxCredit ctxBound) (fun _ _ _ => rfl) A κ C hc
    (.pollSpend st₁.2.spendReqs.length) st₃] at hpoll₁
  uc_norm [factOnInput, hc0] at hpoll₁
  obtain ⟨_, _, _, hSid⟩ := hTrack₃
  rcases hreq : st₃.2.spendReqs[st₁.2.spendReqs.length]? with _ | ⟨_ | _ | (_ | res), c'⟩ <;>
    simp only [hreq, DoubleSpendSidOk] at hSid
  case some.finalized.some =>
    obtain ⟨hc', hDead⟩ := hSid
    subst c'
    simp only [hreq, beq_self_eq_true, ↓reduceIte] at hpoll₁
    exact spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₂
      params.debit₂ _ _ stFin hpoll₁ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
      fun _ _ _ _ hnote₂ _ _ _ _ => by cases (not_mem_ids_noteOf_eq_none hDead).symm.trans hnote₂
  all_goals
    simp only [hreq, hSid, beq_self_eq_true, ↓reduceIte] at hpoll₁
    exact false_of_runFrom_pure_mem_support _ A κ C _ hpoll₁

/-- Unconditional zero sequential post-finalization double-spend error for `fact` in
`Game.SuccWithin` over arbitrary adversaries `A`, corruption sets `C`, clients `c`, auxiliary
words `z`, and `{Resource}` / `Within` (`c ∈ C ∨ c = 0` is trivial; concurrent `.spendReq` races
are not modeled). -/
theorem fact_doubleSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTDoubleSpendAdv n AdvQ AdvR → Prop) :
    Game.SuccWithin (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) :=
  succWithin_false_of_support fun _ _ adv _ _ hb =>
    fact_doubleSpend_support_false maxCredit ctxBound A C c z adv _ hb

/-! ### Issuer-authorized credit origin -/

/-- Query predicate rejecting `.issueDecide _ true` queries on honest issuer `0`. -/
@[expose] def ACTNoIssueAcceptQuery {n : ℕ} {AdvQ : Type} :
    (Fin (n + 1) × ACTInput) ⊕ AdvQ → Prop
  | .inl (i, .issueDecide _ true) => i ≠ 0
  | _ => True

/-- Query predicate asserting a UC program never queries honest issuer `0` with
`.issueDecide _ true`. -/
@[expose] def ACTProgNoIssueAccept {n : ℕ} {AdvQ AdvR α : Type}
    (prog : ProbOracleComp (actExecSpec n AdvQ AdvR) α) : Prop :=
  OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) ACTNoIssueAcceptQuery) prog

/-- Spend target proposed by `ACTUnauthSpendAdv.prep` before settlement. -/
structure ACTUnauthSpendParams : Type where
  /-- Handle of the note to attempt spending. -/
  noteId : ℕ
  /-- Context byte string for the spend request. -/
  ctx : List Bool
  /-- Debit amount for the spend request. -/
  debit : ℕ

/-- UC adversary attempting to obtain an accepted spend against honest issuer `0 ∉ C`;
`fact_unauthSpend_succWithin` requires `ACTProgNoIssueAccept (adv.prep κ z)` while leaving
`adv.settle` unconstrained. -/
structure ACTUnauthSpendAdv (n : ℕ) (AdvQ AdvR : Type) : Type where
  /-- Phase 1: interact with the protocol and propose `(noteId, ctx, debit)`. -/
  prep : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) ACTUnauthSpendParams
  /-- Phase 2: drive settlement of spend request `sid`. -/
  settle : ℕ → List Bool → ℕ → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit

/-- UC issuer-authorization spend game around honest client `c` (`c ∈ C ∨ c = 0` returns `false`
trivially). -/
@[expose] def actUnauthSpendProgram {n : ℕ} {AdvQ AdvR : Type} (c : Fin (n + 1)) (κ : ℕ)
    (z : List Bool) (adv : ACTUnauthSpendAdv n AdvQ AdvR) :
    ProbOracleComp (actExecSpec n AdvQ AdvR) Bool := do
  let params ← adv.prep κ z
  let out ← queryParty c (.spendReq params.noteId params.ctx params.debit)
  match out with
  | some (.spendId sid) =>
    adv.settle κ z sid
    let res ← queryParty c (.pollSpend sid)
    match res with
    | some (.spendResult (some _)) => return true
    | _ => return false
  | _ => return false

/-- Evaluated UC issuer-authorization game for an arbitrary ACT protocol `π`. -/
@[expose] noncomputable def actUnauthSpendGame {n : ℕ} {AdvQ AdvR : Type}
    (π : ACTProtocol n)
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR) (κ : ℕ) : Game :=
  ((execMachine π A κ C).run (actUnauthSpendProgram c κ z adv)).eval

private def NoAcceptedIssue {n : ℕ} (s : ACTState n) : Prop :=
  s.notes = [] ∧ ∀ e ∈ s.issueReqs, ∀ ctx amt, (e : ACTIssueEntry n).phase ≠ .decided true ctx amt

private theorem noAcceptedIssue_onInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hNo : ∀ reqId, i = 0 → x ≠ .issueDecide reqId true) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnInput maxCredit ctxBound i x s).2 := by
  rcases hs with ⟨hNotes, hReqs⟩
  by_cases hi : i = 0
  · subst hi
    have hS := factOnInput_step_inv_zero maxCredit ctxBound x s
    refine ⟨hS.notes_eq.trans hNotes, fun e he => ?_⟩
    cases x with
    | issueDecide reqId accept =>
      simp only [factOnInput, ↓reduceIte] at he
      cases hri : s.issueReqs[reqId]? with
      | none => exact hReqs e (by simpa [hri] using he)
      | some ei =>
        rcases ei with ⟨pi, _⟩
        cases pi with
        | pending _ _ =>
          obtain rfl : accept = false := Bool.eq_false_iff.mpr fun ha => hNo reqId rfl (ha ▸ rfl)
          rcases List.mem_or_eq_of_mem_set (by simpa [hri] using he) with hOld | rfl
          · exact hReqs e hOld
          · exact fun _ _ h => by cases h
        | decided _ _ _ | finalized _ => exact hReqs e (by simpa [hri] using he)
    | _ =>
      rw [hS.issueReqs_eq_of_ne fun _ _ h => by cases h] at he
      exact hReqs e he
  · have hS := factOnInput_step_inv_pos maxCredit ctxBound hi x s
    refine ⟨hS.notes_eq.trans hNotes, fun e he => ?_⟩
    cases x with
    | issueReq ctx amt =>
      simp only [factOnInput, hi, ↓reduceIte] at he
      split_ifs at he
      · rcases List.mem_append.1 he with hOld | hNew
        · exact hReqs e hOld
        · exact List.mem_singleton.1 hNew ▸ fun _ _ h => by cases h
      · exact hReqs e he
    | _ =>
      rw [hS.issueReqs_eq_of_ne fun _ _ h => by cases h] at he
      exact hReqs e he

private theorem noAcceptedIssue_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hNotes, hReqs⟩
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun nt hnt => ?_, fun e he ctx amt hdec => ?_⟩
  · exact factOnBackdoor_not_mem_notes_id_of maxCredit q s (by simp [hNotes])
      (fun _ e ctx amt _ hri hph => hReqs e (List.mem_of_getElem? hri) ctx amt hph)
      (fun _ _ _ _ _ _ _ _ _ => by simp [findACTNoteIdx, hNotes])
      (List.mem_map.2 ⟨nt, hnt, rfl⟩)
  · cases q with
    | poll => exact hReqs e he ctx amt hdec
    | deliverIssue reqId =>
      dsimp only [factOnBackdoor] at he
      cases hri : s.issueReqs[reqId]? with
      | none => exact hReqs e (by simpa [hri] using he) ctx amt hdec
      | some ei =>
        rcases ei with ⟨pi, _⟩
        cases pi with
        | pending _ _ | finalized _ => exact hReqs e (by simpa [hri] using he) ctx amt hdec
        | decided _ _ _ =>
          simp only [hri, ACTState.settleIssue] at he
          split_ifs at he <;>
            rcases List.mem_or_eq_of_mem_set he with hOld | rfl <;>
            first | exact hReqs e hOld ctx amt hdec | cases hdec
    | deliverSpend sid =>
      cases hsp : s.spendReqs[sid]? with
      | none => exact hReqs e (by simpa [factOnBackdoor, hsp] using he) ctx amt hdec
      | some es =>
        rcases es with ⟨ps, _⟩
        cases ps with
        | pending _ _ _ | finalized _ =>
          exact hReqs e (by simpa [factOnBackdoor, hsp] using he) ctx amt hdec
        | decided rf _ _ _ =>
          cases rf <;>
            exact hReqs e (by simpa [factOnBackdoor, hsp, ACTState.settleSpend, findACTNoteIdx,
              hNotes] using he) ctx amt hdec

/-- Every supported outcome of `actUnauthSpendProgram` against `fact` is `false` whenever
issuer `0 ∉ C` and `adv.prep κ z` satisfies `ACTProgNoIssueAccept`. -/
theorem fact_unauthSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTUnauthSpendAdv n AdvQ AdvR) (κ : ℕ)
    (h0 : (0 : Fin (n + 1)) ∉ C) (hNo : ACTProgNoIssueAccept (adv.prep κ z)) {b : Bool}
    (hb : b ∈ (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  let F := fact n maxCredit ctxBound
  rcases execMachine_fact_link_support maxCredit ctxBound A C κ (actUnauthSpendProgram c κ z adv)
    hb with ⟨st₀, _, hP, stFin, hprog⟩
  dsimp only [actUnauthSpendProgram] at hprog
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at hprog
  rcases hprog with ⟨⟨params, st₁⟩, hprep, hafter⟩
  dsimp only at hafter
  have hNo₁ : NoAcceptedIssue st₁.2 :=
    execMachine_pureIdeal_preserves_of F (factOnInput maxCredit ctxBound) (factOnBackdoor maxCredit)
      (fun _ _ _ => rfl) (fun _ _ => rfl) A κ C ACTNoIssueAcceptQuery NoAcceptedIssue
      (fun i inp s hi => noAcceptedIssue_onInput maxCredit ctxBound i inp s fun _ => by
        rintro rfl rfl
        exact hi rfl)
      (fun j x s hj => noAcceptedIssue_onInput maxCredit ctxBound j x s
        (fun _ hj0 => False.elim (h0 (hj0 ▸ hj))))
      (fun q s => noAcceptedIssue_onBackdoor maxCredit q s)
      (adv.prep κ z) hNo ⟨by rw [hP], by simp [hP]⟩ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx params.debit _
    st₁ stFin hafter (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun _ _ _ _ hnote _ _ _ _ => ?_
  have hnone : st₁.2.noteOf c params.noteId params.ctx = none :=
    not_mem_ids_noteOf_eq_none (by simp [hNo₁.1])
  cases hnone.symm.trans hnote

/-- Zero unauthorized-spend error for `fact` in `Game.SuccWithin` over arbitrary `{Resource}`
and `Within` guaranteeing `ACTProgNoIssueAccept (adv.prep κ z)` when `0 ∉ C` (`adv.settle` is
unconstrained, and `c ∈ C ∨ c = 0` is trivial). -/
theorem fact_unauthSpend_succWithin {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type} {Resource : Type*}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (Within : ℕ → Resource → ACTUnauthSpendAdv n AdvQ AdvR → Prop)
    (h0 : (0 : Fin (n + 1)) ∉ C)
    (hWithin : ∀ κ r adv, Within κ r adv → ACTProgNoIssueAccept (adv.prep κ z)) :
    Game.SuccWithin (actUnauthSpendGame (fact n maxCredit ctxBound).toProtocol A C c z)
      Within (fun _ _ => 0) :=
  succWithin_false_of_support fun κ r adv hw _ hb =>
    fact_unauthSpend_support_false maxCredit ctxBound A C c z adv κ h0 (hWithin κ r adv hw) hb

end Cslib.Crypto.Protocols.UC
