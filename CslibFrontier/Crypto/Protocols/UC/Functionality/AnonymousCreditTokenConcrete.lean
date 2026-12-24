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
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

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
   bounds (`< maxCredit κ`), unique note handles, issuer-acceptance `spendRefund` live-note
   consumption and conflict clearing (`spendRefundConsumed`), or backdoor `deliverSpend`
   finalization from a decided spend with a matching undelivered change note
   (`deliverSpendSettled`). Lifting `ACTState.Inv` through `execMachine`
   (`execMachine_fact_inv`) gives `0` violation probability (`factMonitor_safety_succWithin`).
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
  `Cslib.Crypto.Protocols.UC.spendRefundConsumed`,
  `Cslib.Crypto.Protocols.UC.deliverSpendSettled`,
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

private theorem false_of_runFrom_pure_mem_support {n : ℕ}
    {In Out BackQ BackR AdvQ AdvR : Type}
    (π : Protocol n In Out BackQ BackR) (A : ExecAdversary n In Out BackQ BackR AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n))
    (st : (execMachine π A κ C).State) {b : Bool} {st' : (execMachine π A κ C).State}
    (h : (b, st') ∈ (closeEval ((execMachine π A κ C).runFrom (pure false) st)).support) :
    b = false := by
  uc_norm [PMF.mem_support_pure_iff] at h
  exact (Prod.mk.inj h).1

private theorem mem_support_execMachine_bind {n : ℕ} {In Out BackQ BackR AdvQ AdvR α β : Type}
    {π : Protocol n In Out BackQ BackR} {A : ExecAdversary n In Out BackQ BackR AdvQ AdvR}
    {κ : ℕ} {C : Finset (Fin n)} {p : ProbOracleComp (execSpec n In Out AdvQ AdvR) α}
    {k : α → ProbOracleComp (execSpec n In Out AdvQ AdvR) β}
    {st stFin : (execMachine π A κ C).State} {b : β}
    (h : (b, stFin) ∈ (closeEval ((execMachine π A κ C).runFrom (p >>= k) st)).support) :
    ∃ a st', (a, st') ∈ (closeEval ((execMachine π A κ C).runFrom p st)).support ∧
      (b, stFin) ∈ (closeEval ((execMachine π A κ C).runFrom (k a) st')).support := by
  rw [Machine.runFrom_bind, closeEval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨⟨a, st'⟩, hp, hk⟩ := h
  exact ⟨a, st', hp, hk⟩

private theorem set_preserves_fin {α : Type} {P : α → Prop} {l : List α} {idx k : ℕ} {e₀ e₁ : α}
    (hget : l[idx]? = some e₀) (hfin : ∃ e, l[k]? = some e ∧ P e) (hnot : ¬ P e₀) :
    ∃ e, (l.set idx e₁)[k]? = some e ∧ P e := by
  obtain ⟨e, he, hph⟩ := hfin
  have hne : idx ≠ k := fun h => hnot ((Option.some.inj (hget.symm.trans (h ▸ he))) ▸ hph)
  exact ⟨e, by rwa [List.getElem?_set_ne hne], hph⟩

private theorem noteOf_eq_some_mem_ids {n : ℕ} {s : ACTState n} {c : Fin (n + 1)}
    {noteId : ℕ} {ctx : List Bool} {nt : ACTNote n}
    (h : s.noteOf c noteId ctx = some nt) : noteId ∈ s.notes.map ACTNote.id := by
  obtain ⟨⟨nt', idx⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hget, -, rfl, -, -⟩ := findACTNoteIdx_eq_some_spec hf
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
  issuer-acceptance `spendRefund` consumption fail on any step. -/
  violated : Bool := false

/-- Computable boolean invariant check corresponding to the conservation, `(V4)` range, and
handle-uniqueness fields of `ACTState.Inv`. -/
@[expose] def actStateSafe {n : ℕ} (maxCredit : ℕ → ℕ) (s : ACTState n) : Bool :=
  decide (s.totalSpent + s.totalOutstanding = s.totalGranted) &&
    decide (s.totalSpent ≤ s.totalGranted) &&
    s.notes.all (fun note =>
      decide (note.credit < maxCredit s.secParam ∧ note.refund < maxCredit s.secParam)) &&
    decide (s.notes.map ACTNote.id).Nodup

/-- Computable post-step check ensuring issuer `0`'s accepted `spendRefund sid (some r)` requires
a live pre-state note `(s.noteOf client noteId ctx).isSome`, atomically consumes `noteId` from
`notes`, clears any conflicting `.pending` spend targeting `noteId`, and never jumps illegally
from `none`, `.pending`, `.decided none`, or `.finalized _` into `.decided (some _)` or
`.finalized (some _)`. -/
@[expose] def spendRefundConsumed {n : ℕ} (i : Fin (n + 1)) (x : ACTInput)
    (s s' : ACTState n) : Bool :=
  if i = 0 then
    match x with
    | .spendRefund sid (some _) =>
      match s.spendReqs[sid]?, s'.spendReqs[sid]? with
      | some { phase := .pending noteId ctx _, client },
        some { phase := .decided (some _) _ _, .. } =>
        (s.noteOf client noteId ctx).isSome &&
          decide (noteId ∉ s'.notes.map ACTNote.id) &&
          s'.spendReqs.all fun e =>
            match e.phase with
            | .pending nid _ _ => nid != noteId
            | _ => true
      | some e, some e' =>
        match e'.phase with
        | .decided (some _) _ _ | .finalized (some _) => decide (e = e')
        | _ => true
      | none, some e' =>
        match e'.phase with
        | .decided (some _) _ _ | .finalized (some _) => false
        | _ => true
      | _, none => true
    | _ => true
  else true

/-- Computable post-step check ensuring backdoor `deliverSpend sid` finalizes to
`.finalized (some res')` only from a matching `.decided (some r)` entry with a pre-state
undelivered change note `chg` (handle `2 * sid + 1`) that is marked delivered in `s'` (no
undelivered `2 * sid + 1` remaining and `{ chg with delivered := true } ∈ s'.notes`), or as an
unchanged no-op on an already-finalized entry. -/
@[expose] def deliverSpendSettled {n : ℕ} (q : ACTBackQ) (s s' : ACTState n) : Bool :=
  match q with
  | .deliverSpend sid =>
    match s.spendReqs[sid]?, s'.spendReqs[sid]? with
    | some { phase := .decided (some r) _ _, client },
      some { phase := .finalized (some res'), client := client' } =>
      match findUndeliveredACTNoteIdx s.notes (2 * sid + 1) with
      | some (chg, _) =>
        decide (res' = ⟨2 * sid + 1, r⟩ ∧ client' = client) &&
          (findUndeliveredACTNoteIdx s'.notes (2 * sid + 1)).isNone &&
          decide ({ chg with delivered := true } ∈ s'.notes)
      | none => false
    | some e, some e' =>
      match e'.phase with
      | .finalized (some _) => decide (e = e')
      | _ => true
    | none, some { phase := .finalized (some _), .. } => false
    | _, _ => true
  | _ => true

/-- Party input step of `factMonitor`, running `factOnInput` identically while checking
`actStateSafe` and atomic note consumption on `spendRefund`. -/
@[expose] def factMonitorOnInput {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    (i : Fin (n + 1)) (x : ACTInput) (st : ACTMonitorState n) :
    Option (ACTOutput n) × ACTMonitorState n :=
  let (out, act') := factOnInput maxCredit ctxBound i x st.act
  (out, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !spendRefundConsumed i x st.act act' })

/-- Backdoor step of `factMonitor`, running `factOnBackdoor` identically while checking
`actStateSafe` and `deliverSpendSettled`. -/
@[expose] def factMonitorOnBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (st : ACTMonitorState n) : ACTBackR n × ACTMonitorState n :=
  let (resp, act') := factOnBackdoor maxCredit q st.act
  (resp, {
    act := act'
    violated := st.violated || !actStateSafe maxCredit act' ||
      !deliverSpendSettled q st.act act' })

/-- Passive monitoring wrapper around `fact` recording any violation of conservation, `(V4)`
range bounds, handle uniqueness, or single-use `spendRefund` consumption. -/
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
      (exec (fact n maxCredit ctxBound).toProtocol A C Z κ z).eval :=
  congrArg ProbComp.eval (exec_eq_of_protocol_map_state
    (factMonitor n maxCredit ctxBound).toProtocol (fact n maxCredit ctxBound).toProtocol
    A C Z κ z ACTMonitorState.act (by simp [factMonitor, fact, IdealFunctionality.toProtocol])
    fun q s => by
      rcases q with ⟨j, x⟩ | bq <;>
        simp [factMonitor, fact, IdealFunctionality.toProtocol, factMonitorOnInput,
          factMonitorOnBackdoor, StateT.run, ProbOracleComp.sample_pure])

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
  refine execMachine_ideal_inv_of_pure (fact n maxCredit ctxBound) A κ C
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun s => s.Inv maxCredit ∧ s.secParam = κ)
    (fun j y s ⟨hInv, hsec⟩ => ⟨hInv.onInput j y, by
      rcases factOnInput_snd_cases maxCredit ctxBound j y s with
        h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> simp [h, hsec]⟩)
    (fun q s ⟨hInv, hsec⟩ => ⟨hInv.onBackdoor q, by
      rcases factOnBackdoor_snd_cases maxCredit q s with
        h | ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ <;>
        simp [h, hsec]⟩)
    prog hs hx

private theorem actStateSafe_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) : actStateSafe maxCredit s = true := by
  simp only [actStateSafe, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨h.conserves, h.spent_le_granted⟩, fun note hn => h.bounded note hn⟩, h.nodupIds⟩

private theorem spendRefundConsumed_of_inv {n : ℕ} {maxCredit ctxBound : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (i : Fin (n + 1)) (x : ACTInput) :
    spendRefundConsumed i x s (factOnInput maxCredit ctxBound i x s).2 = true := by
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with
    hs | ⟨_, _, _, _, _, _, rfl, _, _⟩ |
    ⟨rfl, sid, r, nid, ctx, d, cl, old, idx, rfl, hreq, hf, hcan, hr, hs⟩ |
    ⟨_, _, _, _, _, _, rfl, _, _⟩ | ⟨rfl, sid, r, _, _, _, _, rfl, hreq, hs⟩ |
    ⟨hi, _, _, _, _⟩ | ⟨hi, _, _, _, _, _⟩
  · rw [hs]
    rcases eq_or_ne i 0 with rfl | hi
    · rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨sid, _ | r⟩ <;> try rfl
      dsimp only [spendRefundConsumed]
      simp only [↓reduceIte]
      rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _⟩, _⟩ <;>
        simp [decide_true]
    · simp [spendRefundConsumed, hi]
  · simp [spendRefundConsumed]
  · obtain ⟨hnotMem, -, hnoPend, -⟩ :=
      h.spendRefund_consumes_note (ctxBound := ctxBound) hreq hf hcan hr
    have hdec : (resolveConflictingSpends (s.spendReqs.set sid ⟨.decided (some r) ctx d, cl⟩)
        nid)[sid]? = some ⟨.decided (some r) ctx d, cl⟩ := by
      rw [resolveConflictingSpends, List.getElem?_map,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]
      rfl
    rw [hs] at hnotMem hnoPend ⊢
    simp only [spendRefundConsumed, ↓reduceIte, hreq, hdec, ACTState.noteOf, hf,
      Option.map_some, Option.isSome_some, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨hnotMem, fun e he => ?_⟩
    cases hpe : e.phase with
    | pending nid' c' d' =>
      simpa [bne_iff_ne] using fun (heq : nid' = nid) => hnoPend e he c' d' (heq ▸ hpe)
    | decided _ _ _ | finalized _ => rfl
  · simp [spendRefundConsumed]
  · rw [hs]
    simp only [spendRefundConsumed, ↓reduceIte, hreq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]
  · simp [spendRefundConsumed, hi]
  · simp [spendRefundConsumed, hi]

private theorem findUndelivered_set_delivered_none {n : ℕ} {notes : List (ACTNote n)}
    (hnd : (notes.map ACTNote.id).Nodup) {nid idx : ℕ} {chg : ACTNote n}
    (hf : findUndeliveredACTNoteIdx notes nid = some (chg, idx)) :
    findUndeliveredACTNoteIdx (notes.set idx { chg with delivered := true }) nid = none := by
  obtain ⟨hget, -, hid⟩ := findUndeliveredACTNoteIdx_eq_some_spec hf
  obtain ⟨hlt, hchgeq⟩ := List.getElem?_eq_some_iff.mp hget
  cases h2 : findUndeliveredACTNoteIdx (notes.set idx { chg with delivered := true }) nid with
  | none => rfl
  | some p =>
    obtain ⟨hjget, hjdel, hjid⟩ := findUndeliveredACTNoteIdx_eq_some_spec h2
    obtain ⟨hjlt, hjval⟩ := List.getElem?_eq_some_iff.mp hjget
    rcases eq_or_ne p.2 idx with rfl | hne
    · exact Bool.noConfusion
        ((List.getElem_set_self (by simpa using hjlt)).symm.trans hjval ▸ hjdel)
    · rw [List.getElem_set_ne (Ne.symm hne)] at hjval
      exact (hne ((List.Nodup.getElem_inj_iff hnd).mp (show (notes.map ACTNote.id)[p.2]'(by
        simpa using hjlt) = (notes.map ACTNote.id)[idx]'(by simpa using hlt) by
        simp only [List.getElem_map, hjval, hchgeq, hjid, hid]))).elim

private theorem deliverSpendSettled_of_inv {n : ℕ} {maxCredit : ℕ → ℕ} {s : ACTState n}
    (h : s.Inv maxCredit) (q : ACTBackQ) :
    deliverSpendSettled q s (factOnBackdoor maxCredit q s).2 = true := by
  rcases factOnBackdoor_snd_cases maxCredit q s with
    hs | ⟨_, _, _, _, rfl, _, _, _, _⟩ | ⟨_, _, _, _, _, rfl, _, _⟩ |
    ⟨sid, r, ctx, d, cl, chg, idx, rfl, hreq, hf, hs⟩ | ⟨sid, r?, ctx, d, cl, rfl, hreq, hs⟩ <;>
    try rfl
  · rcases q with _ | _ | sid <;> try rfl
    rw [hs]
    dsimp only [deliverSpendSettled]
    rcases s.spendReqs[sid]? with _ | ⟨⟨_, _, _⟩ | ⟨_ | _, _, _⟩ | ⟨_ | _⟩, _⟩ <;> simp
  · simp [hs, deliverSpendSettled, hreq, hf, findUndelivered_set_delivered_none h.nodupIds hf,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1,
      List.mem_of_getElem? (List.getElem?_set_self
        (List.getElem?_eq_some_iff.mp (findUndeliveredACTNoteIdx_eq_some_spec hf).1).1)]
  · simp [hs, deliverSpendSettled, hreq,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hreq).1]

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

/-- Passive monitoring over `fact` never observes a violation, evaluating identically to
`PMF.pure false` for every adversary `A`, corruption set `C`, and program `prog`. -/
theorem factMonitorGame_eq_pure_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (z : List Bool)
    (prog : ℕ → List Bool → ProbOracleComp (actExecSpec n AdvQ AdvR) Unit) (κ : ℕ) :
    factMonitorGame maxCredit ctxBound A C z prog κ = PMF.pure false := by
  simp only [factMonitorGame, closeEval_bind, closeEval_sample, PMF.map_bind]
  refine execMachine_ideal_obs_eq_pure_false_of_inv
    (factMonitor n maxCredit ctxBound) A κ C (prog κ z) ACTMonitorState.violated
    (fun _ _ _ => rfl) (fun _ _ => rfl)
    (fun st => st.act.Inv maxCredit ∧ st.violated = false)
    (fun st₀ hst₀ => by
      rw [mem_support_execMachine_ideal_init_of_pure
        (F := factMonitor n maxCredit ctxBound) rfl hst₀]
      exact ⟨ACTState.inv_init maxCredit κ C, rfl⟩)
    (fun j y st ⟨hInv, hv⟩ =>
      ⟨hInv.onInput j y, by
        simp [factMonitorOnInput, hv, actStateSafe_of_inv (hInv.onInput j y),
          spendRefundConsumed_of_inv hInv j y]⟩)
    (fun q st ⟨hInv, hv⟩ =>
      ⟨hInv.onBackdoor q, by
        simp [factMonitorOnBackdoor, hv, actStateSafe_of_inv (hInv.onBackdoor q),
          deliverSpendSettled_of_inv hInv q]⟩)
    fun _ h => h.2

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
  | some { phase := .pending nd _ _, client := c' } => nd = noteId ∧ c' = c
  | some { phase := .decided (some _) _ _, client := c' } =>
    c' = c ∧ noteId ∉ s.notes.map ACTNote.id
  | some { phase := .decided none _ _, client := c' } => c' = c
  | some { phase := .finalized none, client := c' } => c' = c
  | some { phase := .finalized (some _), client := c' } =>
    c' = c ∧ noteId ∉ s.notes.map ACTNote.id
  | none => False

private def DoubleSpendTrack {n : ℕ} (maxCredit : ℕ → ℕ) (noteId sid₁ : ℕ)
    (c : Fin (n + 1)) (s : ACTState n) : Prop :=
  s.Inv maxCredit ∧
    (∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?) ∧
    (∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d) ∧
    DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?

private theorem doubleSpendSidOk_of_notes {n : ℕ} {noteId : ℕ} {c : Fin (n + 1)}
    {s s' : ACTState n} {entry? : Option (ACTSpendEntry n)}
    (hSid : DoubleSpendSidOk noteId c s entry?)
    (hnotes : noteId ∈ s'.notes.map ACTNote.id → noteId ∈ s.notes.map ACTNote.id) :
    DoubleSpendSidOk noteId c s' entry? := by
  rcases entry? with _ | ⟨_ | (_ | _) | (_ | _), _⟩ <;>
    simp only [DoubleSpendSidOk] at hSid ⊢
  · exact hSid
  · exact hSid
  · exact ⟨hSid.1, fun hm => hSid.2 (hnotes hm)⟩
  · exact hSid
  · exact ⟨hSid.1, fun hm => hSid.2 (hnotes hm)⟩

private theorem doubleSpendTrack_set_pending_nonPending {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ sid nd db : ℕ} {ct : List Bool} {c cl : Fin (n + 1)} {ph : ACTSpendPhase}
    {s : ACTState n} (hInv : ({ s with spendReqs := s.spendReqs.set sid ⟨ph, cl⟩ }).Inv maxCredit)
    (hIssFin : ∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?)
    (hChgNP : ∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d)
    (hSid : DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?)
    (he : s.spendReqs[sid]? = some ⟨.pending nd ct db, cl⟩)
    (hph : ∀ {cl'}, cl' = c → DoubleSpendSidOk noteId c s (some ⟨ph, cl'⟩)) :
    DoubleSpendTrack maxCredit noteId sid₁ c
      { s with spendReqs := s.spendReqs.set sid ⟨ph, cl⟩ } := by
  refine ⟨hInv, hIssFin,
    fun k hk => set_preserves_fin he (hChgNP k hk) (fun hnp => hnp nd ct db rfl), ?_⟩
  rcases eq_or_ne sid sid₁ with rfl | hne
  · simp only [he, DoubleSpendSidOk] at hSid
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1]
    exact hph hSid.2
  · rwa [List.getElem?_set_ne hne]

private theorem doubleSpendTrack_set_finalized {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ sid : ℕ} {c cl : Fin (n + 1)} {res? : Option ACTSpendResult}
    {old : ACTSpendEntry n} {s s' : ACTState n}
    (hInv : s'.Inv maxCredit) (hIss : s'.issueReqs = s.issueReqs)
    (hReqs : s'.spendReqs = s.spendReqs.set sid ⟨.finalized res?, cl⟩)
    (hIds : s'.notes.map ACTNote.id = s.notes.map ACTNote.id)
    (hIssFin : ∀ r, noteId = 2 * r →
      ∃ e, s.issueReqs[r]? = some e ∧ ∃ nid?, e.phase = .finalized nid?)
    (hChgNP : ∀ k, noteId = 2 * k + 1 →
      ∃ e, s.spendReqs[k]? = some e ∧ ∀ nd c d, e.phase ≠ .pending nd c d)
    (hSid : DoubleSpendSidOk noteId c s s.spendReqs[sid₁]?)
    (he : s.spendReqs[sid]? = some old)
    (hRes : sid = sid₁ → DoubleSpendSidOk noteId c s' (some ⟨.finalized res?, cl⟩)) :
    DoubleSpendTrack maxCredit noteId sid₁ c s' := by
  refine ⟨hInv, hIss ▸ hIssFin, fun k hk => ?_, ?_⟩
  · rw [hReqs]
    rcases eq_or_ne k sid with rfl | hne
    · exact ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1,
        fun _ _ _ hc => nomatch hc⟩
    · obtain ⟨e, hke, hnp⟩ := hChgNP k hk
      exact ⟨e, by rwa [List.getElem?_set_ne (Ne.symm hne)], hnp⟩
  · rw [hReqs]
    rcases eq_or_ne sid sid₁ with rfl | hne
    · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1]
      exact hRes rfl
    · rw [List.getElem?_set_ne hne]
      exact doubleSpendSidOk_of_notes hSid fun hm => hIds ▸ hm

private theorem doubleSpendTrack_onInput {n : ℕ} {maxCredit ctxBound : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (j : Fin (n + 1)) (x : ACTInput) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnInput maxCredit ctxBound j x s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgNP, hSid⟩
  rcases factOnInput_snd_cases maxCredit ctxBound j x s with
    h | ⟨_, rid, acc, ctx, amt, cl, _, he, h⟩ |
    ⟨rfl, sid, r, nd, ct, db, cl, old, idx, rfl, he, hf, hcan, hr, h⟩ |
    ⟨_, sid, nd, ct, db, cl, _, he, h⟩ | ⟨_, sid, r, nd, ct, db, cl, _, he, h⟩ |
    ⟨_, ctx, amt, _, h⟩ | ⟨_, nd, ct, db, _, h⟩
  · exact h.symm ▸ ⟨hInv, hIssFin, hChgNP, hSid⟩
  · exact ⟨hInv.onInput j x, h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · refine ⟨hInv.onInput _ _, h.symm ▸ hIssFin, h.symm ▸ fun k hk =>
      let ⟨e, hke, hnp⟩ := set_preserves_fin he (hChgNP k hk) fun hnp => hnp nd ct db rfl
      ⟨e, notPending_resolveConflictingSpends _ nd k hke hnp, hnp⟩, h.symm ▸ ?_⟩
    rcases eq_or_ne sid sid₁ with rfl | hne
    · obtain ⟨rfl, rfl⟩ := by simpa only [he, DoubleSpendSidOk] using hSid
      have hcons := (hInv.spendRefund_consumes_note (ctxBound := ctxBound) he hf hcan hr).1
      rw [h] at hcons
      simpa only [resolveConflictingSpends, List.getElem?_map,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp he).1, Option.map_some,
        DoubleSpendSidOk, true_and] using hcons
    · let newNote : ACTNote n :=
        ⟨2 * sid + 1, actOwnerOf s.corrupt cl, old.balance - db, r, ct, false⟩
      have hnotes : noteId ∈ (s.notes.set idx newNote).map ACTNote.id →
          noteId ∈ s.notes.map ACTNote.id := fun hm =>
        (List.mem_or_eq_of_mem_set (List.map_set ▸ hm)).elim id fun hId =>
          let ⟨_, hke, hnp⟩ := hChgNP sid hId
          (hnp nd ct db (congrArg ACTSpendEntry.phase (Option.some.inj (hke.symm.trans he)))).elim
      have hOk := doubleSpendSidOk_of_notes (s' := { s with notes := s.notes.set idx newNote })
        hSid hnotes
      simp only [resolveConflictingSpends, List.getElem?_map, List.getElem?_set_ne hne]
      rcases h1 : s.spendReqs[sid₁]? with _ | ⟨⟨u, _, _⟩ | _ | _, _⟩ <;>
        simp only [h1, Option.map_some, DoubleSpendSidOk] at hOk ⊢
      · split_ifs <;> simp [hOk]
      all_goals exact hOk
  · exact h.symm ▸ doubleSpendTrack_set_pending_nonPending (h ▸ hInv.onInput j x) hIssFin hChgNP
      hSid he id
  · exact h.symm ▸ doubleSpendTrack_set_pending_nonPending (h ▸ hInv.onInput j x) hIssFin hChgNP
      hSid he id
  · exact ⟨hInv.onInput j x, h.symm ▸ fun r hr => let ⟨e, hre, hph⟩ := hIssFin r hr
      ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hre).1], hph⟩,
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · refine ⟨hInv.onInput j x, h.symm ▸ hIssFin,
      h.symm ▸ fun k hk => let ⟨e, hke, hph⟩ := hChgNP k hk
        ⟨e, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hke).1], hph⟩,
      h.symm ▸ ?_⟩
    rcases hreq : s.spendReqs[sid₁]? with _ | _
    · simp [hreq, DoubleSpendSidOk] at hSid
    · rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hreq).1]

private theorem doubleSpendTrack_onBackdoor {n : ℕ} {maxCredit : ℕ → ℕ}
    {noteId sid₁ : ℕ} {c : Fin (n + 1)} (q : ACTBackQ) (s : ACTState n)
    (hs : DoubleSpendTrack maxCredit noteId sid₁ c s) :
    DoubleSpendTrack maxCredit noteId sid₁ c (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hInv, hIssFin, hChgNP, hSid⟩
  rcases factOnBackdoor_snd_cases maxCredit q s with h | ⟨rid, _, _, _, _, he, _, _, h⟩ |
    ⟨rid, _, _, _, _, _, he, h⟩ | ⟨sid, r, _, _, cl, chg, idx, _, he, hf, h⟩ |
    ⟨sid, r?, _, _, _, _, he, h⟩
  · exact h.symm ▸ ⟨hInv, hIssFin, hChgNP, hSid⟩
  · refine ⟨hInv.onBackdoor q,
      h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ doubleSpendSidOk_of_notes hSid fun hm =>
        (List.mem_cons.1 (List.map_cons ▸ hm)).elim (fun hEq => by
          obtain ⟨_, hre, _, hph⟩ := hIssFin rid hEq
          cases (congrArg ACTIssueEntry.phase (Option.some.inj (he.symm.trans hre))).trans hph) id⟩
  · exact ⟨hInv.onBackdoor q, h.symm ▸ fun r hr => set_preserves_fin he (hIssFin r hr) (by simp),
      h.symm ▸ hChgNP, h.symm ▸ hSid⟩
  · have hmapId := ACTNote.map_id_set_delivered (findUndeliveredACTNoteIdx_eq_some_spec hf).1
    exact doubleSpendTrack_set_finalized (hInv.onBackdoor q) (by rw [h]) (by rw [h])
      (by simpa only [h] using hmapId) hIssFin hChgNP hSid he fun hEq => by
        simpa only [← hEq, he, h, DoubleSpendSidOk, hmapId] using hSid
  · exact doubleSpendTrack_set_finalized (hInv.onBackdoor q) (by rw [h]) (by rw [h]) (by rw [h])
      hIssFin hChgNP hSid he fun hEq => by
        cases r? <;> simp only [← hEq, he, DoubleSpendSidOk] at hSid ⊢ <;>
          first | exact hSid | exact hSid.1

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
  supp_cases hb [Machine.runFrom_bind, closeEval_bind] with ⟨⟨out, st₂⟩, hsp, hafter⟩
  dsimp only at hafter
  by_cases hc : c ∈ C
  · obtain ⟨rfl, rfl⟩ := mem_support_execMachine_queryParty_of_mem hc hsp
    exact hkNone _ hafter
  · obtain ⟨rfl, hst1, hst2⟩ := mem_support_execMachine_ideal_queryParty_of_pure
      (F := fact n maxCredit ctxBound)
      (r := (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2).1)
      (s' := (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2).2)
      hc rfl hsp
    have hst : st₂ = (st₁.1, (factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit)
        st₁.2).2) := Prod.ext hst1 hst2
    rw [hst] at hafter
    have hnone (heq : factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2 =
        ((none, st₁.2) : Option (ACTOutput n) × ACTState n)) : b = false :=
      hkNone _ (by rwa [heq] at hafter)
    rcases eq_or_ne c 0 with rfl | hc0
    · exact hnone (by simp [factOnInput])
    · by_cases hctx : ctx.length ≤ ctxBound st₁.2.secParam
      · cases hnote : st₁.2.noteOf c noteId ctx with
        | none => exact hnone (by simp [factOnInput, hc0, hctx, hnote])
        | some nt =>
          by_cases hcan : nt.canSpend (maxCredit st₁.2.secParam) debit = true
          · rw [show factOnInput maxCredit ctxBound c (.spendReq noteId ctx debit) st₁.2 =
              (some (.spendId st₁.2.spendReqs.length),
                { st₁.2 with spendReqs := st₁.2.spendReqs ++
                  [{ phase := .pending noteId ctx debit, client := c }] })
              by simp [factOnInput, hc0, hctx, hnote, hcan]] at hafter
            exact hkSome hc hc0 hctx nt hnote hcan _ rfl hafter
          · exact hnone (by simp [factOnInput, hc0, hctx, hnote, hcan])
      · exact hnone (by simp [factOnInput, hc0, hctx])

/-- Every supported outcome of the sequential post-finalization `actDoubleSpendProgram` against
`fact` is `false`. -/
theorem fact_doubleSpend_support_false {n : ℕ} (maxCredit ctxBound : ℕ → ℕ)
    {AdvQ AdvR : Type}
    (A : ExecAdversary (n + 1) ACTInput (ACTOutput n) ACTBackQ (ACTBackR n) AdvQ AdvR)
    (C : Finset (Fin (n + 1))) (c : Fin (n + 1)) (z : List Bool)
    (adv : ACTDoubleSpendAdv n AdvQ AdvR) (κ : ℕ) {b : Bool}
    (hb : b ∈ (actDoubleSpendGame (fact n maxCredit ctxBound).toProtocol A C c z adv κ).support) :
    b = false := by
  obtain ⟨st₀, stFin, hst₀, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  obtain ⟨params, st₁, hprep, hafter₁⟩ := mem_support_execMachine_bind hprog
  have hInv₁ := execMachine_fact_inv maxCredit ctxBound A κ C (adv.prep κ z)
    ⟨hst₀ ▸ ACTState.inv_init maxCredit κ C, hst₀ ▸ rfl⟩ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₁ params.debit₁ _
    st₁ stFin hafter₁ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun hc hc0 hctx nt hnote hcan st₂ hst₂ hcont₁ => ?_
  obtain ⟨_, st₃, hset₁, hpoll₁⟩ := mem_support_execMachine_bind hcont₁
  have hTrack₃ : DoubleSpendTrack maxCredit params.noteId st₁.2.spendReqs.length c st₃.2 :=
    execMachine_ideal_inv_of_pure (fact n maxCredit ctxBound) A κ C
      (fun _ _ _ => rfl) (fun _ _ => rfl) _
      (doubleSpendTrack_onInput · · ·) (doubleSpendTrack_onBackdoor · ·) _ (by
        rw [hst₂]
        have hmem := noteOf_eq_some_mem_ids hnote
        exact ⟨by simpa [factOnInput, hc0, hctx, hnote, hcan] using (hInv₁.1.onInput
            (ctxBound := ctxBound) c (.spendReq params.noteId params.ctx₁ params.debit₁)),
          fun r hr => let ⟨e, nid?, he, hph⟩ := hInv₁.1.issuedFinalized r (hr ▸ hmem)
            ⟨e, he, nid?, hph⟩,
          fun k hk => let ⟨e, he, hnp⟩ := hInv₁.1.changeNotPending k (hk ▸ hmem)
            ⟨e, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1, he], hnp⟩,
          by simp [DoubleSpendSidOk]⟩) hset₁
  obtain ⟨res₁, st₄, hq₁, hafter₂⟩ := mem_support_execMachine_bind hpoll₁
  obtain ⟨rfl, -, hst4⟩ := mem_support_execMachine_ideal_queryParty_of_pure
    (F := fact n maxCredit ctxBound)
    (r := (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1)
    (s' := (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).2)
    hc rfl hq₁
  obtain ⟨_, _, _, hSid⟩ := hTrack₃
  rcases hreq : st₃.2.spendReqs[st₁.2.spendReqs.length]? with _ | ⟨_ | _ | (_ | res), c'⟩ <;>
    simp only [hreq, DoubleSpendSidOk] at hSid
  case some.finalized.some =>
    obtain ⟨hc', hDead⟩ := hSid
    rw [show factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2 =
        ((some (.spendResult (some res)), st₃.2) : Option (ACTOutput n) × ACTState n) by
          simp [factOnInput, hc0, hreq, hc']] at hafter₂ hst4
    exact spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx₂
      params.debit₂ _ _ stFin hafter₂ (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
      fun _ _ _ _ hnote₂ _ _ _ _ => by
        cases (not_mem_ids_noteOf_eq_none hDead).symm.trans (hst4 ▸ hnote₂)
  case some.finalized.none =>
    rw [show (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1 =
      some (.spendResult none) by simp [factOnInput, hc0, hreq, hSid]] at hafter₂
    exact false_of_runFrom_pure_mem_support _ A κ C _ hafter₂
  all_goals
    rw [show (factOnInput maxCredit ctxBound c (.pollSpend st₁.2.spendReqs.length) st₃.2).1 =
      none by simp [factOnInput, hc0, hreq]] at hafter₂
    exact false_of_runFrom_pure_mem_support _ A κ C _ hafter₂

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
  Game.succWithin_zero_of_support_false fun _ _ adv _ _ hb =>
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
  rcases factOnInput_snd_cases maxCredit ctxBound i x s with
    h | ⟨hi, rid, acc, ctx, amt, cl, hx, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hf, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, _, _, h⟩ |
    ⟨_, ctx, amt, _, h⟩ | ⟨_, _, _, _, _, h⟩
  · exact h.symm ▸ ⟨hNotes, hReqs⟩
  · obtain rfl : acc = false := Bool.eq_false_iff.mpr fun ha => hNo rid hi (ha ▸ hx)
    rw [h]
    refine ⟨hNotes, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with hOld | rfl
    · exact hReqs e hOld
    · exact fun _ _ hc => by cases hc
  · simp [findACTNoteIdx, hNotes] at hf
  · exact h.symm ▸ ⟨hNotes, hReqs⟩
  · exact h.symm ▸ ⟨hNotes, hReqs⟩
  · rw [h]
    refine ⟨hNotes, fun e he => ?_⟩
    rcases List.mem_append.1 he with hOld | hNew
    · exact hReqs e hOld
    · exact List.mem_singleton.1 hNew ▸ fun _ _ hc => by cases hc
  · exact h.symm ▸ ⟨hNotes, hReqs⟩

private theorem noAcceptedIssue_onBackdoor {n : ℕ} (maxCredit : ℕ → ℕ)
    (q : ACTBackQ) (s : ACTState n) (hs : NoAcceptedIssue s) :
    NoAcceptedIssue (factOnBackdoor maxCredit q s).2 := by
  rcases hs with ⟨hNotes, hReqs⟩
  rcases factOnBackdoor_snd_cases maxCredit q s with
    h | ⟨rid, ctx, amt, cl, _, he, _, _, _⟩ | ⟨rid, acc, ctx, amt, cl, _, _, h⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ | ⟨_, _, _, _, _, _, _, h⟩
  · exact h.symm ▸ ⟨hNotes, hReqs⟩
  · exact False.elim (hReqs _ (List.mem_of_getElem? he) ctx amt rfl)
  · rw [h]
    refine ⟨hNotes, fun e he => ?_⟩
    rcases List.mem_or_eq_of_mem_set he with hOld | rfl
    · exact hReqs e hOld
    · exact fun _ _ hc => by cases hc
  · simp [findUndeliveredACTNoteIdx, hNotes] at hf
  · exact h.symm ▸ ⟨hNotes, hReqs⟩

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
  obtain ⟨st₀, stFin, hP, _, hprog⟩ :=
    mem_support_execMachine_run_ideal_of_init_pure (F := fact n maxCredit ctxBound) rfl hb
  obtain ⟨params, st₁, hprep, hafter⟩ := mem_support_execMachine_bind hprog
  have hNo₁ : NoAcceptedIssue st₁.2 :=
    execMachine_ideal_invariant_of_mem_support_runFrom (fact n maxCredit ctxBound) A κ C
      ACTNoIssueAcceptQuery NoAcceptedIssue
      (fun i inp s hi _ hs r hr => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
        exact noAcceptedIssue_onInput maxCredit ctxBound i inp s (fun _ h0 h1 => by
          subst h0
          subst h1
          exact hi rfl) hs)
      (fun j x s hj hs r hr => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
        exact noAcceptedIssue_onInput maxCredit ctxBound j x s
          (fun _ hj0 => False.elim (h0 (hj0 ▸ hj))) hs)
      (fun q s hs r hr => by
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
        exact noAcceptedIssue_onBackdoor maxCredit q s hs)
      (adv.prep κ z) hNo ⟨by rw [hP], by simp [hP]⟩ hprep
  refine spendReq_false_of_cont maxCredit ctxBound A κ C c params.noteId params.ctx params.debit _
    st₁ stFin hafter (fun _ h => false_of_runFrom_pure_mem_support _ A κ C _ h)
    fun _ _ _ _ hnote _ _ _ _ => by
      cases (not_mem_ids_noteOf_eq_none (by simp [hNo₁.1])).symm.trans hnote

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
  Game.succWithin_zero_of_support_false fun κ r adv hw _ hb =>
    fact_unauthSpend_support_false maxCredit ctxBound A C c z adv κ h0 (hWithin κ r adv hw) hb

end Cslib.Crypto.Protocols.UC
