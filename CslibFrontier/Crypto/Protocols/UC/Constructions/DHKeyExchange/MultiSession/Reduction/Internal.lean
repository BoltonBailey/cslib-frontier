/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-session UC DHKE reduction: internal `parFinLazy` bridging helpers

Internal `SSP.parFinLazy` bridging lemmas and `DhFlags` helpers under
`Cslib.Crypto.Protocols.UC.DhMultiInternal`, privately imported by both
`Reduction.RealWorld` and `Reduction.IdealWorld` and never re-exported on the public
`MultiSession.Reduction` surface.
-/

public section

namespace Cslib.Crypto.Protocols.UC.DhMultiInternal

/-- Marking party `i` released preserves every party's started flag. -/
@[scoped simp]
theorem dhFlags_started_setReleased (s : DhFlags) (i j : Fin 2) :
    (s.setReleased i).started j = s.started j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Single-query simulation condition matching `eval_runFrom_eq_parFinLazy_comp_prob_inv` for
`dhUnitResource draw`. -/
abbrev ParFinStep {SID ιE α : Type} [DecidableEq SID] {E : ιE → Type}
    (draw : ProbComp α)
    (M₁ : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E)
    (M₂ : Machine OracleSpec.empty E)
    (Inv : (SID → Option α) → M₁.State → M₂.State → Prop)
    (s0 : SID → Option α) (s1 : M₁.State) (s2 : M₂.State) (q : ιE) : Prop :=
  (∃ r s1' s2', (M₁.handle q).run s1 = pure (r, s1') ∧
    Machine.closeEval ((M₂.handle q).run s2) = PMF.pure (r, s2') ∧ Inv s0 s1' s2') ∨
  (∃ (p : ProbComp (E q × M₁.State)) (g : M₁.State → M₂.State),
    (M₁.handle q).run s1 = ProbOracleComp.sample p ∧
    Machine.closeEval ((M₂.handle q).run s2) = p.eval.map (fun y => (y.1, g y.2)) ∧
    ∀ y ∈ p.eval.support, Inv s0 y.2 (g y.2)) ∨
  (∃ (sid : SID) (f1 : α → E q × M₁.State) (f2 : α → M₂.State),
    (M₁.handle q).run s1 =
      ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
        (fun a => pure (f1 a)) ∧
    Machine.closeEval ((M₂.handle q).run s2) =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle
        (sid, ())).run s0)).map (fun y => ((f1 y.1).1, f2 y.1)) ∧
    ∀ y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle
        (sid, ())).run s0)).support,
      Inv y.2 (f1 y.1).2 (f2 y.1))

/-- Evaluating a `parFinLazy` step on a `dhUnitResource` when session `sid` is already cached. -/
theorem closeEval_parFinLazy_unitResource_some {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID) (s0 : SID → Option α)
    (x : α) (hs : s0 sid = some x) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      PMF.pure (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]
  rw [hs]
  simp

/-- Evaluating a `parFinLazy` step on a `dhUnitResource` when session `sid` is uninitialized. -/
theorem closeEval_parFinLazy_unitResource_none {SID α : Type} [DecidableEq SID]
    (draw : ProbComp α) (sid : SID) (s0 : SID → Option α)
    (hs : s0 sid = none) :
    Machine.closeEval
      (((SSP.parFinLazy fun _ : SID => dhUnitResource draw).handle (sid, ())).run s0) =
      draw.eval.map fun x => (x, Function.update s0 sid (some x)) := by
  dsimp only [SSP.parFinLazy, dhUnitResource, StateT.run]
  rw [hs]
  simp

/-- The first projection of a `parFinLazy` step on `dhUnitResource (dhResolveExps F κ d none)`
equals `(dhResolveExps F κ d exps).eval` whenever `s0 sid = exps` and cached exponents are in
range. -/
theorem eval_dhResolveExps_eq_map_fst_parFinLazy {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} (sid : SID) (s0 : SID → Option DhExps)
    (exps : Option DhExps) (hexp : s0 sid = exps)
    (hlt : ∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d) :
    (dhResolveExps F κ d exps).eval =
      (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
        dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).map Prod.fst := by
  cases hs0 : s0 sid with
  | none =>
    have hex : exps = none := hexp.symm.trans hs0
    subst hex
    uc_norm [closeEval_parFinLazy_unitResource_none _ sid s0 hs0]
    exact (PMF.map_id _).symm
  | some e0 =>
    have hex : exps = some e0 := hexp.symm.trans hs0
    subst hex
    obtain ⟨hl0, hl1⟩ := hlt e0 hs0
    uc_norm [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0,
      dhResolveExps_some_eq hl0 hl1]

/-- Support characterization for a `parFinLazy` step on
`dhUnitResource (dhResolveExps F κ d none)` when `s0 sid = exps`. -/
theorem mem_support_parFinLazy_dhResolveExps {F : DecodablePrimeOrderGroupFamily} {SID : Type}
    [DecidableEq SID] {κ : ℕ} {d : F.Desc} {sid : SID} {s0 : SID → Option DhExps}
    {exps : Option DhExps} (hexp : s0 sid = exps)
    (hlt : ∀ e, s0 sid = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d)
    {y} (hy : y ∈ (Machine.closeEval (((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).handle (sid, ())).run s0)).support) :
    y.2 = Function.update s0 sid (some y.1) ∧
      y.1 ∈ (dhResolveExps F κ d exps).eval.support ∧
      y.1.exp0 < F.order d ∧ y.1.exp1 < F.order d ∧ (s0 sid = none ∨ s0 sid = some y.1) := by
  cases hs0 : s0 sid with
  | none =>
    have hex : exps = none := hexp.symm.trans hs0
    subst hex
    supp_cases hy [closeEval_parFinLazy_unitResource_none _ sid s0 hs0] with ⟨e, he, rfl⟩
    obtain ⟨hl0, hl1⟩ := mem_support_dhResolveExps he
    exact ⟨rfl, he, hl0, hl1, .inl rfl⟩
  | some e0 =>
    have hex : exps = some e0 := hexp.symm.trans hs0
    subst hex
    supp_cases hy [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0]
    obtain ⟨hl0, hl1⟩ := hlt e0 hs0
    exact ⟨rfl, by
      rw [dhResolveExps_some_eq hl0 hl1]
      simp, hl0, hl1, .inr rfl⟩

private theorem eval_runFrom_parFinLazy_map_unitResource_step {SID α β γ : Type} [DecidableEq SID]
    {draw₁ : ProbComp α} {draw₂ : ProbComp DhTriple} {proj : α → DhTriple}
    (hdraw : draw₂.eval = draw₁.eval.map proj) (sid : SID) (f : DhTriple → γ)
    (k : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => α)) (β × List (SID × DhFlags)))
    (k' : γ → ProbOracleComp (SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
      (β × List (SID × DhFlags)))
    (s0 : SID → Option α) (s0' : SID → Option DhTriple) (hs0 : ∀ x, s0' x = (s0 x).map proj)
    (ih : ∀ r t0 t0', (∀ x, t0' x = (t0 x).map proj) →
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
        (k r) t0)).map (fun ((b, _), _) => b) =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
        (k' r) t0')).map (fun ((b, _), _) => b)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => α)) (sid, ()) >>=
        fun a => k (f (proj a))) s0)).map (fun ((b, _), _) => b) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      (ProbOracleComp.query (spec := SSP.dynSessionSpec SID (fun _ : Unit => DhTriple))
        (sid, ()) >>= fun t => k' (f t)) s0')).map (fun ((b, _), _) => b) := by
  have hupd (a : α) (x : SID) : Function.update s0' sid (some (proj a)) x =
      (Function.update s0 sid (some a) x).map proj := by
    by_cases hx : x = sid <;> simp [Function.update, hx, hs0 x]
  uc_norm
  cases hs : s0 sid with
  | some a =>
    uc_norm [closeEval_parFinLazy_unitResource_some draw₁ sid s0 a hs,
      closeEval_parFinLazy_unitResource_some draw₂ sid s0' (proj a) (by simp [hs0 sid, hs])]
    exact ih (f (proj a)) _ _ (hupd a)
  | none =>
    uc_norm [closeEval_parFinLazy_unitResource_none draw₁ sid s0 hs,
      closeEval_parFinLazy_unitResource_none draw₂ sid s0' (by simp [hs0 sid, hs]), hdraw]
    exact Probability.PMF.bind_congr_on_support _ _ _ fun a _ => ih (f (proj a)) _ _ (hupd a)

/-- Pushing a deterministic projection `proj : α → DhTriple` through `parFinLazy (dhUnitResource _)`
and `dhMultiMappedOracle` produces `dhMultiTupleOracle`. -/
theorem eval_runFrom_parFinLazy_map_unitResource (F : DecodablePrimeOrderGroupFamily)
    {SID α β : Type} [DecidableEq SID] (d : F.Desc) (draw₁ : ProbComp α)
    (draw₂ : ProbComp DhTriple) (proj : α → DhTriple)
    (hdraw : draw₂.eval = draw₁.eval.map proj)
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) β)
    (s0 : SID → Option α) (s0' : SID → Option DhTriple)
    (hs0 : ∀ x, s0' x = (s0 x).map proj) (st : List (SID × DhFlags)) :
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₁).runFrom
      ((dhMultiMappedOracle F SID proj d).runFrom cont st) s0)).map (fun ((b, _), _) => b) =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw₂).runFrom
      ((dhMultiTupleOracle F SID d).runFrom cont st) s0')).map (fun ((b, _), _) => b) := by
  induction cont using OracleComp.induction generalizing s0 s0' st with
  | pure b => uc_norm
  | query_bind q k ih =>
    rcases q with m | q
    · rw [runFrom_coin_eq (dhMultiMappedOracle F SID proj d),
        runFrom_coin_eq (dhMultiTupleOracle F SID d)]
      uc_norm
      exact Probability.PMF.bind_congr_on_support _ _ _ fun c _ => ih c s0 s0' hs0 st
    · rw [runFrom_query_bind (dhMultiMappedOracle F SID proj d),
        runFrom_query_bind (dhMultiTupleOracle F SID d)]
      rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨⟨⟩ | a⟩
      · cases inp with
        | params => exact ih (some (.inl d)) s0 s0' hs0 st
        | key =>
          let fl₁ := ((assocGet st sid).getD {}).setStarted i
          dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact eval_runFrom_parFinLazy_map_unitResource_step (γ := Option (F.Desc ⊕ List Bool))
            hdraw sid (fun t => if fl₁.released (1 - i) then some (.inr t.key) else none)
            (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) (assocSet st sid fl₁))
            (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) (assocSet st sid fl₁))
            s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 _)
      · exact ih (.inl none) s0 s0' hs0 st
      · exact ih (.inr (.inl (some d))) s0 s0' hs0 st
      · rcases a with ⟨i, req⟩ | ⟨sid, b⟩
        · exact ih (.inr (.inr (.inl none))) s0 s0' hs0 st
        · cases b with
          | leak i =>
            dsimp only [dhMultiTupleOracle, dhMultiMappedOracle, StateT.run]
            by_cases hst : ((assocGet st sid).getD {}).started i
            · simp only [hst, ↓reduceIte, bind_assoc, pure_bind]
              exact eval_runFrom_parFinLazy_map_unitResource_step (γ := DhMultiRealR F) hdraw sid
                (fun t => (.inr (.inr (.inr (some (t.share i)))) : DhMultiRealR F))
                (fun r => (dhMultiMappedOracle F SID proj d).runFrom (k r) st)
                (fun r => (dhMultiTupleOracle F SID d).runFrom (k r) st)
                s0 s0' hs0 (fun r t0 t0' ht0 => ih r t0 t0' ht0 st)
            · simp only [hst, Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact ih (.inr (.inr (.inr none))) s0 s0' hs0 st
          | release i => exact ih (.inr (.inr (.inr none))) s0 s0' hs0 _

/-- Unrolling `(parFinLazy (dhUnitResource draw)).run (M.link prog)` into `closeEval` over
`runFrom` from initial state `(fun _ => none)` and `sInit`. -/
theorem eval_parFinLazy_comp_eq_run {SID ιE α β : Type} [DecidableEq SID]
    {E : ιE → Type} (draw : ProbComp α)
    (M : Machine (SSP.dynSessionSpec SID (fun _ : Unit => α)) E) (sInit : M.State)
    (hinit : M.init = pure sInit) (prog : ProbOracleComp E β) :
    ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).run (M.link prog)).eval =
      (Machine.closeEval ((SSP.parFinLazy fun _ : SID => dhUnitResource draw).runFrom
        (M.runFrom prog sInit) (fun _ => none))).map (fun ((b, _), _) => b) := by
  have h0 : (SSP.parFinLazy fun _ : SID => dhUnitResource draw).init = pure (fun _ => none) := rfl
  uc_norm [Machine.run, Machine.link, h0, hinit, Machine.closeEval]

end Cslib.Crypto.Protocols.UC.DhMultiInternal
