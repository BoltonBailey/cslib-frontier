/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.CDCL.Minimize
public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Propagate
public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Conflict
public import CslibFrontier.Algorithms.Lean.CDCL.Watched.Reduce
public import CslibFrontier.Logics.Propositional.CNF.DenseRenaming
public import CslibFrontier.Logics.Propositional.CNF.LRATRelabel

/-! # A CDCL solver with watched literals and LRAT certificates

An executable instance of abstract DPLL with learning, returning a model or an accepted LRUP
(RUP-only LRAT) certificate (`Cslib.Algorithms.Lean.CDCL.solve`, `solveWith`, `solveCompact`,
`solveCompactWith`). The state, propagation, conflict/decision/restart, and reduction/simplification
subsystems live in `Watched.Core`, `Watched.Propagate`, `Watched.Conflict`, and `Watched.Reduce`,
all re-exported from this barrel module.

## Main definitions

* `Cslib.Algorithms.Lean.CDCL.WExec`, `WExec.Inv`, `Options`, `Stats`, `Reduction`: solver state.
* `Cslib.Algorithms.Lean.CDCL.WExec.processFrom`, `WExec.processQueue`, `WExec.afterConflict`,
  `WExec.reduce`, `WExec.simplify`: unit propagation, conflict backjumping, and database reduction.
* `Cslib.Algorithms.Lean.CDCL.step`, `loop`, `solveWith.search`, `solveWith`, `solve`,
  `solveCompactWith`, `solveCompact`: the top-level CDCL loop and solver entry points.

## Main results

* `Cslib.Algorithms.Lean.CDCL.solve_sat`, `solve_unsat`, `isSat_solve_iff`, `isSat_solveWith_iff`:
  soundness and completeness of `solve` and `solveWith`.
* `Cslib.Algorithms.Lean.CDCL.WExec.Inv.pickVar_max`, `Options.lt_restartBudget`,
  `WExec.Inv.measure_lt_restartBound`: VSIDS optimality and restart termination.
* `Cslib.Algorithms.Lean.CDCL.solveCompactWith_sat`, `solveCompactWith_unsat`,
  `isSat_solveCompactWith_iff`: correctness on densely renamed formulas.
-/

public section

namespace Cslib.Algorithms.Lean.CDCL

open Cslib.Logic.PL Cslib.Logic.PL.CNF

variable {φ : CNF ℕ}

/-- The answer of the solver: a model, or an LRUP certificate accepted by `CNF.checkLRUP`. -/
inductive Answer (φ : CNF ℕ) : Type
  /-- A model. -/
  | sat (σ : ℕ → Bool) (h : φ.eval σ = true)
  /-- An accepted LRUP certificate. -/
  | unsat (cert : Array Std.Tactic.BVDecide.LRAT.IntAction) (h : φ.checkLRUP cert = true)

/-- **A run of the loop for up to `2 ^ d` moves** from `S`, started with `c₀` conflicts. -/
inductive Run (φ : CNF ℕ) (limit : Option ℕ) (c₀ : ℕ) (S : WExec φ) (d : ℕ) : Type
  /-- The answer, with the statistics. -/
  | done (r : Answer φ × Stats)
  /-- A restarted state reaching `limit` with fewer than `c₀ + restartBound φ` conflicts. -/
  | restart (S' : WExec φ) (h : S'.Inv)
      (hr : ∃ n, limit = some n ∧ n ≤ S'.stats.conflicts ∧ S'.stats.conflicts < c₀ + restartBound φ)
  /-- The state after `2 ^ d` moves. -/
  | next (T : WExec φ) (hT : T.Inv) (hm : T.measure + 2 ^ d ≤ S.measure)
      (hc : T.stats.conflicts + T.measure ≤ S.stats.conflicts + S.measure)

/-- One move to `T`, lowering the measure and counting at most one conflict. -/
@[expose] def Run.move {limit : Option ℕ} {c₀ : ℕ} {S : WExec φ} (T : WExec φ) (hT : T.Inv)
    (hm : T.measure < S.measure) (hc : T.stats.conflicts ≤ S.stats.conflicts + 1) :
    Run φ limit c₀ S 0 :=
  .next T hT (by omega) (by omega)

private theorem WExec.Inv.withScratch {S : WExec φ} (h : S.Inv) (wbuf : Array ℕ)
    (marks seenMarks memoMarks : {A : Assign // ∀ v, A.value v = none}) :
    ({ S with wbuf, marks, seenMarks, memoMarks } : WExec φ).Inv :=
  ⟨h.exec, h.store, h.short_mem, h.short_covers, h.queue_nodup, h.queue_trail, h.queue_above,
    h.order, h.assign, h.occurs⟩

/-- **A move of the CDCL loop with watched literals**, restarting once conflicts reach `limit`. -/
@[expose] def step (φ : CNF ℕ) (limit : Option ℕ) (c₀ : ℕ) (S : WExec φ) (hS : S.Inv)
    (hP : S.stats.conflicts + S.measure < c₀ + restartBound φ) : Run φ limit c₀ S 0 :=
  let onConflict (T : WExec φ) (hT : T.Inv) (e : ℕ × Clause ℕ) (he : e ∈ T.exec.db)
      (hconf : Trail.Falsifies T.M e.2) (hm : T.measure ≤ S.measure)
      (hc : T.stats.conflicts = S.stats.conflicts) : Run φ limit c₀ S 0 :=
    match hpn : T.exec.tr.newestDecision T.exec.tr.size with
    | none =>
      let r := refute T.exec.trail T.exec.log e.1 e.2 (hT.exec.db_log e he) hT.exec.reasons
        (XTrail.split_eq_none (ATrail.split_toX_none hpn)) hconf
      .done (.unsat r.cert (LRATLog.checkLRUP_finish r.rup), T.stats.conflict)
    | some p =>
      have hp : T.exec.tr.IsNewest p := ATrail.isNewest_of_newestDecision hpn
      have hsp := hp.split
      let marks := T.marks
      let seen := T.seenMarks
      let memo := T.memoMarks
      let T₁ := T.dropScratch
      have hT₁ : T₁.Inv := by exact hT.withScratch T.wbuf _ _ _
      let L₀ := analyze T₁.exec.log T₁.exec.tr p (T₁.exec.tr.assignLevelAt p marks.val)
        (ATrail.assignLevelAt_eq T.exec.tr _ hp.lt ▸
          Assign.agrees_assignTrail marks.property _ (hT.exec.split_level_nodup hsp))
        seen e.1 e.2 (hT.exec.db_log e he) (hT.exec.split_reasons hsp)
        (XTrail.split_eq_some hsp).2 (XTrail.falsifies_of_split hsp hconf)
        (hT.exec.split_cur hsp he hconf) (hT.exec.split_nodup hsp)
      have hbelow : Reasons T₁.exec.log (T₁.exec.tr.seg 0 p) :=
        (hT.exec.split_reasons hsp).append_right.tail
      have hnd : (Trail.vars (XTrail.trail (T₁.exec.tr.seg 0 p))).Nodup :=
        (vars_append .. ▸ trail_level .. ▸ hT.exec.split_nodup hsp).of_append_right
      let k₀ := L₀.clause.length
      let lm : T₁.exec.LearnedAt (T₁.exec.tr.splitAt p) ×
          {A : Assign // ∀ v, A.value v = none} :=
        match T₁.opts.ccminMode with
        | .none => (L₀, memo)
        | .basic => L₀.minimize T₁.exec.tr T₁.vpos p memo hbelow hnd (recursive := false)
        | .recursive => L₀.minimize T₁.exec.tr T₁.vpos p memo hbelow hnd (recursive := true)
      let T₂ : WExec φ := { T₁ with memoMarks := lm.2 }
      have hT₂ : T₂.Inv := by exact hT₁.withScratch T₁.wbuf T₁.marks T₁.seenMarks lm.2
      have hspec := WExec.afterConflict_spec hT₂ he hconf hp lm.1 k₀
      .move (T₂.afterConflict p lm.1 k₀) hspec.1 (lt_of_lt_of_le hspec.2 hm)
        ((T₂.afterConflict_conflicts p lm.1 k₀).trans (congrArg (· + 1) hc)).le
  if hlt : S.qhead < S.exec.tr.size then
    let codes := S.store.codes
    let watches := S.store.watches
    let ex := S.exec
    let A := S.assign
    let vpos := S.vpos
    let wbuf := S.wbuf
    let S₀ : WExec φ :=
      { S with
        store := WatchStore.empty, exec := { ex with tr := ATrail.empty }, assign := Assign.empty
        vpos := #[], wbuf := #[] }
    have hS₀ : S₀.withParts codes watches ex.tr A vpos S.qhead S.stats.propagations =
        { S with wbuf := #[] } := rfl
    match S₀.processQueue S.measure S.stats.conflicts A.vals.size codes watches ex.tr A vpos wbuf
        S.qhead S.stats.propagations hlt (by exact hS₀.symm ▸ hS.withScratch #[] _ _ _)
        (hS₀ ▸ le_rfl) (by rw [hS₀]) with
    | .stop T hT hm hc => .move T hT hm (by omega)
    | .conflict T hT e he hconf hm hc => onConflict T hT e he hconf hm hc
  else
    have hq : S.queue = [] := WExec.queue_of_le (by omega)
    match hc : S.short.find? (fun e => S.assign.falsifies e.2) with
    | some e =>
      onConflict S hS e (hS.short_mem e (List.mem_of_find?_eq_some hc))
        ((hS.assign.falsifies_iff e.2).1
          (List.find?_some (p := fun e : ℕ × Clause ℕ => S.assign.falsifies e.2) hc))
        le_rfl rfl
    | none =>
      have hnoconf := hS.noConflict hq fun e he hf =>
        List.find?_eq_none.1 hc e he ((hS.assign.falsifies_iff _).2 hf)
      match hu : findUnit S.assign S.short with
      | some (e, l) =>
        have ⟨he, hl, hundef, hfalse⟩ := findUnit_spec hS.assign hu
        have hspec := Exec.propagate_spec hS.exec (hS.short_mem e he) hl hundef hfalse
        have hq' := WExec.queue_push_end (S := S) (S' := S.propagateShort e l) (.implied l e.1)
          rfl rfl
        .move (S.propagateShort e l)
          (hS.push hq hspec.1 (WExec.M_propagateShort S e l) hq' rfl rfl rfl hundef
            (fun hv => (hS.order hv).extend rfl rfl rfl fun _ hv =>
              WExec.M_propagateShort S e l ▸ List.mem_cons_of_mem _ hv) rfl rfl)
          (WExec.measure_push_lt hq (congrArg List.length hq') hspec.2) (Nat.le_succ _)
      | none =>
        have ⟨hS₀, hq₀, hnoconf₀, hm₀⟩ := hS.maybeSimplify hq hnoconf
        let S₀ := S.maybeSimplify
        have ⟨hS₁, hq₁, hnoconf₁, hm₁⟩ := hS₀.maybeReduce hq₀ hnoconf₀
        let S₁ := S₀.maybeReduce
        have hc₁ : S₁.stats.conflicts = S.stats.conflicts :=
          S₀.maybeReduce_conflicts.trans S.maybeSimplify_conflicts
        match hr : limit.any (· ≤ S₁.stats.conflicts) with
        | true => .restart S₁.restart (hS₁.restart hq₁) (by
            cases limit with
            | none => simp at hr
            | some n =>
              simp only [Option.any_some, decide_eq_true_eq] at hr
              exact ⟨n, rfl, hr, by
                change S₁.stats.conflicts < _
                omega⟩)
        | false =>
          let ord := S₁.order
          let S₂ : WExec φ := { S₁ with order := VarOrder.empty 0 }
          match hx : S₂.pickVarIn ord with
          | ⟨some x, H⟩ =>
            have hx' : S₁.pickVar = ⟨some x, H⟩ := hx
            have ⟨hxV, hundef⟩ := hS₁.pickVar_some hx'
            have hspec := Exec.decide_spec hS₁.exec hnoconf₁ hxV hundef (S₁.polarity x)
            have hq' := WExec.queue_push_end (S := S₁) (S' := S₂.decide x H)
              (.decision (x, S₁.polarity x)) rfl rfl
            .move (S₂.decide x H)
              (hS₁.push hq₁ hspec.1 (WExec.M_decide S₂ x H) hq' rfl rfl rfl hundef
                (hS₁.pickVar_order hx') rfl rfl)
              (hm₀ ▸ hm₁ ▸ WExec.measure_push_lt hq₁ (congrArg List.length hq') hspec.2)
              (hc₁ ▸ Nat.le_succ _)
          | ⟨none, _⟩ =>
            .done (.sat (Trail.assignment S₂.M)
              (hS₁.exec.run.eval_model hnoconf₁ (hS₁.pickVar_none hx)), S₂.stats)

/-- **The CDCL loop with watched literals**: up to `2 ^ d` moves, structurally on `d`. -/
@[expose] def loop (φ : CNF ℕ) (limit : Option ℕ) (c₀ : ℕ) :
    (d : ℕ) → (S : WExec φ) → S.Inv →
      S.stats.conflicts + S.measure < c₀ + restartBound φ → Run φ limit c₀ S d
  | 0, S, hS, hP => step φ limit c₀ S hS hP
  | d + 1, S, hS, hP =>
    match loop φ limit c₀ d S hS hP with
    | .done r => .done r
    | .restart S' h hr => .restart S' h hr
    | .next T hT hm hc =>
      match loop φ limit c₀ d T hT (by omega) with
      | .done r => .done r
      | .restart S' h hr => .restart S' h hr
      | .next U hU hm' hc' =>
        .next U hU ((Nat.pow_succ 2 d).symm ▸ (by omega : U.measure + 2 ^ d * 2 ≤ S.measure))
          (by omega)

/-- **Search with restarts**: runs of the loop, restarting after `o.restartBudget i` conflicts. -/
@[expose] def solveWith.search (φ : CNF ℕ) (o : Options) (D : ℕ) (hD : restartBound φ < 2 ^ D) :
    (i k : ℕ) → (S : WExec φ) → S.Inv →
    (∃ j, i ≤ j ∧ j ≤ i + k ∧ restartBound φ < o.restartBudget j) → Answer φ × Stats
  | i, k, S, hS, hk =>
    let limit := if o.restarts then some (S.stats.conflicts + o.restartBudget i) else none
    have hm := hS.measure_lt_restartBound
    match loop φ limit S.stats.conflicts D S hS (by omega) with
    | .done r => r
    | .next _ _ hm' _ => absurd hm' (by omega)
    | .restart S' h hr =>
      have hi : o.restartBudget i ≤ restartBound φ := by
        obtain ⟨n, hn, hn₁, hle⟩ := hr
        cases ho : o.restarts <;>
          simp only [limit, ho, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
            Option.some.injEq] at hn
        omega
      match k, hk with
      | 0, hk => absurd hk fun ⟨j, h₁, h₂, h₃⟩ =>
          Nat.not_lt.2 hi ((show j = i by omega) ▸ h₃)
      | k + 1, hk => solveWith.search φ o D hD (i + 1) k S' h (by
          obtain ⟨j, h₁, h₂, h₃⟩ := hk
          exact ⟨j, Nat.lt_of_le_of_ne h₁ (fun h => Nat.not_lt.2 hi (h ▸ h₃)), by omega, h₃⟩)

/-- **The CDCL solver with options**: returns a model or LRUP certificate with run statistics. -/
@[expose] def solveWith (o : Options) (φ : CNF ℕ) : DPLL.Result × Stats :=
  match solveWith.search φ o ((restartBound φ).log2 + 1) Nat.lt_log2_self 0
      (o.restartRuns (restartBound φ)) (WExec.init φ o) (WExec.init_inv φ o)
      ⟨_, Nat.zero_le _, by omega, o.lt_restartBudget _⟩ with
  | (.sat σ _, s) => (.sat σ, s)
  | (.unsat cert _, s) => (.unsat cert, s)

/-- **The CDCL solver**, with the default options. -/
@[expose] def solve (φ : CNF ℕ) : DPLL.Result := (solveWith {} φ).1

/-- **The models returned by the solver are models**, whatever the options. -/
theorem solveWith_sat {o : Options} {φ : CNF ℕ} {σ : ℕ → Bool} (h : (solveWith o φ).1 = .sat σ) :
    φ.eval σ = true := by
  unfold solveWith at h
  split at h <;> cases h
  assumption

/-- **The certificates returned by the solver are accepted by `CNF.checkLRUP`**. -/
theorem solveWith_unsat {o : Options} {φ : CNF ℕ}
    {cert : Array Std.Tactic.BVDecide.LRAT.IntAction} (h : (solveWith o φ).1 = .unsat cert) :
    φ.checkLRUP cert = true := by
  unfold solveWith at h
  split at h <;> cases h
  assumption

/-- **The solver decides satisfiability**, whatever the options. -/
theorem isSat_solveWith_iff (o : Options) (φ : CNF ℕ) :
    (solveWith o φ).1.isSat = true ↔ φ.Satisfiable :=
  DPLL.Result.isSat_iff (fun _ => solveWith_sat) (fun _ => solveWith_unsat)

/-- **The models returned by the solver are models.** -/
theorem solve_sat {φ : CNF ℕ} {σ : ℕ → Bool} (h : solve φ = .sat σ) : φ.eval σ = true :=
  solveWith_sat h

/-- **The certificates returned by the solver are accepted by `CNF.checkLRUP`.** -/
theorem solve_unsat {φ : CNF ℕ} {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : solve φ = .unsat cert) : φ.checkLRUP cert = true :=
  solveWith_unsat h

/-- **The solver decides satisfiability.** -/
theorem isSat_solve_iff (φ : CNF ℕ) : (solve φ).isSat = true ↔ φ.Satisfiable :=
  isSat_solveWith_iff {} φ

/-! ### Renaming the variables first -/

/-- **The CDCL solver on renamed variables, with options**. -/
@[expose] def solveCompactWith (o : Options) (φ : CNF ℕ) : DPLL.Result × Stats :=
  match solveWith o (φ.relabel φ.denseRenaming.toDense) with
  | (.sat σ, st) => (.sat (σ ∘ φ.denseRenaming.toDense), st)
  | (.unsat cert, st) => (.unsat (cert.map (relabelAction φ.denseRenaming.fromDense)), st)

/-- **The CDCL solver on renamed variables**, with the default options. -/
@[expose] def solveCompact (φ : CNF ℕ) : DPLL.Result := (solveCompactWith {} φ).1

/-- **The models returned on renamed variables are models.** -/
theorem solveCompactWith_sat {o : Options} {φ : CNF ℕ} {σ : ℕ → Bool}
    (h : (solveCompactWith o φ).1 = .sat σ) : φ.eval σ = true := by
  unfold solveCompactWith at h
  split at h <;> cases h
  rename_i hs
  simpa using solveWith_sat (congrArg Prod.fst hs)

/-- **The certificates returned on renamed variables are accepted by `CNF.checkLRUP`.** -/
theorem solveCompactWith_unsat {o : Options} {φ : CNF ℕ}
    {cert : Array Std.Tactic.BVDecide.LRAT.IntAction} (h : (solveCompactWith o φ).1 = .unsat cert) :
    φ.checkLRUP cert = true := by
  unfold solveCompactWith at h
  split at h <;> cases h
  rename_i hs
  have hcert := solveWith_unsat (congrArg Prod.fst hs)
  rwa [← CNF.checkLRUP_relabel (DenseRenaming.fromDense_injective φ),
    DenseRenaming.relabel_relabel] at hcert

/-- **The solver on renamed variables decides satisfiability**, whatever the options. -/
theorem isSat_solveCompactWith_iff (o : Options) (φ : CNF ℕ) :
    (solveCompactWith o φ).1.isSat = true ↔ φ.Satisfiable :=
  DPLL.Result.isSat_iff (fun _ => solveCompactWith_sat) (fun _ => solveCompactWith_unsat)

theorem solveCompact_sat {φ : CNF ℕ} {σ : ℕ → Bool} (h : solveCompact φ = .sat σ) :
    φ.eval σ = true :=
  solveCompactWith_sat h

theorem solveCompact_unsat {φ : CNF ℕ} {cert : Array Std.Tactic.BVDecide.LRAT.IntAction}
    (h : solveCompact φ = .unsat cert) : φ.checkLRUP cert = true :=
  solveCompactWith_unsat h

theorem isSat_solveCompact_iff (φ : CNF ℕ) : (solveCompact φ).isSat = true ↔ φ.Satisfiable :=
  isSat_solveCompactWith_iff {} φ

end Cslib.Algorithms.Lean.CDCL
