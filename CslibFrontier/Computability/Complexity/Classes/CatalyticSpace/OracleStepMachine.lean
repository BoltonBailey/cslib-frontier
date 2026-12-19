/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Loop
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases

/-!
# Native `MultiTapeMachine` compiler for `CatalyticOracleStepMachine`

Compiles any `CatalyticOracleStepMachine σ` whose macro-step transition runs in linear space
(`ComputableInSpaceWithOutput`) into a single finite-state `(K + 1)`-tape deterministic oracle
machine `MultiTapeMachine (K + 1) Bool State Unit Id`, preserving clean space `O(L + 1)`,
binary catalytic tape integrity, query-length bounds, fixed oracle answer head `answerPos = 0`,
oracle query count, halting, catalyst restoration, and output.

## Main results

- `Cslib.Complexity.CatalyticStep.CatalyticOracleStepMachine.mem_CSPACEWithPromiseOracle`
- `Cslib.Complexity.CatalyticStep.CatalyticOracleStepMachine.mem_CSPACEWithSinglePromiseOracleQuery`
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine

/-! ### Compositional catalytic oracle runs (`OracleCatRuns`) -/

/-- Oracle-machine configuration built from clean words `ws`, catalytic tape `(catTape, catPos)`,
output `out`, query buffer `qBuf`, and answer tape `ans` (answer head at `0`). -/
private def oracleCatCfg {k : ℕ} {State : Type} (w : List Bool) (q : Option State)
    (inPos : Fin (w.length + 2)) (ws : Fin k → List Bool)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (out qBuf ans : List Bool) :
    MultiTapeMachine.Config (k + 1) Bool State Unit w where
  tapes := catCfg w q inPos ws catTape catPos out
  channels := fun _ => ⟨qBuf, ans, 0⟩

/-- Replace the control state of a `MultiTapeMachine.Config`. -/
private def cfgWithState {k : ℕ} {S₀ S₁ : Type} {w : List Bool}
    (c : MultiTapeMachine.Config (k + 1) Bool S₀ Unit w) (q : Option S₁) :
    MultiTapeMachine.Config (k + 1) Bool S₁ Unit w :=
  { c with tapes := c.tapes.withState q }

/-- Step-by-step safety invariant for a catalytic oracle machine: `CatSafe s cb` on the ordinary
tapes, query buffer length at most `qLen`, and answer head at `0`. -/
private def OracleCatSafe {k : ℕ} {State : Type} {w : List Bool} (s cb qLen : ℕ)
    (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w) : Prop :=
  CatSafe s cb cfg.tapes ∧
    (cfg.channels ()).queryBuffer.length ≤ qLen ∧
    (cfg.channels ()).answerPos = 0

/-- An `oracleCatCfg` satisfies `OracleCatSafe` whenever the catalytic tape is binary and the
query buffer respects `qLen`. -/
private theorem oracleCatSafe_oracleCatCfg {k : ℕ} {State : Type} {w : List Bool}
    {s cb qLen : ℕ} {q : Option State} {inPos : Fin (w.length + 2)} {ws : Fin k → List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out qBuf ans : List Bool}
    (hbin : IsBinaryCatalytic cb catTape catPos) (hq : qBuf.length ≤ qLen) :
    OracleCatSafe s cb qLen (oracleCatCfg w q inPos ws catTape catPos out qBuf ans) :=
  ⟨catSafe_catCfg hbin, hq, rfl⟩

/-- Compositional catalytic oracle run: started at `cfgWithState c (some tm.initial)`, `tm`
halts by step `t` at `cfgWithState c' none`, preserving `OracleCatSafe` at every step `r ≤ t`
and making at most `dq` oracle queries. -/
private structure OracleCatRuns {k : ℕ} {State : Type}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {w : List Bool} (s cb qLen : ℕ)
    (c c' : MultiTapeMachine.Config (k + 1) Bool Unit Unit w) (t dq : ℕ) : Prop where
  /-- Configuration reached at step `t`. -/
  run_eq : (stepWithOracle tm oracle)^[t] (cfgWithState c (some tm.initial)) = cfgWithState c' none
  /-- Safety at every step `r ≤ t`. -/
  safe : ∀ r ≤ t, OracleCatSafe s cb qLen
    ((stepWithOracle tm oracle)^[r] (cfgWithState c (some tm.initial)))
  /-- Upper bound on oracle queries made during the first `t` steps. -/
  qcount : oracleQueryCount tm oracle t (cfgWithState c (some tm.initial)) ≤ dq

/-- Safety holds at every step `r : ℕ`, including after halting. -/
private theorem OracleCatRuns.safe_all {k : ℕ} {State : Type}
    {tm : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t dq : ℕ}
    {c c' : MultiTapeMachine.Config (k + 1) Bool Unit Unit w}
    (h : OracleCatRuns tm oracle s cb qLen c c' t dq) (r : ℕ) :
    OracleCatSafe s cb qLen
      ((stepWithOracle tm oracle)^[r] (cfgWithState c (some tm.initial))) := by
  by_cases hr : r ≤ t
  · exact h.safe r hr
  · have hhalt : ((stepWithOracle tm oracle)^[t]
        (cfgWithState c (some tm.initial))).tapes.state = none := by
      rw [h.run_eq]
      rfl
    have heq : (stepWithOracle tm oracle)^[r] (cfgWithState c (some tm.initial)) =
        (stepWithOracle tm oracle)^[t] (cfgWithState c (some tm.initial)) := by
      rw [show r = (r - t) + t by omega, Function.iterate_add_apply]
      exact stepWithOracle_iterate_of_halt tm oracle hhalt (r - t)
    rw [heq]
    exact h.safe t le_rfl

private theorem stepWithOracle_ofDeterministic {k : ℕ} {State : Type} {w : List Bool}
    (tm : MultiTapeTM (k + 1) Bool State) (oracle : List Bool → Bool) (r : ℕ)
    (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w) :
    (stepWithOracle (MultiTapeMachine.ofDeterministic tm) oracle)^[r] cfg =
      { cfg with tapes := tm.runFrom cfg.tapes r } := by
  rw [stepWithOracle_iterate_eq_interpret_runConfigFrom,
    MultiTapeMachine.runConfigFrom_ofDeterministic
      (spec := fun _ : Unit × List Bool => List Bool),
    OracleComp.interpret_pure]
  rfl

/-- Lift any deterministic `CatRuns` to an `OracleCatRuns` with `0` queries and unchanged
channels. -/
private theorem OracleCatRuns.of_catRuns {k : ℕ} {State : Type}
    {tm : MultiTapeTM (k + 1) Bool State} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t : ℕ} {c c' : Cfg (k + 1) Bool Unit w}
    {ch : Unit → MultiTapeMachine.Channel Bool}
    (h : CatRuns tm s cb c c' t)
    (hq : (ch ()).queryBuffer.length ≤ qLen) (hap : (ch ()).answerPos = 0) :
    OracleCatRuns (MultiTapeMachine.ofDeterministic tm) oracle s cb qLen
      ⟨c, ch⟩ ⟨c', ch⟩ t 0 where
  run_eq := by
    rw [stepWithOracle_ofDeterministic]
    exact MultiTapeMachine.Config.ext h.run_eq rfl
  safe r hr := by
    rw [stepWithOracle_ofDeterministic]
    exact ⟨h.safe r hr, hq, hap⟩
  qcount := by
    simp [oracleQueryCount, MultiTapeMachine.runConfigFrom_ofDeterministic]

private theorem oracleQueryCount_add {k : ℕ} {State : Type} {w : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    (t₁ t₂ : ℕ) (cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w) :
    oracleQueryCount tm oracle (t₁ + t₂) cfg =
      oracleQueryCount tm oracle t₁ cfg +
        oracleQueryCount tm oracle t₂ ((stepWithOracle tm oracle)^[t₁] cfg) := by
  simp only [oracleQueryCount, MultiTapeMachine.runConfigFrom_add, OracleComp.queriesWith_bind,
    List.length_append, stepWithOracle_iterate_eq_interpret_runConfigFrom]

private theorem oracleQueryCount_of_halt {k : ℕ} {State : Type} {w : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w} (h : cfg.tapes.state = none)
    (t : ℕ) : oracleQueryCount tm oracle t cfg = 0 := by
  cases t with
  | zero => simp [oracleQueryCount, runConfigFrom]
  | succ t => simp [oracleQueryCount, runConfigFrom, h]

private theorem oracleCatRuns_exists_first_halt {k : ℕ} {State : Type}
    {tm : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w} {t : ℕ}
    (hh : ((stepWithOracle tm oracle)^[t] cfg).tapes.state = none) :
    ∃ u ≤ t, ((stepWithOracle tm oracle)^[u] cfg).tapes.state = none ∧
      ∀ r < u, ((stepWithOracle tm oracle)^[r] cfg).tapes.state ≠ none := by
  classical
  have hex : ∃ n, ((stepWithOracle tm oracle)^[n] cfg).tapes.state = none := ⟨t, hh⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hh, Nat.find_spec hex, fun r hr => Nat.find_min hex hr⟩

private def handOverCfg {k : ℕ} {S₀ S₁ : Type} {w : List Bool} (next : S₁)
    (c : MultiTapeMachine.Config (k + 1) Bool S₀ Unit w) :
    MultiTapeMachine.Config (k + 1) Bool (S₀ ⊕ S₁) Unit w :=
  { c with tapes := c.tapes.mapState (handOver next) }

private theorem stepWithOracle_leftAction_iterate {k : ℕ} {S₀ S₁ : Type} {w : List Bool}
    (tm₀ : MultiTapeMachine (k + 1) Bool S₀ Unit Id)
    (mach : MultiTapeMachine (k + 1) Bool (S₀ ⊕ S₁) Unit Id) (next : S₁)
    (htr : ∀ q sym wk ans,
      mach.tr (.inl q) sym wk ans = Sequential.leftAction next (tm₀.tr q sym wk ans))
    (oracle : List Bool → Bool) (cfg : MultiTapeMachine.Config (k + 1) Bool S₀ Unit w)
    (n : ℕ) (hlive : ∀ r < n, ((stepWithOracle tm₀ oracle)^[r] cfg).tapes.state ≠ none) :
    (stepWithOracle mach oracle)^[n] (handOverCfg next cfg) =
        handOverCfg next ((stepWithOracle tm₀ oracle)^[n] cfg) ∧
      oracleQueryCount mach oracle n (handOverCfg next cfg) =
        oracleQueryCount tm₀ oracle n cfg := by
  induction n generalizing cfg with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h0 : cfg.tapes.state ≠ none := hlive 0 (Nat.succ_pos _)
    have h1 : (stepWithOracle mach oracle) (handOverCfg next cfg) =
          handOverCfg next (stepWithOracle tm₀ oracle cfg) ∧
        oracleQueryCount mach oracle 1 (handOverCfg next cfg) =
          oracleQueryCount tm₀ oracle 1 cfg := by
      have hrun := Sequential.runConfigFrom_one_of_leftAction
        (spec := fun _ : Unit × List Bool => List Bool) tm₀ pure
        (fun _ _ => rfl) (fun op x => OracleComp.query (op, x)) mach next htr cfg h0
      refine ⟨?_, ?_⟩
      · dsimp only [handOverCfg]
        rw [← Function.iterate_one (stepWithOracle mach oracle),
          ← Function.iterate_one (stepWithOracle tm₀ oracle),
          stepWithOracle_iterate_eq_interpret_runConfigFrom,
          stepWithOracle_iterate_eq_interpret_runConfigFrom, hrun, OracleComp.interpret_map]
        rfl
      · dsimp only [handOverCfg, oracleQueryCount]
        rw [hrun, OracleComp.queriesWith_map]
    obtain ⟨hrest, hqrest⟩ := ih (stepWithOracle tm₀ oracle cfg) fun r hr => by
      simpa only [← Function.iterate_succ_apply] using hlive (r + 1) (Nat.succ_lt_succ hr)
    refine ⟨by rw [Function.iterate_succ_apply, h1.1, hrest, ← Function.iterate_succ_apply], ?_⟩
    rw [show n + 1 = 1 + n by omega, oracleQueryCount_add, oracleQueryCount_add, h1.2,
      Function.iterate_one, Function.iterate_one, h1.1, hqrest]

/-- Sequential composition of two `OracleCatRuns` via `MultiTapeMachine.seq`. -/
private theorem OracleCatRuns.seq {k : ℕ} {S₀ S₁ : Type}
    {tm₀ : MultiTapeMachine (k + 1) Bool S₀ Unit Id}
    {tm₁ : MultiTapeMachine (k + 1) Bool S₁ Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t₀ t₁ dq₀ dq₁ : ℕ}
    {c₀ c₁ c₂ : MultiTapeMachine.Config (k + 1) Bool Unit Unit w}
    (h₀ : OracleCatRuns tm₀ oracle s cb qLen c₀ c₁ t₀ dq₀)
    (h₁ : OracleCatRuns tm₁ oracle s cb qLen c₁ c₂ t₁ dq₁) :
    OracleCatRuns (tm₀.seq tm₁) oracle s cb qLen c₀ c₂ (t₀ + t₁) (dq₀ + dq₁) := by
  let cfg₀ := cfgWithState c₀ (some tm₀.initial)
  have hstart : cfgWithState c₀ (some (tm₀.seq tm₁).initial) = handOverCfg tm₁.initial cfg₀ := rfl
  obtain ⟨u, hu, huhalt, hulive⟩ := oracleCatRuns_exists_first_halt
    (show ((stepWithOracle tm₀ oracle)^[t₀] cfg₀).tapes.state = none by rw [h₀.run_eq]; rfl)
  obtain ⟨hpre, hqpre⟩ := stepWithOracle_leftAction_iterate tm₀ (tm₀.seq tm₁) tm₁.initial
    (fun _ _ _ _ => rfl) oracle cfg₀ u hulive
  have huEq : (stepWithOracle tm₀ oracle)^[u] cfg₀ = cfgWithState c₁ none := by
    have hfix := stepWithOracle_iterate_of_halt tm₀ oracle huhalt (t₀ - u)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hu] at hfix
    exact hfix.symm.trans h₀.run_eq
  have hhand : handOverCfg tm₁.initial ((stepWithOracle tm₀ oracle)^[u] cfg₀) =
      Sequential.right (cfgWithState c₁ (some tm₁.initial)) := by
    rw [huEq]
    rfl
  have hright (m : ℕ) : (stepWithOracle (tm₀.seq tm₁) oracle)^[m]
      (Sequential.right (cfgWithState c₁ (some tm₁.initial))) =
      Sequential.right ((stepWithOracle tm₁ oracle)^[m] (cfgWithState c₁ (some tm₁.initial))) ∧
      oracleQueryCount (tm₀.seq tm₁) oracle m
        (Sequential.right (cfgWithState c₁ (some tm₁.initial))) =
      oracleQueryCount tm₁ oracle m (cfgWithState c₁ (some tm₁.initial)) := by
    have hr := Sequential.runConfigFrom_right (spec := fun _ : Unit × List Bool => List Bool)
      tm₀ tm₁ pure (fun _ _ => rfl) (fun op x => OracleComp.query (op, x)) m
      (cfgWithState c₁ (some tm₁.initial))
    refine ⟨?_, ?_⟩
    · rw [stepWithOracle_iterate_eq_interpret_runConfigFrom,
        stepWithOracle_iterate_eq_interpret_runConfigFrom, hr, OracleComp.interpret_map]
      rfl
    · simp only [oracleQueryCount, hr, OracleComp.queriesWith_map]
  refine ⟨?_, fun r _ => ?_, ?_⟩
  · rw [hstart, show t₀ + t₁ = (t₀ - u + t₁) + u by omega, Function.iterate_add_apply, hpre,
      hhand, (hright _).1, show t₀ - u + t₁ = (t₀ - u) + t₁ by omega, Function.iterate_add_apply,
      h₁.run_eq, stepWithOracle_iterate_of_halt tm₁ oracle rfl (t₀ - u)]
    rfl
  · rw [hstart]
    by_cases hru : r ≤ u
    · obtain ⟨hstep, _⟩ := stepWithOracle_leftAction_iterate tm₀ (tm₀.seq tm₁) tm₁.initial
        (fun _ _ _ _ => rfl) oracle cfg₀ r (fun j hj => hulive j (lt_of_lt_of_le hj hru))
      rw [hstep]
      exact h₀.safe_all r
    · rw [show r = (r - u) + u by omega, Function.iterate_add_apply, hpre, hhand, (hright _).1]
      exact h₁.safe_all (r - u)
  · have hq0 : oracleQueryCount tm₁ oracle (t₀ - u) (cfgWithState c₂ none) = 0 :=
      oracleQueryCount_of_halt tm₁ oracle rfl (t₀ - u)
    rw [hstart, show t₀ + t₁ = u + (t₀ - u + t₁) by omega, oracleQueryCount_add, hqpre, hpre,
      hhand, (hright _).2, show t₀ - u + t₁ = t₁ + (t₀ - u) by omega, oracleQueryCount_add,
      h₁.run_eq, hq0, Nat.add_zero]
    have hqu : oracleQueryCount tm₀ oracle u cfg₀ ≤ oracleQueryCount tm₀ oracle t₀ cfg₀ := by
      rw [show t₀ = u + (t₀ - u) by omega, oracleQueryCount_add]
      omega
    exact Nat.add_le_add (hqu.trans h₀.qcount) h₁.qcount

/-- Loop combinator for `OracleCatRuns` using `RepeatUntilBlank.startAtCheck`. -/
private theorem OracleCatRuns.whileLoop {k : ℕ} {State : Type}
    {body : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen : ℕ} (flagT : Fin (k + 1))
    (cfg : ℕ → MultiTapeMachine.Config (k + 1) Bool Unit Unit w) (T B : ℕ) (tB dqB : ℕ → ℕ)
    (hround : ∀ i < T, ((cfg i).tapes.workTapeSymbols flagT).isSome = true ∧
      OracleCatRuns body oracle s cb qLen (cfg i) (cfg (i + 1)) (tB i) (dqB i) ∧ tB i ≤ B)
    (hend : ((cfg T).tapes.workTapeSymbols flagT).isSome = false)
    (hsafeT : OracleCatSafe s cb qLen (cfg T)) :
    ∃ Ttot ≤ T * (B + 1) + 1,
      OracleCatRuns (RepeatUntilBlank.startAtCheck flagT body) oracle s cb qLen
        (cfg 0) (cfg T) Ttot (∑ i ∈ Finset.range T, dqB i) := by
  let loop := RepeatUntilBlank.startAtCheck flagT body
  have hcheck (c : MultiTapeMachine.Config (k + 1) Bool Unit Unit w) :
      stepWithOracle loop oracle (cfgWithState c (some (.inr ()))) =
        cfgWithState c ((c.tapes.workTapeSymbols flagT).map fun _ => .inl body.initial) ∧
      oracleQueryCount loop oracle 1 (cfgWithState c (some (.inr ()))) = 0 := by
    refine ⟨?_, ?_⟩
    · dsimp only [stepWithOracle, cfgWithState, Cfg.withState, loop, RepeatUntilBlank.startAtCheck,
        MultiTapeMachine.repeatUntilBlank, RepeatUntilBlank.checkAction, pure]
      rw [Config.step_idle]
      rfl
    · dsimp only [oracleQueryCount, runConfigFrom, cfgWithState, Cfg.withState, loop,
        RepeatUntilBlank.startAtCheck, MultiTapeMachine.repeatUntilBlank,
        RepeatUntilBlank.checkAction, pure]
      simp
  have hrec : ∀ n ≤ T, ∃ τ ≤ n * (B + 1),
      (stepWithOracle loop oracle)^[τ] (cfgWithState (cfg 0) (some (.inr ()))) =
        cfgWithState (cfg n) (some (.inr ())) ∧
      (∀ r ≤ τ, OracleCatSafe s cb qLen
        ((stepWithOracle loop oracle)^[r] (cfgWithState (cfg 0) (some (.inr ()))))) ∧
      oracleQueryCount loop oracle τ (cfgWithState (cfg 0) (some (.inr ()))) ≤
        ∑ i ∈ Finset.range n, dqB i := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨0, Nat.zero_le _, rfl, fun r hr => ?_, by simp [oracleQueryCount, runConfigFrom]⟩
      obtain rfl : r = 0 := by omega
      rcases Nat.eq_zero_or_pos T with rfl | hTpos
      · exact hsafeT
      · exact (hround 0 hTpos).2.1.safe 0 (Nat.zero_le _)
    | succ n ih =>
      obtain ⟨τ, hτle, hτ, hsafe_pre, hq_pre⟩ := ih (by omega)
      obtain ⟨hflag, hbody, htBle⟩ := hround n (by omega)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hflag
      obtain ⟨u, hu, huhalt, hulive⟩ := oracleCatRuns_exists_first_halt
        (show ((stepWithOracle body oracle)^[tB n]
          (cfgWithState (cfg n) (some body.initial))).tapes.state = none by rw [hbody.run_eq]; rfl)
      obtain ⟨hpre, hqpre⟩ := stepWithOracle_leftAction_iterate body loop ()
        (fun _ _ _ _ => rfl) oracle (cfgWithState (cfg n) (some body.initial)) u hulive
      have hstep0 : stepWithOracle loop oracle (cfgWithState (cfg n) (some (.inr ()))) =
          handOverCfg () (cfgWithState (cfg n) (some body.initial)) := by
        rw [(hcheck (cfg n)).1, hb]
        rfl
      have huEq : (stepWithOracle body oracle)^[u] (cfgWithState (cfg n) (some body.initial)) =
          cfgWithState (cfg (n + 1)) none := by
        have hfix := stepWithOracle_iterate_of_halt body oracle huhalt (tB n - u)
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hu] at hfix
        exact hfix.symm.trans hbody.run_eq
      refine ⟨τ + (1 + u), by nlinarith, ?_, fun r hr => ?_, ?_⟩
      · rw [Nat.add_comm τ, Function.iterate_add_apply, hτ, Nat.add_comm 1 u,
          Function.iterate_add_apply, Function.iterate_one, hstep0, hpre, huEq]
        rfl
      · by_cases h1 : r ≤ τ
        · exact hsafe_pre r h1
        · obtain ⟨m, hm⟩ : ∃ m, r = (m + 1) + τ := ⟨r - τ - 1, by omega⟩
          rw [hm, Function.iterate_add_apply, hτ, Function.iterate_add_apply, Function.iterate_one,
            hstep0]
          obtain ⟨hstepM, _⟩ := stepWithOracle_leftAction_iterate body loop ()
            (fun _ _ _ _ => rfl) oracle (cfgWithState (cfg n) (some body.initial)) m
            (fun j hj => hulive j (by omega))
          rw [hstepM]
          exact hbody.safe_all m
      · rw [oracleQueryCount_add, hτ, oracleQueryCount_add, (hcheck (cfg n)).2, Nat.zero_add,
          Function.iterate_one, hstep0, hqpre, Finset.sum_range_succ]
        have hqu : oracleQueryCount body oracle u (cfgWithState (cfg n) (some body.initial)) ≤
            dqB n := by
          refine le_trans ?_ hbody.qcount
          rw [show tB n = u + (tB n - u) by omega, oracleQueryCount_add]
          omega
        omega
  obtain ⟨τ, hτle, hτ, hsafe, hq⟩ := hrec T le_rfl
  have hnone : (cfg T).tapes.workTapeSymbols flagT = none :=
    Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hend)
  refine ⟨τ + 1, by omega, ?_, fun r hr => ?_, ?_⟩
  · change (stepWithOracle loop oracle)^[τ + 1] (cfgWithState (cfg 0) (some (.inr ()))) = _
    rw [Nat.add_comm τ 1, Function.iterate_add_apply, hτ, Function.iterate_one, (hcheck (cfg T)).1,
      hnone]
    rfl
  · by_cases h1 : r ≤ τ
    · exact hsafe r h1
    · obtain rfl : r = τ + 1 := by omega
      change OracleCatSafe s cb qLen
        ((stepWithOracle loop oracle)^[τ + 1] (cfgWithState (cfg 0) (some (.inr ()))))
      rw [Nat.add_comm τ 1, Function.iterate_add_apply, hτ, Function.iterate_one,
        (hcheck (cfg T)).1, hnone]
      exact hsafeT
  · change oracleQueryCount loop oracle (τ + 1) (cfgWithState (cfg 0) (some (.inr ()))) ≤ _
    rw [oracleQueryCount_add, hτ, (hcheck (cfg T)).2, Nat.add_zero]
    exact hq

/-! ### Header-stripping transducer and oracle hardware primitives -/

/-- 8-state transducer dropping the uniform 7-bit oracle action header and prepending 6 slot zeros
(and emitting `[]` on 3-bit `.halt`). -/
private def drop7Slot6T : Transducer Bool (Fin 8) where
  q₀ := 0
  step q b := match q.val with
    | 0 => (1, [])
    | 1 => (2, [])
    | 2 => (3, [])
    | 3 => (4, [])
    | 4 => (5, [false, false])
    | 5 => (6, [false, false])
    | 6 => (7, [false, false])
    | _ => (7, [b])
  final _ := []
  length_step_le q b := by fin_cases q <;> simp
  length_final_le _ := by simp

private theorem drop7Slot6T_run_seven (s : List Bool) : drop7Slot6T.run 7 s = s := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [Transducer.run_cons]
    exact congrArg (List.cons b) ih

private theorem drop7Slot6T_run_header (b0 b1 b2 b3 b4 b5 b6 : Bool) (s : List Bool) :
    drop7Slot6T.run 0 ([b0, b1, b2, b3, b4, b5, b6] ++ s) =
      [false, false, false, false, false, false] ++ s := by
  have h0 : drop7Slot6T.step 0 b0 = (1, []) := rfl
  have h1 : drop7Slot6T.step 1 b1 = (2, []) := rfl
  have h2 : drop7Slot6T.step 2 b2 = (3, []) := rfl
  have h3 : drop7Slot6T.step 3 b3 = (4, []) := rfl
  have h4 : drop7Slot6T.step 4 b4 = (5, [false, false]) := rfl
  have h5 : drop7Slot6T.step 5 b5 = (6, [false, false]) := rfl
  have h6 : drop7Slot6T.step 6 b6 = (7, [false, false]) := rfl
  simp only [List.cons_append, List.nil_append, Transducer.run_cons, h0, h1, h2, h3, h4, h5, h6,
    drop7Slot6T_run_seven]

private theorem drop7Slot6T_run_halt (b0 b1 b2 : Bool) :
    drop7Slot6T.run 0 [b0, b1, b2] = [] := by
  simp [drop7Slot6T, Transducer.run_cons]

/-- Multi-tape wrapper running `drop7Slot6T` from `outT` to `inT` using `scratchT`. -/
private noncomputable def drop7Slot6TM {K : ℕ} (inT outT scratchT : Fin K)
    (hio : inT ≠ outT) (his : inT ≠ scratchT) (hos : outT ≠ scratchT) :=
  ((drop7Slot6T.toTM.seq (rewindInput Bool)).onWords true).extendTapes
    (threeTapes inT outT scratchT hio his hos)

/-- Specification of `drop7Slot6TM`: strips the 7-bit oracle action header from `outT` onto `inT`
with 6 leading slot zeros (or `[]` on 3-bit `.halt`). -/
private theorem transformsTapes_drop7Slot6 {K : ℕ} (inT outT scratchT : Fin K)
    (hio : inT ≠ outT) (his : inT ≠ scratchT) (hos : outT ≠ scratchT) (v : List Bool) :
    TransformsTapes (drop7Slot6TM inT outT scratchT hio his hos)
      (fun _ ws => ws outT = v ∧ ws inT = [] ∧ ws scratchT = [])
      (fun _ ws ws' em => ws' = Function.update ws inT (drop7Slot6T.run 0 v) ∧ em = [])
      (4 * v.length + 8 + (drop7Slot6T.run 0 v).length + 6)
      (2 * v.length + 2 * (drop7Slot6T.run 0 v).length + K + 18) := by
  let e := threeTapes inT outT scratchT hio his hos
  have hq0 : drop7Slot6T.q₀ = 0 := rfl
  refine (((drop7Slot6T.computesTidily v).onWords true).extendTapes e).imp
    (fun _ ws ⟨h1, h0, h2⟩ => ?_)
    (fun _ ws ws' _ ⟨h1, h0, h2⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨?_, he⟩) le_rfl
    (by
      have hcard := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin] at hcard
      rw [hq0]
      omega)
  · funext j
    fin_cases j <;> simp [e, threeTapes, h0, h1, h2]
  · funext l
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      have := congrFun hv j
      fin_cases j <;> simpa [e, threeTapes, hq0, h1, h2, hio.symm, his.symm] using this
    · have hne0 : l ≠ inT := fun h => hl ⟨0, h.symm⟩
      rw [hx l hl, Function.update_of_ne hne0]

/-- Straight-line oracle-step chain helper for `peekInCatAns` and `applyOracleAction`. -/
private structure OracleCatSteps {k : ℕ} {State : Type}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {w : List Bool} (s cb qLen : ℕ)
    (c c' : MultiTapeMachine.Config (k + 1) Bool State Unit w) (t dq : ℕ) : Prop where
  run_eq : (stepWithOracle tm oracle)^[t] c = c'
  safe : ∀ r ≤ t, OracleCatSafe s cb qLen ((stepWithOracle tm oracle)^[r] c)
  qcount : oracleQueryCount tm oracle t c ≤ dq

private theorem OracleCatSteps.refl {k : ℕ} {State : Type}
    {tm : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen : ℕ}
    {c : MultiTapeMachine.Config (k + 1) Bool State Unit w} (hs : OracleCatSafe s cb qLen c) :
    OracleCatSteps tm oracle s cb qLen c c 0 0 where
  run_eq := rfl
  safe r hr := by
    obtain rfl := Nat.eq_zero_of_le_zero hr
    exact hs
  qcount := by simp [oracleQueryCount, runConfigFrom]

private theorem OracleCatSteps.step {k : ℕ} {State : Type}
    {tm : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t dq dq1 : ℕ}
    {c₀ c₁ c₂ : MultiTapeMachine.Config (k + 1) Bool State Unit w}
    (hstep : stepWithOracle tm oracle c₀ = c₁)
    (hq1 : oracleQueryCount tm oracle 1 c₀ ≤ dq1)
    (hs : OracleCatSafe s cb qLen c₀)
    (hrest : OracleCatSteps tm oracle s cb qLen c₁ c₂ t dq) :
    OracleCatSteps tm oracle s cb qLen c₀ c₂ (t + 1) (dq1 + dq) where
  run_eq := by
    rw [Function.iterate_succ_apply, hstep]
    exact hrest.run_eq
  safe r hr := by
    cases r with
    | zero => exact hs
    | succ r =>
      rw [Function.iterate_succ_apply, hstep]
      exact hrest.safe r (by omega)
  qcount := by
    rw [show t + 1 = 1 + t by omega, oracleQueryCount_add, Function.iterate_one, hstep]
    exact Nat.add_le_add hq1 hrest.qcount

private theorem OracleCatSteps.toRuns {k : ℕ} {State : Type}
    {tm : MultiTapeMachine (k + 1) Bool State Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t dq : ℕ}
    {c c' : MultiTapeMachine.Config (k + 1) Bool Unit Unit w}
    {c₀ c₁ : MultiTapeMachine.Config (k + 1) Bool State Unit w}
    (hstart : cfgWithState c (some tm.initial) = c₀) (hend : c₁ = cfgWithState c' none)
    (h : OracleCatSteps tm oracle s cb qLen c₀ c₁ t dq) :
    OracleCatRuns tm oracle s cb qLen c c' t dq where
  run_eq := by rw [hstart, h.run_eq, hend]
  safe r hr := by
    rw [hstart]
    exact h.safe r hr
  qcount := by
    rw [hstart]
    exact h.qcount

private theorem update6_tapeOfList (b0 b1 b2 b3 b4 b5 : Bool) (l : List Bool)
    (_hl : l = [] ∨ 6 ≤ l.length) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (tapeOfList l) 0 (some b0)) 1 (some b1))
      2 (some b2)) 3 (some b3)) 4 (some b4)) 5 (some b5) =
      tapeOfList ([b0, b1, b2, b3, b4, b5] ++ l.drop 6) := by
  funext z
  match z with
  | Int.ofNat 0 | Int.ofNat 1 | Int.ofNat 2 | Int.ofNat 3 | Int.ofNat 4 | Int.ofNat 5
  | Int.negSucc _ => simp [tapeOfList]
  | Int.ofNat (n + 6) =>
    rw [Int.ofNat_eq_natCast]
    update_simp
    simp only [tapeOfList]
    rw [List.getElem?_append_right (by simp), List.getElem?_drop]
    simp [Nat.add_comm]

/-- Finite control states for `peekInCatAns`: writes the 6-bit `(inSym, catSym, ansSym)` header
onto cells `0..5` of clean tape `inT` and rewinds back to cell `0` (10 steps total). -/
private inductive PeekOracleState : Type where
  /-- Initial read state. -/
  | s0
  /-- Write header bit 1 and carry remaining bits. -/
  | w1 (b1 b2 b3 b4 b5 : Bool)
  /-- Write header bit 2 and carry remaining bits. -/
  | w2 (b2 b3 b4 b5 : Bool)
  /-- Write header bit 3 and carry remaining bits. -/
  | w3 (b3 b4 b5 : Bool)
  /-- Write header bit 4 and carry remaining bits. -/
  | w4 (b4 b5 : Bool)
  /-- Write header bit 5 and start rewinding. -/
  | w5 (b5 : Bool)
  /-- Rewind from cell 4. -/
  | r4
  /-- Rewind from cell 3. -/
  | r3
  /-- Rewind from cell 2. -/
  | r2
  /-- Rewind from cell 1 and halt at cell 0. -/
  | r1

private instance : Finite PeekOracleState := by
  let e : PeekOracleState → Fin 10 × Bool × Bool × Bool × Bool × Bool := fun
    | .s0 => (0, false, false, false, false, false)
    | .w1 a b c d e => (1, a, b, c, d, e)
    | .w2 b c d e => (2, b, c, d, e, false)
    | .w3 c d e => (3, c, d, e, false, false)
    | .w4 d e => (4, d, e, false, false, false)
    | .w5 e => (5, e, false, false, false, false)
    | .r4 => (6, false, false, false, false, false)
    | .r3 => (7, false, false, false, false, false)
    | .r2 => (8, false, false, false, false, false)
    | .r1 => (9, false, false, false, false, false)
  let d : Fin 10 × Bool × Bool × Bool × Bool × Bool → PeekOracleState :=
    fun (k, a, b, c, dd, ee) => match k.val with
      | 0 => .s0 | 1 => .w1 a b c dd ee | 2 => .w2 a b c dd | 3 => .w3 a b c
      | 4 => .w4 a b | 5 => .w5 a | 6 => .r4 | 7 => .r3 | 8 => .r2 | _ => .r1
  exact Finite.of_injective e (Function.LeftInverse.injective (g := d) fun x => by cases x <;> rfl)

/-- Peek `(inSym, catSym, ansSym)` and write `oracleHeaderBits` to cells `0..5` of `inT`,
rewinding `inT` back to cell `0` in 10 steps (`5 ≤ s`). -/
private noncomputable def peekInCatAns {K : ℕ} (inT : Fin K) :
    MultiTapeMachine (K + 1) Bool PeekOracleState Unit Id where
  initial := .s0
  tr q inSym work ans :=
    let tC : Fin (K + 1) := inT.castSucc
    let catSym := work (Fin.last K)
    let ansSym := ans ()
    let act := match q with
      | .s0 => singleTapeAct tC (some (some (optBit0 inSym))) 1
          (some (.w1 (optBit1 inSym) (optBit0 catSym) (optBit1 catSym)
            (optBit0 ansSym) (optBit1 ansSym)))
      | .w1 b1 b2 b3 b4 b5 => singleTapeAct tC (some (some b1)) 1 (some (.w2 b2 b3 b4 b5))
      | .w2 b2 b3 b4 b5 => singleTapeAct tC (some (some b2)) 1 (some (.w3 b3 b4 b5))
      | .w3 b3 b4 b5 => singleTapeAct tC (some (some b3)) 1 (some (.w4 b4 b5))
      | .w4 b4 b5 => singleTapeAct tC (some (some b4)) 1 (some (.w5 b5))
      | .w5 b5 => singleTapeAct tC (some (some b5)) (-1) (some .r4)
      | .r4 => singleTapeAct tC none (-1) (some .r3)
      | .r3 => singleTapeAct tC none (-1) (some .r2)
      | .r2 => singleTapeAct tC none (-1) (some .r1)
      | .r1 => singleTapeAct tC none (-1) none
    .step act (fun _ => none) (fun _ => 0)

private theorem stepWithOracle_of_step {k : ℕ} {State : Type} {w : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w} {q : State}
    {act : Turing.Action (k + 1) Bool State} {sym : Unit → Option Bool} {mv : Unit → SignType}
    (hs : cfg.tapes.state = some q)
    (htr : tm.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols =
      .step act sym mv) :
    stepWithOracle tm oracle cfg = cfg.step act sym mv ∧
      oracleQueryCount tm oracle 1 cfg ≤ 0 := by
  refine ⟨?_, ?_⟩
  · simp [stepWithOracle, hs, htr]
  · simp [oracleQueryCount, runConfigFrom, hs, htr]

/-- Specification of `peekInCatAns`: updates cells `0..5` of clean tape `t` with
`oracleHeaderBits` in 10 steps and 0 oracle queries. -/
private theorem oracleCatRuns_peekInCatAns {K : ℕ} (t : Fin K) {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen : ℕ} (hs : 5 ≤ s) {inPos : Fin (w.length + 2)}
    {ws : Fin K → List Bool} (hw : ws t = [] ∨ 6 ≤ (ws t).length)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (peekInCatAns t) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos
        (Function.update ws t (oracleHeaderBits (inputSymAt w inPos) (catTape catPos) ans[0]? ++
          (ws t).drop 6)) catTape catPos out qBuf ans) 10 0 := by
  let tm := peekInCatAns t
  let tC : Fin (K + 1) := t.castSucc
  have hne : tC ≠ Fin.last K := Fin.castSucc_ne_last t
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
  let mk (q : Option PeekOracleState) (tp : Fin (K + 1) → ℤ → Option Bool) (p : ℤ) :
      MultiTapeMachine.Config (K + 1) Bool PeekOracleState Unit w :=
    ⟨catWorkCfg w q inPos tp t p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩
  let b0 := optBit0 (inputSymAt w inPos)
  let b1 := optBit1 (inputSymAt w inPos)
  let b2 := optBit0 (catTape catPos)
  let b3 := optBit1 (catTape catPos)
  let b4 := optBit0 ans[0]?
  let b5 := optBit1 ans[0]?
  let f6 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (tapeOfList (ws t)) 0 (some b0)) 1 (some b1)) 2 (some b2)) 3 (some b3))
    4 (some b4)) 5 (some b5)
  have hstepC {q : PeekOracleState} {q' : Option PeekOracleState}
      {tp tp' : Fin (K + 1) → ℤ → Option Bool} {p : ℤ} {wCell : Option (Option Bool)} {d : SignType}
      {n : ℕ} (p' : ℤ) (hp : p.natAbs ≤ s) (hlast : tp (Fin.last K) = catTape)
      (hp' : p + (d : ℤ) = p')
      (htp' : tp' = wCell.elim tp fun v => Function.update tp tC (Function.update (tp tC) p v))
      (htr : tm.tr q (mk (some q) tp p).tapes.inputSymbol (mk (some q) tp p).tapes.workTapeSymbols
          (mk (some q) tp p).answerSymbols =
        .step (singleTapeAct tC wCell d q') (fun _ => none) (fun _ => 0))
      (hrest : OracleCatSteps tm oracle s cb qLen (mk q' tp' p')
        (mk none (Function.update tp0 tC f6) 0) n 0) :
      OracleCatSteps tm oracle s cb qLen (mk (some q) tp p)
        (mk none (Function.update tp0 tC f6) 0) (n + 1) 0 := by
    obtain ⟨hstep, hq1⟩ := stepWithOracle_of_step tm oracle (cfg := mk (some q) tp p) rfl htr
    have hstep' : stepWithOracle tm oracle (mk (some q) tp p) = mk q' tp' p' := by
      refine hstep.trans ?_
      rw [htp']
      simp only [mk, catWorkCfg, Config.step, Action.apply, singleTapeAct, tC, Option.toList_none,
        List.append_nil, SignType.coe_zero, add_zero]
      refine MultiTapeMachine.Config.ext (Cfg.ext rfl (moveInputPos_zero inPos) (funext fun i => ?_)
        (funext fun i => ?_) rfl) (funext fun _ => rfl)
      · by_cases hi : i = t.castSucc
        · subst hi
          cases wCell <;> simp
        · cases wCell <;> simp [hi]
      · by_cases hi : i = t.castSucc
        · subst hi
          simp [hp']
        · simp [hi]
    exact .step hstep' hq1 ⟨catSafe_catWorkCfg hp (hlast.symm ▸ hbin), hq, rfl⟩ hrest
  have hbinU (f : ℤ → Option Bool) : (Function.update tp0 tC f) (Fin.last K) = catTape := by
    simp [tp0, hne.symm]
  have hstepF {q : PeekOracleState} {q' : Option PeekOracleState} {f f' : ℤ → Option Bool} {p : ℤ}
      {wCell : Option (Option Bool)} {d : SignType} {n : ℕ} (p' : ℤ) (hp : p.natAbs ≤ s)
      (hp' : p + (d : ℤ) = p') (hf' : f' = wCell.elim f (Function.update f p))
      (htr : tm.tr q (mk (some q) (Function.update tp0 tC f) p).tapes.inputSymbol
          (mk (some q) (Function.update tp0 tC f) p).tapes.workTapeSymbols
          (mk (some q) (Function.update tp0 tC f) p).answerSymbols =
        .step (singleTapeAct tC wCell d q') (fun _ => none) (fun _ => 0))
      (hrest : OracleCatSteps tm oracle s cb qLen (mk q' (Function.update tp0 tC f') p')
        (mk none (Function.update tp0 tC f6) 0) n 0) :
      OracleCatSteps tm oracle s cb qLen (mk (some q) (Function.update tp0 tC f) p)
        (mk none (Function.update tp0 tC f6) 0) (n + 1) 0 :=
    hstepC p' hp (hbinU f) hp' (by subst hf'; cases wCell <;> simp [tC]) htr hrest
  have h0 : tm.tr .s0 (mk (some .s0) tp0 0).tapes.inputSymbol
      (mk (some .s0) tp0 0).tapes.workTapeSymbols (mk (some .s0) tp0 0).answerSymbols =
      .step (singleTapeAct tC (some (some b0)) 1 (some (.w1 b1 b2 b3 b4 b5)))
        (fun _ => none) (fun _ => 0) := by
    have hin : (mk (some .s0) tp0 0).tapes.inputSymbol = inputSymAt w inPos := by
      rw [inputSymbol_eq_inputSymbolAt, ← inputSymAt_eq_inputSymbolAt]
      rfl
    have hcat : (mk (some .s0) tp0 0).tapes.workTapeSymbols (Fin.last K) = catTape catPos := by
      simp [mk, catWorkCfg, Cfg.workTapeSymbols, tp0, (Fin.castSucc_ne_last t).symm]
    dsimp only [tm, peekInCatAns]
    rw [hin, hcat]
    rfl
  have hsteps : OracleCatSteps tm oracle s cb qLen (mk (some .s0) tp0 0)
      (mk none (Function.update tp0 tC f6) 0) 10 0 := by
    refine hstepC (tp' := Function.update tp0 tC (Function.update (tapeOfList (ws t)) 0 (some b0)))
      1 (by omega) (by simp [tp0]) rfl (by simp [tp0, tC]) h0 ?_
    exact hstepF 2 (by omega) rfl rfl rfl <| hstepF 3 (by omega) rfl rfl rfl <|
      hstepF 4 (by omega) rfl rfl rfl <| hstepF 5 (by omega) rfl rfl rfl <|
      hstepF 4 (by omega) rfl rfl rfl <| hstepF 3 (by omega) rfl rfl rfl <|
      hstepF 2 (by omega) rfl rfl rfl <| hstepF 1 (by omega) rfl rfl rfl <|
      hstepF 0 (by omega) rfl rfl rfl <|
      .refl ⟨catSafe_catWorkCfg (by omega) ((hbinU _).symm ▸ hbin), hq, rfl⟩
  refine hsteps.toRuns ?_ ?_
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..) rfl
  refine MultiTapeMachine.Config.ext ?_ rfl
  dsimp only [mk, cfgWithState, oracleCatCfg]
  rw [catWorkCfg_zero (t := t)]
  refine Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl
  induction i using Fin.lastCases with
  | last => simp [catWorkCfg, tp0, hne.symm]
  | cast i =>
    by_cases hi : i = t
    · subst hi
      simp only [catWorkCfg, tC, Function.update_self, Fin.lastCases_castSucc, f6,
        oracleHeaderBits, b0, b1, b2, b3, b4, b5]
      exact update6_tapeOfList b0 b1 b2 b3 b4 b5 (ws i) hw
    · simp [catWorkCfg, tp0, tC, Function.update_of_ne ((Fin.castSucc_injective K).ne hi),
        Function.update_of_ne hi]

/-- Finite control states for `applyOracleAction`: decodes the 2-bit action tag on `outT` and
executes `.halt`, `.emitQueryBit`, `.submitQuery`, or `.cont`, rewinding `outT` back to cell `0`. -/
private inductive ApplyOracleState : Type where
  /-- Read tag bit 0. -/
  | readTag0
  /-- Read tag bit 1 given bit 0. -/
  | readTag1 (b0 : Bool)
  /-- Read halt output bit and clear `flagT`. -/
  | readHalt
  /-- Read emitted query bit and append to query buffer. -/
  | readEmit
  /-- Submit query buffer to oracle `()`. -/
  | doSubmit
  /-- Read `idir.bit0`. -/
  | readId0
  /-- Read `idir.bit1`. -/
  | readId1 (id0 : Bool)
  /-- Read `catFlip`. -/
  | readFlip (id0 id1 : Bool)
  /-- Read `cdir.bit0`. -/
  | readCd0 (id0 id1 flip : Bool)
  /-- Read `cdir.bit1`. -/
  | readCd1 (id0 id1 flip cd0 : Bool)
  /-- Apply physical input/catalytic head moves and optional catalytic bit flip. -/
  | applyPhys (idir : StepDir) (flip : Bool) (cdir : StepDir)
  /-- Rewind `outT` from cell 4. -/
  | rew4
  /-- Rewind `outT` from cell 3. -/
  | rew3
  /-- Rewind `outT` from cell 2. -/
  | rew2
  /-- Rewind `outT` from cell 1 and halt at cell 0. -/
  | rew1

private instance : Finite ApplyOracleState := by
  let f3 : StepDir → Fin 3 | .left => 0 | .stay => 1 | .right => 2
  let g3 : Fin 3 → StepDir | ⟨0, _⟩ => .left | ⟨1, _⟩ => .stay | ⟨2, _⟩ => .right
  let e : ApplyOracleState → Fin 15 × Bool × Bool × Bool × Bool × Fin 3 × Fin 3 := fun
    | .readTag0 => (0, false, false, false, false, 0, 0)
    | .readTag1 a => (1, a, false, false, false, 0, 0)
    | .readHalt => (2, false, false, false, false, 0, 0)
    | .readEmit => (3, false, false, false, false, 0, 0)
    | .doSubmit => (4, false, false, false, false, 0, 0)
    | .readId0 => (5, false, false, false, false, 0, 0)
    | .readId1 a => (6, a, false, false, false, 0, 0)
    | .readFlip a b => (7, a, b, false, false, 0, 0)
    | .readCd0 a b c => (8, a, b, c, false, 0, 0)
    | .readCd1 a b c d => (9, a, b, c, d, 0, 0)
    | .applyPhys id f cd => (10, f, false, false, false, f3 id, f3 cd)
    | .rew4 => (11, false, false, false, false, 0, 0)
    | .rew3 => (12, false, false, false, false, 0, 0)
    | .rew2 => (13, false, false, false, false, 0, 0)
    | .rew1 => (14, false, false, false, false, 0, 0)
  let d : Fin 15 × Bool × Bool × Bool × Bool × Fin 3 × Fin 3 → ApplyOracleState :=
    fun (k, a, b, c, dd, d1, d2) => match k.val with
      | 0 => .readTag0 | 1 => .readTag1 a | 2 => .readHalt | 3 => .readEmit | 4 => .doSubmit
      | 5 => .readId0 | 6 => .readId1 a | 7 => .readFlip a b | 8 => .readCd0 a b c
      | 9 => .readCd1 a b c dd | 10 => .applyPhys (g3 d1) a (g3 d2) | 11 => .rew4
      | 12 => .rew3 | 13 => .rew2 | _ => .rew1
  refine Finite.of_injective e (Function.LeftInverse.injective (g := d) fun x => ?_)
  cases x with
  | applyPhys id f cd => cases id <;> cases cd <;> rfl
  | _ => rfl

/-- Decode and execute the `OracleStepAction` header written on `outT`, rewinding `outT` to `0`. -/
private noncomputable def applyOracleAction {K : ℕ} (outT flagT : Fin K) :
    MultiTapeMachine (K + 1) Bool ApplyOracleState Unit Id where
  initial := .readTag0
  tr q _ work _ :=
    let outC : Fin (K + 1) := outT.castSucc
    let flagC : Fin (K + 1) := flagT.castSucc
    let catC : Fin (K + 1) := Fin.last K
    let stepOnly a := MultiTapeMachine.Action.step a (fun _ => none) (fun _ => 0)
    match q with
    | .readTag0 =>
      stepOnly (singleTapeAct outC none 1 (some (.readTag1 ((work outC).getD false))))
    | .readTag1 b0 =>
      match b0, (work outC).getD false with
      | false, false => stepOnly (singleTapeAct outC none 1 (some .readHalt))
      | false, true => stepOnly (singleTapeAct outC none 1 (some .readEmit))
      | true, false => stepOnly (singleTapeAct outC none 0 (some .doSubmit))
      | true, true => stepOnly (singleTapeAct outC none 1 (some .readId0))
    | .readHalt =>
      stepOnly
        { inputTape := 0
          workTapes := Function.update (Function.update (fun _ => (none, 0))
            flagC (some none, 0)) outC (none, -1)
          output := some ((work outC).getD false)
          state := some .rew1 }
    | .readEmit =>
      MultiTapeMachine.Action.step (singleTapeAct outC none (-1) (some .rew1))
        (fun _ => some ((work outC).getD false)) (fun _ => 0)
    | .doSubmit => MultiTapeMachine.Action.query () .rew1
    | .readId0 =>
      stepOnly (singleTapeAct outC none 1 (some (.readId1 ((work outC).getD false))))
    | .readId1 a =>
      stepOnly (singleTapeAct outC none 1 (some (.readFlip a ((work outC).getD false))))
    | .readFlip a b =>
      stepOnly (singleTapeAct outC none 1 (some (.readCd0 a b ((work outC).getD false))))
    | .readCd0 a b c =>
      stepOnly (singleTapeAct outC none 1 (some (.readCd1 a b c ((work outC).getD false))))
    | .readCd1 a b c d =>
      stepOnly (singleTapeAct outC none (-1)
        (some (.applyPhys (StepDir.ofBits a b) c (StepDir.ofBits d ((work outC).getD false)))))
    | .applyPhys idir flip cdir =>
      let catW : Option (Option Bool) :=
        if flip then (work catC).map (fun b => some (!b)) else none
      stepOnly
        { inputTape := idir.toSign
          workTapes := Function.update (Function.update (fun _ => (none, 0))
            catC (catW, cdir.toSign)) outC (none, -1)
          output := none
          state := some .rew4 }
    | .rew4 => stepOnly (singleTapeAct outC none (-1) (some .rew3))
    | .rew3 => stepOnly (singleTapeAct outC none (-1) (some .rew2))
    | .rew2 => stepOnly (singleTapeAct outC none (-1) (some .rew1))
    | .rew1 => stepOnly (singleTapeAct outC none (-1) none)

private theorem oracleWork_read_out {K : ℕ} {S : Type} {w : List Bool}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {outT : Fin K} {v : List Bool}
    (hout : ws outT = v) {catTape : ℤ → Option Bool} {catPos : ℤ} {out : List Bool}
    {q : Option S} {p : ℤ} {idx : ℕ} (hp : p = idx) (hidx : idx < v.length) :
    (catWorkCfg w q inPos (Fin.lastCases catTape fun i => tapeOfList (ws i)) outT p
      catPos out).workTapeSymbols outT.castSucc = some (v[idx]'hidx) := by
  subst hp
  simp only [Cfg.workTapeSymbols, catWorkCfg, Function.update_self, Fin.lastCases_castSucc, hout,
    tapeOfList]
  exact List.getElem?_eq_getElem hidx

private theorem applyOracle_step_move {K : ℕ} {outT flagT : Fin K} {oracle : List Bool → Bool}
    (w : List Bool) (inPos : Fin (w.length + 2)) (tp : Fin (K + 1) → ℤ → Option Bool)
    (p p' catPos : ℤ) (out qBuf ans : List Bool) {q : ApplyOracleState}
    {q' : Option ApplyOracleState} {d : SignType} {qSym : Option Bool}
    (hp' : p + (d : ℤ) = p')
    (htr : (applyOracleAction outT flagT).tr q
        (catWorkCfg w (some q) inPos tp outT p catPos out).inputSymbol
        (catWorkCfg w (some q) inPos tp outT p catPos out).workTapeSymbols
        (fun _ => (MultiTapeMachine.Channel.mk qBuf ans 0).answerSymbol) =
      .step (singleTapeAct outT.castSucc none d q') (fun _ => qSym) (fun _ => 0)) :
    stepWithOracle (applyOracleAction outT flagT) oracle
        ⟨catWorkCfg w (some q) inPos tp outT p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩ =
      ⟨catWorkCfg w q' inPos tp outT p' catPos out,
        fun _ => ⟨qBuf ++ qSym.toList, ans, 0⟩⟩ ∧
      oracleQueryCount (applyOracleAction outT flagT) oracle 1
        ⟨catWorkCfg w (some q) inPos tp outT p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩ ≤ 0 := by
  let cfg : MultiTapeMachine.Config (K + 1) Bool ApplyOracleState Unit w :=
    ⟨catWorkCfg w (some q) inPos tp outT p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩
  obtain ⟨hstep, hq1⟩ := stepWithOracle_of_step (applyOracleAction outT flagT) oracle
    (cfg := cfg) rfl htr
  refine ⟨hstep.trans ?_, hq1⟩
  simp only [cfg, catWorkCfg, Config.step, Action.apply, singleTapeAct, SignType.coe_zero, add_zero]
  refine MultiTapeMachine.Config.ext
    (Cfg.ext rfl (moveInputPos_zero inPos)
      (funext fun i => by by_cases hi : i = outT.castSucc <;> simp [hi])
      (funext fun i => by by_cases hi : i = outT.castSucc <;> simp [hi, hp'])
      (List.append_nil _))
    (funext fun _ => rfl)

/-- Shared two-step header read (`readTag0 → readTag1 → q₂`) for all `applyOracleAction`
handlers (`.halt`, `.emitQueryBit`, `.submitQuery`, `.cont`). -/
private theorem applyOracle_readTag01 {K : ℕ} {outT flagT : Fin K} {oracle : List Bool → Bool}
    (w : List Bool) (inPos : Fin (w.length + 2)) {ws : Fin K → List Bool} {b0 b1 : Bool}
    {tail : List Bool} (hout : ws outT = b0 :: b1 :: tail)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (out qBuf ans : List Bool)
    (q₂ : Option ApplyOracleState) (d1 : SignType) (p2 : ℤ) (hp2 : 1 + (d1 : ℤ) = p2)
    (hmatch : (match b0, b1 with
        | false, false => ((1 : SignType), some ApplyOracleState.readHalt)
        | false, true => (1, some .readEmit)
        | true, false => (0, some .doSubmit)
        | true, true => (1, some .readId0)) = (d1, q₂)) :
    let tm := applyOracleAction outT flagT
    let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
    let ch : Unit → MultiTapeMachine.Channel Bool := fun _ => ⟨qBuf, ans, 0⟩
    (stepWithOracle tm oracle ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, ch⟩ =
      ⟨catWorkCfg w (some (.readTag1 b0)) inPos tp0 outT 1 catPos out, ch⟩ ∧
      oracleQueryCount tm oracle 1
        ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, ch⟩ ≤ 0) ∧
    (stepWithOracle tm oracle
        ⟨catWorkCfg w (some (.readTag1 b0)) inPos tp0 outT 1 catPos out, ch⟩ =
      ⟨catWorkCfg w q₂ inPos tp0 outT p2 catPos out, ch⟩ ∧
      oracleQueryCount tm oracle 1
        ⟨catWorkCfg w (some (.readTag1 b0)) inPos tp0 outT 1 catPos out, ch⟩ ≤ 0) := by
  have s0 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos (Fin.lastCases catTape fun i => tapeOfList (ws i)) 0 1 catPos out qBuf ans
    (q := .readTag0) (q' := some (.readTag1 b0)) (d := 1) (qSym := none) rfl
    (by
      dsimp only [applyOracleAction]
      rw [oracleWork_read_out hout (p := 0) (idx := 0) rfl (by simp)]
      simp)
  have s1 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos (Fin.lastCases catTape fun i => tapeOfList (ws i)) 1 p2 catPos out qBuf ans
    (q := .readTag1 b0) (q' := q₂) (d := d1) (qSym := none) hp2
    (by
      dsimp only [applyOracleAction]
      rw [oracleWork_read_out hout (p := 1) (idx := 1) rfl (by simp)]
      cases b0 <;> cases b1 <;> cases hmatch <;> rfl)
  simp only [Option.toList_none, List.append_nil] at s0 s1
  exact ⟨s0, s1⟩

/-- Specification of `applyOracleAction` on a `.halt b` action word. -/
private theorem oracleCatRuns_applyOracleAction_halt {K : ℕ} {outT flagT : Fin K}
    (hne : outT ≠ flagT) {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ}
    (hs : 2 ≤ s) {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {b : Bool}
    (hout : ws outT = [false, false, b]) (hflag : ws flagT = [true])
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos (Function.update ws flagT []) catTape catPos (out ++ [b])
        qBuf ans) 4 0 := by
  let tm := applyOracleAction outT flagT
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
  let tp1 : Fin (K + 1) → ℤ → Option Bool :=
    Fin.lastCases catTape fun i => tapeOfList (Function.update ws flagT [] i)
  let ch : Unit → MultiTapeMachine.Channel Bool := fun _ => ⟨qBuf, ans, 0⟩
  have hneC : outT.castSucc ≠ flagT.castSucc := (Fin.castSucc_injective K).ne hne
  have hneL : outT.castSucc ≠ Fin.last K := Fin.castSucc_ne_last outT
  have hneFL : flagT.castSucc ≠ Fin.last K := Fin.castSucc_ne_last flagT
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  have hbin1 : IsBinaryCatalytic cb (tp1 (Fin.last K)) catPos := by simpa [tp1] using hbin
  obtain ⟨s0, s1⟩ := applyOracle_readTag01 (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos hout catTape catPos out qBuf ans (some .readHalt) 1 2 rfl rfl
  have s3 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos tp1 1 0 catPos (out ++ [b]) qBuf ans (q := .rew1) (q' := none) (d := -1)
    (qSym := none) rfl rfl
  have s2_step : stepWithOracle tm oracle
      ⟨catWorkCfg w (some .readHalt) inPos tp0 outT 2 catPos out, ch⟩ =
      ⟨catWorkCfg w (some .rew1) inPos tp1 outT 1 catPos (out ++ [b]), ch⟩ := by
    have hr := oracleWork_read_out (w := w) (inPos := inPos) (catTape := catTape)
      (catPos := catPos) (out := out) (q := some ApplyOracleState.readHalt) hout (p := 2)
      (idx := 2) rfl (by simp)
    dsimp only [stepWithOracle, tm, applyOracleAction, tp0]
    rw [hr]
    simp only [catWorkCfg, Config.step, Action.apply, Option.getD_some, Option.toList_none,
      Option.toList_some, List.append_nil, SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl (moveInputPos_zero inPos) (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl)
    · induction i using Fin.lastCases with
      | last => simp [tp1, hneL.symm, hneFL.symm]
      | cast i =>
        by_cases hif : i = flagT
        · subst hif
          simp only [tp1, Function.update_of_ne hneC.symm, Function.update_self,
            Fin.lastCases_castSucc, hflag]
          funext z
          cases z with
          | negSucc _ => simp [tapeOfList]
          | ofNat n =>
            cases n with
            | zero => simp [tapeOfList]
            | succ n =>
              rw [Int.ofNat_eq_natCast, Function.update_of_ne (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)]
              simp [tapeOfList]
        · by_cases hio : i = outT
          · subst hio; simp [tp1, hif]
          · simp [tp1, (Fin.castSucc_injective K).ne hio, (Fin.castSucc_injective K).ne hif, hif]
    · induction i using Fin.lastCases with
      | last => simp [hneL.symm, hneFL.symm]
      | cast i =>
        by_cases hio : i = outT
        · subst hio; simp
        · by_cases hif : i = flagT
          · subst hif; simp [hneC.symm]
          · simp [(Fin.castSucc_injective K).ne hio, (Fin.castSucc_injective K).ne hif]
  have s2_q : oracleQueryCount tm oracle 1
      ⟨catWorkCfg w (some .readHalt) inPos tp0 outT 2 catPos out, ch⟩ ≤ 0 := by
    simp [oracleQueryCount, runConfigFrom, tm, applyOracleAction, catWorkCfg]
  simp only [Option.toList_none, List.append_nil] at s3
  have hsteps : OracleCatSteps tm oracle s cb qLen
      ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, ch⟩
      ⟨catWorkCfg w none inPos tp1 outT 0 catPos (out ++ [b]), ch⟩ 4 0 :=
    .step s0.1 s0.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s1.1 s1.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s2_step s2_q ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s3.1 s3.2 ⟨catSafe_catWorkCfg (by omega) hbin1, hq, rfl⟩ <|
    .refl ⟨catSafe_catWorkCfg (by omega) hbin1, hq, rfl⟩
  refine hsteps.toRuns ?_ ?_
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..) rfl
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..).symm rfl

/-- Specification of `applyOracleAction` on an `.emitQueryBit` action word. -/
private theorem oracleCatRuns_applyOracleAction_emit {K : ℕ} (outT flagT : Fin K)
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ} (hs : 2 ≤ s)
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {bit : Bool} {rest : List Bool}
    (hout : ws outT = [false, true, bit, false, false, false, false] ++ rest)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length + 1 ≤ qLen) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos ws catTape catPos out (qBuf ++ [bit]) ans) 4 0 := by
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  obtain ⟨s0, s1⟩ := applyOracle_readTag01 (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos hout catTape catPos out qBuf ans (some .readEmit) 1 2 rfl rfl
  have s2 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos tp0 2 1 catPos out qBuf ans (q := .readEmit) (q' := some .rew1) (d := -1)
    (qSym := some bit) rfl
    (by
      dsimp only [applyOracleAction]
      rw [oracleWork_read_out hout (p := 2) (idx := 2) rfl (by simp)]
      simp)
  have s3 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos tp0 1 0 catPos out (qBuf ++ [bit]) ans (q := .rew1) (q' := none) (d := -1)
    (qSym := none) rfl rfl
  simp only [Option.toList_none, Option.toList_some, List.append_nil] at s2 s3
  have hsteps : OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩
      ⟨catWorkCfg w none inPos tp0 outT 0 catPos out, fun _ => ⟨qBuf ++ [bit], ans, 0⟩⟩ 4 0 :=
    .step s0.1 s0.2 ⟨catSafe_catWorkCfg (by omega) hbin0, Nat.le_of_succ_le hq, rfl⟩ <|
    .step s1.1 s1.2 ⟨catSafe_catWorkCfg (by omega) hbin0, Nat.le_of_succ_le hq, rfl⟩ <|
    .step s2.1 s2.2 ⟨catSafe_catWorkCfg (by omega) hbin0, Nat.le_of_succ_le hq, rfl⟩ <|
    .step s3.1 s3.2 ⟨catSafe_catWorkCfg (by omega) hbin0, by simp; omega, rfl⟩ <|
    .refl ⟨catSafe_catWorkCfg (by omega) hbin0, by simp; omega, rfl⟩
  refine hsteps.toRuns ?_ ?_
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..) rfl
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..).symm rfl

/-- Specification of `applyOracleAction` on a `.submitQuery` action word. -/
private theorem oracleCatRuns_applyOracleAction_submit {K : ℕ} (outT flagT : Fin K)
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ} (hs : 1 ≤ s)
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {rest : List Bool}
    (hout : ws outT = [true, false, false, false, false, false, false] ++ rest)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos ws catTape catPos out [] [oracle qBuf]) 4 1 := by
  let tm := applyOracleAction outT flagT
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  obtain ⟨s0, s1⟩ := applyOracle_readTag01 (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos hout catTape catPos out qBuf ans (some .doSubmit) 0 1 rfl rfl
  have s2_step : stepWithOracle tm oracle
      ⟨catWorkCfg w (some .doSubmit) inPos tp0 outT 1 catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩ =
      ⟨catWorkCfg w (some .rew1) inPos tp0 outT 1 catPos out, fun _ => ⟨[], [oracle qBuf], 0⟩⟩ := by
    simp only [stepWithOracle, tm, applyOracleAction, catWorkCfg, Config.receive]
    refine MultiTapeMachine.Config.ext rfl (funext fun op => by cases op; simp)
  have s2_q : oracleQueryCount tm oracle 1
      ⟨catWorkCfg w (some .doSubmit) inPos tp0 outT 1 catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩ ≤ 1 := by
    simp [oracleQueryCount, runConfigFrom, tm, applyOracleAction, catWorkCfg]
  have s3 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos tp0 1 0 catPos out [] [oracle qBuf] (q := .rew1) (q' := none) (d := -1)
    (qSym := none) rfl rfl
  simp only [Option.toList_none, List.append_nil] at s3
  have hsteps : OracleCatSteps tm oracle s cb qLen
      ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩
      ⟨catWorkCfg w none inPos tp0 outT 0 catPos out, fun _ => ⟨[], [oracle qBuf], 0⟩⟩ 4 1 :=
    .step s0.1 s0.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s1.1 s1.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s2_step s2_q ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s3.1 s3.2 ⟨catSafe_catWorkCfg (by omega) hbin0, Nat.zero_le _, rfl⟩ <|
    .refl ⟨catSafe_catWorkCfg (by omega) hbin0, Nat.zero_le _, rfl⟩
  refine hsteps.toRuns ?_ ?_
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..) rfl
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..).symm rfl

private theorem applyOracle_cont_physStep {K : ℕ} (outT flagT : Fin K)
    (oracle : List Bool → Bool) (w : List Bool) (inPos : Fin (w.length + 2))
    (ws : Fin K → List Bool) (catTape : ℤ → Option Bool) (catPos : ℤ)
    (out qBuf ans : List Bool) (idir cdir : StepDir) (flip : Bool) :
    let catTape' := if flip then flipCell catTape catPos else catTape
    let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
    let tp' : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape' fun i => tapeOfList (ws i)
    let ch : Unit → MultiTapeMachine.Channel Bool := fun _ => ⟨qBuf, ans, 0⟩
    stepWithOracle (applyOracleAction outT flagT) oracle
        ⟨catWorkCfg w (some (.applyPhys idir flip cdir)) inPos tp0 outT 5 catPos out, ch⟩ =
      ⟨catWorkCfg w (some .rew4) (moveInputPos inPos idir.toSign) tp' outT 4
        (catPos + cdir.toInt) out, ch⟩ := by
  intro catTape' tp0 tp' ch
  have hneL : outT.castSucc ≠ Fin.last K := Fin.castSucc_ne_last outT
  have htoInt : (cdir.toSign : ℤ) = cdir.toInt := by cases cdir <;> rfl
  simp only [stepWithOracle, applyOracleAction, catWorkCfg, Config.step,
    Action.apply, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
  refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
    (funext fun i => ?_) rfl) (funext fun _ => rfl)
  · induction i using Fin.lastCases with
    | last =>
      simp only [tp0, tp', Cfg.workTapeSymbols, Function.update_of_ne hneL.symm,
        Function.update_self, Fin.lastCases_last, catTape', flipCell]
      cases flip
      · simp
      · cases hct : catTape catPos <;> simp [hct]
    | cast i =>
      by_cases hi : i = outT
      · subst hi
        simp [tp0, tp']
      · simp [tp0, tp', (Fin.castSucc_injective K).ne hi, Fin.castSucc_ne_last i]
  · induction i using Fin.lastCases with
    | last => simp [Function.update_of_ne hneL.symm, htoInt]
    | cast i =>
      by_cases hi : i = outT <;> simp [hi, (Fin.castSucc_injective K).ne, Fin.castSucc_ne_last]

/-- Specification of `applyOracleAction` on a `.cont` action word. -/
private theorem oracleCatRuns_applyOracleAction_cont {K : ℕ} (outT flagT : Fin K)
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ} (hs : 6 ≤ s)
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {idir cdir : StepDir} {flip : Bool}
    {rest : List Bool}
    (hout : ws outT = [true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ rest)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    (hbin' : IsBinaryCatalytic cb
      (if flip then flipCell catTape catPos else catTape) (catPos + cdir.toInt))
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none (moveInputPos inPos idir.toSign) ws
        (if flip then flipCell catTape catPos else catTape) (catPos + cdir.toInt) out
        qBuf ans) 12 0 := by
  let tm := applyOracleAction outT flagT
  let catTape' := if flip then flipCell catTape catPos else catTape
  let catPos' := catPos + cdir.toInt
  let inPos' := moveInputPos inPos idir.toSign
  let tp0 : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape fun i => tapeOfList (ws i)
  let tp' : Fin (K + 1) → ℤ → Option Bool := Fin.lastCases catTape' fun i => tapeOfList (ws i)
  let ch : Unit → MultiTapeMachine.Channel Bool := fun _ => ⟨qBuf, ans, 0⟩
  have hbin0 : IsBinaryCatalytic cb (tp0 (Fin.last K)) catPos := by simpa [tp0] using hbin
  have hbin1 : IsBinaryCatalytic cb (tp' (Fin.last K)) catPos' := by simpa [tp'] using hbin'
  have hM {ip : Fin (w.length + 2)} {tp : Fin (K + 1) → ℤ → Option Bool} {p p' cp : ℤ}
      {q : ApplyOracleState} {q' : Option ApplyOracleState} {d : SignType} {n : ℕ}
      (hp : p.natAbs ≤ s) (hb : IsBinaryCatalytic cb (tp (Fin.last K)) cp) (hp' : p + (d : ℤ) = p')
      (htr : tm.tr q (catWorkCfg w (some q) ip tp outT p cp out).inputSymbol
          (catWorkCfg w (some q) ip tp outT p cp out).workTapeSymbols
          (fun _ => (MultiTapeMachine.Channel.mk qBuf ans 0).answerSymbol) =
        .step (singleTapeAct outT.castSucc none d q') (fun _ => none) (fun _ => 0))
      (hrest : OracleCatSteps tm oracle s cb qLen ⟨catWorkCfg w q' ip tp outT p' cp out, ch⟩
        ⟨catWorkCfg w none inPos' tp' outT 0 catPos' out, ch⟩ n 0) :
      OracleCatSteps tm oracle s cb qLen ⟨catWorkCfg w (some q) ip tp outT p cp out, ch⟩
        ⟨catWorkCfg w none inPos' tp' outT 0 catPos' out, ch⟩ (n + 1) 0 := by
    have h1 := applyOracle_step_move (outT := outT) (flagT := flagT) (oracle := oracle)
      w ip tp p p' cp out qBuf ans (q := q) (q' := q') (d := d) (qSym := none) hp' htr
    simp only [Option.toList_none, List.append_nil] at h1
    exact .step h1.1 h1.2 ⟨catSafe_catWorkCfg hp hb, hq, rfl⟩ hrest
  have s7_step := applyOracle_cont_physStep outT flagT oracle w inPos ws catTape catPos out qBuf
    ans idir cdir flip
  have s7_q : oracleQueryCount tm oracle 1
      ⟨catWorkCfg w (some (.applyPhys idir flip cdir)) inPos tp0 outT 5 catPos out, ch⟩ ≤ 0 := by
    simp [oracleQueryCount, runConfigFrom, tm, applyOracleAction, catWorkCfg]
  have hR {p : ℤ} {idx : ℕ} (hp : p = idx) (hi : idx < 7) {q : ApplyOracleState}
      {q' : Option ApplyOracleState} {p' : ℤ} {d : SignType} {n : ℕ}
      (hpa : p.natAbs ≤ s) (hp' : p + (d : ℤ) = p')
      (htr : tm.tr q (catWorkCfg w (some q) inPos tp0 outT p catPos out).inputSymbol
          (Function.update (catWorkCfg w (some q) inPos tp0 outT p catPos out).workTapeSymbols
            outT.castSucc (some (([true, true, idir.bit0, idir.bit1, flip, cdir.bit0,
              cdir.bit1] ++ rest)[idx]'(by simp; omega))))
          (fun _ => (MultiTapeMachine.Channel.mk qBuf ans 0).answerSymbol) =
        .step (singleTapeAct outT.castSucc none d q') (fun _ => none) (fun _ => 0))
      (hrest : OracleCatSteps tm oracle s cb qLen ⟨catWorkCfg w q' inPos tp0 outT p' catPos out, ch⟩
        ⟨catWorkCfg w none inPos' tp' outT 0 catPos' out, ch⟩ n 0) :
      OracleCatSteps tm oracle s cb qLen ⟨catWorkCfg w (some q) inPos tp0 outT p catPos out, ch⟩
        ⟨catWorkCfg w none inPos' tp' outT 0 catPos' out, ch⟩ (n + 1) 0 := by
    have hupd : Function.update (catWorkCfg w (some q) inPos tp0 outT p catPos out).workTapeSymbols
        outT.castSucc (some (([true, true, idir.bit0, idir.bit1, flip, cdir.bit0,
          cdir.bit1] ++ rest)[idx]'(by simp; omega))) =
        (catWorkCfg w (some q) inPos tp0 outT p catPos out).workTapeSymbols :=
      Function.update_eq_self_iff.mpr
        (oracleWork_read_out (w := w) (inPos := inPos) (catTape := catTape) (catPos := catPos)
          (out := out) (q := some q) hout hp (by simp; omega)).symm
    exact hM hpa hbin0 hp' (hupd ▸ htr) hrest
  obtain ⟨s0, s1⟩ := applyOracle_readTag01 (outT := outT) (flagT := flagT) (oracle := oracle)
    w inPos hout catTape catPos out qBuf ans (some .readId0) 1 2 rfl rfl
  have hsteps : OracleCatSteps tm oracle s cb qLen
      ⟨catWorkCfg w (some .readTag0) inPos tp0 outT 0 catPos out, ch⟩
      ⟨catWorkCfg w none inPos' tp' outT 0 catPos' out, ch⟩ 12 0 :=
    .step s0.1 s0.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    .step s1.1 s1.2 ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    hR (idx := 2) (q' := some (.readId1 idir.bit0)) (d := 1) rfl (by omega) (by omega) rfl
      (by simp [tm, applyOracleAction]) <|
    hR (idx := 3) (q' := some (.readFlip idir.bit0 idir.bit1)) (d := 1) rfl (by omega) (by omega)
      rfl (by simp [tm, applyOracleAction]) <|
    hR (idx := 4) (q' := some (.readCd0 idir.bit0 idir.bit1 flip)) (d := 1) rfl (by omega)
      (by omega) rfl (by simp [tm, applyOracleAction]) <|
    hR (idx := 5) (q' := some (.readCd1 idir.bit0 idir.bit1 flip cdir.bit0)) (d := 1) rfl
      (by omega) (by omega) rfl (by simp [tm, applyOracleAction]) <|
    hR (idx := 6) (q' := some (.applyPhys idir flip cdir)) (d := -1) rfl (by omega) (by omega) rfl
      (by simp [tm, applyOracleAction, StepDir.ofBits_bits]) <|
    .step s7_step s7_q ⟨catSafe_catWorkCfg (by omega) hbin0, hq, rfl⟩ <|
    hM (p := 4) (p' := 3) (q' := some .rew3) (d := -1) (by omega) hbin1 rfl rfl <|
    hM (p := 3) (p' := 2) (q' := some .rew2) (d := -1) (by omega) hbin1 rfl rfl <|
    hM (p := 2) (p' := 1) (q' := some .rew1) (d := -1) (by omega) hbin1 rfl rfl <|
    hM (p := 1) (p' := 0) (q' := none) (d := -1) (by omega) hbin1 rfl rfl <|
    .refl ⟨catSafe_catWorkCfg (by omega) hbin1, hq, rfl⟩
  refine hsteps.toRuns ?_ ?_
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..) rfl
  · exact MultiTapeMachine.Config.ext (catWorkCfg_zero ..).symm rfl

/-! ### Post-action cleanup and single-round compiler -/

/-- Binary catalytic tape integrity holds throughout an oracle step machine run whenever the
catalytic head stays in `[-1, cb]`. -/
private theorem oracleStepMachine_isBinaryCatalytic_all {σ : Type}
    (M : CatalyticOracleStepMachine σ) (w τ : List Bool) (oracle : List Bool → Bool) (cb T : ℕ)
    (hlen : τ.length = cb)
    (hpre : ∀ t < T, ∃ st, ((M.macroStep w oracle)^[t] (M.initCfg w τ)).state = some st)
    (hpos : ∀ t ≤ T,
      -1 ≤ ((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos ∧
      ((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos ≤ cb) :
    ∀ t ≤ T, IsBinaryCatalytic cb
      (((M.macroStep w oracle)^[t] (M.initCfg w τ)).catTape)
      (((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa only [Function.iterate_zero_apply, CatalyticOracleStepMachine.initCfg, ← hlen] using
      isBinaryCatalytic_catalyticTape τ
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hp := hpos (t + 1) ht
    rw [Function.iterate_succ_apply'] at hp ⊢
    obtain ⟨st, hst⟩ := hpre t (by omega)
    dsimp only [CatalyticOracleStepMachine.macroStep] at hp ⊢
    rw [hst] at hp ⊢
    dsimp only at hp ⊢
    cases hact : M.step ⟨st, inputSymAt w _, _, _⟩ with
    | halt _ | emitQueryBit _ _ | submitQuery _ =>
      rw [hact] at hp
      exact ⟨hp.1, hp.2, hprev.2.2⟩
    | cont _ _ flip _ =>
      rw [hact] at hp
      refine ⟨hp.1, hp.2, ?_⟩
      cases flip
      · exact hprev.2.2
      · exact (isBinaryCatalytic_flipCell hprev).2.2

/-- Telescoping sum of per-step `queriesMade` increments equals total `queriesMade`. -/
private theorem queriesMade_sum_eq {σ : Type} (M : CatalyticOracleStepMachine σ)
    (w τ : List Bool) (oracle : List Bool → Bool) (T : ℕ) :
    ∑ i ∈ Finset.range T,
      (((M.macroStep w oracle)^[i + 1] (M.initCfg w τ)).queriesMade -
        ((M.macroStep w oracle)^[i] (M.initCfg w τ)).queriesMade) =
      ((M.macroStep w oracle)^[T] (M.initCfg w τ)).queriesMade := by
  induction T with
  | zero => simp [CatalyticOracleStepMachine.initCfg]
  | succ n ih =>
    have hmono : ∀ c : CatalyticOracleStepCfg σ w,
        c.queriesMade ≤ (M.macroStep w oracle c).queriesMade := fun c => by
      dsimp only [CatalyticOracleStepMachine.macroStep]
      cases c.state with
      | none => exact le_rfl
      | some st =>
        cases hst : M.step ⟨st, inputSymAt w c.inPos, c.catTape c.catPos, c.ans[0]?⟩ <;> simp [hst]
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    have := hmono ((M.macroStep w oracle)^[n] (M.initCfg w τ))
    omega

/-- Shared post-`applyOracleAction` cleanup: strip the 7-bit header onto `inT'`, clear `outT'`,
and refill the 6-bit `(inSym, catSym, ansSym)` header on `inT'`. -/
private theorem oracleStepMachine_postAction {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    {oracle : List Bool → Bool} (w : List Bool) (s cb qLen : ℕ)
    (inPos : Fin (w.length + 2)) (catTape : ℤ → Option Bool) (catPos : ℤ)
    (out qBuf ans actW flagW : List Bool) (hbin : IsBinaryCatalytic cb catTape catPos)
    (hq : qBuf.length ≤ qLen)
    (hact_eq : drop7Slot6T.run 0 actW = [] ∨ 6 ≤ (drop7Slot6T.run 0 actW).length)
    (hs1 : 2 * actW.length + 2 * (drop7Slot6T.run 0 actW).length + K + 18 ≤ s)
    (hs2 : actW.length + 1 + K ≤ s) (hs3 : 5 ≤ s) :
    let wsIn := Function.update (Function.update (fun _ => []) flagT flagW) outT' actW
    let outW := oracleHeaderBits (inputSymAt w inPos) (catTape catPos) ans[0]? ++
      (drop7Slot6T.run 0 actW).drop 6
    let post := (MultiTapeMachine.ofDeterministic
        (liftClean (drop7Slot6TM inT' outT' scratchT hio his hos))).seq
      ((MultiTapeMachine.ofDeterministic
        (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb outT')))).seq
        (peekInCatAns inT'))
    OracleCatRuns post oracle s cb qLen
      (oracleCatCfg w none inPos wsIn catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos (stepMachineMkWs inT' flagT outW flagW)
        catTape catPos out qBuf ans)
      ((4 * actW.length + 8 + (drop7Slot6T.run 0 actW).length + 6) +
        (3 * (actW.length + 1) + 10)) 0 := by
  intro wsIn outW post
  obtain ⟨ws3, em3, ⟨rfl, rfl⟩, hr3⟩ := CatRuns.of_clean
    (transformsTapes_drop7Slot6 inT' outT' scratchT hio his hos actW) (s := s) hs1
    (ws := wsIn) ⟨by simp [wsIn], by simp [wsIn, hio, hif], by simp [wsIn, hos.symm, hfs.symm]⟩
    hbin (w := w) (inPos := inPos) (out := out)
  obtain ⟨ws4, em4, ⟨rfl, rfl⟩, hr4⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb outT' actW) (s := s) hs2
    (ws := Function.update wsIn inT' (drop7Slot6T.run 0 actW))
    (by simp [wsIn, hio.symm]) hbin (w := w) (inPos := inPos) (out := out)
  have hws4_eq : Function.update (Function.update wsIn inT' (drop7Slot6T.run 0 actW)) outT' [] =
      stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW := by
    funext i
    dsimp only [wsIn, stepMachineMkWs]
    simp only [Function.update_apply]
    by_cases h1 : i = outT'
    · subst h1
      simp [hio.symm, hof]
    · simp [h1]
  rw [List.append_nil] at hr3 hr4
  rw [hws4_eq] at hr4
  have hr5 := oracleCatRuns_peekInCatAns inT' (oracle := oracle) (w := w) (s := s) (cb := cb)
    (qLen := qLen) hs3 (inPos := inPos)
    (ws := stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW)
    (by simpa [stepMachineMkWs] using hact_eq) hbin (out := out) (ans := ans) hq
  have hws5_eq : Function.update (stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW) inT'
      (oracleHeaderBits (inputSymAt w inPos) (catTape catPos) ans[0]? ++
        (stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW inT').drop 6) =
      stepMachineMkWs inT' flagT outW flagW := by
    simp [stepMachineMkWs, outW]
  rw [hws5_eq] at hr5
  exact (OracleCatRuns.of_catRuns hr3 hq rfl).seq
    ((OracleCatRuns.of_catRuns hr4 hq rfl).seq hr5)

/-- Tail sub-machine of one compiled `CatalyticOracleStepMachine` round: execute the action
header, strip its 7-bit tag onto `inT'`, clear `outT'`, and refill the 6-bit header. -/
private noncomputable abbrev oracleRoundTail {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT) :=
  (applyOracleAction outT' flagT).seq
    ((MultiTapeMachine.ofDeterministic
      (liftClean (drop7Slot6TM inT' outT' scratchT hio his hos))).seq
      ((MultiTapeMachine.ofDeterministic
        (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb outT')))).seq
        (peekInCatAns inT')))

/-- Compose a single `applyOracleAction` step with post-action cleanup and header refill for any
abstract `OracleStepAction` outcome. -/
private theorem oracleStepMachine_round_tail {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    {oracle : List Bool → Bool} (w : List Bool) (s cb qLen : ℕ)
    (inPos inPos' : Fin (w.length + 2)) (catTape catTape' : ℤ → Option Bool) (catPos catPos' : ℤ)
    (out' qBuf qBuf' ans ans' actW flagW : List Bool)
    (hbin' : IsBinaryCatalytic cb catTape' catPos') (hq' : qBuf'.length ≤ qLen)
    (hact_eq : drop7Slot6T.run 0 actW = [] ∨ 6 ≤ (drop7Slot6T.run 0 actW).length)
    (hs1 : 2 * actW.length + 2 * (drop7Slot6T.run 0 actW).length + K + 18 ≤ s)
    (hs2 : actW.length + 1 + K ≤ s) (hs3 : 5 ≤ s) {t3 dq3 : ℕ}
    (hr3 : OracleCatRuns (applyOracleAction outT' flagT) oracle s cb qLen
      (oracleCatCfg w none inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        catTape catPos [] qBuf ans)
      (oracleCatCfg w none inPos'
        (Function.update (Function.update (fun _ => []) flagT flagW) outT' actW)
        catTape' catPos' out' qBuf' ans') t3 dq3) :
    let outW := oracleHeaderBits (inputSymAt w inPos') (catTape' catPos') ans'[0]? ++
      (drop7Slot6T.run 0 actW).drop 6
    ∃ tTail, OracleCatRuns (oracleRoundTail inT' outT' flagT scratchT hio his hos) oracle s cb qLen
      (oracleCatCfg w none inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        catTape catPos [] qBuf ans)
      (oracleCatCfg w none inPos' (stepMachineMkWs inT' flagT outW flagW)
        catTape' catPos' out' qBuf' ans') tTail dq3 := by
  have hr4 := oracleStepMachine_postAction inT' outT' flagT scratchT hio his hos hof hif hfs
    (oracle := oracle) w s cb qLen inPos' catTape' catPos' out' qBuf' ans' actW flagW
    hbin' hq' hact_eq hs1 hs2 hs3
  exact ⟨_, by simpa only [Nat.add_zero] using hr3.seq hr4⟩

/-- Non-halting specialization of `oracleStepMachine_round_tail` when `actW` has a 7-bit header
followed by `encS s'`. -/
private theorem oracleStepMachine_round_tail_keep {σ : Type} {encS : σ ↪ List Bool}
    {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    {oracle : List Bool → Bool} (w : List Bool) (s cb qLen : ℕ)
    (inPos inPos' : Fin (w.length + 2)) (catTape catTape' : ℤ → Option Bool) (catPos catPos' : ℤ)
    (qBuf qBuf' ans ans' actW : List Bool) (s' : σ) {b0 b1 b2 b3 b4 b5 b6 : Bool}
    (hactW : actW = [b0, b1, b2, b3, b4, b5, b6] ++ encS s')
    (hbin' : IsBinaryCatalytic cb catTape' catPos') (hq' : qBuf'.length ≤ qLen)
    (hs_act : 4 * actW.length + K + 18 ≤ s) {t3 dq3 : ℕ}
    (hr3 : OracleCatRuns (applyOracleAction outT' flagT) oracle s cb qLen
      (oracleCatCfg w none inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        catTape catPos [] qBuf ans)
      (oracleCatCfg w none inPos'
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        catTape' catPos' [] qBuf' ans') t3 dq3) :
    ∃ tTail, OracleCatRuns (oracleRoundTail inT' outT' flagT scratchT hio his hos) oracle s cb qLen
      (oracleCatCfg w none inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        catTape catPos [] qBuf ans)
      (oracleCatCfg w none inPos'
        (stepMachineMkWs inT' flagT
          (encOracleStepInput encS ⟨s', inputSymAt w inPos', catTape' catPos', ans'[0]?⟩) [true])
        catTape' catPos' [] qBuf' ans') tTail dq3 := by
  have hdrop : drop7Slot6T.run 0 actW = [false, false, false, false, false, false] ++ encS s' := by
    rw [hactW]
    exact drop7Slot6T_run_header ..
  have hdlen : (drop7Slot6T.run 0 actW).length ≤ actW.length := by
    rw [hdrop, hactW]
    simp
  obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail inT' outT' flagT scratchT hio his hos hof hif
    hfs w s cb qLen inPos inPos' catTape catTape' catPos catPos' [] qBuf qBuf' ans ans' actW
    [true] hbin' hq' (Or.inr (by rw [hdrop]; simp)) (by omega) (by omega) (by omega) hr3
  have houtEq : oracleHeaderBits (inputSymAt w inPos') (catTape' catPos') ans'[0]? ++
      (drop7Slot6T.run 0 actW).drop 6 =
      encOracleStepInput encS ⟨s', inputSymAt w inPos', catTape' catPos', ans'[0]?⟩ := by
    rw [hdrop]
    rfl
  exact ⟨tT, houtEq ▸ hT⟩

/-- Execute the `.halt`, `.emitQueryBit`, `.submitQuery`, or `.cont` tail of a single macro-step
round, returning the updated loop configuration and query-count increment. -/
private theorem oracleStepMachine_action_tail {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticOracleStepMachine σ) {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    (w : List Bool) (oracle : List Bool → Bool) (cb s qLen : ℕ)
    (c_t : CatalyticOracleStepCfg σ w) {st : σ}
    (hst : c_t.state = some st) (hout_t : c_t.out = none)
    (hbin_t : IsBinaryCatalytic cb c_t.catTape c_t.catPos)
    (hbin_next : IsBinaryCatalytic cb (M.macroStep w oracle c_t).catTape
      (M.macroStep w oracle c_t).catPos)
    (hq_t : c_t.qBuf.length ≤ qLen) (hq_next : (M.macroStep w oracle c_t).qBuf.length ≤ qLen)
    (hs_act : 4 * (encOracleStepAction encS
      (M.step ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩)).length +
      K + 18 ≤ s) :
    let x : OracleStepInput σ := ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩
    let actW := encOracleStepAction encS (M.step x)
    let c_next := M.macroStep w oracle c_t
    let nextW := match c_next.state with
      | some s' => encOracleStepInput encS
          ⟨s', inputSymAt w c_next.inPos, c_next.catTape c_next.catPos, c_next.ans[0]?⟩
      | none => oracleHeaderBits (inputSymAt w c_next.inPos)
          (c_next.catTape c_next.catPos) c_next.ans[0]?
    ∃ tTail, OracleCatRuns (oracleRoundTail inT' outT' flagT scratchT hio his hos) oracle s cb qLen
      (oracleCatCfg w none c_t.inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
        c_t.catTape c_t.catPos [] c_t.qBuf c_t.ans)
      (oracleCatCfg w none c_next.inPos
        (stepMachineMkWs inT' flagT nextW (if c_next.state.isSome then [true] else []))
        c_next.catTape c_next.catPos c_next.out.toList c_next.qBuf c_next.ans)
      tTail (c_next.queriesMade - c_t.queriesMade) := by
  intro x actW c_next nextW
  have hact_le : 4 * actW.length + K + 18 ≤ s := hs_act
  have hnext : c_next = match M.step x with
      | .halt b => { c_t with state := none, out := some b }
      | .emitQueryBit s' bit => { c_t with state := some s', qBuf := c_t.qBuf ++ [bit] }
      | .submitQuery s' => { c_t with
          state := some s', qBuf := [], ans := [oracle c_t.qBuf],
          queriesMade := c_t.queriesMade + 1 }
      | .cont s' idir flip cdir => { c_t with
          state := some s', out := none,
          inPos := moveInputPos c_t.inPos idir.toSign,
          catTape := if flip then flipCell c_t.catTape c_t.catPos else c_t.catTape,
          catPos := c_t.catPos + cdir.toInt } := by
    simp only [c_next, CatalyticOracleStepMachine.macroStep, hst, x]
    rfl
  cases hact : M.step x with
  | halt b =>
    have hcnext : c_next = { c_t with state := none, out := some b } := by
      simpa only [hact] using hnext
    have hactW : actW = [false, false, b] := by simp [actW, hact, encOracleStepAction]
    have hdrop : drop7Slot6T.run 0 actW = [] := by rw [hactW]; exact drop7Slot6T_run_halt ..
    have hr3 := oracleCatRuns_applyOracleAction_halt hof (oracle := oracle) (w := w) (s := s)
      (cb := cb) (qLen := qLen) (by omega) (inPos := c_t.inPos)
      (ws := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW) (b := b)
      (by simp [hactW]) (by simp [hof.symm]) hbin_t (out := []) (ans := c_t.ans) hq_t
    have hws3 : Function.update
        (Function.update (Function.update (fun _ => []) flagT [true]) outT' actW) flagT [] =
        Function.update (Function.update (fun _ => []) flagT []) outT' actW := by
      rw [Function.update_comm hof.symm, Function.update_idem, Function.update_comm hof]
    rw [hws3, List.nil_append] at hr3
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail inT' outT' flagT scratchT hio his hos hof hif
      hfs w s cb qLen c_t.inPos c_t.inPos c_t.catTape c_t.catTape c_t.catPos c_t.catPos [b]
      c_t.qBuf c_t.qBuf c_t.ans c_t.ans actW [] hbin_t hq_t (Or.inl hdrop)
      (by rw [hdrop]; simp only [List.length_nil]; omega) (by omega) (by omega) hr3
    exact ⟨tT, by simpa only [nextW, hcnext, hdrop, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, Option.toList_some, List.drop_nil, List.append_nil, Nat.sub_self] using hT⟩
  | emitQueryBit s' bit =>
    have hcnext : c_next = { c_t with state := some s', qBuf := c_t.qBuf ++ [bit] } := by
      simpa only [hact] using hnext
    have hactW : actW = [false, true, bit, false, false, false, false] ++ encS s' := by
      simp [actW, hact, encOracleStepAction]
    have hq_e : c_t.qBuf.length + 1 ≤ qLen := by
      have hqn : c_next.qBuf.length ≤ qLen := hq_next
      simpa [hcnext] using hqn
    have hr3 := oracleCatRuns_applyOracleAction_emit outT' flagT (oracle := oracle) (w := w)
      (s := s) (cb := cb) (qLen := qLen) (by omega) (inPos := c_t.inPos)
      (ws := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
      (bit := bit) (rest := encS s') (by simp [hactW]) hbin_t (out := []) (ans := c_t.ans) hq_e
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep inT' outT' flagT scratchT hio his hos hof
      hif hfs w s cb qLen c_t.inPos c_t.inPos c_t.catTape c_t.catTape c_t.catPos c_t.catPos
      c_t.qBuf (c_t.qBuf ++ [bit]) c_t.ans c_t.ans actW s' hactW hbin_t (by simpa using hq_e)
      hact_le hr3
    exact ⟨tT, by simpa only [nextW, hcnext, hout_t, Option.isSome_some, ↓reduceIte,
      Option.toList_none, Nat.sub_self] using hT⟩
  | submitQuery s' =>
    have hcnext : c_next = { c_t with
        state := some s', qBuf := [], ans := [oracle c_t.qBuf],
        queriesMade := c_t.queriesMade + 1 } := by
      simpa only [hact] using hnext
    have hactW : actW = [true, false, false, false, false, false, false] ++ encS s' := by
      simp [actW, hact, encOracleStepAction]
    have hr3 := oracleCatRuns_applyOracleAction_submit outT' flagT (oracle := oracle) (w := w)
      (s := s) (cb := cb) (qLen := qLen) (by omega) (inPos := c_t.inPos)
      (ws := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
      (rest := encS s') (by simp [hactW]) hbin_t (out := []) (ans := c_t.ans) hq_t
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep inT' outT' flagT scratchT hio his hos hof
      hif hfs w s cb qLen c_t.inPos c_t.inPos c_t.catTape c_t.catTape c_t.catPos c_t.catPos
      c_t.qBuf [] c_t.ans [oracle c_t.qBuf] actW s' hactW hbin_t (Nat.zero_le _) hact_le hr3
    exact ⟨tT, by simpa only [nextW, hcnext, hout_t, Option.isSome_some, ↓reduceIte,
      Option.toList_none, Nat.add_sub_cancel_left] using hT⟩
  | cont s' idir flip cdir =>
    have hcnext : c_next = { c_t with
        state := some s', out := none,
        inPos := moveInputPos c_t.inPos idir.toSign,
        catTape := if flip then flipCell c_t.catTape c_t.catPos else c_t.catTape,
        catPos := c_t.catPos + cdir.toInt } := by
      simpa only [hact] using hnext
    have hactW : actW = [true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++
        encS s' := by simp [actW, hact, encOracleStepAction]
    have hbin_n : IsBinaryCatalytic cb
        (if flip then flipCell c_t.catTape c_t.catPos else c_t.catTape)
        (c_t.catPos + cdir.toInt) := by
      have hbn : IsBinaryCatalytic cb c_next.catTape c_next.catPos := hbin_next
      simpa [hcnext] using hbn
    have hr3 := oracleCatRuns_applyOracleAction_cont outT' flagT (oracle := oracle) (w := w)
      (s := s) (cb := cb) (qLen := qLen) (by omega) (inPos := c_t.inPos)
      (ws := Function.update (Function.update (fun _ => []) flagT [true]) outT' actW)
      (idir := idir) (cdir := cdir) (flip := flip) (rest := encS s')
      (by simp [hactW]) hbin_t hbin_n (out := []) (ans := c_t.ans) hq_t
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep inT' outT' flagT scratchT hio his hos hof
      hif hfs w s cb qLen c_t.inPos (moveInputPos c_t.inPos idir.toSign) c_t.catTape
      (if flip then flipCell c_t.catTape c_t.catPos else c_t.catTape) c_t.catPos
      (c_t.catPos + cdir.toInt) c_t.qBuf c_t.qBuf c_t.ans c_t.ans actW s' hactW hbin_n hq_t
      hact_le hr3
    exact ⟨tT, by simpa only [nextW, hcnext, Option.isSome_some, ↓reduceIte,
      Option.toList_none, Nat.sub_self] using hT⟩

/-- One complete round of the compiled `CatalyticOracleStepMachine` loop. -/
private theorem oracleStepMachine_round_step {σ : Type} {encS : σ ↪ List Bool}
    {k0 k1 cN : ℕ} {State0 StateW : Type} [Fintype State0]
    (M : CatalyticOracleStepMachine σ) (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW)
    (inT outT : Fin (k1 + 1 + 2)) (hne : inT ≠ outT)
    (hlen0 : ∀ x, (encOracleStepAction encS (M.step x)).length ≤
      cN * ((encOracleStepInput encS x).length + 1))
    (htrW : ∀ x, TransformsTapes tmW
      (fun _ ws => ws = Function.update (fun _ => []) inT (encOracleStepInput encS x))
      (fun _ ws ws' em => ws' = Function.update ws outT (encOracleStepAction encS (M.step x)) ∧
        em = [])
      (((encOracleStepInput encS x).length + 2) *
          storageBound Bool State0 k0 (cN * ((encOracleStepInput encS x).length + 1)) +
        (encOracleStepAction encS (M.step x)).length + 6)
      (cN * ((encOracleStepInput encS x).length + 1) +
        2 * (encOracleStepInput encS x).length + 2 * (encOracleStepAction encS (M.step x)).length +
        3 * k1 + 18))
    (w τ : List Bool) (oracle : List Bool → Bool) (Llen cb s qLen T : ℕ)
    (hs : 5 * cN * (Llen + 7) + 4 * (Llen + 6) + 6 * ((k1 + 1 + 2) + 2) + 3 * k1 + 40 ≤ s)
    (hbin_all : ∀ r ≤ T, IsBinaryCatalytic cb
      (((M.macroStep w oracle)^[r] (M.initCfg w τ)).catTape)
      (((M.macroStep w oracle)^[r] (M.initCfg w τ)).catPos))
    (hq_all : ∀ r ≤ T, (((M.macroStep w oracle)^[r] (M.initCfg w τ)).qBuf).length ≤ qLen)
    {t : ℕ} (ht : t < T) {st : σ}
    (hst : ((M.macroStep w oracle)^[t] (M.initCfg w τ)).state = some st)
    (hout_t : ((M.macroStep w oracle)^[t] (M.initCfg w τ)).out = none)
    (hlen_st : (encS st).length ≤ Llen) :
    let K := (k1 + 1 + 2) + 2
    let inT' : Fin K := inT.castAdd 2
    let outT' : Fin K := outT.castAdd 2
    let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
    let scratchT : Fin K := Fin.natAdd (k1 + 1 + 2) 1
    let hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
    let his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
    let roundBody :=
      (MultiTapeMachine.ofDeterministic (liftClean (tmW.extendTapes (Fin.castAddEmb 2)))).seq
        ((MultiTapeMachine.ofDeterministic
          (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb inT')))).seq
          (oracleRoundTail inT' outT' flagT scratchT hio his hos))
    let roundInWord (r : ℕ) : List Bool :=
      let c_r := (M.macroStep w oracle)^[r] (M.initCfg w τ)
      match c_r.state with
      | some s' => encOracleStepInput encS ⟨s', inputSymAt w c_r.inPos, c_r.catTape c_r.catPos,
          c_r.ans[0]?⟩
      | none => oracleHeaderBits (inputSymAt w c_r.inPos) (c_r.catTape c_r.catPos) c_r.ans[0]?
    let loopCfg (r : ℕ) : MultiTapeMachine.Config (K + 1) Bool Unit Unit w :=
      let c_r := (M.macroStep w oracle)^[r] (M.initCfg w τ)
      oracleCatCfg w none c_r.inPos
        (stepMachineMkWs inT' flagT (roundInWord r) (if c_r.state.isSome then [true] else []))
        c_r.catTape c_r.catPos c_r.out.toList c_r.qBuf c_r.ans
    let dqStep := ((M.macroStep w oracle)^[t + 1] (M.initCfg w τ)).queriesMade -
      ((M.macroStep w oracle)^[t] (M.initCfg w τ)).queriesMade
    ((loopCfg t).tapes.workTapeSymbols flagT.castSucc).isSome = true ∧
    ∃ tR, OracleCatRuns roundBody oracle s cb qLen (loopCfg t) (loopCfg (t + 1)) tR dqStep := by
  intro K inT' outT' flagT scratchT hio his hos roundBody roundInWord loopCfg dqStep
  have hof : outT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  have hfs : flagT ≠ scratchT := fun h => by
    have := congrArg Fin.val h
    simp [flagT, scratchT] at this
  let c_t := (M.macroStep w oracle)^[t] (M.initCfg w τ)
  let x : OracleStepInput σ := ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩
  have hx_len : (encOracleStepInput encS x).length ≤ Llen + 6 := by
    simp only [x, length_encOracleStepInput]
    omega
  have hact_len : (encOracleStepAction encS (M.step x)).length ≤ cN * (Llen + 7) :=
    (hlen0 x).trans (Nat.mul_le_mul_left cN (by omega))
  have hloop_t : loopCfg t = oracleCatCfg w none c_t.inPos
      (stepMachineMkWs inT' flagT (encOracleStepInput encS x) [true])
      c_t.catTape c_t.catPos [] c_t.qBuf c_t.ans := by
    simp [loopCfg, roundInWord, c_t, hst, hout_t, x]
  refine ⟨?_, ?_⟩
  · rw [hloop_t]
    simp [Cfg.workTapeSymbols, oracleCatCfg, catCfg, stepMachineMkWs, hif.symm, tapeOfList]
  have h5assoc : 5 * cN * (Llen + 7) = 5 * (cN * (Llen + 7)) := by ring
  have h1mul : cN * ((encOracleStepInput encS x).length + 1) ≤ cN * (Llen + 7) :=
    Nat.mul_le_mul_left cN (by omega)
  have h2act : 2 * (encOracleStepAction encS (M.step x)).length ≤ 2 * (cN * (Llen + 7)) :=
    Nat.mul_le_mul_left 2 hact_len
  obtain ⟨hr1, hr2⟩ := stepMachine_round_prefix hne (htrW x) w c_t.inPos c_t.catTape c_t.catPos
    (s := s) (cb := cb) (hbin_all t ht.le) (by omega) (by omega)
  have hq_t : c_t.qBuf.length ≤ qLen := hq_all t ht.le
  have hr1o := OracleCatRuns.of_catRuns (oracle := oracle) hr1
    (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hq_t rfl
  have hr2o := OracleCatRuns.of_catRuns (oracle := oracle) hr2
    (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hq_t rfl
  have hstepEq : (M.macroStep w oracle)^[t + 1] (M.initCfg w τ) = M.macroStep w oracle c_t :=
    Function.iterate_succ_apply' _ t _
  have h4act : 4 * (encOracleStepAction encS (M.step x)).length ≤ 4 * (cN * (Llen + 7)) :=
    Nat.mul_le_mul_left 4 hact_len
  have hs_act : 4 * (encOracleStepAction encS
      (M.step ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩)).length +
      K + 18 ≤ s := by
    dsimp only [K, x] at h4act ⊢
    omega
  obtain ⟨tT, hT⟩ := oracleStepMachine_action_tail (encS := encS) M inT' outT' flagT scratchT
    hio his hos hof hif hfs w oracle cb s qLen c_t hst hout_t (hbin_all t ht.le)
    (by simpa only [hstepEq] using hbin_all (t + 1) (by omega)) hq_t
    (by simpa only [hstepEq] using hq_all (t + 1) (by omega)) hs_act
  have hsum : 0 + (0 + ((M.macroStep w oracle c_t).queriesMade - c_t.queriesMade)) = dqStep := by
    simp only [dqStep, hstepEq, c_t, Nat.zero_add]
  have hfin : oracleCatCfg w none (M.macroStep w oracle c_t).inPos
      (stepMachineMkWs inT' flagT
        (match (M.macroStep w oracle c_t).state with
          | some s' => encOracleStepInput encS
              ⟨s', inputSymAt w (M.macroStep w oracle c_t).inPos,
                (M.macroStep w oracle c_t).catTape (M.macroStep w oracle c_t).catPos,
                (M.macroStep w oracle c_t).ans[0]?⟩
          | none => oracleHeaderBits (inputSymAt w (M.macroStep w oracle c_t).inPos)
              ((M.macroStep w oracle c_t).catTape (M.macroStep w oracle c_t).catPos)
              (M.macroStep w oracle c_t).ans[0]?)
        (if (M.macroStep w oracle c_t).state.isSome then [true] else []))
      (M.macroStep w oracle c_t).catTape (M.macroStep w oracle c_t).catPos
      (M.macroStep w oracle c_t).out.toList (M.macroStep w oracle c_t).qBuf
      (M.macroStep w oracle c_t).ans = loopCfg (t + 1) := by
    simp only [loopCfg, roundInWord, hstepEq]
  rw [hfin] at hT
  rw [hloop_t]
  exact ⟨_, hsum ▸ hr1o.seq (hr2o.seq hT)⟩

/-- Initialization phase for a compiled `CatalyticOracleStepMachine`: writes the initial state
word and loop flag `[true]`, then fills the initial 6-bit `(inSym, catSym, ansSym)` header. -/
private theorem oracleStepMachine_init_run {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticOracleStepMachine σ) {K : ℕ} (inT' flagT : Fin K) (hif : inT' ≠ flagT)
    {Sw1 Sw2 : Type} (writeInitTM : MultiTapeTM K Bool Sw1) (writeFlagTM : MultiTapeTM K Bool Sw2)
    {tW1 tW2 : ℕ}
    (hW1 : TransformsTapes writeInitTM (fun inp ws => inp = [] ∧ ws inT' = [])
      (fun _ ws ws' e => ws' = Function.update ws inT'
        ([false, false, false, false, false, false] ++ encS M.init) ∧ e = [])
      tW1 (2 * ([false, false, false, false, false, false] ++ encS M.init).length + K + 4))
    (hW2 : TransformsTapes writeFlagTM (fun inp ws => inp = [] ∧ ws flagT = [])
      (fun _ ws ws' e => ws' = Function.update ws flagT [true] ∧ e = [])
      tW2 (2 * ([true] : List Bool).length + K + 4))
    (w τ : List Bool) (oracle : List Bool → Bool) (s qLen : ℕ)
    (hs : 2 * ([false, false, false, false, false, false] ++ encS M.init).length + K + 6 ≤ s) :
    let initCat := (MultiTapeMachine.ofDeterministic (liftClean writeInitTM)).seq
      ((MultiTapeMachine.ofDeterministic (liftClean writeFlagTM)).seq (peekInCatAns inT'))
    OracleCatRuns initCat oracle s τ.length qLen
      (MultiTapeMachine.Config.mk
        (catCfg (State := Unit) w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [])
        (fun _ => ⟨[], [], 0⟩))
      (oracleCatCfg w none ⟨1, by omega⟩
        (stepMachineMkWs inT' flagT (encOracleStepInput encS
          ⟨M.init, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0, none⟩) [true])
        (catalyticTape τ) 0 [] [] []) (tW1 + (tW2 + 10)) 0 := by
  let initWord := [false, false, false, false, false, false] ++ encS M.init
  have hbin0 : IsBinaryCatalytic τ.length (catalyticTape τ) 0 := isBinaryCatalytic_catalyticTape τ
  obtain ⟨ws1, em1, ⟨rfl, rfl⟩, hi1⟩ := CatRuns.of_clean hW1 (s := s) (by omega)
    (ws := fun _ => []) ⟨rfl, rfl⟩ hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  obtain ⟨ws2, em2, ⟨rfl, rfl⟩, hi2⟩ := CatRuns.of_clean hW2 (s := s)
    (by simp only [List.length_cons, List.length_nil]; omega)
    (ws := Function.update (fun _ => []) inT' initWord) ⟨rfl, by simp [hif.symm]⟩
    hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  have hi3 := oracleCatRuns_peekInCatAns inT' (oracle := oracle) (w := w) (s := s) (cb := τ.length)
    (qLen := qLen) (by omega) (inPos := ⟨1, by omega⟩)
    (ws := Function.update (Function.update (fun _ => []) inT' initWord) flagT [true])
    (Or.inr (by simp [hif, initWord])) hbin0 (out := []) (qBuf := []) (ans := []) (Nat.zero_le _)
  have hwsInit : Function.update
      (Function.update (Function.update (fun _ => []) inT' initWord) flagT [true]) inT'
      (oracleHeaderBits (inputSymAt w ⟨1, by omega⟩) (catalyticTape τ 0) ([] : List Bool)[0]? ++
        (Function.update (Function.update (fun _ => []) inT' initWord)
          flagT [true] inT').drop 6) =
      stepMachineMkWs inT' flagT (encOracleStepInput encS
        ⟨M.init, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0, none⟩) [true] := by
    rw [Function.update_comm hif.symm, Function.update_idem, Function.update_of_ne hif,
      Function.update_self, Function.update_comm hif]
    rfl
  rw [List.append_nil] at hi1 hi2
  rw [hwsInit] at hi3
  exact (OracleCatRuns.of_catRuns (oracle := oracle) hi1
      (ch := fun _ => ⟨[], [], 0⟩) (Nat.zero_le _) rfl).seq
    ((OracleCatRuns.of_catRuns (oracle := oracle) hi2
      (ch := fun _ => ⟨[], [], 0⟩) (Nat.zero_le _) rfl).seq hi3)

/-! ### Top-level native compilation theorems -/

/-- **Compiling a `CatalyticOracleStepMachine` into a native `MultiTapeMachine`**: if `M.step`
runs in space linear in `encOracleStepInput`, then one fixed finite-state `(K + 1)`-tape oracle
machine `tm` simulates `M` on every `(w, τ, oracle)` whose run has state encodings `≤ L`,
catalytic head in `[-1, cb]`, and query buffer length `≤ qLen`, maintaining `CleanInWindow` in
`D * (L + 1)`, `IsBinaryCatalytic cb`, query buffer length `≤ qLen`, total oracle query count
at most the abstract `queriesMade`, halting, catalyst restoration, and exact output. -/
private theorem CatalyticOracleStepMachine.exists_native_machine {σ : Type} {encS : σ ↪ List Bool}
    (M : CatalyticOracleStepMachine σ)
    (hstep : ComputableInSpaceWithOutput M.step (encOracleStepInput encS) (encOracleStepAction encS)
      fun x => (encOracleStepInput encS x).length) :
    ∃ (D K : ℕ) (State : Type) (_ : Finite State)
      (tm : MultiTapeMachine (K + 1) Bool State Unit Id),
      ∀ (w τ : List Bool) (oracle : List Bool → Bool) (Llen qLen T : ℕ),
        (∀ t < T, ∃ st, ((M.macroStep w oracle)^[t] (M.initCfg w τ)).state = some st ∧
          ((M.macroStep w oracle)^[t] (M.initCfg w τ)).out = none ∧
          (encS st).length ≤ Llen) →
        (∀ t ≤ T,
          -1 ≤ ((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos ∧
          ((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos ≤ τ.length) →
        (∀ t ≤ T, (((M.macroStep w oracle)^[t] (M.initCfg w τ)).qBuf).length ≤ qLen) →
        ((M.macroStep w oracle)^[T] (M.initCfg w τ)).state = none →
        (∀ t, CleanInWindow (D * (Llen + 1))
          ((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm w τ)).tapes) ∧
        (∀ t, IsBinaryCatalytic τ.length
          (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm w τ)).tapes.workTapes
            (Fin.last K))
          (((stepWithOracle tm oracle)^[t] (catalyticInitOracle tm w τ)).tapes.workTapePos
            (Fin.last K))) ∧
        (∀ t, (((stepWithOracle tm oracle)^[t]
          (catalyticInitOracle tm w τ)).channels ()).queryBuffer.length ≤ qLen) ∧
        (∀ t, (((stepWithOracle tm oracle)^[t]
          (catalyticInitOracle tm w τ)).channels ()).answerPos = 0) ∧
        ∃ Ttm, oracleQueryCount tm oracle Ttm (catalyticInitOracle tm w τ) ≤
            ((M.macroStep w oracle)^[T] (M.initCfg w τ)).queriesMade ∧
          ((stepWithOracle tm oracle)^[Ttm] (catalyticInitOracle tm w τ)).tapes.Halted ∧
          ((stepWithOracle tm oracle)^[Ttm] (catalyticInitOracle tm w τ)).tapes.workTapes
            (Fin.last K) = ((M.macroStep w oracle)^[T] (M.initCfg w τ)).catTape ∧
          ((stepWithOracle tm oracle)^[Ttm] (catalyticInitOracle tm w τ)).tapes.output =
            ((M.macroStep w oracle)^[T] (M.initCfg w τ)).out.toList := by
  obtain ⟨cN, k0, k1, State0, _, StateW, _, tmW, inT, outT, hne, hlen0, htrW⟩ :=
    exists_onWords_of_computableInSpaceWithOutput hstep
  let K := (k1 + 1 + 2) + 2
  let inT' : Fin K := inT.castAdd 2
  let outT' : Fin K := outT.castAdd 2
  let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
  let scratchT : Fin K := Fin.natAdd (k1 + 1 + 2) 1
  have hio : inT' ≠ outT' := (Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne
  have his : inT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hos : outT' ≠ scratchT := Fin.castAdd_ne_natAdd _ _
  have hif : inT' ≠ flagT := Fin.castAdd_ne_natAdd _ _
  let initWord := [false, false, false, false, false, false] ++ encS M.init
  obtain ⟨Sw1, _, writeInitTM, tW1, hW1⟩ := exists_writeConstTape (K := K) initWord inT'
  obtain ⟨Sw2, _, writeFlagTM, tW2, hW2⟩ := exists_writeConstTape (K := K) [true] flagT
  let initCat := (MultiTapeMachine.ofDeterministic (liftClean writeInitTM)).seq
    ((MultiTapeMachine.ofDeterministic (liftClean writeFlagTM)).seq (peekInCatAns inT'))
  let roundBody :=
    (MultiTapeMachine.ofDeterministic (liftClean (tmW.extendTapes (Fin.castAddEmb 2)))).seq
      ((MultiTapeMachine.ofDeterministic
        (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb inT')))).seq
        (oracleRoundTail inT' outT' flagT scratchT hio his hos))
  let tm := initCat.seq (RepeatUntilBlank.startAtCheck flagT.castSucc roundBody)
  let D := 2 * initWord.length + 5 * cN * 7 + 6 * K + 3 * k1 + 80
  refine ⟨D, K, _, inferInstance, tm, fun w τ oracle Llen qLen T hpre hpos hq_all hhalt => ?_⟩
  let s := D * (Llen + 1)
  have hBs : 2 * initWord.length + 5 * cN * (Llen + 7) + 4 * (Llen + 6) +
      6 * K + 3 * k1 + 40 ≤ s := by
    dsimp only [s, D]
    nlinarith
  have hbin_all := oracleStepMachine_isBinaryCatalytic_all M w τ oracle τ.length T rfl
    (fun t ht => let ⟨st, hst, _, _⟩ := hpre t ht; ⟨st, hst⟩) hpos
  have hInit := oracleStepMachine_init_run (encS := encS) M inT' flagT hif writeInitTM writeFlagTM
    hW1 hW2 w τ oracle s qLen (by dsimp only [initWord] at hBs; omega)
  let roundInWord (r : ℕ) : List Bool :=
    let c_r := (M.macroStep w oracle)^[r] (M.initCfg w τ)
    match c_r.state with
    | some s' => encOracleStepInput encS ⟨s', inputSymAt w c_r.inPos, c_r.catTape c_r.catPos,
        c_r.ans[0]?⟩
    | none => oracleHeaderBits (inputSymAt w c_r.inPos) (c_r.catTape c_r.catPos) c_r.ans[0]?
  let loopCfg (r : ℕ) : MultiTapeMachine.Config (K + 1) Bool Unit Unit w :=
    let c_r := (M.macroStep w oracle)^[r] (M.initCfg w τ)
    oracleCatCfg w none c_r.inPos
      (stepMachineMkWs inT' flagT (roundInWord r) (if c_r.state.isSome then [true] else []))
      c_r.catTape c_r.catPos c_r.out.toList c_r.qBuf c_r.ans
  let dqStep (r : ℕ) := ((M.macroStep w oracle)^[r + 1] (M.initCfg w τ)).queriesMade -
    ((M.macroStep w oracle)^[r] (M.initCfg w τ)).queriesMade
  have hRound : ∀ i < T, ((loopCfg i).tapes.workTapeSymbols flagT.castSucc).isSome = true ∧
      ∃ tR, OracleCatRuns roundBody oracle s τ.length qLen (loopCfg i) (loopCfg (i + 1))
        tR (dqStep i) := fun i hi => by
    obtain ⟨st, hst, hout_i, hlen_st⟩ := hpre i hi
    exact oracleStepMachine_round_step M tmW inT outT hne hlen0 htrW w τ oracle Llen τ.length s
      qLen T (by omega) hbin_all hq_all hi hst hout_i hlen_st
  choose tR hRoundRuns using fun i (hi : i < T) => (hRound i hi).2
  let Bmax := (Finset.range T).sup fun i => if h : i < T then tR i h else 0
  obtain ⟨tLoop, _, hLoopRun⟩ := OracleCatRuns.whileLoop flagT.castSucc loopCfg T Bmax
    (fun i => if h : i < T then tR i h else 0) dqStep
    (fun i hi => ⟨(hRound i hi).1, by simpa [hi] using hRoundRuns i hi,
      Finset.le_sup (f := fun j => if h : j < T then tR j h else 0) (Finset.mem_range.mpr hi)⟩)
    (by simp [loopCfg, hhalt, Cfg.workTapeSymbols, oracleCatCfg, catCfg, stepMachineMkWs,
      hif.symm, tapeOfList])
    (oracleCatSafe_oracleCatCfg (hbin_all T le_rfl) (hq_all T le_rfl))
  have hloop0 : loopCfg 0 = oracleCatCfg w none ⟨1, by omega⟩
      (stepMachineMkWs inT' flagT (encOracleStepInput encS
        ⟨M.init, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0, none⟩) [true])
      (catalyticTape τ) 0 [] [] [] := by
    simp [loopCfg, roundInWord, CatalyticOracleStepMachine.initCfg]
  rw [hloop0] at hLoopRun
  have hFull := hInit.seq hLoopRun
  have hinit_eq : cfgWithState
      (MultiTapeMachine.Config.mk
        (catCfg (State := Unit) w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [])
        (fun _ => ⟨[], [], 0⟩)) (some tm.initial) = catalyticInitOracle tm w τ := by
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl) <;>
      induction i using Fin.lastCases <;>
      simp [cfgWithState, catCfg, Cfg.withState, catalyticInitOracle]
  refine ⟨fun t => (hinit_eq ▸ hFull.safe_all t).1.1,
    fun t => (hinit_eq ▸ hFull.safe_all t).1.2, fun t => (hinit_eq ▸ hFull.safe_all t).2.1,
    fun t => (hinit_eq ▸ hFull.safe_all t).2.2,
    tW1 + (tW2 + 10) + tLoop, ?_, ?_, ?_, ?_⟩
  · rw [← hinit_eq]
    exact hFull.qcount.trans_eq (by
      dsimp only [dqStep]
      simp only [Nat.zero_add, queriesMade_sum_eq])
  · change ((stepWithOracle tm oracle)^[_] (catalyticInitOracle tm w τ)).tapes.state = none
    rw [← hinit_eq, hFull.run_eq]
    rfl
  · rw [← hinit_eq, hFull.run_eq]
    simp [loopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState]
  · rw [← hinit_eq, hFull.run_eq]
    simp [loopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState]

/-- **Compiling a `CatalyticOracleStepMachine` into `CSPACEWithPromiseOracle`**: if `M.step` runs
in space linear in `encOracleStepInput`, `c n ≤ 2 ^ (D₀ * (L n + 1))`, and for every admissible
oracle solving `Q` the run halts deciding `A` within state-encoding length `L`, catalytic head in
`[-1, c]`, and query buffer length `≤ qLen` while restoring the catalytic tape identically, then
`A ∈ CSPACEWithPromiseOracle enc (fun n => D * (L n + 1)) c qLen Q`. -/
theorem CatalyticOracleStepMachine.mem_CSPACEWithPromiseOracle {α σ : Type} {enc : α ↪ List Bool}
    {encS : σ ↪ List Bool} (M : CatalyticOracleStepMachine σ) {A : Set α}
    {Q : PromiseProblem (List Bool)}
    (hstep : ComputableInSpaceWithOutput M.step (encOracleStepInput encS) (encOracleStepAction encS)
      fun x => (encOracleStepInput encS x).length)
    (L c qLen : ℕ → ℕ)
    (haddr : ∃ D₀ : ℕ, ∀ n, c n ≤ 2 ^ (D₀ * (L n + 1)))
    (hrun : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∀ oracle : List Bool → Bool, Q.SolvedBy oracle →
        ∃ T,
          (∀ t < T, ∃ st, ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).state = some st ∧
            ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).out = none ∧
            (encS st).length ≤ L (enc a).length) ∧
          (∀ t ≤ T,
            -1 ≤ ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).catPos ∧
            ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).catPos ≤ c (enc a).length) ∧
          (∀ t ≤ T, (((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).qBuf).length ≤
            qLen (enc a).length) ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).state = none ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).catTape = catalyticTape τ ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).out =
            some (open scoped Classical in decide (a ∈ A))) :
    ∃ D : ℕ, A ∈ CSPACEWithPromiseOracle enc (fun n => D * (L n + 1)) c qLen Q := by
  obtain ⟨D₀, hD₀⟩ := haddr
  obtain ⟨D, K, State, hFin, tm, htm⟩ := M.exists_native_machine hstep
  refine ⟨max D D₀, fun n => (hD₀ n).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_right D D₀))),
    K, State, hFin, tm, fun a τ hτ oracle hadm => ?_⟩
  obtain ⟨T, hpre, hpos, hqbuf, hhalt, hrest, hout⟩ := hrun a τ hτ oracle hadm
  obtain ⟨hclean, hcat, hq, hans, Ttm, _, hTtm, hcatT, houtT⟩ :=
    htm (enc a) τ oracle (L (enc a).length) (qLen (enc a).length) T hpre
      (by simpa only [hτ] using hpos) hqbuf hhalt
  exact ⟨fun t i => (hclean t i).trans (Nat.mul_le_mul_right _ (le_max_left D D₀)),
    by simpa only [hτ] using hcat, hq, hans, Ttm, hTtm, hcatT.trans hrest, by simp [houtT, hout]⟩

/-- **Compiling a single-query universally restoring `CatalyticOracleStepMachine` into
`CSPACEWithSinglePromiseOracleQuery`** (matching the §3 remark in [KouckyMertzPyneSami2025]). -/
theorem CatalyticOracleStepMachine.mem_CSPACEWithSinglePromiseOracleQuery {α σ : Type}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool} (M : CatalyticOracleStepMachine σ) {A : Set α}
    {Q : PromiseProblem (List Bool)}
    (hstep : ComputableInSpaceWithOutput M.step (encOracleStepInput encS) (encOracleStepAction encS)
      fun x => (encOracleStepInput encS x).length)
    (L c qLen : ℕ → ℕ)
    (haddr : ∃ D₀ : ℕ, ∀ n, c n ≤ 2 ^ (D₀ * (L n + 1)))
    (hrun : ∀ (a : α) (τ : List Bool), τ.length = c (enc a).length →
      ∀ oracle : List Bool → Bool,
        ∃ T,
          (∀ t < T, ∃ st, ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).state = some st ∧
            ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).out = none ∧
            (encS st).length ≤ L (enc a).length) ∧
          (∀ t ≤ T,
            -1 ≤ ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).catPos ∧
            ((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).catPos ≤ c (enc a).length) ∧
          (∀ t ≤ T, (((M.macroStep (enc a) oracle)^[t] (M.initCfg (enc a) τ)).qBuf).length ≤
            qLen (enc a).length) ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).queriesMade ≤ 1 ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).state = none ∧
          ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).catTape = catalyticTape τ ∧
          (Q.SolvedBy oracle →
            ((M.macroStep (enc a) oracle)^[T] (M.initCfg (enc a) τ)).out =
              some (open scoped Classical in decide (a ∈ A)))) :
    ∃ D : ℕ, A ∈ CSPACEWithSinglePromiseOracleQuery enc (fun n => D * (L n + 1)) c qLen Q := by
  obtain ⟨D₀, hD₀⟩ := haddr
  obtain ⟨D, K, State, hFin, tm, htm⟩ := M.exists_native_machine hstep
  refine ⟨max D D₀, fun n => (hD₀ n).trans (Nat.pow_le_pow_right (by omega)
      (Nat.mul_le_mul_right _ (le_max_right D D₀))),
    K, State, hFin, tm, fun a τ hτ oracle => ?_⟩
  obtain ⟨T, hpre, hpos, hqbuf, hq1, hhalt, hrest, hout⟩ := hrun a τ hτ oracle
  obtain ⟨hclean, hcat, hq, hans, Ttm, hqc, hTtm, hcatT, houtT⟩ :=
    htm (enc a) τ oracle (L (enc a).length) (qLen (enc a).length) T hpre
      (by simpa only [hτ] using hpos) hqbuf hhalt
  exact ⟨fun t i => (hclean t i).trans (Nat.mul_le_mul_right _ (le_max_left D D₀)),
    by simpa only [hτ] using hcat, hq, hans, Ttm, hqc.trans hq1, hTtm, hcatT.trans hrest,
    fun hadm => by simp [houtT, hout hadm]⟩

end Cslib.Complexity.CatalyticStep
