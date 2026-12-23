/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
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
  rcases le_or_gt r t with hr | hr
  · exact h.safe r hr
  · rw [show r = (r - t) + t by omega, Function.iterate_add_apply,
      stepWithOracle_iterate_of_halt tm oracle (h.run_eq ▸ rfl) (r - t)]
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

private theorem OracleCatRuns.embed_left {k : ℕ} {S₀ S₁ : Type}
    {tm₀ : MultiTapeMachine (k + 1) Bool S₀ Unit Id}
    {mach : MultiTapeMachine (k + 1) Bool (S₀ ⊕ S₁) Unit Id} {next : S₁}
    (htr : ∀ q sym wk ans,
      mach.tr (.inl q) sym wk ans = Sequential.leftAction next (tm₀.tr q sym wk ans))
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen t₀ dq₀ : ℕ}
    {c₀ c₁ : MultiTapeMachine.Config (k + 1) Bool Unit Unit w}
    (h₀ : OracleCatRuns tm₀ oracle s cb qLen c₀ c₁ t₀ dq₀) :
    ∃ u ≤ t₀,
      (stepWithOracle mach oracle)^[u] (handOverCfg next (cfgWithState c₀ (some tm₀.initial))) =
        cfgWithState c₁ (some (.inr next)) ∧
      (∀ r ≤ u, OracleCatSafe s cb qLen
        ((stepWithOracle mach oracle)^[r]
          (handOverCfg next (cfgWithState c₀ (some tm₀.initial))))) ∧
      oracleQueryCount mach oracle u (handOverCfg next (cfgWithState c₀ (some tm₀.initial))) ≤
        dq₀ := by
  let cfg₀ := cfgWithState c₀ (some tm₀.initial)
  obtain ⟨u, hu, huhalt, hulive⟩ := oracleCatRuns_exists_first_halt (cfg := cfg₀)
    (show ((stepWithOracle tm₀ oracle)^[t₀] cfg₀).tapes.state = none from h₀.run_eq ▸ rfl)
  obtain ⟨hpre, hqpre⟩ := stepWithOracle_leftAction_iterate tm₀ mach next htr oracle cfg₀ u hulive
  have huEq : (stepWithOracle tm₀ oracle)^[u] cfg₀ = cfgWithState c₁ none := by
    have hfix := stepWithOracle_iterate_of_halt tm₀ oracle huhalt (t₀ - u)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hu] at hfix
    exact hfix.symm.trans h₀.run_eq
  refine ⟨u, hu, hpre.trans (congrArg (handOverCfg next) huEq), fun r hru => ?_, ?_⟩
  · rw [(stepWithOracle_leftAction_iterate tm₀ mach next htr oracle cfg₀ r
      (fun j hj => hulive j (lt_of_lt_of_le hj hru))).1]
    exact h₀.safe_all r
  · have hqle : oracleQueryCount tm₀ oracle u cfg₀ ≤ oracleQueryCount tm₀ oracle t₀ cfg₀ := by
      rw [show t₀ = u + (t₀ - u) by omega, oracleQueryCount_add]
      exact Nat.le_add_right _ _
    exact hqpre ▸ hqle.trans h₀.qcount

/-- Sequential composition of two `OracleCatRuns` via `MultiTapeMachine.seq`. -/
private theorem OracleCatRuns.seq {k : ℕ} {S₀ S₁ : Type}
    {tm₀ : MultiTapeMachine (k + 1) Bool S₀ Unit Id}
    {tm₁ : MultiTapeMachine (k + 1) Bool S₁ Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen t₀ t₁ dq₀ dq₁ : ℕ}
    {c₀ c₁ c₂ : MultiTapeMachine.Config (k + 1) Bool Unit Unit w}
    (h₀ : OracleCatRuns tm₀ oracle s cb qLen c₀ c₁ t₀ dq₀)
    (h₁ : OracleCatRuns tm₁ oracle s cb qLen c₁ c₂ t₁ dq₁) :
    OracleCatRuns (tm₀.seq tm₁) oracle s cb qLen c₀ c₂ (t₀ + t₁) (dq₀ + dq₁) := by
  have hstart : cfgWithState c₀ (some (tm₀.seq tm₁).initial) =
      handOverCfg tm₁.initial (cfgWithState c₀ (some tm₀.initial)) := rfl
  obtain ⟨u, hu, hpre, hs_pre, hq_pre⟩ := h₀.embed_left (mach := tm₀.seq tm₁) (next := tm₁.initial)
    fun _ _ _ _ => rfl
  have hright (m : ℕ) : (stepWithOracle (tm₀.seq tm₁) oracle)^[m]
      (cfgWithState c₁ (some (.inr tm₁.initial))) =
      Sequential.right ((stepWithOracle tm₁ oracle)^[m] (cfgWithState c₁ (some tm₁.initial))) ∧
      oracleQueryCount (tm₀.seq tm₁) oracle m (cfgWithState c₁ (some (.inr tm₁.initial))) =
      oracleQueryCount tm₁ oracle m (cfgWithState c₁ (some tm₁.initial)) := by
    have hr := Sequential.runConfigFrom_right (spec := fun _ : Unit × List Bool => List Bool)
      tm₀ tm₁ pure (fun _ _ => rfl) (fun op x => OracleComp.query (op, x)) m
      (cfgWithState c₁ (some tm₁.initial))
    refine ⟨?_, ?_⟩
    · change (stepWithOracle (tm₀.seq tm₁) oracle)^[m]
        (Sequential.right (cfgWithState c₁ (some tm₁.initial))) = _
      rw [stepWithOracle_iterate_eq_interpret_runConfigFrom,
        stepWithOracle_iterate_eq_interpret_runConfigFrom, hr, OracleComp.interpret_map]
      rfl
    · change (OracleComp.queriesWith _ ((tm₀.seq tm₁).runConfigFrom _ _ m
        (Sequential.right (cfgWithState c₁ (some tm₁.initial))))).length = _
      rw [hr, OracleComp.queriesWith_map]
      rfl
  refine ⟨?_, fun r _ => ?_, ?_⟩
  · rw [hstart, show t₀ + t₁ = ((t₀ - u) + t₁) + u by omega, Function.iterate_add_apply, hpre,
      (hright _).1, Function.iterate_add_apply, h₁.run_eq,
      stepWithOracle_iterate_of_halt tm₁ oracle rfl (t₀ - u)]
    rfl
  · rw [hstart]
    exact (le_or_gt r u).elim (hs_pre r) fun _ => by
      rw [show r = (r - u) + u by omega, Function.iterate_add_apply, hpre, (hright _).1]
      exact h₁.safe_all (r - u)
  · rw [hstart, show t₀ + t₁ = u + (t₁ + (t₀ - u)) by omega, oracleQueryCount_add, hpre,
      (hright _).2, oracleQueryCount_add, h₁.run_eq,
      oracleQueryCount_of_halt tm₁ oracle (cfg := cfgWithState c₂ none) rfl (t₀ - u)]
    exact Nat.add_zero _ ▸ Nat.add_le_add hq_pre h₁.qcount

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
    dsimp only [stepWithOracle, oracleQueryCount, runConfigFrom, cfgWithState, Cfg.withState, loop,
      RepeatUntilBlank.startAtCheck, MultiTapeMachine.repeatUntilBlank,
      RepeatUntilBlank.checkAction, pure]
    refine ⟨?_, by simp⟩
    rw [Config.step_idle]
    rfl
  have hrec (n : ℕ) (hn : n ≤ T) : ∃ τ ≤ n * (B + 1),
      (stepWithOracle loop oracle)^[τ] (cfgWithState (cfg 0) (some (.inr ()))) =
        cfgWithState (cfg n) (some (.inr ())) ∧
      (∀ r ≤ τ, OracleCatSafe s cb qLen
        ((stepWithOracle loop oracle)^[r] (cfgWithState (cfg 0) (some (.inr ()))))) ∧
      oracleQueryCount loop oracle τ (cfgWithState (cfg 0) (some (.inr ()))) ≤
        ∑ i ∈ Finset.range n, dqB i := by
    induction n with
    | zero =>
      refine ⟨0, Nat.zero_le _, rfl, fun r hr => ?_, by simp [oracleQueryCount, runConfigFrom]⟩
      obtain rfl := Nat.eq_zero_of_le_zero hr
      rcases T.eq_zero_or_pos with rfl | hpos
      · obtain ⟨⟨hs1, hs2⟩, hs3, hs4⟩ := hsafeT
        exact ⟨⟨hs1, hs2⟩, hs3, hs4⟩
      · obtain ⟨_, hbody0, _⟩ := hround 0 hpos
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hbody0.safe 0 (Nat.zero_le _)
        exact ⟨⟨h1, h2⟩, h3, h4⟩
    | succ n ih =>
      obtain ⟨τ, hτle, hτ, hsafe_pre, hq_pre⟩ := ih (by omega)
      obtain ⟨hflag, hbody, htBle⟩ := hround n (by omega)
      obtain ⟨_, hb⟩ := Option.isSome_iff_exists.mp hflag
      obtain ⟨u, hu, hpre, hs_u, hq_u⟩ := hbody.embed_left (mach := loop) (next := ())
        fun _ _ _ _ => rfl
      have hstep0 : stepWithOracle loop oracle (cfgWithState (cfg n) (some (.inr ()))) =
          handOverCfg () (cfgWithState (cfg n) (some body.initial)) := by
        rw [(hcheck (cfg n)).1, hb]
        rfl
      refine ⟨τ + (1 + u), by nlinarith, ?_,
        fun r hr => (le_or_gt r τ).elim (hsafe_pre r) fun _ => ?_, ?_⟩
      · rw [Nat.add_comm τ, Function.iterate_add_apply, hτ, Nat.add_comm 1 u,
          Function.iterate_add_apply, Function.iterate_one, hstep0, hpre]
      · rw [show r = ((r - τ - 1) + 1) + τ by omega, Function.iterate_add_apply, hτ,
          Function.iterate_add_apply, Function.iterate_one, hstep0]
        exact hs_u _ (by omega)
      · rw [oracleQueryCount_add, hτ, oracleQueryCount_add, (hcheck (cfg n)).2, Nat.zero_add,
          Function.iterate_one, hstep0, Finset.sum_range_succ]
        exact Nat.add_le_add hq_pre hq_u
  obtain ⟨τ, hτle, hτ, hsafe, hq⟩ := hrec T le_rfl
  have hfin : (stepWithOracle loop oracle)^[τ + 1] (cfgWithState (cfg 0) (some (.inr ()))) =
      cfgWithState (cfg T) none := by
    rw [Nat.add_comm τ 1, Function.iterate_add_apply, hτ, Function.iterate_one, (hcheck (cfg T)).1,
      Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hend)]
    rfl
  refine ⟨τ + 1, by omega, hfin, fun r hr => (lt_or_eq_of_le hr).elim
      (fun h1 => hsafe r (Nat.le_of_lt_succ h1)) fun h1 => ?_, ?_⟩
  · change OracleCatSafe s cb qLen
      ((stepWithOracle loop oracle)^[r] (cfgWithState (cfg 0) (some (.inr ()))))
    rwa [h1, hfin]
  · change oracleQueryCount loop oracle (τ + 1)
      (cfgWithState (cfg 0) (some (.inr ()))) ≤ _
    rwa [oracleQueryCount_add, hτ, (hcheck (cfg T)).2, Nat.add_zero]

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
  simp [Transducer.run_cons, drop7Slot6T_run_seven,
    show ∀ b, drop7Slot6T.step 0 b = (1, []) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 1 b = (2, []) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 2 b = (3, []) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 3 b = (4, []) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 4 b = (5, [false, false]) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 5 b = (6, [false, false]) from fun _ => rfl,
    show ∀ b, drop7Slot6T.step 6 b = (7, [false, false]) from fun _ => rfl]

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
  refine (((drop7Slot6T.computesTidily v).onWords true).extendTapes e).imp
    (fun _ ws ⟨h1, h0, h2⟩ => funext fun j => by fin_cases j <;> simp [e, threeTapes, h0, h1, h2])
    (fun _ ws ws' _ ⟨h1, h0, h2⟩ ⟨⟨hv, he⟩, hx⟩ => ⟨funext fun l => ?_, he⟩) le_rfl
    (by
      have hcard := Fintype.card_le_of_embedding e
      simp only [Fintype.card_fin, show drop7Slot6T.q₀ = 0 from rfl] at hcard ⊢
      omega)
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    have hj := congrFun hv j
    fin_cases j <;>
      simpa [e, threeTapes, show drop7Slot6T.q₀ = 0 from rfl, h1, h2, hio.symm, his.symm] using hj
  · rw [hx l hl, Function.update_of_ne (show l ≠ inT from fun h => hl ⟨0, h.symm⟩)]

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
    OracleCatSteps tm oracle s cb qLen c₀ c₂ (t + 1) (dq + dq1) where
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
    rw [show t + 1 = 1 + t by omega, oracleQueryCount_add, Function.iterate_one, hstep,
      Nat.add_comm dq dq1]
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

private theorem update6_tapeOfList (b0 b1 b2 b3 b4 b5 : Bool) (l : List Bool) :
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
    have hlen6 : [b0, b1, b2, b3, b4, b5].length = 6 := rfl
    rw [List.getElem?_append_right (by omega), List.getElem?_drop, hlen6]
    exact congrArg (l[·]?) (by omega)

private def oracleCleanCfg {K : ℕ} {S : Type} (w : List Bool) (q : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool) (catTape : ℤ → Option Bool)
    (t : Fin K) (f : ℤ → Option Bool) (p catPos : ℤ) (out qBuf ans : List Bool) :
    MultiTapeMachine.Config (K + 1) Bool S Unit w :=
  ⟨catWorkCfg w q inPos
    (Function.update (Fin.lastCases catTape fun i => tapeOfList (ws i)) t.castSucc f)
    t p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩

private theorem oracleCleanCfg_zero {K : ℕ} {S : Type} (w : List Bool) (q₁ : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool)
    (t : Fin K) (catTape : ℤ → Option Bool) (catPos : ℤ) (out qBuf ans : List Bool) :
    cfgWithState (oracleCatCfg w (none : Option Unit) inPos ws catTape catPos out qBuf ans) q₁ =
      oracleCleanCfg w q₁ inPos ws catTape t (tapeOfList (ws t)) 0 catPos out qBuf ans := by
  refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
    (funext fun i => ?_) rfl) rfl
  · by_cases hi : i = t.castSucc <;>
      simp [cfgWithState, oracleCatCfg, oracleCleanCfg, catCfg, Cfg.withState, catWorkCfg, hi]
  · by_cases hi : i = t.castSucc <;>
      simp [cfgWithState, oracleCatCfg, oracleCleanCfg, catCfg, Cfg.withState, catWorkCfg, hi]

private theorem stepWithOracle_of_step {k : ℕ} {State : Type} {w : List Bool}
    (tm : MultiTapeMachine (k + 1) Bool State Unit Id) (oracle : List Bool → Bool)
    {cfg : MultiTapeMachine.Config (k + 1) Bool State Unit w} {q : State}
    {act : Turing.Action (k + 1) Bool State} {sym : Unit → Option Bool} {mv : Unit → SignType}
    (hs : cfg.tapes.state = some q)
    (htr : tm.tr q cfg.tapes.inputSymbol cfg.tapes.workTapeSymbols cfg.answerSymbols =
      .step act sym mv) :
    stepWithOracle tm oracle cfg = cfg.step act sym mv ∧
      oracleQueryCount tm oracle 1 cfg ≤ 0 :=
  ⟨by simp [stepWithOracle, hs, htr], by simp [oracleQueryCount, runConfigFrom, hs, htr]⟩

private theorem OracleCatSteps.cleanAct {K : ℕ} {S : Type}
    {tm : MultiTapeMachine (K + 1) Bool S Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen n dq : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    {t : Fin K} {f : ℤ → Option Bool} {p catPos : ℤ} {out qBuf qBuf' ans : List Bool}
    {wCell : Option (Option Bool)} {d : SignType} {qSym : Option Bool}
    {fin : MultiTapeMachine.Config (K + 1) Bool S Unit w}
    (htr : tm.tr q
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).tapes.inputSymbol
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).tapes.workTapeSymbols
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).answerSymbols =
      .step (singleTapeAct t.castSucc wCell d q') (fun _ => qSym) (fun _ => 0))
    (p' : ℤ) (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos)
    (hq : qBuf.length ≤ qLen) (hp' : p + (d : ℤ) = p') (hq' : qBuf ++ qSym.toList = qBuf')
    (hrest : OracleCatSteps tm oracle s cb qLen
      (oracleCleanCfg w q' inPos ws catTape t (wCell.elim f (Function.update f p)) p' catPos
        out qBuf' ans) fin n dq) :
    OracleCatSteps tm oracle s cb qLen
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans) fin (n + 1) dq := by
  let cfg := oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans
  obtain ⟨hstep, hq1⟩ := stepWithOracle_of_step tm oracle (cfg := cfg) rfl htr
  have hstep' : stepWithOracle tm oracle cfg =
      oracleCleanCfg w q' inPos ws catTape t (wCell.elim f (Function.update f p)) p' catPos
        out qBuf' ans := by
    refine hstep.trans ?_
    rw [← hp', ← hq']
    simp only [cfg, oracleCleanCfg, catWorkCfg, Config.step, Action.apply, singleTapeAct,
      SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl (moveInputPos_zero inPos)
      (funext fun i => by by_cases hi : i = t.castSucc <;> cases wCell <;> simp [hi])
      (funext fun i => by by_cases hi : i = t.castSucc <;> simp [hi])
      (List.append_nil _)) (funext fun _ => rfl)
  exact OracleCatSteps.step hstep' hq1
    ⟨catSafe_catWorkCfg hp (by simpa [(Fin.castSucc_ne_last t).symm] using hbin), hq, rfl⟩ hrest

private theorem OracleCatSteps.cleanMove {K : ℕ} {S : Type}
    {tm : MultiTapeMachine (K + 1) Bool S Unit Id} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen n dq : ℕ} {q : S} {q' : Option S}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    {t : Fin K} {f : ℤ → Option Bool} {p catPos : ℤ} {out qBuf qBuf' ans : List Bool}
    {d : SignType} {qSym : Option Bool}
    {fin : MultiTapeMachine.Config (K + 1) Bool S Unit w}
    (htr : tm.tr q
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).tapes.inputSymbol
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).tapes.workTapeSymbols
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans).answerSymbols =
      .step (singleTapeAct t.castSucc none d q') (fun _ => qSym) (fun _ => 0))
    (p' : ℤ) (hp : p.natAbs ≤ s) (hbin : IsBinaryCatalytic cb catTape catPos)
    (hq : qBuf.length ≤ qLen) (hp' : p + (d : ℤ) = p') (hq' : qBuf ++ qSym.toList = qBuf')
    (hrest : OracleCatSteps tm oracle s cb qLen
      (oracleCleanCfg w q' inPos ws catTape t f p' catPos out qBuf' ans) fin n dq) :
    OracleCatSteps tm oracle s cb qLen
      (oracleCleanCfg w (some q) inPos ws catTape t f p catPos out qBuf ans) fin (n + 1) dq :=
  .cleanAct htr p' hp hbin hq hp' hq' hrest

/-- Finite control states for `peekInCatAns`: writes the 6-bit `(inSym, catSym, ansSym)` header
onto cells `0..5` of clean tape `inT` and rewinds back to cell `0` (10 steps total). -/
private inductive PeekOracleState : Type where
  | s0
  | w1 (b1 b2 b3 b4 b5 : Bool)
  | w2 (b2 b3 b4 b5 : Bool)
  | w3 (b3 b4 b5 : Bool)
  | w4 (b4 b5 : Bool)
  | w5 (b5 : Bool)
  | r4
  | r3
  | r2
  | r1

private instance : Finite PeekOracleState := by
  let e : PeekOracleState → Fin 10 × Bool × Bool × Bool × Bool × Bool := fun
    | .s0 => (0, false, false, false, false, false) | .w1 a b c d e => (1, a, b, c, d, e)
    | .w2 b c d e => (2, b, c, d, e, false) | .w3 c d e => (3, c, d, e, false, false)
    | .w4 d e => (4, d, e, false, false, false) | .w5 e => (5, e, false, false, false, false)
    | .r4 => (6, false, false, false, false, false) | .r3 => (7, false, false, false, false, false)
    | .r2 => (8, false, false, false, false, false) | .r1 => (9, false, false, false, false, false)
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

/-- Specification of `peekInCatAns`: updates cells `0..5` of clean tape `t` with
`oracleHeaderBits` in 10 steps and 0 oracle queries. -/
private theorem oracleCatRuns_peekInCatAns {K : ℕ} (t : Fin K) {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen : ℕ} (hs : 5 ≤ s) {inPos : Fin (w.length + 2)}
    {ws : Fin K → List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (peekInCatAns t) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos
        (Function.update ws t (oracleHeaderBits (inputSymAt w inPos) (catTape catPos) ans[0]? ++
          (ws t).drop 6)) catTape catPos out qBuf ans) 10 0 := by
  let f6 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (tapeOfList (ws t)) 0 (some (optBit0 (inputSymAt w inPos))))
      1 (some (optBit1 (inputSymAt w inPos)))) 2 (some (optBit0 (catTape catPos))))
      3 (some (optBit1 (catTape catPos)))) 4 (some (optBit0 ans[0]?))) 5 (some (optBit1 ans[0]?))
  have hsteps : OracleCatSteps (peekInCatAns t) oracle s cb qLen
      (oracleCleanCfg w (some .s0) inPos ws catTape t (tapeOfList (ws t)) 0 catPos out qBuf ans)
      (oracleCleanCfg w none inPos ws catTape t f6 0 catPos out qBuf ans) 10 0 := by
    refine .cleanAct (by
        simp only [peekInCatAns, oracleCleanCfg, inputSymbol_eq_inputSymbolAt,
          ← inputSymAt_eq_inputSymbolAt, catWorkCfg, Cfg.workTapeSymbols,
          Function.update_of_ne (Fin.castSucc_ne_last t).symm, Fin.lastCases_last,
          MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol]
        rfl)
      1 (by omega) hbin hq rfl (List.append_nil _)
      (.cleanAct rfl 2 (by omega) hbin hq rfl (List.append_nil _) ?_)
    refine .cleanAct rfl 3 (by omega) hbin hq rfl (List.append_nil _)
      (.cleanAct rfl 4 (by omega) hbin hq rfl (List.append_nil _) ?_)
    refine .cleanAct rfl 5 (by omega) hbin hq rfl (List.append_nil _)
      (.cleanAct rfl 4 (by omega) hbin hq rfl (List.append_nil _) ?_)
    refine .cleanMove rfl 3 (by omega) hbin hq rfl (List.append_nil _)
      (.cleanMove rfl 2 (by omega) hbin hq rfl (List.append_nil _) ?_)
    refine .cleanMove rfl 1 (by omega) hbin hq rfl (List.append_nil _)
      (.cleanMove rfl 0 (by omega) hbin hq rfl (List.append_nil _) ?_)
    exact .refl ⟨catSafe_catWorkCfg (by omega)
      (by simpa [(Fin.castSucc_ne_last t).symm] using hbin), hq, rfl⟩
  refine hsteps.toRuns (oracleCleanCfg_zero ..) ?_
  rw [oracleCleanCfg_zero (t := t)]
  refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_) rfl rfl) rfl
  induction i using Fin.lastCases with
  | last => simp [oracleCleanCfg, catWorkCfg, (Fin.castSucc_ne_last t).symm]
  | cast i =>
    by_cases hi : i = t
    · subst hi
      simp [oracleCleanCfg, catWorkCfg, f6, oracleHeaderBits, update6_tapeOfList]
    · simp [oracleCleanCfg, catWorkCfg, (Fin.castSucc_injective K).ne hi, hi]

/-- Finite control states for `applyOracleAction`: decodes the 2-bit action tag on `outT` and
executes `.halt`, `.emitQueryBit`, `.submitQuery`, or `.cont`, rewinding `outT` back to cell `0`. -/
private inductive ApplyOracleState : Type where
  | readTag0
  | readTag1 (b0 : Bool)
  | readHalt
  | readEmit
  | doSubmit
  | readId0
  | readId1 (id0 : Bool)
  | readFlip (id0 id1 : Bool)
  | readCd0 (id0 id1 flip : Bool)
  | readCd1 (id0 id1 flip cd0 : Bool)
  | applyPhys (id0 id1 flip cd0 cd1 : Bool)
  | rew4
  | rew3
  | rew2
  | rew1

private instance : Finite ApplyOracleState := by
  let e : ApplyOracleState → Fin 15 × Bool × Bool × Bool × Bool × Bool := fun
    | .readTag0 => (0, false, false, false, false, false)
    | .readTag1 a => (1, a, false, false, false, false)
    | .readHalt => (2, false, false, false, false, false)
    | .readEmit => (3, false, false, false, false, false)
    | .doSubmit => (4, false, false, false, false, false)
    | .readId0 => (5, false, false, false, false, false)
    | .readId1 a => (6, a, false, false, false, false)
    | .readFlip a b => (7, a, b, false, false, false)
    | .readCd0 a b c => (8, a, b, c, false, false)
    | .readCd1 a b c d => (9, a, b, c, d, false)
    | .applyPhys a b c d ee => (10, a, b, c, d, ee)
    | .rew4 => (11, false, false, false, false, false)
    | .rew3 => (12, false, false, false, false, false)
    | .rew2 => (13, false, false, false, false, false)
    | .rew1 => (14, false, false, false, false, false)
  let d : Fin 15 × Bool × Bool × Bool × Bool × Bool → ApplyOracleState :=
    fun (k, a, b, c, dd, ee) => match k.val with
      | 0 => .readTag0 | 1 => .readTag1 a | 2 => .readHalt | 3 => .readEmit | 4 => .doSubmit
      | 5 => .readId0 | 6 => .readId1 a | 7 => .readFlip a b | 8 => .readCd0 a b c
      | 9 => .readCd1 a b c dd | 10 => .applyPhys a b c dd ee | 11 => .rew4
      | 12 => .rew3 | 13 => .rew2 | _ => .rew1
  exact Finite.of_injective e (Function.LeftInverse.injective (g := d) fun x => by cases x <;> rfl)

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
        (some (.applyPhys a b c d ((work outC).getD false))))
    | .applyPhys id0 id1 flip cd0 cd1 =>
      let idir := StepDir.ofBits id0 id1
      let cdir := StepDir.ofBits cd0 cd1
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
    (hout : ws outT = v) {catTape : ℤ → Option Bool} {catPos : ℤ} {out qBuf ans : List Bool}
    {q : Option S} {idx : ℕ} (hidx : idx < v.length) :
    (oracleCleanCfg w q inPos ws catTape outT (tapeOfList (ws outT)) idx catPos
      out qBuf ans).tapes.workTapeSymbols outT.castSucc = some (v[idx]'hidx) := by
  simp only [oracleCleanCfg, Cfg.workTapeSymbols, catWorkCfg, Function.update_self, hout,
    tapeOfList]
  exact List.getElem?_eq_getElem hidx

/-- Prepend the two-step header decode (`readTag0 → readTag1 → q₂`) onto an `OracleCatSteps`
chain for `applyOracleAction`. -/
private theorem OracleCatSteps.readTag01 {K : ℕ} {outT flagT : Fin K} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen n dq : ℕ}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {b0 b1 : Bool} {tail : List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out qBuf ans : List Bool}
    {q₂ : Option ApplyOracleState} {d1 : SignType} (p2 : ℤ) (hs : 1 ≤ s)
    (hout : ws outT = b0 :: b1 :: tail)
    (hbin : IsBinaryCatalytic cb catTape catPos) (hq : qBuf.length ≤ qLen)
    (hp2 : 1 + (d1 : ℤ) = p2)
    (hmatch : (match b0, b1 with
        | false, false => ((1 : SignType), some ApplyOracleState.readHalt)
        | false, true => (1, some .readEmit)
        | true, false => (0, some .doSubmit)
        | true, true => (1, some .readId0)) = (d1, q₂))
    {fin : MultiTapeMachine.Config (K + 1) Bool ApplyOracleState Unit w}
    (hrest : OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans)
      fin n dq) :
    OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w (some .readTag0) inPos ws catTape outT (tapeOfList (ws outT)) 0 catPos
        out qBuf ans) fin (n + 2) dq := by
  refine .cleanMove (by
      simp only [applyOracleAction, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        oracleWork_read_out hout (idx := 0) (by simp), List.getElem_cons_zero, Option.getD_some]
      rfl)
    1 (by omega) hbin hq rfl (List.append_nil _) ?_
  exact .cleanMove (by
      have h1 := oracleWork_read_out (w := w) (inPos := inPos) (catTape := catTape)
        (catPos := catPos) (out := out) (qBuf := qBuf) (ans := ans)
        (q := some (ApplyOracleState.readTag1 b0)) hout (idx := 1) (by simp)
      dsimp only [applyOracleAction]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, h1]
      cases b0 <;> cases b1 <;> cases hmatch <;> rfl)
    p2 (by omega) hbin hq hp2 (List.append_nil _) hrest

private theorem oracleCatRuns_of_readTag01_step {K : ℕ} {outT flagT : Fin K}
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen dq : ℕ}
    {inPos : Fin (w.length + 2)} {ws ws1 : Fin K → List Bool} {b0 b1 : Bool} {tail : List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out out1 qBuf qBuf1 ans ans1 : List Bool}
    {q₂ : Option ApplyOracleState} {d1 : SignType} (p2 : ℕ)
    (hs : 1 ≤ s) (hp2s : p2 ≤ s) (hout : ws outT = b0 :: b1 :: tail)
    (hbin : IsBinaryCatalytic cb catTape catPos)
    (hq : qBuf.length ≤ qLen) (hq1 : qBuf1.length ≤ qLen)
    (hp2 : 1 + (d1 : ℤ) = (p2 : ℤ))
    (hmatch : (match b0, b1 with
        | false, false => ((1 : SignType), some ApplyOracleState.readHalt)
        | false, true => (1, some .readEmit)
        | true, false => (0, some .doSubmit)
        | true, true => (1, some .readId0)) = (d1, q₂))
    (hs2 : stepWithOracle (applyOracleAction outT flagT) oracle
        (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans) =
      oracleCleanCfg w (some .rew1) inPos ws1 catTape outT (tapeOfList (ws1 outT)) 1 catPos
        out1 qBuf1 ans1)
    (hdq : oracleQueryCount (applyOracleAction outT flagT) oracle 1
      (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans) ≤
        dq) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos ws1 catTape catPos out1 qBuf1 ans1) 4 dq := by
  have h0 : 0 + dq = dq := Nat.zero_add dq
  refine h0 ▸ OracleCatSteps.toRuns (oracleCleanCfg_zero (t := outT) ..)
    (oracleCleanCfg_zero (t := outT) ..).symm ?_
  refine .readTag01 (d1 := d1) (p2 : ℤ) hs hout hbin hq hp2 hmatch ?_
  refine .step (dq1 := dq) hs2 hdq ⟨catSafe_catWorkCfg (p := p2) (by simpa using hp2s)
    (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin), hq, rfl⟩ ?_
  exact .cleanMove rfl 0 hs hbin hq1 rfl (List.append_nil _)
    (.refl ⟨catSafe_catWorkCfg (by omega)
      (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin), hq1, rfl⟩)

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
  let ws1 := Function.update ws flagT []
  let c2 := oracleCleanCfg (S := ApplyOracleState) w (some .readHalt) inPos ws catTape outT
    (tapeOfList (ws outT)) 2 catPos out qBuf ans
  have s2 : stepWithOracle tm oracle c2 =
      oracleCleanCfg w (some .rew1) inPos ws1 catTape outT (tapeOfList (ws1 outT)) 1 catPos
        (out ++ [b]) qBuf ans := by
    dsimp only [stepWithOracle, tm, applyOracleAction, c2]
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
      oracleWork_read_out (q := some ApplyOracleState.readHalt) hout (idx := 2) (by simp)]
    simp only [oracleCleanCfg, catWorkCfg, Config.step, Action.apply, Option.getD_some,
      Option.toList_none, Option.toList_some, List.append_nil, SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl (moveInputPos_zero inPos) (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl)
    · induction i using Fin.lastCases with
      | last => simp [(Fin.castSucc_ne_last _).symm]
      | cast i =>
        by_cases hif : i = flagT
        · subst hif
          have hupd0 : Function.update (tapeOfList [true]) 0 none = tapeOfList [] := by
            funext z
            rcases z with (_ | n) | n
            · simp [tapeOfList]
            · rw [Int.ofNat_eq_natCast, Function.update_of_ne (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)]
              simp [tapeOfList]
            · simp [tapeOfList]
          simp [ws1, ((Fin.castSucc_injective K).ne hne).symm, hflag, hupd0]
        · by_cases hio : i = outT <;> simp [ws1, Fin.castSucc_inj, hif, hio, hne]
    · induction i using Fin.lastCases with
      | last => simp [(Fin.castSucc_ne_last _).symm]
      | cast i =>
        by_cases hio : i = outT <;> by_cases hif : i = flagT <;>
          simp [Fin.castSucc_inj, hio, hif, hne.symm]
  exact oracleCatRuns_of_readTag01_step 2 (by omega) hs hout hbin hq hq rfl rfl s2
    (by simp [oracleQueryCount, runConfigFrom, applyOracleAction, oracleCleanCfg, catWorkCfg])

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
  have hq' : (qBuf ++ [bit]).length ≤ qLen := by
    simp only [List.length_append, List.length_singleton]
    exact hq
  refine OracleCatSteps.toRuns (oracleCleanCfg_zero (t := outT) ..)
    (oracleCleanCfg_zero (t := outT) ..).symm ?_
  refine .readTag01 (d1 := 1) 2 (by omega) hout hbin (Nat.le_of_succ_le hq) rfl rfl ?_
  refine .cleanMove (by
      simp only [applyOracleAction, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        oracleWork_read_out hout (idx := 2) (by simp), List.cons_append,
        List.getElem_cons_succ, List.getElem_cons_zero, Option.getD_some]
      rfl)
    1 (by omega) hbin (Nat.le_of_succ_le hq) rfl rfl ?_
  exact .cleanMove rfl 0 (by omega) hbin hq' rfl (List.append_nil _)
    (.refl ⟨catSafe_catWorkCfg (by omega)
      (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin), hq', rfl⟩)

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
  let c2 := oracleCleanCfg (S := ApplyOracleState) w (some .doSubmit) inPos ws catTape outT
    (tapeOfList (ws outT)) 1 catPos out qBuf ans
  have s2_step : stepWithOracle tm oracle c2 =
      oracleCleanCfg w (some .rew1) inPos ws catTape outT (tapeOfList (ws outT)) 1 catPos out
        [] [oracle qBuf] := by
    simp only [stepWithOracle, tm, applyOracleAction, c2, oracleCleanCfg, catWorkCfg,
      Config.receive]
    exact MultiTapeMachine.Config.ext rfl (funext fun () => by simp)
  exact oracleCatRuns_of_readTag01_step 1 hs hs hout hbin hq (Nat.zero_le _) rfl rfl s2_step
    (by simp [oracleQueryCount, runConfigFrom, applyOracleAction, oracleCleanCfg, catWorkCfg])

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
  have hneL : outT.castSucc ≠ Fin.last K := Fin.castSucc_ne_last outT
  let mk (q : Option ApplyOracleState) (p : ℤ) :=
    oracleCleanCfg w q inPos ws catTape outT (tapeOfList (ws outT)) p catPos out qBuf ans
  let fin := oracleCleanCfg (S := ApplyOracleState) w none (moveInputPos inPos idir.toSign) ws
    catTape' outT (tapeOfList (ws outT)) 0 (catPos + cdir.toInt) out qBuf ans
  have s7 : stepWithOracle tm oracle
      (mk (some (.applyPhys idir.bit0 idir.bit1 flip cdir.bit0 cdir.bit1)) 5) =
      oracleCleanCfg w (some .rew4) (moveInputPos inPos idir.toSign) ws catTape' outT
        (tapeOfList (ws outT)) 4 (catPos + cdir.toInt) out qBuf ans := by
    have htoInt : (cdir.toSign : ℤ) = cdir.toInt := by cases cdir <;> rfl
    simp only [stepWithOracle, tm, applyOracleAction, StepDir.ofBits_bits, mk, oracleCleanCfg,
      catWorkCfg, Config.step, Action.apply, Option.toList_none, List.append_nil,
      SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl)
    · induction i using Fin.lastCases with
      | last =>
        dsimp only [Cfg.workTapeSymbols, catTape', flipCell]
        rw [Function.update_of_ne hneL.symm, Function.update_self]
        cases flip <;> cases hct : catTape catPos <;>
          simp [Function.update_of_ne hneL.symm, Fin.lastCases_last, hct]
      | cast i => by_cases hi : i = outT <;> simp [Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
    · induction i using Fin.lastCases with
      | last => simp [Function.update_of_ne hneL.symm, htoInt]
      | cast i => by_cases hi : i = outT <;> simp [Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
  have stepRd (idx : ℕ) (b : Bool) (hb : (ws outT)[idx]? = some b)
      {q : ApplyOracleState} {q' : Option ApplyOracleState} {d : SignType} {p' : ℤ} {n : ℕ}
      (hp : (idx : ℤ) ≤ 6) (hp' : (idx : ℤ) + (d : ℤ) = p')
      (h : ∀ iSym wk aSym, tm.tr q iSym (Function.update wk outT.castSucc (some b)) aSym =
        .step (singleTapeAct outT.castSucc none d q') (fun _ => none) (fun _ => 0))
      (hrest : OracleCatSteps tm oracle s cb qLen (mk q' p') fin n 0) :
      OracleCatSteps tm oracle s cb qLen (mk (some q) idx) fin (n + 1) 0 := by
    have hupd : Function.update (mk (some q) idx).tapes.workTapeSymbols outT.castSucc (some b) =
        (mk (some q) idx).tapes.workTapeSymbols :=
      Function.update_eq_self_iff.mpr (by
        simp [mk, Cfg.workTapeSymbols, oracleCleanCfg, catWorkCfg, tapeOfList, hb])
    exact .cleanMove (hupd ▸ h _ _ _) p' (by omega) hbin hq hp' (List.append_nil _) hrest
  refine (?_ : OracleCatSteps tm oracle s cb qLen (mk (some .readTag0) 0) fin 12 0).toRuns
    (oracleCleanCfg_zero ..) (oracleCleanCfg_zero ..).symm
  exact .readTag01 (d1 := 1) (2 : ℕ) (by omega) hout hbin hq rfl rfl <|
    stepRd 2 idir.bit0 (by simp [hout]) (q' := some (.readId1 idir.bit0)) (d := 1) (p' := 3)
      (by omega) rfl (fun _ _ _ => by simp [tm, applyOracleAction]) <|
    stepRd 3 idir.bit1 (by simp [hout]) (q' := some (.readFlip idir.bit0 idir.bit1)) (d := 1)
      (p' := 4) (by omega) rfl (fun _ _ _ => by simp [tm, applyOracleAction]) <|
    stepRd 4 flip (by simp [hout]) (q' := some (.readCd0 idir.bit0 idir.bit1 flip)) (d := 1)
      (p' := 5) (by omega) rfl (fun _ _ _ => by simp [tm, applyOracleAction]) <|
    stepRd 5 cdir.bit0 (by simp [hout]) (q' := some (.readCd1 idir.bit0 idir.bit1 flip cdir.bit0))
      (d := 1) (p' := 6) (by omega) rfl (fun _ _ _ => by simp [tm, applyOracleAction]) <|
    stepRd 6 cdir.bit1 (by simp [hout])
      (q' := some (.applyPhys idir.bit0 idir.bit1 flip cdir.bit0 cdir.bit1)) (d := -1) (p' := 5)
      (by omega) rfl (fun _ _ _ => by simp [tm, applyOracleAction]) <|
    .step (dq1 := 0) s7 (by
        simp [oracleQueryCount, runConfigFrom, tm, applyOracleAction, mk, oracleCleanCfg,
          catWorkCfg])
      ⟨catSafe_catWorkCfg (p := 5) (by omega) (by simpa [hneL.symm] using hbin), hq, rfl⟩ <|
    .cleanMove rfl 3 (by omega) hbin' hq rfl (List.append_nil _) <|
    .cleanMove rfl 2 (by omega) hbin' hq rfl (List.append_nil _) <|
    .cleanMove rfl 1 (by omega) hbin' hq rfl (List.append_nil _) <|
    .cleanMove rfl 0 (by omega) hbin' hq rfl (List.append_nil _) <|
    .refl ⟨catSafe_catWorkCfg (by omega) (by simpa [hneL.symm] using hbin'), hq, rfl⟩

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
    exact fun _ => by simpa [CatalyticOracleStepMachine.initCfg, ← hlen] using
      isBinaryCatalytic_catalyticTape τ
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have ⟨_, _, hprev3⟩ := hprev
    have hp := hpos (t + 1) ht
    obtain ⟨st, hst⟩ := hpre t (by omega)
    rw [Function.iterate_succ_apply'] at hp ⊢
    simp only [CatalyticOracleStepMachine.macroStep, hst] at hp ⊢
    cases hact : M.step ⟨st, inputSymAt w _, _, _⟩ with
    | halt _ | emitQueryBit _ _ | submitQuery _ =>
      rw [hact] at hp
      exact ⟨hp.1, hp.2, hprev3⟩
    | cont _ _ flip _ =>
      rw [hact] at hp
      refine ⟨hp.1, hp.2, ?_⟩
      cases flip
      · exact hprev3
      · obtain ⟨_, _, hflip3⟩ := isBinaryCatalytic_flipCell hprev
        exact hflip3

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
    have hmono (c : CatalyticOracleStepCfg σ w) :
        c.queriesMade ≤ (M.macroStep w oracle c).queriesMade := by
      dsimp only [CatalyticOracleStepMachine.macroStep]
      cases c.state with
      | none => exact le_rfl
      | some st =>
        dsimp only
        cases M.step ⟨st, _, _, _⟩ <;> simp
    have := hmono ((M.macroStep w oracle)^[n] (M.initCfg w τ))
    rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
    omega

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
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ}
    {inPos inPos' : Fin (w.length + 2)} {catTape catTape' : ℤ → Option Bool} {catPos catPos' : ℤ}
    {out' qBuf qBuf' ans ans' actW flagW : List Bool}
    (hbin' : IsBinaryCatalytic cb catTape' catPos') (hq' : qBuf'.length ≤ qLen)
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
  intro outW
  let wsIn := Function.update (Function.update (fun _ => []) flagT flagW) outT' actW
  obtain ⟨_, _, ⟨rfl, rfl⟩, hr3'⟩ := CatRuns.of_clean
    (transformsTapes_drop7Slot6 inT' outT' scratchT hio his hos actW) (s := s) hs1
    (ws := wsIn) ⟨by simp [wsIn], by simp [wsIn, hio, hif], by simp [wsIn, hos.symm, hfs.symm]⟩
    hbin' (w := w) (inPos := inPos') (out := out')
  obtain ⟨_, _, ⟨rfl, rfl⟩, hr4⟩ := CatRuns.of_clean
    (transformsTapes_clearWork_tapeEmb outT' actW) (s := s) hs2
    (ws := Function.update wsIn inT' (drop7Slot6T.run 0 actW))
    (by simp [wsIn, hio.symm]) hbin' (w := w) (inPos := inPos') (out := out')
  have hws4 : Function.update (Function.update wsIn inT' (drop7Slot6T.run 0 actW)) outT' [] =
      stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW := funext fun i => by
    by_cases h1 : i = outT' <;>
      simp [wsIn, stepMachineMkWs, Function.update_apply, h1, hio.symm, hof]
  rw [List.append_nil] at hr3' hr4
  rw [hws4] at hr4
  have hr5 := oracleCatRuns_peekInCatAns inT' (oracle := oracle) (w := w) (s := s) (cb := cb)
    (qLen := qLen) hs3 (inPos := inPos')
    (ws := stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW)
    hbin' (out := out') (ans := ans') hq'
  simp only [stepMachineMkWs, Function.update_self, Function.update_idem] at hr5
  have hRun := hr3.seq
    ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨qBuf', ans', 0⟩) hr3' hq' rfl).seq
      ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨qBuf', ans', 0⟩) hr4 hq' rfl).seq hr5))
  exact ⟨_, by simpa only [stepMachineMkWs, outW, Nat.add_zero] using hRun⟩

/-- Non-halting specialization of `oracleStepMachine_round_tail` when `actW` has a 7-bit header
followed by `encS s'`. -/
private theorem oracleStepMachine_round_tail_keep {σ : Type} {encS : σ ↪ List Bool}
    {K : ℕ} (inT' outT' flagT scratchT : Fin K)
    (hio : inT' ≠ outT') (his : inT' ≠ scratchT) (hos : outT' ≠ scratchT)
    (hof : outT' ≠ flagT) (hif : inT' ≠ flagT) (hfs : flagT ≠ scratchT)
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ}
    {inPos inPos' : Fin (w.length + 2)} {catTape catTape' : ℤ → Option Bool} {catPos catPos' : ℤ}
    {qBuf qBuf' ans ans' actW : List Bool} (s' : σ) {b0 b1 b2 b3 b4 b5 b6 : Bool}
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
  have hdrop : drop7Slot6T.run 0 actW = [false, false, false, false, false, false] ++ encS s' :=
    hactW ▸ drop7Slot6T_run_header ..
  have hdlen : (drop7Slot6T.run 0 actW).length ≤ actW.length := by
    rw [hdrop, hactW]
    simp
  obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail inT' outT' flagT scratchT hio his hos hof hif
    hfs hbin' hq' (by omega) (by omega) (by omega) hr3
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
  simp only [c_next, nextW, actW, x, CatalyticOracleStepMachine.macroStep, hst]
    at hbin_next hq_next ⊢
  let ws0 (a : OracleStepAction σ) :=
    Function.update (Function.update (fun _ : Fin K => ([] : List Bool)) flagT [true]) outT'
      (encOracleStepAction encS a)
  have hs6 : 6 ≤ s := by omega
  rcases hact : M.step ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩ with
    b | ⟨s', bit⟩ | s' | ⟨s', idir, flip, cdir⟩
  · have hactW : encOracleStepAction encS (.halt b) = [false, false, b] := by
      simp [encOracleStepAction]
    simp only [hact, hactW] at hs_act ⊢
    have hdrop : drop7Slot6T.run 0 [false, false, b] = [] := drop7Slot6T_run_halt false false b
    have hr3 := oracleCatRuns_applyOracleAction_halt hof (oracle := oracle) (w := w) (s := s)
      (b := b) (by omega) (inPos := c_t.inPos) (ws := ws0 (.halt b))
      (by simp [ws0, hactW]) (by simp [ws0, hof.symm]) hbin_t (out := [])
      (qBuf := c_t.qBuf) (ans := c_t.ans) hq_t
    rw [List.nil_append, show Function.update (ws0 (.halt b)) flagT [] =
        Function.update (Function.update (fun _ => []) flagT []) outT' [false, false, b] by
      dsimp only [ws0]
      rw [hactW, Function.update_comm hof.symm, Function.update_idem,
        Function.update_comm hof]] at hr3
    simp only [ws0, hactW] at hr3
    have hlen3 : ([false, false, b] : List Bool).length = 3 := rfl
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail inT' outT' flagT scratchT hio his hos hof hif
      hfs hbin_t hq_t
      (by
        rw [hdrop, hlen3, List.length_nil]
        omega)
      (by omega) (by omega) hr3
    rw [hdrop, List.drop_nil, List.append_nil] at hT
    exact ⟨tT, by simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Option.toList_some, Nat.sub_self] using hT⟩
  · have hactW : encOracleStepAction encS (.emitQueryBit s' bit) =
        [false, true, bit, false, false, false, false] ++ encS s' := by
      simp [encOracleStepAction]
    simp only [hact, hactW] at hs_act hq_next ⊢
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT
      scratchT hio his hos hof hif hfs s' rfl hbin_t hq_next hs_act
      (oracleCatRuns_applyOracleAction_emit outT' flagT (rest := encS s') (by omega)
        (ws := ws0 (.emitQueryBit s' bit)) (by simp [ws0, hactW]) hbin_t
        (by simpa using hq_next))
    exact ⟨tT, by simpa only [hout_t, Option.isSome_some, ↓reduceIte, Option.toList_none,
      Nat.sub_self] using hT⟩
  · have hactW : encOracleStepAction encS (.submitQuery s') =
        [true, false, false, false, false, false, false] ++ encS s' := by
      simp [encOracleStepAction]
    simp only [hact, hactW] at hs_act ⊢
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT
      scratchT hio his hos hof hif hfs s' rfl hbin_t (Nat.zero_le _) hs_act
      (oracleCatRuns_applyOracleAction_submit outT' flagT (rest := encS s') (by omega)
        (ws := ws0 (.submitQuery s')) (by simp [ws0, hactW]) hbin_t hq_t)
    exact ⟨tT, by simpa only [hout_t, Option.isSome_some, ↓reduceIte, Option.toList_none,
      Nat.add_sub_cancel_left] using hT⟩
  · have hactW : encOracleStepAction encS (.cont s' idir flip cdir) =
        [true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s' := by
      simp [encOracleStepAction]
    simp only [hact, hactW] at hs_act hbin_next ⊢
    obtain ⟨tT, hT⟩ := oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT
      scratchT hio his hos hof hif hfs s' rfl hbin_next hq_t hs_act
      (oracleCatRuns_applyOracleAction_cont outT' flagT
        (idir := idir) (cdir := cdir) (flip := flip) (rest := encS s') hs6
        (ws := ws0 (.cont s' idir flip cdir)) (by simp [ws0, hactW])
        hbin_t hbin_next hq_t)
    exact ⟨tT, by simpa only [Option.isSome_some, ↓reduceIte, Option.toList_none,
      Nat.sub_self] using hT⟩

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
  have hfs : flagT ≠ scratchT := Fin.ext_iff.not.mpr (by simp [flagT, scratchT])
  let c_t := (M.macroStep w oracle)^[t] (M.initCfg w τ)
  let x : OracleStepInput σ := ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩
  have hx_len : (encOracleStepInput encS x).length ≤ Llen + 6 := by
    simp only [x, length_encOracleStepInput]
    omega
  have hact_len : (encOracleStepAction encS (M.step x)).length ≤ cN * (Llen + 7) :=
    (hlen0 x).trans (Nat.mul_le_mul_left cN (by omega))
  rw [show loopCfg t = oracleCatCfg w none c_t.inPos
      (stepMachineMkWs inT' flagT (encOracleStepInput encS x) [true])
      c_t.catTape c_t.catPos [] c_t.qBuf c_t.ans by
        simp [loopCfg, roundInWord, c_t, hst, hout_t, x]]
  refine ⟨by simp [Cfg.workTapeSymbols, oracleCatCfg, catCfg, stepMachineMkWs, hif.symm,
      tapeOfList], ?_⟩
  have h5assoc : 5 * cN * (Llen + 7) = 5 * (cN * (Llen + 7)) := by ring
  have h1mul : cN * ((encOracleStepInput encS x).length + 1) ≤ cN * (Llen + 7) :=
    Nat.mul_le_mul_left cN (by omega)
  obtain ⟨hr1, hr2⟩ := stepMachine_round_prefix hne (htrW x) w c_t.inPos c_t.catTape c_t.catPos
    (s := s) (cb := cb) (hbin_all t ht.le) (by omega) (by omega)
  have hstepEq : (M.macroStep w oracle)^[t + 1] (M.initCfg w τ) = M.macroStep w oracle c_t :=
    Function.iterate_succ_apply' _ t _
  obtain ⟨tT, hT⟩ := oracleStepMachine_action_tail (encS := encS) M inT' outT' flagT scratchT
    hio his hos hof hif hfs w oracle cb s qLen c_t hst hout_t (hbin_all t ht.le)
    (hstepEq ▸ hbin_all (t + 1) (by omega)) (hq_all t ht.le) (hstepEq ▸ hq_all (t + 1) (by omega))
    (by
      dsimp only [K, x] at hact_len ⊢
      omega)
  dsimp only [loopCfg, roundInWord, dqStep]
  rw [hstepEq]
  have hRun :=
    (OracleCatRuns.of_catRuns (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hr1 (hq_all t ht.le) rfl).seq
      ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hr2
        (hq_all t ht.le) rfl).seq hT)
  exact ⟨_, by simpa only [oracleCatCfg, roundBody, c_t, Nat.zero_add] using hRun⟩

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
  have hbin0 := isBinaryCatalytic_catalyticTape τ
  obtain ⟨_, _, ⟨rfl, rfl⟩, hi1⟩ := CatRuns.of_clean hW1 (s := s) (by omega)
    (ws := fun _ => []) ⟨rfl, rfl⟩ hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  obtain ⟨_, _, ⟨rfl, rfl⟩, hi2⟩ := CatRuns.of_clean hW2 (s := s)
    (show 2 * 1 + K + 4 ≤ s by omega)
    (ws := Function.update (fun _ => []) inT' initWord) ⟨rfl, by simp [hif.symm]⟩
    hbin0 (w := w) (inPos := ⟨1, by omega⟩) (out := [])
  have hi3 := oracleCatRuns_peekInCatAns inT' (oracle := oracle) (w := w) (s := s) (cb := τ.length)
    (qLen := qLen) (by omega) (inPos := ⟨1, by omega⟩)
    (ws := Function.update (Function.update (fun _ => []) inT' initWord) flagT [true])
    hbin0 (out := []) (qBuf := []) (ans := []) (Nat.zero_le _)
  rw [List.append_nil] at hi1 hi2
  have hws_end :
      Function.update
        (Function.update (Function.update (fun _ => []) inT' initWord) flagT [true])
        inT' (oracleHeaderBits (inputSymAt w ⟨1, by omega⟩) (catalyticTape τ 0) ([][0]?) ++
          (Function.update (Function.update (fun _ => []) inT' initWord)
            flagT [true] inT').drop 6) =
      stepMachineMkWs inT' flagT (encOracleStepInput encS
        ⟨M.init, inputSymAt w ⟨1, by omega⟩, catalyticTape τ 0, none⟩) [true] := by
    rw [Function.update_of_ne hif, Function.update_self, Function.update_comm hif,
      Function.update_idem]
    rfl
  rw [hws_end] at hi3
  exact (OracleCatRuns.of_catRuns (ch := fun _ => ⟨[], [], 0⟩) hi1 (Nat.zero_le _) rfl).seq
    ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨[], [], 0⟩) hi2 (Nat.zero_le _) rfl).seq hi3)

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
  obtain ⟨cN, k0, k1, _, _, _, _, tmW, inT, outT, hne, hlen0, htrW⟩ :=
    exists_onWords_of_computableInSpaceWithOutput hstep
  let K := (k1 + 1 + 2) + 2
  let inT' : Fin K := inT.castAdd 2
  let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
  let initWord := [false, false, false, false, false, false] ++ encS M.init
  obtain ⟨_, _, writeInitTM, tW1, hW1⟩ := exists_writeConstTape (K := K) initWord inT'
  obtain ⟨_, _, writeFlagTM, tW2, hW2⟩ := exists_writeConstTape (K := K) [true] flagT
  let tm := ((MultiTapeMachine.ofDeterministic (liftClean writeInitTM)).seq
      ((MultiTapeMachine.ofDeterministic (liftClean writeFlagTM)).seq (peekInCatAns inT'))).seq
    (RepeatUntilBlank.startAtCheck flagT.castSucc
      ((MultiTapeMachine.ofDeterministic (liftClean (tmW.extendTapes (Fin.castAddEmb 2)))).seq
        ((MultiTapeMachine.ofDeterministic
          (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb inT')))).seq
          (oracleRoundTail inT' (outT.castAdd 2) flagT (Fin.natAdd (k1 + 1 + 2) 1)
            ((Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne)
            (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _)))))
  let D := 2 * initWord.length + 5 * cN * 7 + 6 * K + 3 * k1 + 80
  refine ⟨D, K, _, inferInstance, tm, fun w τ oracle Llen qLen T hpre hpos hq_all hhalt => ?_⟩
  have hBs : 2 * initWord.length + 5 * cN * (Llen + 7) + 4 * (Llen + 6) +
      6 * K + 3 * k1 + 40 ≤ D * (Llen + 1) := by
    dsimp only [D]
    nlinarith
  have hbin_all := oracleStepMachine_isBinaryCatalytic_all M w τ oracle τ.length T rfl
    (fun t ht => match hpre t ht with | ⟨st, hst, _, _⟩ => ⟨st, hst⟩) hpos
  let loopCfg (r : ℕ) : MultiTapeMachine.Config (K + 1) Bool Unit Unit w :=
    let c_r := (M.macroStep w oracle)^[r] (M.initCfg w τ)
    oracleCatCfg w none c_r.inPos
      (stepMachineMkWs inT' flagT
        (match c_r.state with
         | some s' => encOracleStepInput encS ⟨s', inputSymAt w c_r.inPos, c_r.catTape c_r.catPos,
             c_r.ans[0]?⟩
         | none => oracleHeaderBits (inputSymAt w c_r.inPos) (c_r.catTape c_r.catPos) c_r.ans[0]?)
        (if c_r.state.isSome then [true] else []))
      c_r.catTape c_r.catPos c_r.out.toList c_r.qBuf c_r.ans
  have hRound (i : ℕ) (hi : i < T) :=
    let ⟨st, hst, hout_i, hlen_st⟩ := hpre i hi
    oracleStepMachine_round_step M tmW inT outT hne hlen0 htrW w τ oracle Llen τ.length
      (D * (Llen + 1)) qLen T (by omega) hbin_all hq_all hi hst hout_i hlen_st
  choose tR hRoundRuns using fun i (hi : i < T) => (hRound i hi).2
  obtain ⟨tLoop, _, hLoopRun⟩ := OracleCatRuns.whileLoop flagT.castSucc loopCfg T
    ((Finset.range T).sup fun i => if h : i < T then tR i h else 0)
    (fun i => if h : i < T then tR i h else 0) _
    (fun i hi => ⟨(hRound i hi).1, by simpa only [hi, ↓reduceDIte] using hRoundRuns i hi,
      Finset.le_sup (f := fun j => if h : j < T then tR j h else 0) (Finset.mem_range.mpr hi)⟩)
    (by
      have hfi : flagT ≠ inT' := (Fin.castAdd_ne_natAdd _ _).symm
      simp [loopCfg, hhalt, Cfg.workTapeSymbols, oracleCatCfg, catCfg, stepMachineMkWs, hfi,
        tapeOfList])
    (oracleCatSafe_oracleCatCfg (hbin_all T le_rfl) (hq_all T le_rfl))
  have hFull := (oracleStepMachine_init_run (encS := encS) M inT' flagT (Fin.castAdd_ne_natAdd _ _)
    writeInitTM writeFlagTM hW1 hW2 w τ oracle (D * (Llen + 1)) qLen
    (by
      dsimp only [initWord] at hBs
      omega)).seq hLoopRun
  have hinit_eq : cfgWithState
      (MultiTapeMachine.Config.mk
        (catCfg (State := Unit) w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [])
        (fun _ => ⟨[], [], 0⟩)) (some tm.initial) = catalyticInitOracle tm w τ := by
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl) <;>
      induction i using Fin.lastCases <;>
      simp [cfgWithState, catCfg, Cfg.withState, catalyticInitOracle]
  have hfin_eq : (stepWithOracle tm oracle)^[tW1 + (tW2 + 10) + tLoop]
      (catalyticInitOracle tm w τ) = cfgWithState (loopCfg T) none := hinit_eq ▸ hFull.run_eq
  exact ⟨fun t => match hinit_eq ▸ hFull.safe_all t with | ⟨⟨h1, _⟩, _, _⟩ => h1,
    fun t => match hinit_eq ▸ hFull.safe_all t with | ⟨⟨_, h2⟩, _, _⟩ => h2,
    fun t => match hinit_eq ▸ hFull.safe_all t with | ⟨_, h3, _⟩ => h3,
    fun t => match hinit_eq ▸ hFull.safe_all t with | ⟨_, _, h4⟩ => h4,
    tW1 + (tW2 + 10) + tLoop,
    hinit_eq ▸ hFull.qcount.trans_eq ((Nat.zero_add _).trans (queriesMade_sum_eq M w τ oracle T)),
    hfin_eq.symm ▸ rfl,
    by simp [hfin_eq, loopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState],
    by simp [hfin_eq, loopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState]⟩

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
    htm (enc a) τ oracle (L (enc a).length) (qLen (enc a).length) T hpre (hτ ▸ hpos) hqbuf hhalt
  exact ⟨fun t i => (hclean t i).trans (Nat.mul_le_mul_right _ (le_max_left D D₀)),
    hτ ▸ hcat, hq, hans, Ttm, hTtm, hcatT.trans hrest, by simp [houtT, hout]⟩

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
    htm (enc a) τ oracle (L (enc a).length) (qLen (enc a).length) T hpre (hτ ▸ hpos) hqbuf hhalt
  exact ⟨fun t i => (hclean t i).trans (Nat.mul_le_mul_right _ (le_max_left D D₀)),
    hτ ▸ hcat, hq, hans, Ttm, hqc.trans hq1, hTtm, hcatT.trans hrest,
    fun hadm => by simp [houtT, hout hadm]⟩

end Cslib.Complexity.CatalyticStep
