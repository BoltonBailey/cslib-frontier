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
  run_eq := (stepWithOracle_ofDeterministic tm oracle t _).trans
    (MultiTapeMachine.Config.ext h.run_eq rfl)
  safe r hr := (stepWithOracle_ofDeterministic tm oracle r _).symm ▸ ⟨h.safe r hr, hq, hap⟩
  qcount := by simp [oracleQueryCount, MultiTapeMachine.runConfigFrom_ofDeterministic]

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

private theorem stepWithOracle_of_runConfigFrom_map {k : ℕ} {S₀ S₁ : Type} {w : List Bool}
    {m₀ : MultiTapeMachine (k + 1) Bool S₀ Unit Id}
    {m₁ : MultiTapeMachine (k + 1) Bool S₁ Unit Id} (oracle : List Bool → Bool) (n : ℕ)
    {c₀ : MultiTapeMachine.Config (k + 1) Bool S₀ Unit w}
    {c₁ : MultiTapeMachine.Config (k + 1) Bool S₁ Unit w}
    {f : MultiTapeMachine.Config (k + 1) Bool S₀ Unit w →
      MultiTapeMachine.Config (k + 1) Bool S₁ Unit w}
    (h : m₁.runConfigFrom (spec := fun _ : Unit × List Bool => List Bool) pure
        (fun op x => OracleComp.query (op, x)) n c₁ =
      f <$> m₀.runConfigFrom pure (fun op x => OracleComp.query (op, x)) n c₀) :
    (stepWithOracle m₁ oracle)^[n] c₁ = f ((stepWithOracle m₀ oracle)^[n] c₀) ∧
    oracleQueryCount m₁ oracle n c₁ = oracleQueryCount m₀ oracle n c₀ := by
  refine ⟨?_, ?_⟩
  · rw [stepWithOracle_iterate_eq_interpret_runConfigFrom,
      stepWithOracle_iterate_eq_interpret_runConfigFrom, h, OracleComp.interpret_map]
    rfl
  · dsimp only [oracleQueryCount]
    rw [h, OracleComp.queriesWith_map]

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
    have h1 : (stepWithOracle mach oracle) (handOverCfg next cfg) =
          handOverCfg next (stepWithOracle tm₀ oracle cfg) ∧
        oracleQueryCount mach oracle 1 (handOverCfg next cfg) =
          oracleQueryCount tm₀ oracle 1 cfg :=
      stepWithOracle_of_runConfigFrom_map oracle 1
        (Sequential.runConfigFrom_one_of_leftAction
          (spec := fun _ : Unit × List Bool => List Bool) tm₀ pure
          (fun _ _ => rfl) (fun op x => OracleComp.query (op, x)) mach next htr cfg
          (hlive 0 (Nat.succ_pos _)))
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
  change _ = Sequential.right (cfgWithState c₁ (some tm₁.initial)) at hpre
  have hright (m : ℕ) := stepWithOracle_of_runConfigFrom_map oracle m
    (Sequential.runConfigFrom_right (spec := fun _ : Unit × List Bool => List Bool)
      tm₀ tm₁ pure (fun _ _ => rfl) (fun op x => OracleComp.query (op, x)) m
      (cfgWithState c₁ (some tm₁.initial)))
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
      change OracleCatSafe s cb qLen (cfg 0)
      exact T.eq_zero_or_pos.elim (· ▸ hsafeT) fun h => (hround 0 h).2.1.safe 0 (Nat.zero_le _)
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
  exact ⟨τ + 1, by omega, hfin, fun r hr => (lt_or_eq_of_le hr).elim
    (fun h1 => hsafe r (Nat.le_of_lt_succ h1)) fun h1 => h1 ▸ hfin.symm ▸ hsafeT, by
      change oracleQueryCount loop oracle (τ + 1) (cfgWithState (cfg 0) (some (.inr ()))) ≤ _
      simpa only [oracleQueryCount_add, hτ, (hcheck (cfg T)).2, Nat.add_zero] using hq⟩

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

private theorem drop7Slot6T_run_seven : ∀ s : List Bool, drop7Slot6T.run 7 s = s
  | [] => rfl
  | b :: s => (Transducer.run_cons ..).trans (congrArg (List.cons b) (drop7Slot6T_run_seven s))

private theorem drop7Slot6T_run_header (b0 b1 b2 b3 b4 b5 b6 : Bool) (s : List Bool) :
    drop7Slot6T.run 0 ([b0, b1, b2, b3, b4, b5, b6] ++ s) =
      [false, false, false, false, false, false] ++ s := by
  simpa [drop7Slot6T, Transducer.run_cons] using drop7Slot6T_run_seven s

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
  safe _ hr := Nat.eq_zero_of_le_zero hr ▸ hs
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
  run_eq := by simpa only [Function.iterate_succ_apply, hstep] using hrest.run_eq
  safe
    | 0, _ => hs
    | r + 1, hr => by
      simpa only [Function.iterate_succ_apply, hstep] using hrest.safe r (by omega)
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
  safe r hr := hstart ▸ h.safe r hr
  qcount := hstart ▸ h.qcount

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
    simp [tapeOfList, Nat.add_comm 6]

private def oracleCleanCfg {K : ℕ} {S : Type} (w : List Bool) (q : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool) (catTape : ℤ → Option Bool)
    (t : Fin K) (f : ℤ → Option Bool) (p catPos : ℤ) (out qBuf ans : List Bool) :
    MultiTapeMachine.Config (K + 1) Bool S Unit w :=
  ⟨catWorkCfg w q inPos
    (Function.update (Fin.lastCases catTape fun i => tapeOfList (ws i)) t.castSucc f)
    t p catPos out, fun _ => ⟨qBuf, ans, 0⟩⟩

private theorem oracleCleanCfg_update_zero {K : ℕ} {S : Type} (w : List Bool) (q₁ : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool) (t : Fin K) (v : List Bool)
    (catTape : ℤ → Option Bool) (catPos : ℤ) (out qBuf ans : List Bool) :
    oracleCleanCfg w q₁ inPos ws catTape t (tapeOfList v) 0 catPos out qBuf ans =
      cfgWithState (oracleCatCfg w (none : Option Unit) inPos (Function.update ws t v)
        catTape catPos out qBuf ans) q₁ := by
  refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
    (funext fun i => ?_) rfl) rfl
  · induction i using Fin.lastCases with
    | last => simp [oracleCleanCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState, catWorkCfg,
        (Fin.castSucc_ne_last t).symm]
    | cast i => by_cases hi : i = t <;>
        simp [oracleCleanCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState, catWorkCfg,
          Fin.castSucc_inj, hi]
  · by_cases hi : i = t.castSucc <;>
      simp [oracleCleanCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState, catWorkCfg, hi]

private theorem oracleCleanCfg_zero {K : ℕ} {S : Type} (w : List Bool) (q₁ : Option S)
    (inPos : Fin (w.length + 2)) (ws : Fin K → List Bool)
    (t : Fin K) (catTape : ℤ → Option Bool) (catPos : ℤ) (out qBuf ans : List Bool) :
    cfgWithState (oracleCatCfg w (none : Option Unit) inPos ws catTape catPos out qBuf ans) q₁ =
      oracleCleanCfg w q₁ inPos ws catTape t (tapeOfList (ws t)) 0 catPos out qBuf ans := by
  simpa using (oracleCleanCfg_update_zero w q₁ inPos ws t (ws t) catTape catPos out qBuf ans).symm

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

private abbrev PeekOracleState : Type := Fin 10 × Bool × Bool × Bool × Bool × Bool

/-- Peek `(inSym, catSym, ansSym)` and write `oracleHeaderBits` to cells `0..5` of `inT`,
rewinding `inT` back to cell `0` in 10 steps (`5 ≤ s`). -/
private noncomputable def peekInCatAns {K : ℕ} (inT : Fin K) :
    MultiTapeMachine (K + 1) Bool PeekOracleState Unit Id where
  initial := (0, false, false, false, false, false)
  tr q inSym work ans :=
    let tC : Fin (K + 1) := inT.castSucc
    let catSym := work (Fin.last K)
    let ansSym := ans ()
    let act := match q.1.val, q.2 with
      | 0, _ => singleTapeAct tC (some (some (optBit0 inSym))) 1
          (some (1, optBit1 inSym, optBit0 catSym, optBit1 catSym, optBit0 ansSym, optBit1 ansSym))
      | 1, (b1, b2, b3, b4, b5) =>
          singleTapeAct tC (some (some b1)) 1 (some (2, b2, b3, b4, b5, false))
      | 2, (b2, b3, b4, b5, _) =>
          singleTapeAct tC (some (some b2)) 1 (some (3, b3, b4, b5, false, false))
      | 3, (b3, b4, b5, _, _) =>
          singleTapeAct tC (some (some b3)) 1 (some (4, b4, b5, false, false, false))
      | 4, (b4, b5, _, _, _) =>
          singleTapeAct tC (some (some b4)) 1 (some (5, b5, false, false, false, false))
      | 5, (b5, _, _, _, _) =>
          singleTapeAct tC (some (some b5)) (-1) (some (6, false, false, false, false, false))
      | 6, _ => singleTapeAct tC none (-1) (some (7, false, false, false, false, false))
      | 7, _ => singleTapeAct tC none (-1) (some (8, false, false, false, false, false))
      | 8, _ => singleTapeAct tC none (-1) (some (9, false, false, false, false, false))
      | _, _ => singleTapeAct tC none (-1) none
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
  refine OracleCatSteps.toRuns (oracleCleanCfg_zero (t := t) ..)
    ((congrArg (oracleCleanCfg w (none : Option PeekOracleState) inPos ws catTape t · 0
      catPos out qBuf ans) (update6_tapeOfList ..)).trans (oracleCleanCfg_update_zero ..)) ?_
  refine .cleanAct (by
      simp only [peekInCatAns, oracleCleanCfg, inputSymbol_eq_inputSymbolAt,
        ← inputSymAt_eq_inputSymbolAt, catWorkCfg, Cfg.workTapeSymbols,
        Function.update_of_ne (Fin.castSucc_ne_last t).symm, Fin.lastCases_last,
        MultiTapeMachine.Config.answerSymbols, MultiTapeMachine.Channel.answerSymbol]
      rfl) 1 (by omega) hbin hq rfl (List.append_nil _) ?_
  exact .cleanAct rfl 2 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanAct rfl 3 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanAct rfl 4 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanAct rfl 5 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanAct rfl 4 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanMove rfl 3 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanMove rfl 2 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanMove rfl 1 (by omega) hbin hq rfl (List.append_nil _) <|
    .cleanMove rfl 0 (by omega) hbin hq rfl (List.append_nil _) <|
    .refl ⟨catSafe_catWorkCfg (by omega)
      (by simpa [(Fin.castSucc_ne_last t).symm] using hbin), hq, rfl⟩

private abbrev ApplyOracleState : Type := Fin 15 × Bool × Bool × Bool × Bool × Bool

private def applyOracleActionTr {K : ℕ} (outT flagT : Fin K) (q : ApplyOracleState)
    (outSym catSym : Option Bool) :
    MultiTapeMachine.Action (K + 1) Bool ApplyOracleState Unit :=
  let outC : Fin (K + 1) := outT.castSucc
  let flagC : Fin (K + 1) := flagT.castSucc
  let catC : Fin (K + 1) := Fin.last K
  let b := outSym.getD false
  let stepOnly a := MultiTapeMachine.Action.step a (fun _ => none) (fun _ => 0)
  match q.1.val, q.2 with
  | 0, _ => stepOnly (singleTapeAct outC none 1 (some (1, b, false, false, false, false)))
  | 1, (b0, _, _, _, _) =>
    match b0, b with
    | false, false =>
      stepOnly (singleTapeAct outC none 1 (some (2, false, false, false, false, false)))
    | false, true =>
      stepOnly (singleTapeAct outC none 1 (some (3, false, false, false, false, false)))
    | true, false =>
      stepOnly (singleTapeAct outC none 0 (some (4, false, false, false, false, false)))
    | true, true =>
      stepOnly (singleTapeAct outC none 1 (some (5, false, false, false, false, false)))
  | 2, _ =>
    stepOnly
      { inputTape := 0
        workTapes := Function.update (Function.update (fun _ => (none, 0))
          flagC (some none, 0)) outC (none, -1)
        output := some b
        state := some (14, false, false, false, false, false) }
  | 3, _ =>
    MultiTapeMachine.Action.step (singleTapeAct outC none (-1)
      (some (14, false, false, false, false, false))) (fun _ => some b) (fun _ => 0)
  | 4, _ => MultiTapeMachine.Action.query () (14, false, false, false, false, false)
  | 5, _ => stepOnly (singleTapeAct outC none 1 (some (6, b, false, false, false, false)))
  | 6, (a, _, _, _, _) =>
    stepOnly (singleTapeAct outC none 1 (some (7, a, b, false, false, false)))
  | 7, (a, c, _, _, _) =>
    stepOnly (singleTapeAct outC none 1 (some (8, a, c, b, false, false)))
  | 8, (a, c, d, _, _) =>
    stepOnly (singleTapeAct outC none 1 (some (9, a, c, d, b, false)))
  | 9, (a, c, d, e, _) =>
    stepOnly (singleTapeAct outC none (-1) (some (10, a, c, d, e, b)))
  | 10, (id0, id1, flip, cd0, cd1) =>
    let catW : Option (Option Bool) := if flip then catSym.map (some ∘ Bool.not) else none
    stepOnly
      { inputTape := (StepDir.ofBits id0 id1).toSign
        workTapes := Function.update (Function.update (fun _ => (none, 0))
          catC (catW, (StepDir.ofBits cd0 cd1).toSign)) outC (none, -1)
        output := none
        state := some (11, false, false, false, false, false) }
  | 11, _ => stepOnly (singleTapeAct outC none (-1) (some (12, false, false, false, false, false)))
  | 12, _ => stepOnly (singleTapeAct outC none (-1) (some (13, false, false, false, false, false)))
  | 13, _ => stepOnly (singleTapeAct outC none (-1) (some (14, false, false, false, false, false)))
  | _, _ => stepOnly (singleTapeAct outC none (-1) none)

/-- Decode and execute the `OracleStepAction` header written on `outT`, rewinding `outT` to `0`. -/
private noncomputable def applyOracleAction {K : ℕ} (outT flagT : Fin K) :
    MultiTapeMachine (K + 1) Bool ApplyOracleState Unit Id where
  initial := (0, false, false, false, false, false)
  tr q _ work _ := applyOracleActionTr outT flagT q (work outT.castSucc) (work (Fin.last K))

private theorem applyOracleAction_read {K : ℕ} {outT flagT : Fin K} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen n dq : ℕ} {q : ApplyOracleState} {q' : Option ApplyOracleState}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {catTape : ℤ → Option Bool}
    (idx : ℕ) (b : Bool) {d : SignType} (p' : ℤ) {catPos : ℤ}
    {out qBuf qBuf' ans : List Bool} {qSym : Option Bool}
    {fin : MultiTapeMachine.Config (K + 1) Bool ApplyOracleState Unit w}
    (htr : ∀ cs, applyOracleActionTr outT flagT q (some b) cs =
      .step (singleTapeAct outT.castSucc none d q') (fun _ => qSym) (fun _ => 0))
    (hb : (ws outT)[idx]? = some b) (hp : idx ≤ s)
    (hbin : IsBinaryCatalytic cb catTape catPos) (hq : qBuf.length ≤ qLen)
    (hp' : (idx : ℤ) + (d : ℤ) = p') (hq' : qBuf ++ qSym.toList = qBuf')
    (hrest : OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w q' inPos ws catTape outT (tapeOfList (ws outT)) p' catPos
        out qBuf' ans) fin n dq) :
    OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w (some q) inPos ws catTape outT (tapeOfList (ws outT)) idx catPos
        out qBuf ans) fin (n + 1) dq :=
  .cleanMove (by
      dsimp only [applyOracleAction]
      rw [show (oracleCleanCfg w (some q) inPos ws catTape outT (tapeOfList (ws outT)) idx
        catPos out qBuf ans).tapes.workTapeSymbols outT.castSucc = some b by
          simp [Cfg.workTapeSymbols, oracleCleanCfg, catWorkCfg, tapeOfList, hb]]
      exact htr _)
    p' (by simpa using hp) hbin hq hp' hq' hrest

/-- Prepend the two-step header decode (`readTag0 → readTag1 → q₂`) onto an `OracleCatSteps`
chain for `applyOracleAction`. -/
private theorem OracleCatSteps.readTag01 {K : ℕ} {outT flagT : Fin K} {oracle : List Bool → Bool}
    {w : List Bool} {s cb qLen n dq : ℕ}
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {b0 b1 : Bool} {tail : List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out qBuf ans : List Bool}
    {q₂ : Option ApplyOracleState} {d1 : SignType} (p2 : ℤ)
    (htr1 : ∀ cs, applyOracleActionTr outT flagT (1, b0, false, false, false, false) (some b1) cs =
      .step (singleTapeAct outT.castSucc none d1 q₂) (fun _ => none) (fun _ => 0))
    (hs : 1 ≤ s) (hout : ws outT = b0 :: b1 :: tail)
    (hbin : IsBinaryCatalytic cb catTape catPos) (hq : qBuf.length ≤ qLen)
    (hp2 : 1 + (d1 : ℤ) = p2)
    {fin : MultiTapeMachine.Config (K + 1) Bool ApplyOracleState Unit w}
    (hrest : OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans)
      fin n dq) :
    OracleCatSteps (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCleanCfg w (some (0, false, false, false, false, false)) inPos ws catTape outT
        (tapeOfList (ws outT)) 0 catPos out qBuf ans) fin (n + 2) dq :=
  applyOracleAction_read 0 b0 1 (fun _ => rfl) (by simp [hout]) (Nat.zero_le _) hbin hq rfl
    (List.append_nil _) <|
  applyOracleAction_read 1 b1 p2 htr1 (by simp [hout]) hs hbin hq hp2 (List.append_nil _) hrest

private theorem oracleCatRuns_of_readTag01_step {K : ℕ} {outT flagT : Fin K}
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen dq : ℕ}
    {inPos : Fin (w.length + 2)} {ws ws1 : Fin K → List Bool} {b0 b1 : Bool} {tail : List Bool}
    {catTape : ℤ → Option Bool} {catPos : ℤ} {out out1 qBuf qBuf1 ans ans1 : List Bool}
    {q₂ : Option ApplyOracleState} {d1 : SignType} (p2 : ℕ)
    (htr1 : ∀ cs, applyOracleActionTr outT flagT (1, b0, false, false, false, false) (some b1) cs =
      .step (singleTapeAct outT.castSucc none d1 q₂) (fun _ => none) (fun _ => 0))
    (hs : 1 ≤ s) (hp2s : p2 ≤ s) (hout : ws outT = b0 :: b1 :: tail)
    (hbin : IsBinaryCatalytic cb catTape catPos)
    (hq : qBuf.length ≤ qLen) (hq1 : qBuf1.length ≤ qLen)
    (hp2 : 1 + (d1 : ℤ) = (p2 : ℤ))
    (hs2 : stepWithOracle (applyOracleAction outT flagT) oracle
        (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans) =
      oracleCleanCfg w (some (14, false, false, false, false, false)) inPos ws1 catTape outT
        (tapeOfList (ws1 outT)) 1 catPos out1 qBuf1 ans1)
    (hdq : oracleQueryCount (applyOracleAction outT flagT) oracle 1
      (oracleCleanCfg w q₂ inPos ws catTape outT (tapeOfList (ws outT)) p2 catPos out qBuf ans) ≤
        dq) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos ws1 catTape catPos out1 qBuf1 ans1) 4 dq :=
  Nat.zero_add dq ▸ OracleCatSteps.toRuns (oracleCleanCfg_zero (t := outT) ..)
    (oracleCleanCfg_zero (t := outT) ..).symm
    (.readTag01 (p2 : ℤ) htr1 hs hout hbin hq hp2 <|
      .step (dq1 := dq) hs2 hdq ⟨catSafe_catWorkCfg (p := p2) (by simpa using hp2s)
        (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin), hq, rfl⟩ <|
      .cleanMove rfl 0 hs hbin hq1 rfl (List.append_nil _) <|
      .refl ⟨catSafe_catWorkCfg (by omega)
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
  let c2 := oracleCleanCfg (S := ApplyOracleState) w
    (some (2, false, false, false, false, false)) inPos ws catTape outT
    (tapeOfList (ws outT)) 2 catPos out qBuf ans
  have hupd0 : Function.update (tapeOfList [true]) 0 none = tapeOfList [] := funext fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [tapeOfList]
    · rw [Function.update_of_ne hz]
      rcases z with (_ | _) | _ <;> simp_all [tapeOfList, Int.ofNat_eq_natCast]
  have s2 : stepWithOracle (applyOracleAction outT flagT) oracle c2 =
      oracleCleanCfg w (some (14, false, false, false, false, false)) inPos
        (Function.update ws flagT []) catTape outT
        (tapeOfList (Function.update ws flagT [] outT)) 1 catPos (out ++ [b]) qBuf ans := by
    have hw2 : c2.tapes.workTapeSymbols outT.castSucc = some b := by
      simp [c2, oracleCleanCfg, Cfg.workTapeSymbols, catWorkCfg, hout, tapeOfList]
    dsimp only [stepWithOracle, applyOracleAction]
    rw [hw2]
    simp only [applyOracleActionTr, show (2 : Fin 15).val = 2 from rfl, Option.getD_some,
      Option.toList_some, c2, oracleCleanCfg, catWorkCfg, Config.step, Action.apply,
      Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl (moveInputPos_zero inPos) (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl) <;>
      induction i using Fin.lastCases
    · simp [(Fin.castSucc_ne_last _).symm]
    · rename_i i
      by_cases hif : i = flagT <;> by_cases hio : i = outT <;>
        simp [Fin.castSucc_inj, hif, hio, hne, hne.symm, hflag, hupd0]
    · simp [(Fin.castSucc_ne_last _).symm]
    · rename_i i
      by_cases hio : i = outT <;> by_cases hif : i = flagT <;>
        simp [Fin.castSucc_inj, hio, hif, hne.symm]
  exact oracleCatRuns_of_readTag01_step 2 (fun _ => rfl) (by omega) hs hout hbin hq hq rfl s2
    (by simp [oracleQueryCount, runConfigFrom, applyOracleAction, applyOracleActionTr,
      oracleCleanCfg, catWorkCfg])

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
  have hq' : (qBuf ++ [bit]).length ≤ qLen := by simpa using hq
  exact OracleCatSteps.toRuns (oracleCleanCfg_zero (t := outT) ..)
    (oracleCleanCfg_zero (t := outT) ..).symm
    (.readTag01 2 (fun _ => rfl) (by omega) hout hbin (Nat.le_of_succ_le hq) rfl <|
      applyOracleAction_read (qSym := some bit) 2 bit 1 (fun _ => rfl) (by simp [hout]) (by omega)
        hbin (Nat.le_of_succ_le hq) rfl rfl <|
      .cleanMove (qSym := none) rfl 0 (by omega) hbin hq' rfl (List.append_nil _) <|
      .refl (by exact ⟨catSafe_catWorkCfg (by omega)
        (by simpa [(Fin.castSucc_ne_last outT).symm] using hbin), hq', rfl⟩))

/-- Specification of `applyOracleAction` on a `.submitQuery` action word. -/
private theorem oracleCatRuns_applyOracleAction_submit {K : ℕ} (outT flagT : Fin K)
    {oracle : List Bool → Bool} {w : List Bool} {s cb qLen : ℕ} (hs : 1 ≤ s)
    {inPos : Fin (w.length + 2)} {ws : Fin K → List Bool} {rest : List Bool}
    (hout : ws outT = [true, false, false, false, false, false, false] ++ rest)
    {catTape : ℤ → Option Bool} {catPos : ℤ} (hbin : IsBinaryCatalytic cb catTape catPos)
    {out qBuf ans : List Bool} (hq : qBuf.length ≤ qLen) :
    OracleCatRuns (applyOracleAction outT flagT) oracle s cb qLen
      (oracleCatCfg w none inPos ws catTape catPos out qBuf ans)
      (oracleCatCfg w none inPos ws catTape catPos out [] [oracle qBuf]) 4 1 :=
  oracleCatRuns_of_readTag01_step 1 (fun _ => rfl) hs hs hout hbin hq (Nat.zero_le _) rfl
    (by
      simp only [stepWithOracle, applyOracleAction, applyOracleActionTr,
        show (4 : Fin 15).val = 4 from rfl, oracleCleanCfg, catWorkCfg, Config.receive]
      exact MultiTapeMachine.Config.ext rfl (funext fun () => by simp))
    (by simp [oracleQueryCount, runConfigFrom, applyOracleAction, applyOracleActionTr,
      oracleCleanCfg, catWorkCfg])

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
  let catTape' := if flip then flipCell catTape catPos else catTape
  have hneL : outT.castSucc ≠ Fin.last K := Fin.castSucc_ne_last outT
  have s7 : stepWithOracle (applyOracleAction outT flagT) oracle
      (oracleCleanCfg w (some (10, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1))
        inPos ws catTape outT (tapeOfList (ws outT)) 5 catPos out qBuf ans) =
      oracleCleanCfg w (some (11, false, false, false, false, false))
        (moveInputPos inPos idir.toSign) ws catTape' outT
        (tapeOfList (ws outT)) 4 (catPos + cdir.toInt) out qBuf ans := by
    have htoInt : (cdir.toSign : ℤ) = cdir.toInt := by cases cdir <;> rfl
    simp only [stepWithOracle, applyOracleAction, applyOracleActionTr,
      show (10 : Fin 15).val = 10 from rfl, StepDir.ofBits_bits, oracleCleanCfg, catWorkCfg,
      Config.step, Action.apply, Option.toList_none, List.append_nil, SignType.coe_zero, add_zero]
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl) <;>
      induction i using Fin.lastCases
    · cases flip <;> cases hct : catTape catPos <;>
        simp [Cfg.workTapeSymbols, catTape', flipCell, hneL.symm, hct]
    · rename_i i
      by_cases hi : i = outT <;> simp [Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
    · simp [hneL.symm, htoInt]
    · rename_i i
      by_cases hi : i = outT <;> simp [Fin.castSucc_inj, hi, Fin.castSucc_ne_last]
  exact OracleCatSteps.toRuns (oracleCleanCfg_zero (t := outT) ..)
    (oracleCleanCfg_zero (t := outT) ..).symm
    (.readTag01 2 (fun _ => rfl) (by omega) hout hbin hq rfl <|
      applyOracleAction_read 2 idir.bit0 3 (fun _ => rfl) (by simp [hout]) (by omega) hbin hq rfl
        (List.append_nil _) <|
      applyOracleAction_read 3 idir.bit1 4 (fun _ => rfl) (by simp [hout]) (by omega) hbin hq rfl
        (List.append_nil _) <|
      applyOracleAction_read 4 flip 5 (fun _ => rfl) (by simp [hout]) (by omega) hbin hq rfl
        (List.append_nil _) <|
      applyOracleAction_read 5 cdir.bit0 6 (fun _ => rfl) (by simp [hout]) (by omega) hbin hq rfl
        (List.append_nil _) <|
      applyOracleAction_read 6 cdir.bit1 5 (fun _ => rfl) (by simp [hout]) (by omega) hbin hq rfl
        (List.append_nil _) <|
      .step (dq1 := 0) s7 (by simp [oracleQueryCount, runConfigFrom, applyOracleAction,
        applyOracleActionTr, oracleCleanCfg, catWorkCfg])
        ⟨catSafe_catWorkCfg (p := 5) (by omega) (by simpa [hneL.symm] using hbin), hq, rfl⟩ <|
      .cleanMove rfl 3 (by omega) hbin' hq rfl (List.append_nil _) <|
      .cleanMove rfl 2 (by omega) hbin' hq rfl (List.append_nil _) <|
      .cleanMove rfl 1 (by omega) hbin' hq rfl (List.append_nil _) <|
      .cleanMove rfl 0 (by omega) hbin' hq rfl (List.append_nil _) <|
      .refl ⟨catSafe_catWorkCfg (by omega) (by simpa [hneL.symm] using hbin'), hq, rfl⟩)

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
      (((M.macroStep w oracle)^[t] (M.initCfg w τ)).catPos)
  | 0, _ => by
    simpa [CatalyticOracleStepMachine.initCfg, ← hlen] using isBinaryCatalytic_catalyticTape τ
  | t + 1, ht => by
    have hprev := oracleStepMachine_isBinaryCatalytic_all M w τ oracle cb T hlen hpre hpos t
      (by omega)
    have hp := hpos (t + 1) ht
    obtain ⟨st, hst⟩ := hpre t (by omega)
    rw [Function.iterate_succ_apply'] at hp ⊢
    simp only [CatalyticOracleStepMachine.macroStep, hst] at hp ⊢
    cases hact : M.step ⟨st, inputSymAt w _, _, _⟩ with
    | halt _ | emitQueryBit _ _ | submitQuery _ =>
      rw [hact] at hp
      exact ⟨hp.1, hp.2, hprev.2.2⟩
    | cont _ _ flip _ =>
      rw [hact] at hp
      cases flip
      · exact ⟨hp.1, hp.2, hprev.2.2⟩
      · exact ⟨hp.1, hp.2, (isBinaryCatalytic_flipCell hprev).2.2⟩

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
      rcases h1 : c.state with _ | st
      · simp [CatalyticOracleStepMachine.macroStep, h1]
      · simp only [CatalyticOracleStepMachine.macroStep, h1]
        cases M.step _ <;> simp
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
  rw [List.append_nil] at hr3'
  rw [List.append_nil, show Function.update (Function.update wsIn inT' _) outT' [] =
      stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW from funext fun i => by
    by_cases h1 : i = outT' <;>
      simp [wsIn, stepMachineMkWs, Function.update_apply, h1, hio.symm, hof]] at hr4
  have hr5 := oracleCatRuns_peekInCatAns inT' (oracle := oracle) (w := w) (s := s) (cb := cb)
    (qLen := qLen) hs3 (inPos := inPos')
    (ws := stepMachineMkWs inT' flagT (drop7Slot6T.run 0 actW) flagW)
    hbin' (out := out') (ans := ans') hq'
  simp only [stepMachineMkWs, Function.update_self, Function.update_idem] at hr5
  exact ⟨_, by simpa only [stepMachineMkWs, outW, Nat.add_zero] using
    (hr3.seq ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨qBuf', ans', 0⟩) hr3' hq' rfl).seq
      ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨qBuf', ans', 0⟩) hr4 hq' rfl).seq hr5)))⟩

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

private def oracleLoopCfg {σ : Type} {K : ℕ} (encS : σ ↪ List Bool)
    (inT' flagT : Fin K) (w : List Bool) (c : CatalyticOracleStepCfg σ w) :
    MultiTapeMachine.Config (K + 1) Bool Unit Unit w :=
  oracleCatCfg w none c.inPos
    (stepMachineMkWs inT' flagT
      (match c.state with
       | some s' => encOracleStepInput encS
           ⟨s', inputSymAt w c.inPos, c.catTape c.catPos, c.ans[0]?⟩
       | none => oracleHeaderBits (inputSymAt w c.inPos) (c.catTape c.catPos) c.ans[0]?)
      (if c.state.isSome then [true] else []))
    c.catTape c.catPos c.out.toList c.qBuf c.ans

private noncomputable abbrev oracleRoundTM {k1 : ℕ} {StateW : Type}
    (tmW : MultiTapeTM (k1 + 1 + 2) Bool StateW)
    (inT outT : Fin (k1 + 1 + 2)) (hne : inT ≠ outT) :=
  let inT' : Fin ((k1 + 1 + 2) + 2) := inT.castAdd 2
  (MultiTapeMachine.ofDeterministic (liftClean (tmW.extendTapes (Fin.castAddEmb 2)))).seq
    ((MultiTapeMachine.ofDeterministic
      (liftClean ((MultiTapeTM.clearWork Bool).extendTapes (tapeEmb inT')))).seq
      (oracleRoundTail inT' (outT.castAdd 2) (Fin.natAdd (k1 + 1 + 2) (0 : Fin 2))
        (Fin.natAdd (k1 + 1 + 2) (1 : Fin 2)) ((Fin.castAdd_injective (k1 + 1 + 2) 2).ne hne)
        (Fin.castAdd_ne_natAdd inT (1 : Fin 2)) (Fin.castAdd_ne_natAdd outT (1 : Fin 2))))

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
    ∃ tTail, OracleCatRuns (oracleRoundTail inT' outT' flagT scratchT hio his hos) oracle s cb qLen
      (oracleCatCfg w none c_t.inPos
        (Function.update (Function.update (fun _ => []) flagT [true]) outT'
          (encOracleStepAction encS
            (M.step ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩)))
        c_t.catTape c_t.catPos [] c_t.qBuf c_t.ans)
      (oracleLoopCfg encS inT' flagT w (M.macroStep w oracle c_t))
      tTail ((M.macroStep w oracle c_t).queriesMade - c_t.queriesMade) := by
  simp only [oracleLoopCfg, CatalyticOracleStepMachine.macroStep, hst] at hbin_next hq_next ⊢
  let ws0 (a : OracleStepAction σ) :=
    Function.update (Function.update (fun _ : Fin K => ([] : List Bool)) flagT [true]) outT'
      (encOracleStepAction encS a)
  rcases hact : M.step ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩ with
    b | ⟨s', bit⟩ | s' | ⟨s', idir, flip, cdir⟩
  · have hactW : encOracleStepAction encS (.halt b) = [false, false, b] := rfl
    simp only [hact, hactW] at hs_act ⊢
    have hdrop := drop7Slot6T_run_halt false false b
    have hr3 := oracleCatRuns_applyOracleAction_halt hof (oracle := oracle) (w := w) (s := s)
      (b := b) (by omega) (inPos := c_t.inPos) (ws := ws0 (.halt b)) (by simp [ws0, hactW])
      (by simp [ws0, hof.symm]) hbin_t (out := []) (qBuf := c_t.qBuf) (ans := c_t.ans) hq_t
    rw [List.nil_append, show Function.update (ws0 (.halt b)) flagT [] =
        Function.update (Function.update (fun _ => []) flagT []) outT' [false, false, b] by
      simp [ws0, hactW, Function.update_comm hof]] at hr3
    simp only [ws0, hactW] at hr3
    exact (oracleStepMachine_round_tail inT' outT' flagT scratchT hio his hos hof hif hfs hbin_t
      hq_t ((Nat.add_le_add_right (Nat.add_le_add_right (by simp [hdrop]) K) 18).trans hs_act)
      (by omega) (by omega) hr3).imp fun _ => by simp [hdrop]
  · have hactW : encOracleStepAction encS (.emitQueryBit s' bit) =
        [false, true, bit, false, false, false, false] ++ encS s' := rfl
    simp only [hact, hactW] at hs_act hq_next ⊢
    exact (oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT scratchT hio
      his hos hof hif hfs s' rfl hbin_t hq_next hs_act (oracleCatRuns_applyOracleAction_emit outT'
        flagT (oracle := oracle) (w := w) (inPos := c_t.inPos) (rest := encS s') (by omega)
        (ws := ws0 (.emitQueryBit s' bit)) (by simp [ws0, hactW]) hbin_t (out := [])
        (qBuf := c_t.qBuf) (ans := c_t.ans) (by simpa using hq_next))).imp fun _ => by simp [hout_t]
  · have hactW : encOracleStepAction encS (.submitQuery s') =
        [true, false, false, false, false, false, false] ++ encS s' := rfl
    simp only [hact, hactW] at hs_act ⊢
    exact (oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT scratchT hio
      his hos hof hif hfs s' rfl hbin_t (Nat.zero_le _) hs_act
      (oracleCatRuns_applyOracleAction_submit outT' flagT (oracle := oracle) (w := w)
        (inPos := c_t.inPos) (rest := encS s') (by omega)
        (ws := ws0 (.submitQuery s')) (by simp [ws0, hactW]) hbin_t
        (out := []) (qBuf := c_t.qBuf) (ans := c_t.ans) hq_t)).imp fun _ => by simp [hout_t]
  · have hactW : encOracleStepAction encS (.cont s' idir flip cdir) =
        [true, true, idir.bit0, idir.bit1, flip, cdir.bit0, cdir.bit1] ++ encS s' := rfl
    simp only [hact, hactW] at hs_act hbin_next ⊢
    exact (oracleStepMachine_round_tail_keep (encS := encS) (s := s) inT' outT' flagT scratchT hio
      his hos hof hif hfs s' rfl hbin_next hq_t hs_act (oracleCatRuns_applyOracleAction_cont outT'
        flagT (oracle := oracle) (w := w) (inPos := c_t.inPos) (idir := idir) (cdir := cdir)
        (flip := flip) (rest := encS s') (by omega) (ws := ws0 (.cont s' idir flip cdir))
        (by simp [ws0, hactW]) hbin_t hbin_next (out := []) (qBuf := c_t.qBuf) (ans := c_t.ans)
        hq_t)).imp fun _ => by simp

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
    let flagT : Fin K := Fin.natAdd (k1 + 1 + 2) 0
    let loopCfg (r : ℕ) := oracleLoopCfg encS (inT.castAdd 2) flagT w
      ((M.macroStep w oracle)^[r] (M.initCfg w τ))
    let dqStep := ((M.macroStep w oracle)^[t + 1] (M.initCfg w τ)).queriesMade -
      ((M.macroStep w oracle)^[t] (M.initCfg w τ)).queriesMade
    ((loopCfg t).tapes.workTapeSymbols flagT.castSucc).isSome = true ∧
    ∃ tR, OracleCatRuns (oracleRoundTM tmW inT outT hne) oracle s cb qLen
      (loopCfg t) (loopCfg (t + 1)) tR dqStep := by
  intro K flagT loopCfg dqStep
  let c_t := (M.macroStep w oracle)^[t] (M.initCfg w τ)
  let x : OracleStepInput σ := ⟨st, inputSymAt w c_t.inPos, c_t.catTape c_t.catPos, c_t.ans[0]?⟩
  have hx_len : (encOracleStepInput encS x).length ≤ Llen + 6 := by
    simpa only [x, length_encOracleStepInput, Nat.add_comm 6] using Nat.add_le_add_right hlen_st 6
  have hact_len : (encOracleStepAction encS (M.step x)).length ≤ cN * (Llen + 7) :=
    (hlen0 x).trans (Nat.mul_le_mul_left cN (by omega))
  have hif : (inT.castAdd 2 : Fin K) ≠ flagT := Fin.castAdd_ne_natAdd _ _
  rw [show loopCfg t = oracleCatCfg w none c_t.inPos
      (stepMachineMkWs (inT.castAdd 2) flagT (encOracleStepInput encS x) [true])
      c_t.catTape c_t.catPos [] c_t.qBuf c_t.ans by
        simp [loopCfg, oracleLoopCfg, c_t, hst, hout_t, x]]
  refine ⟨by simp [Cfg.workTapeSymbols, oracleCatCfg, catCfg, stepMachineMkWs, hif.symm,
      tapeOfList], ?_⟩
  have h5assoc : 5 * cN * (Llen + 7) = 5 * (cN * (Llen + 7)) := by ring
  have h1mul := Nat.mul_le_mul_left cN (show (encOracleStepInput encS x).length + 1 ≤ Llen + 7 by
    omega)
  obtain ⟨hr1, hr2⟩ := stepMachine_round_prefix hne (htrW x) w c_t.inPos c_t.catTape c_t.catPos
    (s := s) (cb := cb) (hbin_all t ht.le) (by omega) (by omega)
  have hstepEq : (M.macroStep w oracle)^[t + 1] (M.initCfg w τ) = M.macroStep w oracle c_t :=
    Function.iterate_succ_apply' _ t _
  obtain ⟨tT, hT⟩ := oracleStepMachine_action_tail (encS := encS) M (inT.castAdd 2)
    (outT.castAdd 2) flagT (Fin.natAdd (k1 + 1 + 2) 1) ((Fin.castAdd_injective _ 2).ne hne)
    (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _) (Fin.castAdd_ne_natAdd _ _) hif
    (Fin.ext_iff.not.mpr (by simp [flagT])) w oracle cb s qLen c_t hst hout_t (hbin_all t ht.le)
    (hstepEq ▸ hbin_all (t + 1) (by omega)) (hq_all t ht.le) (hstepEq ▸ hq_all (t + 1) (by omega))
    (by nlinarith [show K = k1 + 5 from rfl, show _ ≤ cN * (Llen + 7) from hact_len])
  exact ⟨_, by simpa only [loopCfg, dqStep, hstepEq, oracleCatCfg, oracleRoundTM, c_t,
    Nat.zero_add] using
      (OracleCatRuns.of_catRuns (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hr1 (hq_all t ht.le)
        rfl).seq ((OracleCatRuns.of_catRuns (ch := fun _ => ⟨c_t.qBuf, c_t.ans, 0⟩) hr2
          (hq_all t ht.le) rfl).seq hT)⟩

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
    OracleCatRuns ((MultiTapeMachine.ofDeterministic (liftClean writeInitTM)).seq
        ((MultiTapeMachine.ofDeterministic (liftClean writeFlagTM)).seq (peekInCatAns inT')))
      oracle s τ.length qLen
      ⟨catCfg (State := Unit) w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [],
        fun _ => ⟨[], [], 0⟩⟩
      (oracleLoopCfg encS inT' flagT w (M.initCfg w τ)) (tW1 + (tW2 + 10)) 0 := by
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
  rw [Function.update_of_ne hif, Function.update_self] at hi3
  nth_rw 2 [Function.update_comm hif] at hi3
  rw [Function.update_idem] at hi3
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
    (RepeatUntilBlank.startAtCheck flagT.castSucc (oracleRoundTM tmW inT outT hne))
  let D := 2 * initWord.length + 5 * cN * 7 + 6 * K + 3 * k1 + 80
  refine ⟨D, K, _, inferInstance, tm, fun w τ oracle Llen qLen T hpre hpos hq_all hhalt => ?_⟩
  have hBs : 2 * initWord.length + 5 * cN * (Llen + 7) + 4 * (Llen + 6) +
      6 * K + 3 * k1 + 40 ≤ D * (Llen + 1) := by
    dsimp only [D]
    nlinarith
  have hbin_all := oracleStepMachine_isBinaryCatalytic_all M w τ oracle τ.length T rfl
    (fun t ht => match hpre t ht with | ⟨st, hst, _, _⟩ => ⟨st, hst⟩) hpos
  let loopCfg r := oracleLoopCfg encS inT' flagT w ((M.macroStep w oracle)^[r] (M.initCfg w τ))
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
      dsimp only [loopCfg, oracleLoopCfg, Cfg.workTapeSymbols, oracleCatCfg, catCfg]
      rw [hhalt, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      simp [stepMachineMkWs, inT', flagT, (Fin.castAdd_ne_natAdd inT (0 : Fin 2)).symm, tapeOfList])
    (oracleCatSafe_oracleCatCfg (hbin_all T le_rfl) (hq_all T le_rfl))
  have hFull := (oracleStepMachine_init_run (encS := encS) M inT' flagT (Fin.castAdd_ne_natAdd _ _)
    writeInitTM writeFlagTM hW1 hW2 w τ oracle (D * (Llen + 1)) qLen
    (by nlinarith [show initWord = _ from rfl])).seq hLoopRun
  have hinit_eq : cfgWithState
      ⟨catCfg (State := Unit) w none ⟨1, by omega⟩ (fun _ => []) (catalyticTape τ) 0 [],
        fun _ => ⟨[], [], 0⟩⟩ (some tm.initial) = catalyticInitOracle tm w τ := by
    refine MultiTapeMachine.Config.ext (Cfg.ext rfl rfl (funext fun i => ?_)
      (funext fun i => ?_) rfl) (funext fun _ => rfl) <;>
      induction i using Fin.lastCases <;>
      simp [cfgWithState, catCfg, Cfg.withState, catalyticInitOracle]
  have hfin_eq : (stepWithOracle tm oracle)^[tW1 + (tW2 + 10) + tLoop]
      (catalyticInitOracle tm w τ) = cfgWithState (loopCfg T) none := hinit_eq ▸ hFull.run_eq
  exact ⟨fun t => (hinit_eq ▸ hFull.safe_all t).1.1, fun t => (hinit_eq ▸ hFull.safe_all t).1.2,
    fun t => (hinit_eq ▸ hFull.safe_all t).2.1, fun t => (hinit_eq ▸ hFull.safe_all t).2.2,
    tW1 + (tW2 + 10) + tLoop, hinit_eq ▸ hFull.qcount.trans_eq ((Nat.zero_add _).trans
      (queriesMade_sum_eq M w τ oracle T)), hfin_eq.symm ▸ rfl,
    by simp [hfin_eq, loopCfg, oracleLoopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState],
    by simp [hfin_eq, loopCfg, oracleLoopCfg, cfgWithState, oracleCatCfg, catCfg, Cfg.withState]⟩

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
