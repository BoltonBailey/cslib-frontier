/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle.Internal.View
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Closure
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Complement
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.BitsGetElem
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Tactic.LogSpace

/-!
# Macro-step configuration graph for Ruzzo–Simon–Tompa `NL^O` machines

Internal simulation layer for `CslibFrontier.Computability.Complexity.Classes.LogSpace.Oracle`:
packs `(tapes, ans)` configurations into `V(w) = 3 * (|w| + 2)^(D * card (Register k))`, defines
the deterministic query-phase simulator `detStep`, query-word streamer `detQueryWord`, and
macro-step edge relation `MacroEdge`, and proves `macroEdge_mem_NL` when `O ∈ NL encBits`.
-/

@[expose] public section

namespace Cslib.Complexity.NLOracleInternal

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
open _root_.Turing.MultiTapeNTM.ConfigurationGraph

variable {k : ℕ} {State : Type} [Fintype State]

/-! ### Finite observation/action tables and deterministic query-phase simulation -/

/-- Local machine observation governing one transition of a single-oracle `NL^O` machine. -/
structure OracleObs (k : ℕ) (State : Type) where
  /-- Current control state. -/
  state : State
  /-- Input-tape symbol currently under the input head. -/
  input : Option Bool
  /-- Symbols currently under the `k` work-tape heads. -/
  workTapes : Fin k → Option Bool
  /-- Current symbol under the oracle answer head. -/
  ans : Option Bool

/-- Equivalence packaging `OracleObs k State` as a finite product. -/
def oracleObsEquiv (k : ℕ) (State : Type) :
    OracleObs k State ≃ State × Option Bool × (Fin k → Option Bool) × Option Bool where
  toFun o := (o.state, o.input, o.workTapes, o.ans)
  invFun := fun (s, i, w, a) => ⟨s, i, w, a⟩
  left_inv o := by cases o; rfl
  right_inv := fun (_, _, _, _) => rfl

instance instFintypeOracleObs : Fintype (OracleObs k State) :=
  Fintype.ofEquiv _ (oracleObsEquiv k State).symm

/-- Equivalence packaging a single-oracle machine action as a finite sum/product. -/
def oracleActionEquiv (k : ℕ) (State : Type) :
    MultiTapeMachine.Action k Bool State Unit ≃
      (Turing.Action k Bool State × Option Bool × SignType) ⊕ State where
  toFun
    | .step act qsym amov => .inl (act, qsym (), amov ())
    | .query () nxt => .inr nxt
  invFun
    | .inl (act, q, m) => .step act (fun _ => q) (fun _ => m)
    | .inr nxt => .query () nxt
  left_inv act := by
    cases act with
    | step a q m =>
      exact congrArg₂ (MultiTapeMachine.Action.step a)
        (funext fun ⟨⟩ => rfl) (funext fun ⟨⟩ => rfl)
    | query u nxt => cases u; rfl
  right_inv x := by rcases x with ⟨a, q, m⟩ | nxt <;> rfl

instance instFintypeOracleAction : Fintype (MultiTapeMachine.Action k Bool State Unit) :=
  let _ : Fintype (Turing.Action k Bool State) := instFintypeActionBool
  Fintype.ofEquiv _ (oracleActionEquiv k State).symm

/-- Finite list of `(obs, act)` pairs where `act` is the unique permitted transition at `obs`. -/
noncomputable def uniqueEntries (M : MultiTapeMachine k Bool State Unit Set) :
    List (OracleObs k State × MultiTapeMachine.Action k Bool State Unit) :=
  open scoped Classical in
  (Finset.univ.filter fun p : OracleObs k State × MultiTapeMachine.Action k Bool State Unit =>
    M.tr p.1.state p.1.input p.1.workTapes (fun _ => p.1.ans) = {p.2}).toList

/-- Finite list of observations where `act` is permitted by `M`. -/
noncomputable def obsForAction (M : MultiTapeMachine k Bool State Unit Set)
    (act : MultiTapeMachine.Action k Bool State Unit) : List (OracleObs k State) :=
  open scoped Classical in
  (Finset.univ.filter fun o : OracleObs k State =>
    act ∈ M.tr o.state o.input o.workTapes (fun _ => o.ans)).toList

theorem mem_uniqueEntries {M : MultiTapeMachine k Bool State Unit Set}
    {o : OracleObs k State} {act : MultiTapeMachine.Action k Bool State Unit} :
    (o, act) ∈ uniqueEntries M ↔ M.tr o.state o.input o.workTapes (fun _ => o.ans) = {act} := by
  classical simp [uniqueEntries]

private theorem mem_obsForAction {M : MultiTapeMachine k Bool State Unit Set}
    {act : MultiTapeMachine.Action k Bool State Unit} {o : OracleObs k State} :
    o ∈ obsForAction M act ↔ act ∈ M.tr o.state o.input o.workTapes (fun _ => o.ans) := by
  classical simp [obsForAction]

/-- Radix `B(w) = (|w| + 2) ^ (radixExponent State c)`. -/
def oracleRadix (State : Type) [Fintype State] (c : ℕ) (w : List Bool) : ℕ :=
  radix (radixExponent State c) w.length

/-- Ambient count of `(tapes, ans)` IDs: `3 * B(w) ^ card (Register k)`. -/
def oracleV (k : ℕ) (State : Type) [Fintype State] (c : ℕ) (w : List Bool) : ℕ :=
  3 * vertexBound (k := k) (oracleRadix State c w)

/-- Read one register directly from the packed oracle ID `u`. -/
noncomputable def oracleReg (k : ℕ) (State : Type) [Fintype State] (c : ℕ)
    (r : Register k) (w : List Bool) (u : ℕ) : ℕ :=
  (u / 3) / (oracleRadix State c w) ^ (Fintype.equivFin (Register k) r).val %
    oracleRadix State c w

theorem oracleReg_eq_readRegisters (c : ℕ) (r : Register k) (w : List Bool) (u : ℕ) :
    oracleReg k State c r w u = readRegisters (oracleRadix State c w) (u / 3) r := by
  simp [oracleReg, readRegisters, Cslib.Radix.component, Cslib.Radix.digit_eq_div_pow_mod]

/-- Ternary input symbol code (`0 = none`, `1 = some false`, `2 = some true`) at `u`. -/
noncomputable def oracleInSymCode (k : ℕ) (State : Type) [Fintype State] (c : ℕ)
    (w : List Bool) (u : ℕ) : ℕ :=
  let p := oracleReg k State c .inputPos w u
  if decide (p = 0) || decide (p = w.length + 1) then 0 else symbolCode w[p - 1]?

private theorem oracleInSymCode_eq {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool) :
    oracleInSymCode k State c w (oracleID (oracleRadix State c w) v ans) =
      symbolCode v.inputSymbol := by
  have hr : oracleReg k State c .inputPos w (oracleID (oracleRadix State c w) v ans) =
      v.inputPos.val := by
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]; rfl
  have hq : inputSymbol w.length v.inputPos.val w[v.inputPos.val - 1]? = v.inputSymbol := by
    subst hw
    simpa [queryIndex, readRegisters_vertexID hf, registers] using inputSymbol_query hf
  rw [← hq, oracleInSymCode, hr]
  simp only [inputSymbol, Bool.or_eq_true, decide_eq_true_eq]
  split_ifs <;> rfl

/-- Check whether `u` is a valid running oracle ID matching observation `o`. -/
noncomputable def matchesObs (c : ℕ) (w : List Bool) (u : ℕ) (o : OracleObs k State) : Bool :=
  decide (u < oracleV k State c w) &&
    decide (oracleReg k State c .inputPos w u < w.length + 2) &&
    decide (oracleReg k State c .control w u = stateCode (some o.state)) &&
    decide (oracleReg k State c .output w u < 3) &&
    decide (oracleInSymCode k State c w u = symbolCode o.input) &&
    decide (u % 3 = symbolCode o.ans) &&
    (Finset.univ.toList : List (Fin k)).all fun i =>
      decide (oracleReg k State c (.head i) w u = symbolCode (o.workTapes i))

theorem matchesObs_oracleID {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool)
    (o : OracleObs k State) :
    matchesObs c w (oracleID (oracleRadix State c w) v ans) o = true ↔
      v.state = some o.state ∧ v.inputSymbol = o.input ∧
      v.workTapeSymbols = o.workTapes ∧ ans = o.ans := by
  have hreg (r : Register k) :
      oracleReg k State c r w (oracleID (oracleRadix State c w) v ans) = registers v r := by
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
  have hlt : oracleID (oracleRadix State c w) v ans < oracleV k State c w := oracleID_lt hf ans
  have hpos : v.inputPos.val < w.length + 2 := by rw [← hw]; exact v.inputPos.isLt
  simp only [matchesObs, hreg, oracleInSymCode_eq hw hf ans, oracleID_mod_three,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Finset.mem_toList, Finset.mem_univ,
    true_implies, hlt, true_and, registers, hpos, outputCode_lt, and_true,
    stateCode_injective.eq_iff, symbolCode_injective.eq_iff]
  exact ⟨fun ⟨⟨⟨hs, hi⟩, ha⟩, hw'⟩ => ⟨hs, hi, funext hw', ha⟩,
    fun ⟨hs, hi, hw', ha⟩ => ⟨⟨⟨hs, hi⟩, ha⟩, fun i => congrFun hw' i⟩⟩

/-- Check whether `u` is a valid halted oracle ID with accepting output `[true]`. -/
noncomputable def isHaltedAcceptID (k : ℕ) (State : Type) [Fintype State] (c : ℕ)
    (w : List Bool) (u : ℕ) : Bool :=
  decide (u < oracleV k State c w) &&
    decide (oracleReg k State c .control w u = stateCode (none : Option State)) &&
    decide (oracleReg k State c .output w u = 1)

/-- Check whether `u` is a valid halted oracle ID. -/
noncomputable def isHaltedID (k : ℕ) (State : Type) [Fintype State] (c : ℕ)
    (w : List Bool) (u : ℕ) : Bool :=
  decide (u < oracleV k State c w) &&
    decide (oracleReg k State c .control w u = stateCode (none : Option State))

/-- Register tuple obtained from `u` by applying ordinary tape action `act`. -/
noncomputable def nextRegFn (c : ℕ) (act : Turing.Action k Bool State)
    (w : List Bool) (u : ℕ) : Register k → ℕ :=
  nextRegisters w.length (fun r => oracleReg k State c r w u) act

/-- Check whether every successor register of `nextRegFn` fits below `oracleRadix`. -/
noncomputable def fitsNextFn (c : ℕ) (act : Turing.Action k Bool State)
    (w : List Bool) (u : ℕ) : Bool :=
  (Finset.univ.toList : List (Register k)).all fun r =>
    decide (nextRegFn c act w u r < oracleRadix State c w)

/-- Pack `nextRegFn` and preserve `u % 3`. -/
noncomputable def nextOracleID (c : ℕ) (act : Turing.Action k Bool State)
    (w : List Bool) (u : ℕ) : ℕ :=
  3 * Cslib.Radix.pack (oracleRadix State c w) (nextRegFn c act w u) + u % 3

/-- Pack the result of `.query () nxt` with oracle answer bit `b : Bool`. -/
noncomputable def receiveOracleID (k : ℕ) (c : ℕ) (nxt : State) (b : Bool)
    (w : List Bool) (u : ℕ) : ℕ :=
  3 * Cslib.Radix.pack (oracleRadix State c w)
      (Function.update (fun r : Register k => oracleReg k State c r w u) .control
        (stateCode (some nxt))) +
    symbolCode (some b)

theorem nextOracleID_eq {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool)
    (act : Turing.Action k Bool State) :
    nextOracleID c act w (oracleID (oracleRadix State c w) v ans) =
      oracleID (oracleRadix State c w) (v.step act).summarizeOutput ans := by
  have hfun : (fun r => oracleReg k State c r w (oracleID (oracleRadix State c w) v ans)) =
      registers v := funext fun r => by
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
  rw [nextOracleID, nextRegFn, hfun, oracleID_mod_three, oracleID, vertexID,
    ← hw, ← registers_step]

theorem fitsNextFn_eq {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool)
    (act : Turing.Action k Bool State) :
    fitsNextFn c act w (oracleID (oracleRadix State c w) v ans) = true ↔
      Fits (oracleRadix State c w) (registers (v.step act).summarizeOutput) := by
  have hfun : (fun r => oracleReg k State c r w (oracleID (oracleRadix State c w) v ans)) =
      registers v := funext fun r => by
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
  rw [fitsNextFn, nextRegFn, hfun, ← hw, ← registers_step]
  simp only [List.all_eq_true, Finset.mem_toList, Finset.mem_univ, true_implies,
    decide_eq_true_eq, Fits]

theorem receiveOracleID_eq {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool)
    (nxt : State) (b : Bool) :
    receiveOracleID k c nxt b w (oracleID (oracleRadix State c w) v ans) =
      oracleID (oracleRadix State c w) { v with state := some nxt } (some b) := by
  have hfun : (fun r => oracleReg k State c r w (oracleID (oracleRadix State c w) v ans)) =
      registers v := funext fun r => by
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
  rw [receiveOracleID, hfun, ← registers_withState, oracleID, vertexID]

/-- Deterministic transition step on extended states `< 2 * V + 2`. -/
noncomputable def detStep (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) (st : ℕ) : ℕ :=
  let V := oracleV k State c w
  if decide (V ≤ st) then st
  else if isHaltedID k State c w st then
    if decide (oracleReg k State c .output w st = 1) then 2 * V else 2 * V + 1
  else
    (uniqueEntries M).foldr (fun entry rest =>
      if matchesObs c w st entry.1 then
        match entry.2 with
        | .query _ _ => V + st
        | .step act _ amov =>
          if decide (amov () = 0) && fitsNextFn c act w st then nextOracleID c act w st
          else 2 * V + 1
      else rest) (2 * V + 1)

/-- Query bit emitted at step `st` during deterministic simulation. -/
noncomputable def emitAt (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) (st : ℕ) : List Bool :=
  if decide (oracleV k State c w ≤ st) then []
  else if isHaltedID k State c w st then []
  else
    (uniqueEntries M).foldr (fun entry rest =>
      if matchesObs c w st entry.1 then
        match entry.2 with
        | .query _ _ => []
        | .step act qsym amov =>
          if decide (amov () = 0) && fitsNextFn c act w st then (qsym ()).toList else []
      else rest) []

theorem detStep_fixed_of_ge (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) {st : ℕ} (h : oracleV k State c w ≤ st) : detStep M c w st = st := by
  simp [detStep, h]

theorem emitAt_of_ge (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) {st : ℕ} (h : oracleV k State c w ≤ st) : emitAt M c w st = [] := by
  simp [emitAt, h]

private theorem detStep_lt (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) {st : ℕ} (hst : st < 2 * oracleV k State c w + 2) :
    detStep M c w st < 2 * oracleV k State c w + 2 := by
  unfold detStep; dsimp only
  split_ifs with hge hhalt hout
  · exact hst
  · omega
  · omega
  · simp only [decide_eq_true_eq, not_le] at hge
    suffices ∀ l : List (OracleObs k State × MultiTapeMachine.Action k Bool State Unit),
        l.foldr (fun entry rest =>
          if matchesObs c w st entry.1 then
            match entry.2 with
            | .query _ _ => oracleV k State c w + st
            | .step act _ amov =>
              if decide (amov () = 0) && fitsNextFn c act w st then nextOracleID c act w st
              else 2 * oracleV k State c w + 1
          else rest) (2 * oracleV k State c w + 1) < 2 * oracleV k State c w + 2 from
      this (uniqueEntries M)
    intro l
    induction l with
    | nil => simp
    | cons entry l ih =>
      rcases entry with ⟨o, act⟩
      simp only [List.foldr_cons]
      split_ifs with hm
      · cases act with
        | query _ _ =>
          change oracleV k State c w + st < 2 * oracleV k State c w + 2
          omega
        | step act _ amov =>
          dsimp only; split_ifs with hfit
          · have hfits : Fits (oracleRadix State c w) (nextRegFn c act w st) := by
              simpa [fitsNextFn, List.all_eq_true, Fits] using ((Bool.and_eq_true _ _).mp hfit).2
            have hp : Cslib.Radix.pack (oracleRadix State c w) (nextRegFn c act w st) <
                vertexBound (k := k) (oracleRadix State c w) := Cslib.Radix.pack_lt hfits
            have hm3 : st % 3 < 3 := Nat.mod_lt st (by decide)
            have hv : oracleV k State c w = 3 * vertexBound (k := k) (oracleRadix State c w) := rfl
            have hn : nextOracleID c act w st =
                3 * Cslib.Radix.pack (oracleRadix State c w) (nextRegFn c act w st) + st % 3 := rfl
            change nextOracleID c act w st < 2 * oracleV k State c w + 2
            omega
          · change 2 * oracleV k State c w + 1 < 2 * oracleV k State c w + 2
            omega
      · exact ih

private theorem detStep_iter_lt (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) {st : ℕ} (hst : st < 2 * oracleV k State c w + 2) (j : ℕ) :
    (detStep M c w)^[j] st < 2 * oracleV k State c w + 2 := by
  induction j with
  | zero => exact hst
  | succ j ih => rw [Function.iterate_succ_apply']; exact detStep_lt M c w ih

omit [Fintype State] in
theorem foldr_unique_hit {β : Type} (l : List (OracleObs k State ×
    MultiTapeMachine.Action k Bool State Unit)) (p : OracleObs k State → Bool)
    (f : OracleObs k State × MultiTapeMachine.Action k Bool State Unit → β) (d : β)
    {e : OracleObs k State × MultiTapeMachine.Action k Bool State Unit}
    (he : e ∈ l) (hpe : p e.1 = true)
    (huniq : ∀ e' ∈ l, p e'.1 = true → e' = e) :
    l.foldr (fun entry rest => if p entry.1 then f entry else rest) d = f e := by
  induction l with
  | nil => cases he
  | cons a t ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a.1 = true
    · rw [ite_eq_left (by simp [hpa]), huniq a List.mem_cons_self hpa]
    · rw [ite_eq_right (by simp [hpa])]
      exact ih ((List.mem_cons.mp he).resolve_left fun h => hpa (h ▸ hpe))
        fun e' he' hpe' => huniq e' (List.mem_cons_of_mem _ he') hpe'

omit [Fintype State] in
theorem foldr_unique_miss {β : Type} (l : List (OracleObs k State ×
    MultiTapeMachine.Action k Bool State Unit)) (p : OracleObs k State → Bool)
    (f : OracleObs k State × MultiTapeMachine.Action k Bool State Unit → β) (d : β)
    (hnone : ∀ e ∈ l, p e.1 = false) :
    l.foldr (fun entry rest => if p entry.1 then f entry else rest) d = d := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, hnone a List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
    exact ih fun e he => hnone e (List.mem_cons_of_mem _ he)

theorem detStep_oracleID_running {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool} {q : State}
    {act : MultiTapeMachine.Action k Bool State Unit}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v))
    (hs : v.state = some q)
    (huniq : M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) = {act}) :
    let u := oracleID (oracleRadix State c w) v ans
    let V := oracleV k State c w
    detStep M c w u = (match act with
      | .query _ _ => V + u
      | .step a _ amov =>
        if decide (amov () = 0) && fitsNextFn c a w u then nextOracleID c a w u else 2 * V + 1) ∧
    emitAt M c w u = (match act with
      | .query _ _ => []
      | .step a qsym amov =>
        if decide (amov () = 0) && fitsNextFn c a w u then (qsym ()).toList else []) := by
  intro u V
  have hlt : ¬ V ≤ u := Nat.not_le_of_gt (oracleID_lt hf ans)
  have hnh : isHaltedID k State c w u = false := by
    dsimp only [u, isHaltedID]
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
    simp only [registers, hs, stateCode_injective.eq_iff, reduceCtorEq, decide_false,
      Bool.and_false]
  let o : OracleObs k State := ⟨q, v.inputSymbol, v.workTapeSymbols, ans⟩
  have hmem : (o, act) ∈ uniqueEntries M := mem_uniqueEntries.mpr huniq
  have hmatch : matchesObs c w u o = true :=
    (matchesObs_oracleID hw hf ans o).mpr ⟨hs, rfl, rfl, rfl⟩
  have huniqe : ∀ e' ∈ uniqueEntries M, matchesObs c w u e'.1 = true → e' = (o, act) := by
    intro ⟨o', act'⟩ he' hm'
    obtain ⟨hs', hi', hw', ha'⟩ := (matchesObs_oracleID hw hf ans o').mp hm'
    have ho : o' = o := by
      cases o'; dsimp only at hs' hi' hw' ha'
      have hq' : _ := Option.some.inj (hs.symm.trans hs')
      subst hq' hi' hw' ha'; rfl
    have htr := mem_uniqueEntries.mp he'; rw [ho, huniq] at htr
    exact Prod.ext ho (Set.singleton_eq_singleton_iff.mp htr).symm
  constructor
  · simp only [detStep, show ¬ oracleV k State c w ≤ u from hlt, decide_false, Bool.false_eq_true,
      ↓reduceIte, hnh, V]
    rw [foldr_unique_hit (uniqueEntries M) (matchesObs c w u) _ _ hmem hmatch huniqe]
    cases act <;> rfl
  · simp only [emitAt, show ¬ oracleV k State c w ≤ u from hlt, decide_false, Bool.false_eq_true,
      ↓reduceIte, hnh]
    rw [foldr_unique_hit (uniqueEntries M) (matchesObs c w u) _ _ hmem hmatch huniqe]
    cases act <;> rfl

theorem detStep_oracleID_halted {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State} {ans : Option Bool}
    (hf : Fits (oracleRadix State c w) (registers v)) (hs : v.state = none) :
    let u := oracleID (oracleRadix State c w) v ans
    let V := oracleV k State c w
    detStep M c w u = (if v.output = [true] then 2 * V else 2 * V + 1) ∧
    emitAt M c w u = [] := by
  intro u V
  have hltV : u < oracleV k State c w := oracleID_lt hf ans
  have hlt : ¬ oracleV k State c w ≤ u := Nat.not_le_of_gt hltV
  have hh : isHaltedID k State c w u = true := by
    dsimp only [u, isHaltedID]
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]
    simp only [registers, hs, decide_true, Bool.and_true, decide_eq_true_eq]
    exact hltV
  have hout : oracleReg k State c .output w u = outputCode v.output := by
    dsimp only [u]
    rw [oracleReg_eq_readRegisters, oracleID_div_three, readRegisters_vertexID hf]; rfl
  simp only [detStep, emitAt, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hh, hout,
    outputCode_eq_one_iff, decide_eq_true_eq, V, and_self]

/-- State after `j` steps of `detStep` from `u` (clamped inside `< 2 * V + 2`). -/
noncomputable def detIter (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (w : List Bool) (u j : ℕ) : ℕ :=
  (detStep M c w)^[j] (min u (2 * oracleV k State c w + 1))

/-- Query word emitted during the deterministic query phase starting at `u` with first bit `b₀`. -/
noncomputable def detQueryWord (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (b₀ : Bool) (w : List Bool) (u : ℕ) : List Bool :=
  b₀ :: (List.range (oracleV k State c w + 1)).flatMap fun j =>
    emitAt M c w (detIter M c w u j)

/-- Boolean test checking whether action `act` is enabled at packed configuration ID `u`. -/
noncomputable def actionEnabled (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (act : MultiTapeMachine.Action k Bool State Unit) (w : List Bool) (u : ℕ) : Bool :=
  (obsForAction M act).any fun o => matchesObs c w u o

theorem actionEnabled_oracleID {M : MultiTapeMachine k Bool State Unit Set}
    {c : ℕ} {w : List Bool} {v : FiniteCfg k Bool State}
    (hw : v.input = w) (hf : Fits (oracleRadix State c w) (registers v)) (ans : Option Bool)
    (act : MultiTapeMachine.Action k Bool State Unit) :
    actionEnabled M c act w (oracleID (oracleRadix State c w) v ans) = true ↔
      ∃ q, v.state = some q ∧ act ∈ M.tr q v.inputSymbol v.workTapeSymbols (fun _ => ans) := by
  simp only [actionEnabled, List.any_eq_true, mem_obsForAction, matchesObs_oracleID hw hf ans]
  exact ⟨fun ⟨o, htr, hs, hi, hw', ha⟩ => ⟨o.state, hs, by rwa [hi, hw', ha]⟩,
    fun ⟨q, hs, htr⟩ => ⟨⟨q, v.inputSymbol, v.workTapeSymbols, ans⟩, htr, hs, rfl, rfl, rfl⟩⟩

/-- Query-submission target state from a frozen query ID `stq < V` with unique `.query () nxt`. -/
noncomputable def frozenReceiveID (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (b : Bool) (w : List Bool) (stq : ℕ) : ℕ :=
  (uniqueEntries M).foldr (fun entry rest =>
    if matchesObs c w stq entry.1 then
      match entry.2 with
      | .query () nxt => receiveOracleID k c nxt b w stq
      | .step _ _ _ => oracleV k State c w + 1
    else rest) (oracleV k State c w + 1)

/-- Macro-step edge contribution of a single fixed action `act`. -/
def ActionMacroEdge (M : MultiTapeMachine k Bool State Unit Set) (O : Set (List Bool))
    (c : ℕ) (act : MultiTapeMachine.Action k Bool State Unit) (w : List Bool) (u v : ℕ) : Prop :=
  let V := oracleV k State c w
  actionEnabled M c act w u = true ∧
  match act with
  | .query () nxt =>
    (v = receiveOracleID k c nxt true w u ∧ ([] : List Bool) ∈ O) ∨
    (v = receiveOracleID k c nxt false w u ∧ ([] : List Bool) ∉ O)
  | .step a qsym amov =>
    amov () = 0 ∧ fitsNextFn c a w u = true ∧
    match qsym () with
    | none => v = nextOracleID c a w u
    | some b₀ =>
      let u₁ := nextOracleID c a w u
      let e := detIter M c w u₁ (V + 1)
      (e = 2 * V ∧ v = V) ∨
      (V ≤ e ∧ e < 2 * V ∧
        ((v = frozenReceiveID M c true w (e - V) ∧ detQueryWord M c b₀ w u₁ ∈ O) ∨
         (v = frozenReceiveID M c false w (e - V) ∧ detQueryWord M c b₀ w u₁ ∉ O)))

/-- Complete macro-step edge relation on `{0, ..., V(w)}` (vertex `V(w)` is the accepting sink). -/
def MacroEdge (M : MultiTapeMachine k Bool State Unit Set) (O : Set (List Bool))
    (c : ℕ) (w : List Bool) (u v : ℕ) : Prop :=
  (isHaltedAcceptID k State c w u = true ∧ v = oracleV k State c w) ∨
  ∃ act : MultiTapeMachine.Action k Bool State Unit, ActionMacroEdge M O c act w u v

/-! ### Logspace computability certificates and `macroEdge_mem_NL` -/

private theorem computableInLogSpace_symbolCode_opt :
    ComputableInLogSpace (fun o : Option Bool => symbolCode o) (encSilentOption encBool)
      encUnary := by
  have hnil : ComputableInLogSpace (fun o : Option Bool => (encSilentOption encBool o).isEmpty)
      (encSilentOption encBool) encBool := ComputableInLogSpace.of_isEmpty fun _ => rfl
  have hget : ComputableInLogSpace (fun o : Option Bool => o.getD false)
      (encSilentOption encBool) encBool := ComputableInLogSpace.optionGetD false
  have h : ComputableInLogSpace (fun o : Option Bool =>
      if (encSilentOption encBool o).isEmpty then 0 else if o.getD false then 2 else 1)
      (encSilentOption encBool) encUnary := by logspace
  exact h.congr_fun fun o => by rcases o with _ | (_ | _) <;> rfl

theorem computableInLogSpace_oracleRadix {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun a => oracleRadix State c (enc a)) enc encUnary := by
  have hlen : ComputableInLogSpace (fun a => (enc a).length) enc encUnary :=
    ComputableInLogSpace.bitsLength.comp
      (ComputableInLogSpace.of_eq (f := fun a => enc a) (encMid := encBits) fun _ => rfl)
  change ComputableInLogSpace (fun a => ((enc a).length + 2) ^ radixExponent State c) enc encUnary
  logspace

theorem computableInLogSpace_oracleV {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun a => oracleV k State c (enc a)) enc encUnary := by
  have hR := computableInLogSpace_oracleRadix (State := State) (enc := enc) c
  change ComputableInLogSpace
    (fun a => 3 * (oracleRadix State c (enc a)) ^ Fintype.card (Register k)) enc encUnary
  logspace

theorem computableInLogSpace_pack {α ι : Type} [Fintype ι] {enc : α ↪ List Bool}
    {B : α → ℕ} {f : α → ι → ℕ}
    (hB : ComputableInLogSpace B enc encUnary)
    (hf : ∀ i, ComputableInLogSpace (fun a => f a i) enc encUnary) :
    ComputableInLogSpace (fun a => Cslib.Radix.pack (B a) (f a)) enc encUnary := by
  have hlist : ∀ l : List ι,
      ComputableInLogSpace (fun a => Nat.ofDigits (B a) (l.map (f a))) enc encUnary := by
    intro l
    induction l with
    | nil => exact ComputableInLogSpace.const 0
    | cons i t ih =>
      have hi := hf i
      simp only [List.map_cons, Nat.ofDigits_cons]
      logspace
  exact (hlist (List.ofFn (Fintype.equivFin ι).symm)).congr_fun fun a => by
    simp [Cslib.Radix.pack, List.map_ofFn, Function.comp_def]

private theorem computableInLogSpace_encLen_fst {α : Type} {enc : α ↪ List Bool} :
    ComputableInLogSpace (fun p : α × ℕ => (enc p.1).length) (encProd enc encUnary) encUnary := by
  have hw : ComputableInLogSpace (fun a => enc a) enc encBits :=
    ComputableInLogSpace.of_eq fun _ => rfl
  logspace

private theorem computableInLogSpace_oracleRadix_fst {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => oracleRadix State c (enc p.1))
      (encProd enc encUnary) encUnary :=
  (computableInLogSpace_oracleRadix (State := State) c).comp (ComputableInLogSpace.fst _ _)

private theorem computableInLogSpace_oracleV_fst {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => oracleV k State c (enc p.1))
      (encProd enc encUnary) encUnary :=
  (computableInLogSpace_oracleV (k := k) (State := State) c).comp (ComputableInLogSpace.fst _ _)

private theorem computableInLogSpace_oracleReg {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (r : Register k) :
    ComputableInLogSpace (fun p : α × ℕ => oracleReg k State c r (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  have hR := computableInLogSpace_oracleRadix_fst (State := State) (enc := enc) c
  unfold oracleReg; logspace

private theorem computableInLogSpace_oracleInSymCode {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => oracleInSymCode k State c (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  let E := encProd enc encUnary
  have hp := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .inputPos
  have hlen := computableInLogSpace_encLen_fst (enc := enc)
  have hw : ComputableInLogSpace (fun p : α × ℕ => enc p.1) E encBits :=
    (ComputableInLogSpace.of_eq (f := fun a => enc a) (encMid := encBits) fun _ => rfl).comp
      (ComputableInLogSpace.fst _ _)
  have hidx : ComputableInLogSpace
      (fun p : α × ℕ => oracleReg k State c .inputPos (enc p.1) p.2 - 1) E encNat :=
    ComputableInLogSpace.unaryToBinary (by logspace)
  have hsym := computableInLogSpace_symbolCode_opt.comp
    (computableInLogSpace_bitsGetElem?.comp (ComputableInLogSpace.pair hw hidx))
  unfold oracleInSymCode; logspace

private theorem computableInLogSpace_matchesObs {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (o : OracleObs k State) :
    ComputableInLogSpace (fun p : α × ℕ => matchesObs c (enc p.1) p.2 o)
      (encProd enc encUnary) encBool := by
  let E := encProd enc encUnary
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hlen := computableInLogSpace_encLen_fst (enc := enc)
  have hpos := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .inputPos
  have hctrl := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .control
  have hout := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .output
  have hin := computableInLogSpace_oracleInSymCode (k := k) (State := State) (enc := enc) c
  have hheads : ComputableInLogSpace
      (fun p : α × ℕ => (Finset.univ.toList : List (Fin k)).all fun i =>
        decide (oracleReg k State c (.head i) (enc p.1) p.2 = symbolCode (o.workTapes i)))
      E encBool :=
    ComputableInLogSpace.listAll_const _ fun i _ => by
      have hi := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c (.head i)
      logspace
  unfold matchesObs; logspace

private theorem computableInLogSpace_nextRegFn {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (act : Turing.Action k Bool State) (r : Register k) :
    ComputableInLogSpace (fun p : α × ℕ => nextRegFn c act (enc p.1) p.2 r)
      (encProd enc encUnary) encUnary := by
  have hlen := computableInLogSpace_encLen_fst (enc := enc)
  cases r with
  | inputPos =>
    have hp := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .inputPos
    unfold nextRegFn nextRegisters; cases act.inputTape <;> simp only [inputMove] <;> logspace
  | control => exact ComputableInLogSpace.const _
  | output =>
    have ho := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .output
    unfold nextRegFn nextRegisters
    rcases act.output with _ | (_ | _) <;> simp only [outputStep] <;> logspace
  | head i | left i | right i =>
    have hh := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c (.head i)
    have hl := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c (.left i)
    have hr := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c (.right i)
    unfold nextRegFn nextRegisters
    rcases hw : act.workTapes i with ⟨w, d⟩
    cases w <;> cases d <;> simp only [hw, tapeStep, Option.elim] <;> logspace

private theorem computableInLogSpace_fitsNextFn {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (act : Turing.Action k Bool State) :
    ComputableInLogSpace (fun p : α × ℕ => fitsNextFn c act (enc p.1) p.2)
      (encProd enc encUnary) encBool := by
  have hR := computableInLogSpace_oracleRadix_fst (State := State) (enc := enc) c
  exact ComputableInLogSpace.listAll_const _ fun r _ => by
    have hr := computableInLogSpace_nextRegFn (enc := enc) c act r; logspace

private theorem computableInLogSpace_nextOracleID {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (act : Turing.Action k Bool State) :
    ComputableInLogSpace (fun p : α × ℕ => nextOracleID c act (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  have hpack := computableInLogSpace_pack
    (computableInLogSpace_oracleRadix_fst (State := State) (enc := enc) c) fun r =>
    computableInLogSpace_nextRegFn (enc := enc) c act r
  unfold nextOracleID; logspace

private theorem computableInLogSpace_receiveOracleID {α : Type} {enc : α ↪ List Bool} (c : ℕ)
    (nxt : State) (b : Bool) :
    ComputableInLogSpace (fun p : α × ℕ => receiveOracleID k c nxt b (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  have hpack : ComputableInLogSpace
      (fun p : α × ℕ => Cslib.Radix.pack (oracleRadix State c (enc p.1))
        (Function.update (fun r : Register k => oracleReg k State c r (enc p.1) p.2) .control
          (stateCode (some nxt)))) (encProd enc encUnary) encUnary :=
    computableInLogSpace_pack
      (computableInLogSpace_oracleRadix_fst (State := State) (enc := enc) c) fun r => by
      by_cases hrc : r = .control
      · subst hrc
        simpa [Function.update] using
          (ComputableInLogSpace.const (stateCode (some nxt)) :
            ComputableInLogSpace _ (encProd enc encUnary) encUnary)
      · simpa [Function.update, hrc] using
          computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c r
  unfold receiveOracleID
  logspace

private theorem computableInLogSpace_isHaltedID {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => isHaltedID k State c (enc p.1) p.2)
      (encProd enc encUnary) encBool := by
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hctrl := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .control
  unfold isHaltedID; logspace

private theorem computableInLogSpace_detStep {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => detStep M c (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  let E := encProd enc encUnary
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hhalt := computableInLogSpace_isHaltedID (k := k) (State := State) (enc := enc) c
  have hout := computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .output
  have hfold : ∀ l : List (OracleObs k State × MultiTapeMachine.Action k Bool State Unit),
      ComputableInLogSpace (fun p : α × ℕ =>
        l.foldr (fun entry rest =>
          if matchesObs c (enc p.1) p.2 entry.1 then
            match entry.2 with
            | .query _ _ => oracleV k State c (enc p.1) + p.2
            | .step act _ amov =>
              if decide (amov () = 0) && fitsNextFn c act (enc p.1) p.2 then
                nextOracleID c act (enc p.1) p.2
              else 2 * oracleV k State c (enc p.1) + 1
          else rest) (2 * oracleV k State c (enc p.1) + 1)) E encUnary := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; logspace
    | cons entry t ih =>
      simp only [List.foldr_cons]
      have hm := computableInLogSpace_matchesObs (enc := enc) c entry.1
      cases entry.2 with
      | query _ _ => dsimp only; logspace
      | step act _ amov =>
        dsimp only
        have hf := computableInLogSpace_fitsNextFn (enc := enc) c act
        have hn := computableInLogSpace_nextOracleID (enc := enc) c act
        have hfb1 :=
          ComputableInLogSpace.unaryAdd (ComputableInLogSpace.unaryMul (.const 2) hV) (.const 1)
        refine ComputableInLogSpace.ite hm ?_ ih
        by_cases hdir : amov () = 0
        · simpa only [hdir, decide_true, Bool.true_and] using ComputableInLogSpace.ite hf hn hfb1
        · simpa only [hdir, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hfb1
  have hfb := hfold (uniqueEntries M)
  unfold detStep; logspace

private theorem computableInLogSpace_emitAt {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ => emitAt M c (enc p.1) p.2)
      (encProd enc encUnary) encBits := by
  let E := encProd enc encUnary
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hhalt := computableInLogSpace_isHaltedID (k := k) (State := State) (enc := enc) c
  have hfold : ∀ l : List (OracleObs k State × MultiTapeMachine.Action k Bool State Unit),
      ComputableInLogSpace (fun p : α × ℕ =>
        l.foldr (fun entry rest =>
          if matchesObs c (enc p.1) p.2 entry.1 then
            match entry.2 with
            | .query _ _ => []
            | .step act qsym amov =>
              if decide (amov () = 0) && fitsNextFn c act (enc p.1) p.2 then (qsym ()).toList
              else []
          else rest) []) E encBits := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; logspace
    | cons entry t ih =>
      simp only [List.foldr_cons]
      have hm := computableInLogSpace_matchesObs (enc := enc) c entry.1
      cases entry.2 with
      | query _ _ => dsimp only; logspace
      | step act qsym amov =>
        dsimp only
        have hf := computableInLogSpace_fitsNextFn (enc := enc) c act
        by_cases hdir : amov () = 0
        · simp only [hdir, decide_true, Bool.true_and]; logspace
        · simp only [hdir, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; logspace
  have hfb := hfold (uniqueEntries M)
  unfold emitAt
  logspace

private theorem computableInLogSpace_detIter {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) :
    ComputableInLogSpace (fun p : (α × ℕ) × ℕ => detIter M c (enc p.1.1) p.1.2 p.2)
      (encProd (encProd enc encUnary) encUnary) encUnary := by
  let E := encProd (encProd enc encUnary) encUnary
  have hp1 : ComputableInLogSpace (fun p : (α × ℕ) × ℕ => p.1.1) E enc := by logspace
  have hV : ComputableInLogSpace (fun p : (α × ℕ) × ℕ => oracleV k State c (enc p.1.1))
      E encUnary := (computableInLogSpace_oracleV (k := k) (State := State) c).comp hp1
  have hbound : ComputableInLogSpace (fun p : (α × ℕ) × ℕ => 2 * oracleV k State c (enc p.1.1) + 2)
      E encUnary := by logspace
  have hinit : ComputableInLogSpace
      (fun p : (α × ℕ) × ℕ => min p.1.2 (2 * oracleV k State c (enc p.1.1) + 1)) E encUnary := by
    logspace
  have hstepArg : ComputableInLogSpace (fun z : ((α × ℕ) × ℕ) × ℕ => (z.1.1.1, z.2))
      (encProd E encUnary) (encProd enc encUnary) := by logspace
  have hstep : ComputableInLogSpace (fun z : ((α × ℕ) × ℕ) × ℕ => detStep M c (enc z.1.1.1) z.2)
      (encProd E encUnary) encUnary :=
    (computableInLogSpace_detStep (enc := enc) M c).comp hstepArg
  have hcount : ComputableInLogSpace (fun p : (α × ℕ) × ℕ => p.2) E encUnary := by logspace
  exact ComputableInLogSpace.iterate_unary hbound hinit hcount hstep
    fun p j _ => detStep_iter_lt M c (enc p.1.1) (by omega) j

private theorem computableInLogSpace_detQueryWord {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) (b₀ : Bool) :
    ComputableInLogSpace (fun p : α × ℕ => detQueryWord M c b₀ (enc p.1) p.2)
      (encProd enc encUnary) encBits := by
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hlen : ComputableInLogSpace (fun p : α × ℕ => oracleV k State c (enc p.1) + 1)
      (encProd enc encUnary) encUnary := by logspace
  have hemit : ComputableInLogSpace
      (fun z : (α × ℕ) × ℕ => emitAt M c (enc z.1.1) (detIter M c (enc z.1.1) z.1.2 z.2))
      (encProd (encProd enc encUnary) encUnary) encBits :=
    (computableInLogSpace_emitAt (enc := enc) M c).comp
      (ComputableInLogSpace.pair
        ((ComputableInLogSpace.fst _ _).comp (ComputableInLogSpace.fst _ _))
        (computableInLogSpace_detIter (enc := enc) M c))
  have hflat := ComputableInLogSpace.flatMapBits_range hlen hemit
  exact ComputableInLogSpace.bitsAppend (.const [b₀]) hflat

private theorem computableInLogSpace_actionEnabled {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ)
    (act : MultiTapeMachine.Action k Bool State Unit) :
    ComputableInLogSpace (fun p : α × ℕ => actionEnabled M c act (enc p.1) p.2)
      (encProd enc encUnary) encBool :=
  ComputableInLogSpace.listAny_const (obsForAction M act) fun o _ =>
    computableInLogSpace_matchesObs (enc := enc) c o

/-- Logspace computability of the query-submission target ID `frozenReceiveID`. -/
private theorem computableInLogSpace_frozenReceiveID {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) (c : ℕ) (b : Bool) :
    ComputableInLogSpace (fun p : α × ℕ => frozenReceiveID M c b (enc p.1) p.2)
      (encProd enc encUnary) encUnary := by
  let E := encProd enc encUnary
  have hV := computableInLogSpace_oracleV_fst (k := k) (State := State) (enc := enc) c
  have hfold : ∀ l : List (OracleObs k State × MultiTapeMachine.Action k Bool State Unit),
      ComputableInLogSpace (fun p : α × ℕ =>
        l.foldr (fun entry rest =>
          if matchesObs c (enc p.1) p.2 entry.1 then
            match entry.2 with
            | .query () nxt => receiveOracleID k c nxt b (enc p.1) p.2
            | .step _ _ _ => oracleV k State c (enc p.1) + 1
          else rest) (oracleV k State c (enc p.1) + 1)) E encUnary := by
    intro l
    induction l with
    | nil => simp only [List.foldr_nil]; logspace
    | cons entry t ih =>
      simp only [List.foldr_cons]
      have hm := computableInLogSpace_matchesObs (enc := enc) c entry.1
      cases entry.2 with
      | query u nxt =>
        cases u; dsimp only
        have hr := computableInLogSpace_receiveOracleID (k := k) (enc := enc) c nxt b; logspace
      | step _ _ _ => dsimp only; logspace
  exact hfold (uniqueEntries M)

/-- Logspace computability of pulling back a `(w, u)` function onto edge triples `(a, u, v)`. -/
private theorem computableInLogSpace_onEdgeAU {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : List Bool → ℕ → β}
    (hf : ComputableInLogSpace (fun p : α × ℕ => f (enc p.1) p.2) (encProd enc encUnary) encB) :
    ComputableInLogSpace (fun p : α × ℕ × ℕ => f (enc p.1) p.2.1)
      (encProd enc (encProd encUnary encUnary)) encB := by
  have hau : ComputableInLogSpace (fun p : α × ℕ × ℕ => (p.1, p.2.1))
      (encProd enc (encProd encUnary encUnary)) (encProd enc encUnary) := by logspace
  exact hf.comp hau

/-- Logspace computability of `oracleV` on edge triples `(a, u, v)`. -/
private theorem computableInLogSpace_triple_oracleV {α : Type} {enc : α ↪ List Bool} (c : ℕ) :
    ComputableInLogSpace (fun p : α × ℕ × ℕ => oracleV k State c (enc p.1))
      (encProd enc (encProd encUnary encUnary)) encUnary := by
  have h1 : ComputableInLogSpace (fun p : α × ℕ × ℕ => p.1)
      (encProd enc (encProd encUnary encUnary)) enc := by logspace
  exact (computableInLogSpace_oracleV (k := k) (State := State) c).comp h1

/-- `NL` membership of a single query-writing deterministic macro-step action. -/
private theorem detQueryStep_mem_NL {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) {O : Set (List Bool)} (hO : O ∈ NL encBits)
    (c : ℕ) (a : Turing.Action k Bool State) (qsym : Unit → Option Bool) (amov : Unit → SignType)
    (b₀ : Bool) (ham : amov () = 0) (hq : qsym () = some b₀) :
    {(x, u, v) : α × ℕ × ℕ | ActionMacroEdge M O c (.step a qsym amov) (enc x) u v} ∈
      NL (encProd enc (encProd encUnary encUnary)) := by
  let encE := encProd enc (encProd encUnary encUnary)
  have hV := computableInLogSpace_triple_oracleV (k := k) (State := State) (enc := enc) c
  have hV2 := ComputableInLogSpace.unaryMul (.const 2) hV
  have hv : ComputableInLogSpace (fun p : α × ℕ × ℕ => p.2.2) encE encUnary :=
    (ComputableInLogSpace.snd _ _).comp (ComputableInLogSpace.snd _ _)
  have hen := computableInLogSpace_onEdgeAU
    (computableInLogSpace_actionEnabled (enc := enc) M c (.step a qsym amov))
  have hfit := computableInLogSpace_onEdgeAU (computableInLogSpace_fitsNextFn (enc := enc) c a)
  have hnxt := computableInLogSpace_onEdgeAU (computableInLogSpace_nextOracleID (enc := enc) c a)
  have he := (computableInLogSpace_detIter (enc := enc) M c).comp
    (ComputableInLogSpace.pair (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _) hnxt)
      (ComputableInLogSpace.unaryAdd hV (.const 1)))
  have hqfn := (computableInLogSpace_detQueryWord (enc := enc) M c b₀).comp
    (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _) hnxt)
  let eFn (p : α × ℕ × ℕ) : ℕ :=
    detIter M c (enc p.1) (nextOracleID c a (enc p.1) p.2.1) (oracleV k State c (enc p.1) + 1)
  let Spre : Set (α × ℕ × ℕ) := {p |
    actionEnabled M c (.step a qsym amov) (enc p.1) p.2.1 = true ∧
    fitsNextFn c a (enc p.1) p.2.1 = true}
  let Sacc : Set (α × ℕ × ℕ) :=
    {p | eFn p = 2 * oracleV k State c (enc p.1) ∧ p.2.2 = oracleV k State c (enc p.1)}
  let Ssub (b : Bool) : Set (α × ℕ × ℕ) := {p | oracleV k State c (enc p.1) ≤ eFn p ∧
    eFn p < 2 * oracleV k State c (enc p.1) ∧
    p.2.2 = frozenReceiveID M c b (enc p.1) (eFn p - oracleV k State c (enc p.1))}
  let Spos : Set (α × ℕ × ℕ) :=
    {p | detQueryWord M c b₀ (enc p.1) (nextOracleID c a (enc p.1) p.2.1) ∈ O}
  let Sneg : Set (α × ℕ × ℕ) :=
    {p | detQueryWord M c b₀ (enc p.1) (nextOracleID c a (enc p.1) p.2.1) ∉ O}
  have hpre : Spre ∈ NL encE :=
    L_subset_NL ⟨_, ComputableInLogSpace.bool_and hen hfit, fun _ => by simp [Spre]⟩
  have hacc : Sacc ∈ NL encE := L_subset_NL ⟨_, ComputableInLogSpace.bool_and
    (ComputableInLogSpace.unaryEq he hV2) (ComputableInLogSpace.unaryEq hv hV),
    fun _ => by simp [Sacc, eFn]⟩
  have hsub (b : Bool) : Ssub b ∈ NL encE := by
    have hfr := (computableInLogSpace_frozenReceiveID (enc := enc) M c b).comp
      (ComputableInLogSpace.pair (ComputableInLogSpace.fst _ _)
        (ComputableInLogSpace.unarySub he hV))
    exact L_subset_NL ⟨_, ComputableInLogSpace.bool_and (ComputableInLogSpace.bool_and
      (ComputableInLogSpace.unaryLe hV he) (ComputableInLogSpace.unaryLt he hV2))
      (ComputableInLogSpace.unaryEq hv hfr), fun _ => by simp [Ssub, eFn, and_assoc]⟩
  have hpos : Spos ∈ NL encE := LogSpaceReducible.mem_NL ⟨_, hqfn, fun _ => Iff.rfl⟩ hO
  have hneg : Sneg ∈ NL encE :=
    LogSpaceReducible.mem_NL ⟨_, hqfn, fun _ => Iff.rfl⟩ (compl_mem_NL hO)
  have hset : {(x, u, v) : α × ℕ × ℕ | ActionMacroEdge M O c (.step a qsym amov) (enc x) u v} =
      Spre ∩ (Sacc ∪ ((Ssub true ∩ Spos) ∪ (Ssub false ∩ Sneg))) := by
    ext ⟨x, u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, ActionMacroEdge,
      Spre, Sacc, Ssub, Spos, Sneg, eFn, ham, hq, true_and]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3.imp id fun ⟨h4, h5, h6⟩ =>
      h6.imp (fun ⟨h7, h8⟩ => ⟨⟨h4, h5, h7⟩, h8⟩) (fun ⟨h7, h8⟩ => ⟨⟨h4, h5, h7⟩, h8⟩)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3.imp id fun h4 =>
        h4.elim (fun ⟨⟨h5, h6, h7⟩, h8⟩ => ⟨h5, h6, .inl ⟨h7, h8⟩⟩)
          (fun ⟨⟨h5, h6, h7⟩, h8⟩ => ⟨h5, h6, .inr ⟨h7, h8⟩⟩)⟩⟩
  rw [hset]
  exact inter_mem_NL hpre (union_mem_NL hacc
    (union_mem_NL (inter_mem_NL (hsub true) hpos) (inter_mem_NL (hsub false) hneg)))

/-- `NL` membership of a single fixed action's contribution to the macro-step edge relation. -/
private theorem actionMacroEdge_mem_NL {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) {O : Set (List Bool)} (hO : O ∈ NL encBits)
    (c : ℕ) (act : MultiTapeMachine.Action k Bool State Unit) :
    {(x, u, v) : α × ℕ × ℕ | ActionMacroEdge M O c act (enc x) u v} ∈
      NL (encProd enc (encProd encUnary encUnary)) := by
  have hen := computableInLogSpace_onEdgeAU
    (computableInLogSpace_actionEnabled (enc := enc) M c act)
  cases act with
  | query u nxt =>
    cases u
    classical
    obtain ⟨b, hb⟩ : ∃ b : Bool, b = true ↔ ([] : List Bool) ∈ O :=
      ⟨decide (([] : List Bool) ∈ O), by simp⟩
    have hr := computableInLogSpace_onEdgeAU
      (computableInLogSpace_receiveOracleID (k := k) (enc := enc) c nxt b)
    exact L_subset_NL ⟨fun p => actionEnabled M c (.query () nxt) (enc p.1) p.2.1 &&
      decide (p.2.2 = receiveOracleID k c nxt b (enc p.1) p.2.1),
      by logspace, fun ⟨_, _, _⟩ => by cases b <;> simp [ActionMacroEdge, ← hb]⟩
  | step a qsym amov =>
    by_cases ham : amov () = 0
    · cases hq : qsym () with
      | none =>
        have hfit := computableInLogSpace_onEdgeAU
          (computableInLogSpace_fitsNextFn (enc := enc) c a)
        have hnxt := computableInLogSpace_onEdgeAU
          (computableInLogSpace_nextOracleID (enc := enc) c a)
        exact L_subset_NL ⟨fun p => actionEnabled M c (.step a qsym amov) (enc p.1) p.2.1 &&
          fitsNextFn c a (enc p.1) p.2.1 && decide (p.2.2 = nextOracleID c a (enc p.1) p.2.1),
          by logspace, fun ⟨_, _, _⟩ => by simp [ActionMacroEdge, ham, hq, and_assoc]⟩
      | some b₀ => exact detQueryStep_mem_NL (enc := enc) M hO c a qsym amov b₀ ham hq
    · exact L_subset_NL ⟨fun _ => false, .const false,
        fun ⟨_, _, _⟩ => by simp [ActionMacroEdge, ham]⟩

/-- The macro-step edge relation of `M` relative to `O ∈ NL encBits` belongs to `NL`. -/
theorem macroEdge_mem_NL {α : Type} {enc : α ↪ List Bool}
    (M : MultiTapeMachine k Bool State Unit Set) {O : Set (List Bool)} (hO : O ∈ NL encBits)
    (c : ℕ) :
    {(x, u, v) : α × ℕ × ℕ | MacroEdge M O c (enc x) u v} ∈
      NL (encProd enc (encProd encUnary encUnary)) := by
  let encE := encProd enc (encProd encUnary encUnary)
  have hV := computableInLogSpace_triple_oracleV (k := k) (State := State) (enc := enc) c
  have hctrl := computableInLogSpace_onEdgeAU
    (computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .control)
  have hout := computableInLogSpace_onEdgeAU
    (computableInLogSpace_oracleReg (k := k) (State := State) (enc := enc) c .output)
  have hacc : {(x, u, v) : α × ℕ × ℕ | isHaltedAcceptID k State c (enc x) u = true ∧
      v = oracleV k State c (enc x)} ∈ NL encE :=
    L_subset_NL ⟨fun p => decide (p.2.1 < oracleV k State c (enc p.1)) &&
      decide (oracleReg k State c .control (enc p.1) p.2.1 = stateCode (none : Option State)) &&
      decide (oracleReg k State c .output (enc p.1) p.2.1 = 1) &&
      decide (p.2.2 = oracleV k State c (enc p.1)),
      by logspace, fun ⟨_, _, _⟩ => by simp [isHaltedAcceptID, and_assoc]⟩
  have hlist : ∀ l : List (MultiTapeMachine.Action k Bool State Unit),
      {(x, u, v) : α × ℕ × ℕ | ∃ act ∈ l, ActionMacroEdge M O c act (enc x) u v} ∈ NL encE := by
    intro l
    induction l with
    | nil => exact L_subset_NL ⟨fun _ => false, .const false, fun ⟨_, _, _⟩ => by simp⟩
    | cons act t ih =>
      have hs : {(x, u, v) : α × ℕ × ℕ | ∃ a ∈ act :: t, ActionMacroEdge M O c a (enc x) u v} =
          {(x, u, v) | ActionMacroEdge M O c act (enc x) u v} ∪
          {(x, u, v) | ∃ a ∈ t, ActionMacroEdge M O c a (enc x) u v} := by
        ext ⟨_, _, _⟩; simp [Set.mem_union]
      rw [hs]
      exact union_mem_NL (actionMacroEdge_mem_NL (enc := enc) M hO c act) ih
  have hm : {(x, u, v) : α × ℕ × ℕ | MacroEdge M O c (enc x) u v} =
      {(x, u, v) | isHaltedAcceptID k State c (enc x) u = true ∧ v = oracleV k State c (enc x)} ∪
      {(x, u, v) | ∃ act ∈ (Finset.univ.toList : List (MultiTapeMachine.Action k Bool State Unit)),
        ActionMacroEdge M O c act (enc x) u v} := by
    ext ⟨_, _, _⟩; simp [MacroEdge]
  rw [hm]
  exact union_mem_NL hacc (hlist Finset.univ.toList)

end Cslib.Complexity.NLOracleInternal
