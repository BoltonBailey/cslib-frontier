/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Counting
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.SharpLAdd
public import Mathlib.Algebra.Ring.Subsemiring.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution

/-!
# Multiplicative closure and semiring structure of `#L`

Proves that `Cslib.Complexity.SharpL` is closed under pointwise multiplication on native
logarithmic-space counting machines (`Turing.MultiTapeCTM`), bundling `SharpL` as a
`Subsemiring (α → ℕ)`.

## Main definitions

* `Cslib.Complexity.SharpL.subsemiring`: `#L` as a subsemiring of `α → ℕ`.

## Main results

* `Cslib.Complexity.SharpL.mul_mem`: `SharpL` is closed under pointwise multiplication.

## Implementation notes

* `mulCTM M₁ M₂` runs in three disjoint control phases (`MulState`):
  1. **Phase 1 (`first`)**: executes `M₁` on the lower `k₁` work tapes while tracking whether `M₁`'s
     output equals `[true]` in a 3-state automaton (`outTag : List Bool → Fin 3`), suppressing all
     output writes; accepting halts transition to `rewindStart` while non-accepting halts halt with
     empty output.
  2. **Phase 2 (`rewindStart` / `rewindScan`)**: deterministically scans the input head left to the
     left sentinel `0` and steps right to `1` in `O(n)` steps and `0` work-tape moves.
  3. **Phase 3 (`second`)**: executes `M₂` on the untouched upper `k₂` work tapes, emitting `M₂`'s
     output directly.
* Lower `k₁` tapes move only in Phase 1 (`mulCTM_lower_space_le`) and upper `k₂` tapes move only
  in Phase 3 (`mulCTM_upper_space_le`), yielding exact additive work space `s₁ + s₂`.
* Structural invariants (`CfgTapeEq`, `MulStepNotSecond`) record multi-field configuration
  agreements via named fields instead of nested conjunctions.
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM Finset

variable {α : Type}

/-! ### Finite-control output monitor and product counting machine -/

/-- Finite-control summary of an output word for checking `output = [true]`:
`0` = `[]`, `1` = `[true]`, `2` = any other word. -/
private def outTag : List Bool → Fin 3
  | [] => 0
  | [true] => 1
  | _ => 2

private def stepOutTag (tag : Fin 3) (b : Option Bool) : Fin 3 :=
  match b with
  | none => tag
  | some true => if tag = 0 then 1 else 2
  | some false => 2

private theorem outTag_append (w : List Bool) (b : Option Bool) :
    outTag (w ++ b.toList) = stepOutTag (outTag w) b := by
  cases b with
  | none => simp only [Option.toList_none, List.append_nil, stepOutTag]
  | some b =>
    cases w with
    | nil => cases b <;> rfl
    | cons x xs => cases x <;> cases xs <;> cases b <;> rfl

private theorem outTag_eq_one_iff (w : List Bool) : outTag w = 1 ↔ w = [true] := by
  cases w with
  | nil => decide
  | cons x xs => cases x <;> cases xs <;> simp [outTag]

/-- Control state for logspace multiplication of two counting machines:
run `M₁` on tapes `0 .. k₁ - 1` monitoring `[true]` in `Fin 3`, rewind the input head in `0` extra
work space, then run `M₂` on blank tapes `k₁ .. k₁ + k₂ - 1`. -/
private inductive MulState (S₁ S₂ : Type) where
  | first (q : S₁) (tag : Fin 3)
  | rewindStart
  | rewindScan
  | second (q : S₂)

private instance instFiniteMulState {S₁ S₂ : Type} [Finite S₁] [Finite S₂] :
    Finite (MulState S₁ S₂) := by
  refine Finite.of_injective (f := fun s : MulState S₁ S₂ =>
    match s with
    | .first q t => Sum.inl (q, t)
    | .rewindStart => Sum.inr (Sum.inl false)
    | .rewindScan => Sum.inr (Sum.inl true)
    | .second q => Sum.inr (Sum.inr q)) ?_
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- Native counting machine multiplying the accepting branch counts of `M₁` and `M₂` in additive
work space `s₁ + s₂`. -/
private def mulCTM {k₁ k₂ : ℕ} {S₁ S₂ : Type}
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) :
    MultiTapeCTM (k₁ + k₂) Bool (MulState S₁ S₂) where
  initial := .first M₁.initial 0
  tr state sym work _ :=
    match state with
    | .first q tag =>
      (M₁.tr q sym (fun i => work (Fin.castAdd k₂ i)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        let tag' := stepOutTag tag act.output
        let nextSt : Option (MulState S₁ S₂) :=
          match act.state with
          | some q' => some (.first q' tag')
          | none => if tag' = 1 then some .rewindStart else none
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases act.workTapes fun _ => (none, 0)
            output := none
            state := nextSt }
    | .rewindStart =>
      [MultiTapeMachine.Action.emptyOracleEquiv.symm
        { inputTape := -1
          workTapes := fun _ => (none, 0)
          output := none
          state := some .rewindScan }]
    | .rewindScan =>
      match sym with
      | some _ =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := -1
            workTapes := fun _ => (none, 0)
            output := none
            state := some .rewindScan }]
      | none =>
        [MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := 1
            workTapes := fun _ => (none, 0)
            output := none
            state := some (.second M₂.initial) }]
    | .second q =>
      (M₂.tr q sym (fun j => work (Fin.natAdd k₁ j)) Empty.elim).map fun a0 =>
        let act := MultiTapeMachine.Action.emptyOracleEquiv a0
        MultiTapeMachine.Action.emptyOracleEquiv.symm
          { inputTape := act.inputTape
            workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes
            output := act.output
            state := act.state.map .second }

/-- Combine `M₁`-tapes and `M₂`-tapes into a single `(k₁ + k₂)`-tape configuration of `mulCTM`. -/
private def mulCfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (st : Option (MulState S₁ S₂)) (inPos : Fin (input.length + 2))
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (wt₂ : Fin k₂ → ℤ → Option Bool) (wp₂ : Fin k₂ → ℤ)
    (out : List Bool) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input where
  state := st
  inputPos := inPos
  workTapes := Fin.addCases wt₁ wt₂
  workTapePos := Fin.addCases wp₁ wp₂
  output := out

/-- Phase 1 control state of `mulCTM` corresponding to a configuration of `M₁`. -/
private def mulPhase1State {k₁ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c₁ : Cfg k₁ Bool S₁ input) : Option (MulState S₁ S₂) :=
  match c₁.state with
  | some q => some (.first q (outTag c₁.output))
  | none => if outTag c₁.output = 1 then some .rewindStart else none

/-- Configuration of `mulCTM` representing `c₁` in Phase 1 with blank upper tapes. -/
private def mulPhase1Cfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (c₁ : Cfg k₁ Bool S₁ input) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (mulPhase1State c₁) c₁.inputPos c₁.workTapes c₁.workTapePos
    (fun _ _ => none) (fun _ => 0) []

/-- Configuration of `mulCTM` in Phase 2 (`rewindStart` or `rewindScan`) with frozen lower tapes
and blank upper tapes. -/
private def mulRewindCfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (st : MulState S₁ S₂) (inPos : Fin (input.length + 2))
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ) :
    Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (some st) inPos wt₁ wp₁ (fun _ _ => none) (fun _ => 0) []

/-- Configuration of `mulCTM` representing `c₂` in Phase 3 with frozen lower tapes `(wt₁, wp₁)`. -/
private def mulPhase3Cfg {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (c₂ : Cfg k₂ Bool S₂ input) : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
  mulCfg (c₂.state.map .second) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output

/-! ### Phase 1–3 halting and branch-count correctness -/

section MulCount

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}

/-- A single deterministic counting step preserves `HaltsWithin` and `acceptCount`. -/
private theorem haltsWithin_acceptCount_singleton {k : ℕ} {State : Type}
    {M : MultiTapeCTM k Bool State} {cfg : Cfg k Bool State input}
    {q : State} (hq : cfg.state = some q) {act : Turing.Action k Bool State}
    (hact : M.actions cfg = [act]) {t : ℕ} {cfg' : Cfg k Bool State input}
    (hnext : act.apply cfg = cfg') (hh : M.HaltsWithin t cfg') :
    M.HaltsWithin (t + 1) cfg ∧ M.acceptCount (t + 1) cfg = M.acceptCount t cfg' := by
  refine ⟨HaltsWithin.step (hact.symm ▸ List.cons_ne_nil _ _) fun idx => ?_, ?_⟩
  · have h0 : idx.val = 0 :=
      Nat.lt_one_iff.mp (by simpa only [hact, List.length_singleton] using idx.isLt)
    change M.HaltsWithin t ((M.actions cfg)[idx.val].apply cfg)
    simpa only [hact, h0, List.getElem_cons_zero, hnext] using hh
  · rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_succ _ cfg t q hq, hact,
      List.flatMap_singleton, hnext]
    exact countP_runList M (· == [true]) t cfg'

/-- Mapped actions lift both `HaltsWithin` and scaled `acceptCount` across a single step. -/
private theorem haltsWithin_acceptCount_of_actions_map
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c₁ : Cfg k₁ Bool S₁ input} {c₂ : Cfg k₂ Bool S₂ input}
    {q₁ : S₁} {q₂ : S₂} (hq₁ : c₁.state = some q₁) (hq₂ : c₂.state = some q₂)
    {lift : Turing.Action k₁ Bool S₁ → Turing.Action k₂ Bool S₂}
    (hne : M₁.actions c₁ ≠ []) (hact : M₂.actions c₂ = (M₁.actions c₁).map lift)
    {t₁ t₂ factor : ℕ}
    (ih : ∀ idx : Fin (M₁.actions c₁).length,
      M₂.HaltsWithin t₂ ((lift (M₁.actions c₁)[idx]).apply c₂) ∧
        M₂.acceptCount t₂ ((lift (M₁.actions c₁)[idx]).apply c₂) =
          M₁.acceptCount t₁ (((M₁.actions c₁)[idx]).apply c₁) * factor) :
    M₂.HaltsWithin (t₂ + 1) c₂ ∧
      M₂.acceptCount (t₂ + 1) c₂ = M₁.acceptCount (t₁ + 1) c₁ * factor := by
  refine ⟨HaltsWithin.step (hact ▸ mt List.map_eq_nil_iff.1 hne) fun idx => ?_, ?_⟩
  · have hlt : idx.val < (M₁.actions c₁).length := by
      simpa only [hact, List.length_map] using idx.isLt
    have hget : (M₂.actions c₂)[idx] = lift ((M₁.actions c₁)[idx.val]'hlt) := by
      change (M₂.actions c₂)[idx.val] = _
      simp only [hact, List.getElem_map]
    rw [hget]
    exact (ih ⟨idx.val, hlt⟩).1
  · rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
      runList_succ _ c₂ t₂ q₂ hq₂, runList_succ _ c₁ t₁ q₁ hq₁,
      hact, List.flatMap_map, List.countP_flatMap, List.countP_flatMap,
      ← List.sum_map_mul_right]
    congr 1
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have hi_eq := (ih ⟨i, hi⟩).2
    rwa [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList,
      ← countP_runList] at hi_eq

/-- Phase 3 of `mulCTM`: running `M₂` on the upper `k₂` tapes preserves `HaltsWithin` and exact
`acceptCount`. -/
private theorem mulCTM_phase3
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    {t₂ : ℕ} {c₂ : Cfg k₂ Bool S₂ input} (h₂ : M₂.HaltsWithin t₂ c₂) :
    (mulCTM M₁ M₂).HaltsWithin t₂ (mulPhase3Cfg wt₁ wp₁ c₂) ∧
      (mulCTM M₁ M₂).acceptCount t₂ (mulPhase3Cfg wt₁ wp₁ c₂) = M₂.acceptCount t₂ c₂ := by
  induction h₂ with
  | @halt fuel c₂ hh =>
    have hst : (c₂.state.map MulState.second : Option (MulState S₁ S₂)) = none := by simp [hh]
    refine ⟨HaltsWithin.halt hst, ?_⟩
    rw [MultiTapeCTM.acceptCount, MultiTapeCTM.acceptCount, ← countP_runList, ← countP_runList,
      runList_halted _ hst, runList_halted _ hh]
    simp [mulPhase3Cfg, mulCfg, hh]
  | @step fuel c₂ hne hnext ih =>
    cases hs : c₂.state with
    | none => exact absurd (M₂.actions_of_halted hs) hne
    | some q =>
      -- Relate the Phase-3 actions and their results to `M₂`'s actions.
      let lift2 (act : Turing.Action k₂ Bool S₂) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        { inputTape := act.inputTape, workTapes := Fin.addCases (fun _ => (none, 0)) act.workTapes,
          output := act.output, state := act.state.map .second }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.second q)) c₂.inputPos wt₁ wp₁ c₂.workTapes c₂.workTapePos c₂.output
      have hcfg_eq : mulPhase3Cfg wt₁ wp₁ c₂ = cfg := by simp [mulPhase3Cfg, cfg, hs]
      have hact : (mulCTM M₁ M₂).actions cfg = (M₂.actions c₂).map lift2 := by
        have hws : (fun j : Fin k₂ => cfg.workTapeSymbols (Fin.natAdd k₁ j)) =
            c₂.workTapeSymbols := funext fun j => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.second q) c₂.inputSymbol cfg.workTapeSymbols Empty.elim).map
            MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift2]
      have happly (act : Turing.Action k₂ Bool S₂) :
          (lift2 act).apply cfg = mulPhase3Cfg wt₁ wp₁ (act.apply c₂) :=
        Cfg.ext rfl rfl
          (funext fun i => funext fun z => by
            induction i using Fin.addCases <;>
              simp [Turing.Action.apply_workTapes, lift2, cfg, mulPhase3Cfg, mulCfg])
          (funext fun i => by
            induction i using Fin.addCases <;>
              simp [Turing.Action.apply_workTapePos, lift2, cfg, mulPhase3Cfg, mulCfg])
          rfl
      rw [hcfg_eq]
      simpa only [mul_one] using haltsWithin_acceptCount_of_actions_map (factor := 1) hs rfl hne
        hact fun idx => by simpa only [happly, mul_one] using ih idx

/-- Phase 2 of `mulCTM`: deterministic input-head rewind from any position in `Fin (n + 2)` to `1`,
taking at most `n + 3` steps and `0` work-tape moves, then handing off to Phase 3. -/
private theorem mulCTM_phase2
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (wt₁ : Fin k₁ → ℤ → Option Bool) (wp₁ : Fin k₁ → ℤ)
    (inPos : Fin (input.length + 2))
    {t₂ : ℕ} (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input)) :
    (mulCTM M₁ M₂).HaltsWithin (input.length + 2 + t₂)
        (mulRewindCfg .rewindStart inPos wt₁ wp₁) ∧
      (mulCTM M₁ M₂).acceptCount (input.length + 2 + t₂)
        (mulRewindCfg .rewindStart inPos wt₁ wp₁) =
        M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  let stepRight : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := 1, workTapes := fun _ => (none, 0), output := none,
      state := some (.second M₂.initial) }
  let stepLeft : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
    { inputTape := -1, workTapes := fun _ => (none, 0), output := none, state := some .rewindScan }
  have happly_left (st : MulState S₁ S₂) (p : Fin (input.length + 2)) :
      stepLeft.apply (mulRewindCfg st p wt₁ wp₁) =
        mulRewindCfg .rewindScan (moveInputPos p (-1)) wt₁ wp₁ :=
    Cfg.ext rfl rfl (funext fun _ => funext fun _ => rfl)
      (funext fun _ => by simp [Turing.Action.apply_workTapePos, stepLeft, mulRewindCfg, mulCfg])
      (by simp [Turing.Action.apply_output, stepLeft, mulRewindCfg, mulCfg])
  -- Induction on the remaining distance `m = p.val ≤ input.length` to the left sentinel `0`.
  have hscan : ∀ (m : ℕ) (p : Fin (input.length + 2)), p.val = m → p.val ≤ input.length →
      (mulCTM M₁ M₂).HaltsWithin (p.val + 1 + t₂) (mulRewindCfg .rewindScan p wt₁ wp₁) ∧
        (mulCTM M₁ M₂).acceptCount (p.val + 1 + t₂) (mulRewindCfg .rewindScan p wt₁ wp₁) =
          M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
    intro m
    induction m with
    | zero =>
      intro p hm _
      let sc := mulRewindCfg (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) .rewindScan p wt₁ wp₁
      have hsym : sc.inputSymbol = none := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulRewindCfg, mulCfg, inputAt, hm]
      have hact : (mulCTM M₁ M₂).actions sc = [stepRight] := by
        have hst : sc.state = some .rewindScan := rfl
        simp only [actions, hst, mulCTM, hsym]
        rfl
      have hnext : stepRight.apply sc = mulPhase3Cfg wt₁ wp₁ (Cfg.init M₂.initial input) :=
        Cfg.ext rfl (Fin.ext (by
          change (moveInputPos p 1).val = 1
          rw [val_moveInputPos_eq_moveInputPosNat, hm]
          simp only [moveInputPosNat, SignType.coe_one]
          omega))
          (funext fun _ => funext fun _ => rfl)
          (funext fun _ => by
            simp [Turing.Action.apply_workTapePos, stepRight, sc, mulRewindCfg, mulPhase3Cfg,
              mulCfg, Cfg.init])
          (by simp [Turing.Action.apply_output, stepRight, sc, mulRewindCfg, mulPhase3Cfg,
            mulCfg, Cfg.init])
      have h3 := mulCTM_phase3 M₁ M₂ wt₁ wp₁ h₂
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact hnext h3.1
      rw [show p.val + 1 + t₂ = t₂ + 1 by omega]
      exact ⟨hstep.1, hstep.2.trans h3.2⟩
    | succ m ih =>
      intro p hm hp
      let sc := mulRewindCfg (k₂ := k₂) (S₁ := S₁) (S₂ := S₂) .rewindScan p wt₁ wp₁
      have hsym : sc.inputSymbol = some (input[m]'(by omega)) := by
        rw [Cfg.inputSymbol_eq_inputAt]
        simp [sc, mulRewindCfg, mulCfg, inputAt, hm,
          List.getElem?_eq_getElem (by omega : m < input.length)]
      have hact : (mulCTM M₁ M₂).actions sc = [stepLeft] := by
        have hst : sc.state = some .rewindScan := rfl
        simp only [actions, hst, mulCTM, hsym]
        rfl
      have hp'_val : (moveInputPos p (-1)).val = m := by
        rw [MultiTapeTM.val_moveInputPos_neg, hm]
        omega
      have hrec := ih (moveInputPos p (-1)) hp'_val (by omega)
      have hstep := haltsWithin_acceptCount_singleton (q := .rewindScan) rfl hact
        (happly_left .rewindScan p) hrec.1
      rw [show p.val + 1 + t₂ = ((moveInputPos p (-1)).val + 1 + t₂) + 1 by omega]
      exact ⟨hstep.1, hstep.2.trans hrec.2⟩
  -- Take the initial left step from `rewindStart`, guaranteeing `p₁.val ≤ input.length`.
  have hp₁_le : (moveInputPos inPos (-1)).val ≤ input.length := by
    have := inPos.isLt
    rw [MultiTapeTM.val_moveInputPos_neg]
    omega
  have hsc := hscan _ (moveInputPos inPos (-1)) rfl hp₁_le
  have hstep0 := haltsWithin_acceptCount_singleton (q := .rewindStart) rfl
    (by simp [actions, mulCTM, mulRewindCfg, mulCfg, stepLeft]) (happly_left .rewindStart inPos)
    (hsc.1.mono (by omega : (moveInputPos inPos (-1)).val + 1 + t₂ ≤ input.length + 1 + t₂))
  rw [show input.length + 2 + t₂ = (input.length + 1 + t₂) + 1 by omega]
  exact ⟨hstep0.1, hstep0.2.trans ((hsc.1.branchCount_eq (by omega) _).trans hsc.2)⟩

/-- Phase 1 of `mulCTM`: running `M₁` on the lower `k₁` tapes multiplies accepting counts by
`M₂.acceptCount t₂ (init input)`. -/
private theorem mulCTM_phase1
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    {t₁ t₂ : ℕ} (h₂ : M₂.HaltsWithin t₂ (Cfg.init M₂.initial input))
    {c₁ : Cfg k₁ Bool S₁ input} (h₁ : M₁.HaltsWithin t₁ c₁) :
    (mulCTM M₁ M₂).HaltsWithin (t₁ + (input.length + 2 + t₂)) (mulPhase1Cfg c₁) ∧
      (mulCTM M₁ M₂).acceptCount (t₁ + (input.length + 2 + t₂)) (mulPhase1Cfg c₁) =
        M₁.acceptCount t₁ c₁ * M₂.acceptCount t₂ (Cfg.init M₂.initial input) := by
  induction h₁ with
  | @halt fuel c₁ hh =>
    have hcnt₁ : M₁.acceptCount fuel c₁ = if c₁.output = [true] then 1 else 0 := by
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ hh]
      simp [hh]
    rw [hcnt₁]
    by_cases hout : c₁.output = [true]
    · have hp2 := mulCTM_phase2 M₁ M₂ c₁.workTapes c₁.workTapePos c₁.inputPos h₂
      have hcfg_rw : mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁ =
          mulRewindCfg .rewindStart c₁.inputPos c₁.workTapes c₁.workTapePos := by
        simp [mulPhase1Cfg, mulPhase1State, mulRewindCfg, hh, hout, outTag]
      rw [hcfg_rw]
      simp only [hout, ↓reduceIte, one_mul]
      exact ⟨hp2.1.mono (Nat.le_add_left _ _),
        (hp2.1.branchCount_eq (Nat.le_add_left _ _) _).trans hp2.2⟩
    · have htag : outTag c₁.output ≠ 1 := fun h => hout ((outTag_eq_one_iff _).1 h)
      have hst_none : (mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁).state = none := by
        simp [mulPhase1Cfg, mulPhase1State, mulCfg, hh, htag]
      simp only [hout, ↓reduceIte, zero_mul]
      refine ⟨HaltsWithin.halt hst_none, ?_⟩
      rw [MultiTapeCTM.acceptCount, ← countP_runList, runList_halted _ hst_none]
      simp [mulPhase1Cfg, mulCfg]
  | @step fuel c₁ hne hnext ih =>
    cases hs : c₁.state with
    | none => exact absurd (M₁.actions_of_halted hs) hne
    | some q =>
      -- Lift each `M₁` action to a Phase-1 action updating the `Fin 3` output tag.
      let lift1 (act : Turing.Action k₁ Bool S₁) : Turing.Action (k₁ + k₂) Bool (MulState S₁ S₂) :=
        let tag' := stepOutTag (outTag c₁.output) act.output
        { inputTape := act.inputTape, workTapes := Fin.addCases act.workTapes fun _ => (none, 0),
          output := none,
          state := match act.state with
            | some q' => some (.first q' tag')
            | none => if tag' = 1 then some .rewindStart else none }
      let cfg : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input :=
        mulCfg (some (.first q (outTag c₁.output))) c₁.inputPos c₁.workTapes
          c₁.workTapePos (fun _ _ => none) (fun _ => 0) []
      have hcfg_eq : mulPhase1Cfg (k₂ := k₂) (S₂ := S₂) c₁ = cfg := by
        simp [mulPhase1Cfg, mulPhase1State, cfg, hs]
      have hact : (mulCTM M₁ M₂).actions cfg = (M₁.actions c₁).map lift1 := by
        have hws : (fun i : Fin k₁ => cfg.workTapeSymbols (Fin.castAdd k₂ i)) =
            c₁.workTapeSymbols := funext fun i => by simp [Cfg.workTapeSymbols, cfg, mulCfg]
        rw [actions, actions, hs]
        change ((mulCTM M₁ M₂).tr (.first q (outTag c₁.output)) c₁.inputSymbol
            cfg.workTapeSymbols Empty.elim).map MultiTapeMachine.Action.emptyOracleEquiv = _
        dsimp only [mulCTM]
        rw [hws, List.map_map, List.map_map]
        exact List.map_congr_left fun a0 _ => by simp [lift1]
      have happly (act : Turing.Action k₁ Bool S₁) :
          (lift1 act).apply cfg = mulPhase1Cfg (act.apply c₁) :=
        Cfg.ext
          (by simp only [lift1, mulPhase1Cfg, mulPhase1State, mulCfg, Turing.Action.apply_state,
            Turing.Action.apply_output, outTag_append])
          rfl
          (funext fun i => funext fun z => by
            induction i using Fin.addCases <;>
              simp [Turing.Action.apply_workTapes, lift1, cfg, mulPhase1Cfg, mulCfg])
          (funext fun i => by
            induction i using Fin.addCases <;>
              simp [Turing.Action.apply_workTapePos, lift1, cfg, mulPhase1Cfg, mulCfg])
          (by simp [Turing.Action.apply_output, lift1, cfg, mulPhase1Cfg, mulCfg])
      rw [hcfg_eq, show fuel + 1 + (input.length + 2 + t₂) = (fuel + (input.length + 2 + t₂)) + 1 by
        omega]
      exact haltsWithin_acceptCount_of_actions_map hs rfl hne hact fun idx => by
        simpa only [happly] using ih idx

end MulCount

/-! ### Phase invariants and additive space bound for `mulCTM` -/

section MulSpace

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} {input : List Bool}

private theorem runPath_zero {k : ℕ} {State : Type} {M : MultiTapeNTM k Bool State}
    (p : M.ComputationPath input) :
    p.toRunPath 0 = M.initCfg input :=
  p.head_eq

private theorem sum_visited_le_space {k k' : ℕ} {S S' : Type}
    {M : MultiTapeNTM k Bool S} {M' : MultiTapeNTM k' Bool S'}
    (p : M.RunPath input) (q : M'.RunPath input) (f : Fin k' → Fin k)
    (h : ∀ (j : Fin k') (idx : Fin (p.length + 1)),
      ∃ idx' : Fin (q.length + 1), (q idx').workTapePos j = (p idx).workTapePos (f j)) :
    ∑ j : Fin k', (MultiTapeNTM.RunPath.visitedByTapeHead p (f j)).card ≤
      ∑ j : Fin k', (MultiTapeNTM.RunPath.visitedByTapeHead q j).card := by
  refine Finset.sum_le_sum fun j _ => Finset.card_le_card fun z hz => ?_
  obtain ⟨idx, -, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨idx', hpos⟩ := h j idx
  exact Finset.mem_image.mpr ⟨idx', Finset.mem_univ _, hpos⟩

private theorem visitedByTapeHead_card_le_one_of_eq_zero {k : ℕ} {State : Type}
    {M : MultiTapeNTM k Bool State} (p : M.RunPath input) (i : Fin k)
    (h0 : ∀ m : Fin (p.length + 1), (p m).workTapePos i = 0) :
    (MultiTapeNTM.RunPath.visitedByTapeHead p i).card ≤ 1 := by
  refine (Finset.card_le_card (t := {0}) fun z hz => ?_).trans (by simp)
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_singleton.mpr (h0 m)

private def mulIsFirst : Option (MulState S₁ S₂) → Bool
  | some (.first _ _) => true
  | _ => false

private def mulIsSecond : Option (MulState S₁ S₂) → Bool
  | some (.second _) => true
  | _ => false

private def mulUnFirst : Option (MulState S₁ S₂) → Option S₁
  | some (.first q _) => some q
  | _ => none

private def mulUnSecond : Option (MulState S₁ S₂) → Option S₂
  | some (.second q) => some q
  | _ => none

private def mulProj1 (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₁ Bool S₁ input where
  state := mulUnFirst c.state
  inputPos := c.inputPos
  workTapes := fun i => c.workTapes (Fin.castAdd k₂ i)
  workTapePos := fun i => c.workTapePos (Fin.castAdd k₂ i)
  output := []

private def mulProj2 (c : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Cfg k₂ Bool S₂ input where
  state := mulUnSecond c.state
  inputPos := c.inputPos
  workTapes := fun j => c.workTapes (Fin.natAdd k₁ j)
  workTapePos := fun j => c.workTapePos (Fin.natAdd k₁ j)
  output := c.output

/-- Agreement of two configurations on control state, input head, work tapes, and work heads
(ignoring the output tape). -/
private structure CfgTapeEq {k : ℕ} {State : Type}
    (c₁ c₂ : Cfg k Bool State input) : Prop where
  state_eq : c₁.state = c₂.state
  inputPos_eq : c₁.inputPos = c₂.inputPos
  workTapes_eq : c₁.workTapes = c₂.workTapes
  workTapePos_eq : c₁.workTapePos = c₂.workTapePos

private theorem CfgTapeEq.apply {k : ℕ} {State : Type} {c₁ c₂ : Cfg k Bool State input}
    (h : CfgTapeEq c₁ c₂) (act : Turing.Action k Bool State) :
    CfgTapeEq (act.apply c₁) (act.apply c₂) :=
  ⟨rfl, by simp [Turing.Action.apply_inputPos, h.inputPos_eq],
    funext fun _ => funext fun _ => by
      simp [Turing.Action.apply_workTapes, h.workTapes_eq, h.workTapePos_eq],
    funext fun _ => by simp [Turing.Action.apply_workTapePos, h.workTapePos_eq]⟩

private theorem CfgTapeEq.trans {k : ℕ} {State : Type} {c₁ c₂ c₃ : Cfg k Bool State input}
    (h₁ : CfgTapeEq c₁ c₂) (h₂ : CfgTapeEq c₂ c₃) : CfgTapeEq c₁ c₃ :=
  ⟨h₁.state_eq.trans h₂.state_eq, h₁.inputPos_eq.trans h₂.inputPos_eq,
    h₁.workTapes_eq.trans h₂.workTapes_eq, h₁.workTapePos_eq.trans h₂.workTapePos_eq⟩

private theorem CfgTapeEq.symm {k : ℕ} {State : Type} {c₁ c₂ : Cfg k Bool State input}
    (h : CfgTapeEq c₁ c₂) : CfgTapeEq c₂ c₁ :=
  ⟨h.state_eq.symm, h.inputPos_eq.symm, h.workTapes_eq.symm, h.workTapePos_eq.symm⟩

/-- Entry condition when `mulCTM` transitions into Phase 3 (`second`) from `rewindScan`. -/
private structure MulEnterSecond (M₂ : MultiTapeCTM k₂ Bool S₂)
    (c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Prop where
  source_state_eq : c.state = some .rewindScan
  inputSymbol_eq : c.inputSymbol = none
  target_state_eq : c'.state = some (.second M₂.initial)
  inputPos_eq : c'.inputPos = moveInputPos c.inputPos 1

/-- Step invariants for `mulCTM` while not yet in Phase 3 (`second`). -/
private structure MulStepNotSecond (M₂ : MultiTapeCTM k₂ Bool S₂)
    (c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input) : Prop where
  upperTapes_eq : ∀ j : Fin k₂, c'.workTapes (Fin.natAdd k₁ j) = c.workTapes (Fin.natAdd k₁ j)
  upperPos_eq : ∀ j : Fin k₂, c'.workTapePos (Fin.natAdd k₁ j) = c.workTapePos (Fin.natAdd k₁ j)
  output_eq : c'.output = c.output
  enterSecond : mulIsSecond c'.state → MulEnterSecond M₂ c c'
  rewindScan_pos : c'.state = some .rewindScan → c'.inputPos.val ≤ input.length

/-- Prefix invariant before the first Phase-3 index `r₀`. -/
private structure MulBeforeSecond {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input)
    (r₀ : Fin (p.toRunPath.length + 1)) (m : ℕ) (hm : m < r₀.val + 1) : Prop where
  not_second : m < r₀.val → ¬ mulIsSecond (p.toRunPath ⟨m, by omega⟩).state
  output_eq : (p.toRunPath ⟨m, by omega⟩).output = []
  upperTapes_blank : ∀ j : Fin k₂,
    (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none)
  upperPos_zero : ∀ j : Fin k₂,
    (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0
  rewindScan_pos : (p.toRunPath ⟨m, by omega⟩).state = some .rewindScan →
    (p.toRunPath ⟨m, by omega⟩).inputPos.val ≤ input.length

/-- Step characterization for `mulCTM` while in Phase 1 (`first`). -/
private theorem mulCTM_step_first
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') {q : S₁} {tag : Fin 3}
    (hcs : c.state = some (.first q tag)) :
    ∃ act : Turing.Action k₁ Bool S₁,
      M₁.toNTM.Tr q c.inputSymbol (mulProj1 c).workTapeSymbols act ∧
      CfgTapeEq (mulProj1 c') (act.apply (mulProj1 c)) := by
  simp only [MultiTapeNTM.Step, hcs] at hst
  obtain ⟨act, htr, rfl⟩ := hst
  simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
  obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
  have hact := (congrArg MultiTapeMachine.Action.emptyOracleEquiv ha0_eq).symm
  simp only [Equiv.apply_symm_apply] at hact
  subst hact
  have htr₁ : M₁.toNTM.Tr q c.inputSymbol (mulProj1 c).workTapeSymbols
      (MultiTapeMachine.Action.emptyOracleEquiv a0) := by
    simp only [MultiTapeCTM.toNTM, Equiv.symm_apply_apply]
    exact ha0_mem
  refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, htr₁, ⟨?_, rfl,
    funext fun _ => funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapes],
    funext fun _ => by simp [mulProj1, Turing.Action.apply_workTapePos]⟩⟩
  cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
  | some q' => simp [mulProj1, mulUnFirst, Turing.Action.apply_state, hst']
  | none =>
    simp only [mulProj1, Turing.Action.apply_state, hst']
    split_ifs <;> rfl

/-- Outside Phase 1, `mulCTM` freezes lower tapes and never re-enters Phase 1. -/
private theorem mulCTM_step_not_first
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsFirst c.state) :
    ¬ mulIsFirst c'.state ∧
      ∀ i : Fin k₁, c'.workTapePos (Fin.castAdd k₂ i) = c.workTapePos (Fin.castAdd k₂ i) := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨hnot, fun _ => rfl⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first _ _ => simp [mulIsFirst, hcs] at hnot
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
      exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩
    | rewindScan =>
      cases hsym : c.inputSymbol <;>
        (simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
         obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
         exact ⟨by simp [Turing.Action.apply_state, mulIsFirst],
           fun _ => by simp [Turing.Action.apply_workTapePos]⟩)
    | second q =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      exact ⟨by cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsFirst],
        fun _ => by simp [Turing.Action.apply_workTapePos]⟩

/-- Step invariants for `mulCTM` before entering Phase 3 (`second`). -/
private theorem mulCTM_step_not_second
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (hnot : ¬ mulIsSecond c.state) :
    MulStepNotSecond M₂ c c' := by
  have hmove_le : (moveInputPos c.inputPos (-1)).val ≤ input.length := by
    have := c.inputPos.isLt
    rw [MultiTapeTM.val_moveInputPos_neg]
    omega
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨fun _ => rfl, fun _ => rfl, rfl, fun h => absurd h hnot, fun h => by simp [hcs] at h⟩
  | some st =>
    simp only [MultiTapeNTM.Step, hcs] at hst
    obtain ⟨act, htr, rfl⟩ := hst
    cases st with
    | first q tag =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, -, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      refine ⟨fun _ => funext fun _ => by simp [Turing.Action.apply_workTapes],
        fun _ => by simp [Turing.Action.apply_workTapePos],
        by simp [Turing.Action.apply_output], fun h2 => ?_, fun hsc => ?_⟩
      · cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
        | some _ => simp [Turing.Action.apply_state, mulIsSecond, hst'] at h2
        | none =>
          simp only [Turing.Action.apply_state, hst'] at h2
          split_ifs at h2 <;> simp [mulIsSecond] at h2
      · cases hst' : (MultiTapeMachine.Action.emptyOracleEquiv a0).state with
        | some _ => simp [Turing.Action.apply_state, hst'] at hsc
        | none =>
          simp only [Turing.Action.apply_state, hst'] at hsc
          split_ifs at hsc
          cases hsc
    | rewindStart =>
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_singleton] at htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
      exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
        by simp [Turing.Action.apply_output],
        fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2,
        fun _ => hmove_le⟩
    | rewindScan =>
      cases hsym : c.inputSymbol with
      | some b =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
          by simp [Turing.Action.apply_output],
          fun h2 => by simp [Turing.Action.apply_state, mulIsSecond] at h2,
          fun _ => hmove_le⟩
      | none =>
        simp only [MultiTapeCTM.toNTM, mulCTM, hsym, List.mem_singleton] at htr
        obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective htr
        exact ⟨fun _ => funext fun _ => rfl, fun _ => by simp [Turing.Action.apply_workTapePos],
          by simp [Turing.Action.apply_output], fun _ => ⟨hcs, hsym, rfl, rfl⟩,
          fun hsc => by simp [Turing.Action.apply_state] at hsc⟩
    | second _ => simp [mulIsSecond, hcs] at hnot

/-- Step characterization for `mulCTM` once in Phase 3 (`second`) or halted. -/
private theorem mulCTM_step_second
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    {c c' : Cfg (k₁ + k₂) Bool (MulState S₁ S₂) input}
    (hst : (mulCTM M₁ M₂).toNTM.Step c c') (h2 : mulIsSecond c.state ∨ c.state = none) :
    (mulIsSecond c'.state ∨ c'.state = none) ∧ M₂.toNTM.Step (mulProj2 c) (mulProj2 c') := by
  cases hcs : c.state with
  | none =>
    rw [(MultiTapeNTM.step_of_halt hcs).mp hst]
    exact ⟨Or.inr hcs,
      (MultiTapeNTM.step_of_halt (by simp [mulProj2, mulUnSecond, hcs])).mpr rfl⟩
  | some st =>
    cases st with
    | second q =>
      simp only [MultiTapeNTM.Step, hcs] at hst
      obtain ⟨act, htr, rfl⟩ := hst
      simp only [MultiTapeCTM.toNTM, mulCTM, List.mem_map] at htr
      obtain ⟨a0, ha0_mem, ha0_eq⟩ := htr
      obtain rfl := MultiTapeMachine.Action.emptyOracleEquiv.symm.injective ha0_eq.symm
      refine ⟨by cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;>
          simp [Turing.Action.apply_state, mulIsSecond], ?_⟩
      simp only [MultiTapeNTM.Step, mulProj2, mulUnSecond, hcs]
      have ha0_tr : MultiTapeMachine.Action.emptyOracleEquiv.symm
          (MultiTapeMachine.Action.emptyOracleEquiv a0) ∈
          M₂.tr q c.inputSymbol (fun j => c.workTapeSymbols (Fin.natAdd k₁ j)) Empty.elim := by
        simpa only [Equiv.symm_apply_apply] using ha0_mem
      refine ⟨MultiTapeMachine.Action.emptyOracleEquiv a0, ha0_tr, Cfg.ext
        (by
          simp only [Turing.Action.apply_state]
          cases (MultiTapeMachine.Action.emptyOracleEquiv a0).state <;> rfl)
        rfl
        (funext fun _ => funext fun _ => by simp [Turing.Action.apply_workTapes])
        (funext fun _ => by simp [Turing.Action.apply_workTapePos])
        rfl⟩
    | _ => simp [mulIsSecond, hcs] at h2

/-- Prefix simulation of Phase 1 of `mulCTM` on `M₁`. -/
private theorem mulCTM_prefix_sim
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∀ t (ht : t < p.toRunPath.length + 1),
      (∀ r (hr : r < t), mulIsFirst (p.toRunPath ⟨r, by omega⟩).state) →
      ∃ q₁ : M₁.toNTM.ComputationPath input, ∃ hqlen : q₁.toRunPath.length = t,
        ∀ r (hr : r < t + 1),
          CfgTapeEq (q₁.toRunPath ⟨r, by omega⟩) (mulProj1 (p.toRunPath ⟨r, by omega⟩)) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨⟨RelSeries.singleton _ (M₁.toNTM.initCfg input), rfl⟩, rfl, fun r hr => ?_⟩
    obtain rfl : r = 0 := by omega
    have h0 : p.toRunPath ⟨0, by omega⟩ = (mulCTM M₁ M₂).toNTM.initCfg input := runPath_zero p
    rw [h0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    intro ht hall
    obtain ⟨q₁, hqlen, hqeq⟩ := ih (by omega) fun r hr => hall r (by omega)
    have hst := p.toRunPath.step ⟨t, by omega⟩
    rw [Fin.castSucc_mk] at hst
    have hfirst := hall t (Nat.lt_succ_self t)
    cases hcs : (p.toRunPath ⟨t, by omega⟩).state with
    | none => simp [mulIsFirst, hcs] at hfirst
    | some st =>
      cases st with
      | first q tag =>
        -- Transport the Phase-1 step from `p` to the last configuration of `q₁`.
        obtain ⟨act, htr, hstep_eq⟩ := mulCTM_step_first hst hcs
        have hlast : q₁.toRunPath.last = q₁.toRunPath ⟨t, by omega⟩ :=
          congrArg q₁.toRunPath (Fin.ext (by simp [hqlen]))
        have hlast_eq : CfgTapeEq q₁.toRunPath.last (mulProj1 (p.toRunPath ⟨t, by omega⟩)) :=
          hlast ▸ hqeq t (Nat.lt_succ_self t)
        have hlast_st : q₁.toRunPath.last.state = some q := by
          rw [hlast_eq.state_eq]
          simp [mulProj1, mulUnFirst, hcs]
        have hlast_sym :
            q₁.toRunPath.last.inputSymbol = (p.toRunPath ⟨t, by omega⟩).inputSymbol := by
          simp only [Cfg.inputSymbol_eq_inputAt, hlast_eq.inputPos_eq, mulProj1]
        have hlast_ws : q₁.toRunPath.last.workTapeSymbols =
            (mulProj1 (p.toRunPath ⟨t, by omega⟩)).workTapeSymbols :=
          funext fun i => by
            simp only [Cfg.workTapeSymbols, hlast_eq.workTapes_eq, hlast_eq.workTapePos_eq]
        have hstep1 : M₁.toNTM.Step q₁.toRunPath.last (act.apply q₁.toRunPath.last) := by
          simp only [MultiTapeNTM.Step, hlast_st]
          exact ⟨act, by rwa [hlast_sym, hlast_ws], rfl⟩
        -- Extend `q₁` by one step and verify agreement on all indices `r ≤ t + 1`.
        refine ⟨⟨q₁.toRunPath.snoc _ hstep1, by simpa using q₁.head_eq⟩,
          by simp [hqlen], fun r hr => ?_⟩
        by_cases hrt : r < t + 1
        · have heq : (q₁.toRunPath.snoc _ hstep1) ⟨r, by
              simp only [RelSeries.snoc_length, hqlen]
              omega⟩ = q₁.toRunPath ⟨r, by omega⟩ := by
            rw [← RelSeries.snoc_cast_castSucc q₁.toRunPath _ hstep1 ⟨r, by omega⟩]
            rfl
          rw [heq]
          exact hqeq r hrt
        · obtain rfl : r = t + 1 := by omega
          have heq : (q₁.toRunPath.snoc _ hstep1) ⟨t + 1, by simp [hqlen]⟩ =
              act.apply q₁.toRunPath.last :=
            (congrArg (q₁.toRunPath.snoc _ hstep1) (Fin.ext (by simp [hqlen]))).trans
              (RelSeries.last_snoc _ _ _)
          have hsucc : (⟨t + 1, by omega⟩ : Fin (p.toRunPath.length + 1)) =
              (⟨t, by omega⟩ : Fin p.toRunPath.length).succ := rfl
          rw [heq, hsucc]
          exact (hlast_eq.apply act).trans hstep_eq.symm
      | _ => simp [mulIsFirst, hcs] at hfirst

/-- Lower `k₁` tapes of `mulCTM M₁ M₂` visit at most `s₁` cells. -/
private theorem mulCTM_lower_space_le
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {s₁ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ i : Fin k₁,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.castAdd k₂ i)).card ≤ s₁ := by
  classical
  let S_exit := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
    ¬ mulIsFirst (p.toRunPath r).state
  let r₀ : Fin (p.toRunPath.length + 1) :=
    if hne : S_exit.Nonempty then S_exit.min' hne else ⟨p.toRunPath.length, Nat.lt_succ_self _⟩
  -- Before `r₀`, `p` stays in Phase 1; from `r₀` onward, lower tapes are frozen.
  have hbefore (r : ℕ) (hr : r < r₀.val) : mulIsFirst (p.toRunPath ⟨r, by omega⟩).state := by
    by_contra hnot
    have hmem : (⟨r, by omega⟩ : Fin (p.toRunPath.length + 1)) ∈ S_exit :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩
    have hr₀_eq : r₀ = S_exit.min' ⟨_, hmem⟩ := dite_eq_left ⟨_, hmem⟩
    have hle := Finset.min'_le S_exit _ hmem
    rw [← hr₀_eq] at hle
    exact Nat.not_lt_of_ge hle hr
  have hafter (m : ℕ) (hm : m < p.toRunPath.length + 1) (hge : r₀.val ≤ m) (i : Fin k₁) :
      (p.toRunPath ⟨m, hm⟩).workTapePos (Fin.castAdd k₂ i) =
        (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) := by
    by_cases hne : S_exit.Nonempty
    · have hr₀_not : ¬ mulIsFirst (p.toRunPath r₀).state := by
        simpa only [r₀, dite_eq_left hne] using (Finset.mem_filter.1 (Finset.min'_mem S_exit hne)).2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
      clear hge
      suffices h : ¬ mulIsFirst (p.toRunPath ⟨r₀.val + d, hm⟩).state ∧
          ∀ i : Fin k₁, (p.toRunPath ⟨r₀.val + d, hm⟩).workTapePos (Fin.castAdd k₂ i) =
            (p.toRunPath r₀).workTapePos (Fin.castAdd k₂ i) from h.2 i
      induction d with
      | zero => exact ⟨by simpa only [add_zero, Fin.eta] using hr₀_not, fun _ => by simp⟩
      | succ d ih =>
        obtain ⟨hnot, hpos⟩ := ih (by omega)
        have hstep := mulCTM_step_not_first (p.toRunPath.step ⟨r₀.val + d, by omega⟩) hnot
        exact ⟨hstep.1, fun i => (hstep.2 i).trans (hpos i)⟩
    · have hr₀_val : r₀.val = p.toRunPath.length := by simp [r₀, hne]
      have hm_eq : m = p.toRunPath.length :=
        le_antisymm (Nat.lt_succ_iff.mp hm) (hr₀_val ▸ hge)
      have hmeq : (⟨m, hm⟩ : Fin (p.toRunPath.length + 1)) = r₀ :=
        Fin.ext (hm_eq.trans hr₀_val.symm)
      rw [hmeq]
  -- Simulate the Phase-1 prefix on `M₁` and bound the visited cells by `q₁.space ≤ s₁`.
  obtain ⟨q₁, hqlen, hqeq⟩ := mulCTM_prefix_sim p r₀.val r₀.isLt hbefore
  refine (sum_visited_le_space p.toRunPath q₁.toRunPath (Fin.castAdd k₂) fun i idx => ?_).trans
    (h₁ q₁)
  by_cases hlt : idx.val < r₀.val + 1
  · exact ⟨⟨idx.val, by omega⟩, congrFun (hqeq idx.val hlt).workTapePos_eq i⟩
  · exact ⟨⟨r₀.val, by omega⟩,
      (congrFun (hqeq r₀.val (Nat.lt_succ_self _)).workTapePos_eq i).trans
        (hafter idx.val idx.isLt (by omega) i).symm⟩

/-- Before the first `second` state `r₀`, upper tapes are blank at `0`, output is empty, and `r₀`
projects to `M₂.toNTM.initCfg input`. -/
private theorem mulCTM_before_second_init
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂}
    (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) (r₀ : Fin (p.toRunPath.length + 1))
    (hr₀_sec : mulIsSecond (p.toRunPath r₀).state)
    (hr₀_min : ∀ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state → r₀ ≤ r) :
    (∀ m (hm : m < r₀.val + 1) (j : Fin k₂),
      (p.toRunPath ⟨m, by omega⟩).workTapes (Fin.natAdd k₁ j) = (fun _ => none) ∧
      (p.toRunPath ⟨m, by omega⟩).workTapePos (Fin.natAdd k₁ j) = 0) ∧
    mulProj2 (p.toRunPath r₀) = M₂.toNTM.initCfg input := by
  have hr₀_pos : 0 < r₀.val := by
    by_contra hz
    have h0 : p.toRunPath r₀ = (mulCTM M₁ M₂).toNTM.initCfg input := by
      rw [show r₀ = 0 from Fin.ext (Nat.eq_zero_of_not_pos hz)]
      exact runPath_zero p
    rw [h0] at hr₀_sec
    simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM] at hr₀_sec
  -- Induct up to `r₀` to establish blank upper tapes, empty output, and `rewindScan` position.
  have hbefore : ∀ m (hm : m < r₀.val + 1), MulBeforeSecond p r₀ m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : p.toRunPath ⟨0, by omega⟩ = (mulCTM M₁ M₂).toNTM.initCfg input := runPath_zero p
      refine ⟨fun _ => ?_, ?_, fun _ => ?_, fun _ => ?_, fun h => ?_⟩ <;> rw [h0] at *
      · simp [mulIsSecond, MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM]
      · rfl
      · rfl
      · rfl
      · simp [MultiTapeNTM.initCfg, MultiTapeCTM.toNTM, Cfg.init, mulCTM] at h
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hstep := mulCTM_step_not_second (p.toRunPath.step ⟨m, by omega⟩)
        (hprev.not_second (by omega))
      exact ⟨fun hlt h2 => Nat.not_lt_of_ge (hr₀_min ⟨m + 1, by omega⟩ h2) hlt,
        hstep.output_eq.trans hprev.output_eq,
        fun j => (hstep.upperTapes_eq j).trans (hprev.upperTapes_blank j),
        fun j => (hstep.upperPos_eq j).trans (hprev.upperPos_zero j),
        hstep.rewindScan_pos⟩
  refine ⟨fun m hm j => ⟨(hbefore m hm).upperTapes_blank j, (hbefore m hm).upperPos_zero j⟩, ?_⟩
  -- Analyze the transition from `r₀ - 1` (`rewindScan` at sentinel `0`) into `r₀`.
  have hst := p.toRunPath.step ⟨r₀.val - 1, by omega⟩
  have hsucc : (⟨r₀.val - 1, by omega⟩ : Fin p.toRunPath.length).succ = r₀ :=
    Fin.ext (Nat.sub_add_cancel hr₀_pos)
  rw [Fin.castSucc_mk, hsucc] at hst
  have hb_prev := hbefore (r₀.val - 1) (by omega)
  have henter := (mulCTM_step_not_second hst (hb_prev.not_second (by omega))).enterSecond hr₀_sec
  have hle_n := hb_prev.rewindScan_pos henter.source_state_eq
  have hzero : (p.toRunPath ⟨r₀.val - 1, by omega⟩).inputPos.val = 0 := by
    have hsym_none := henter.inputSymbol_eq
    rw [Cfg.inputSymbol_eq_inputAt] at hsym_none
    by_contra hne0
    simp only [inputAt, hne0, ↓reduceIte] at hsym_none
    rw [List.getElem?_eq_getElem (by omega)] at hsym_none
    cases hsym_none
  have hin1 : (p.toRunPath r₀).inputPos.val = 1 := by
    rw [henter.inputPos_eq, val_moveInputPos_eq_moveInputPosNat, hzero]
    simp only [moveInputPosNat, SignType.coe_one]
    omega
  have hbr₀ := hbefore r₀.val (Nat.lt_succ_self _)
  exact Cfg.ext
    (by simp [mulProj2, mulUnSecond, henter.target_state_eq, MultiTapeNTM.initCfg,
      MultiTapeCTM.toNTM, Cfg.init])
    (Fin.ext hin1) (funext fun j => hbr₀.upperTapes_blank j)
    (funext fun j => hbr₀.upperPos_zero j)
    (by
      change (p.toRunPath r₀).output = []
      simpa only [Fin.eta] using hbr₀.output_eq)

/-- Upper `k₂` tapes of `mulCTM M₁ M₂` visit at most `s₂` cells. -/
private theorem mulCTM_upper_space_le
    {M₁ : MultiTapeCTM k₁ Bool S₁} {M₂ : MultiTapeCTM k₂ Bool S₂} {s₂ : ℕ}
    (h₂ : M₂.toNTM.RunsInSpace input s₂) (p : (mulCTM M₁ M₂).toNTM.ComputationPath input) :
    ∑ j : Fin k₂,
      (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card ≤ s₂ := by
  classical
  by_cases hex2 : ∃ r : Fin (p.toRunPath.length + 1), mulIsSecond (p.toRunPath r).state
  · -- Case 1: Phase 3 is entered at a minimal index `r₀`; project the suffix onto `M₂`.
    let S_enter := Finset.univ.filter fun r : Fin (p.toRunPath.length + 1) =>
      mulIsSecond (p.toRunPath r).state
    have hne : S_enter.Nonempty :=
      let ⟨r, hr⟩ := hex2
      ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    let r₀ := S_enter.min' hne
    have hr₀_sec : mulIsSecond (p.toRunPath r₀).state :=
      (Finset.mem_filter.1 (Finset.min'_mem S_enter hne)).2
    obtain ⟨hblank, hr₀_init⟩ := mulCTM_before_second_init p r₀ hr₀_sec fun r hr =>
      Finset.min'_le S_enter r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩)
    have hstay2 (m : ℕ) (hm : r₀.val + m < p.toRunPath.length + 1) :
        mulIsSecond (p.toRunPath ⟨r₀.val + m, hm⟩).state ∨
        (p.toRunPath ⟨r₀.val + m, hm⟩).state = none := by
      induction m with
      | zero => exact Or.inl hr₀_sec
      | succ m ih =>
        exact (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + m, by omega⟩) (ih (by omega))).1
    let q₂ : M₂.toNTM.ComputationPath input :=
      ⟨⟨p.toRunPath.length - r₀.val, fun j => mulProj2 (p.toRunPath ⟨r₀.val + j.val, by omega⟩),
          fun j => (mulCTM_step_second (p.toRunPath.step ⟨r₀.val + j.val, by omega⟩)
            (hstay2 j.val (by omega))).2⟩,
        by
          change mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩) = _
          simpa only [add_zero] using hr₀_init⟩
    refine (sum_visited_le_space p.toRunPath q₂.toRunPath (Fin.natAdd k₁) fun j idx => ?_).trans
      (h₂ q₂)
    have hidx_lt := idx.isLt
    have hr₀_lt := r₀.isLt
    by_cases hlt : idx.val < r₀.val
    · refine ⟨⟨0, by omega⟩, ?_⟩
      change (mulProj2 (p.toRunPath ⟨r₀.val + 0, by omega⟩)).workTapePos j = _
      rw [show (⟨r₀.val + 0, by omega⟩ : Fin (p.toRunPath.length + 1)) = r₀ from
        Fin.ext (add_zero _), hr₀_init]
      exact (hblank idx.val (by omega) j).2.symm
    · refine ⟨⟨idx.val - r₀.val, by
          change idx.val - r₀.val < p.toRunPath.length - r₀.val + 1
          omega⟩, ?_⟩
      change (p.toRunPath ⟨r₀.val + (idx.val - r₀.val), by omega⟩).workTapePos (Fin.natAdd k₁ j) = _
      rw [show (⟨r₀.val + (idx.val - r₀.val), by omega⟩ : Fin (p.toRunPath.length + 1)) = idx from
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hlt))]
  · -- Case 2: Phase 3 is never entered, so all upper tape heads stay at `0`.
    push Not at hex2
    have hpos0 (m : Fin (p.toRunPath.length + 1)) (j : Fin k₂) :
        (p.toRunPath m).workTapePos (Fin.natAdd k₁ j) = 0 := by
      induction m using Fin.induction with
      | zero =>
        rw [runPath_zero]
        rfl
      | succ m ih =>
        exact ((mulCTM_step_not_second (p.toRunPath.step m) (hex2 m.castSucc)).upperPos_eq j).trans
          ih
    calc ∑ j : Fin k₂,
            (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath (Fin.natAdd k₁ j)).card
        ≤ ∑ _ : Fin k₂, 1 := Finset.sum_le_sum fun j _ =>
          visitedByTapeHead_card_le_one_of_eq_zero p.toRunPath (Fin.natAdd k₁ j)
            (fun m => hpos0 m j)
      _ = k₂ := by simp
      _ ≤ s₂ := h₂.numTapes_le

/-- `RunsInSpace` for `mulCTM M₁ M₂`: lower `k₁` tapes visit at most `s₁` cells (only active in
Phase 1) and upper `k₂` tapes visit at most `s₂` cells (only active in Phase 3 after rewind). -/
private theorem runsInSpace_mulCTM
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) {s₁ s₂ : ℕ}
    (h₁ : M₁.toNTM.RunsInSpace input s₁) (h₂ : M₂.toNTM.RunsInSpace input s₂) :
    (mulCTM M₁ M₂).toNTM.RunsInSpace input (s₁ + s₂) := fun p => by
  change ∑ i : Fin (k₁ + k₂),
    (MultiTapeNTM.RunPath.visitedByTapeHead p.toRunPath i).card ≤ s₁ + s₂
  rw [Fin.sum_univ_add]
  exact Nat.add_le_add (mulCTM_lower_space_le h₁ p) (mulCTM_upper_space_le h₂ p)

end MulSpace

/-! ### Multiplicative closure and `SharpL.subsemiring` -/

/-- **`SharpL` is closed under multiplication**: monitor `M₁`'s `[true]` output in `Fin 3`, rewind
the input head in `0` extra work space, and run `M₂` on fresh blank work tapes. -/
theorem SharpL.mul_mem {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc) : (f₁ * f₂) ∈ SharpL enc := by
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  refine ⟨k₁ + k₂, MulState S₁ S₂, inferInstance, mulCTM M₁ M₂, c₁ + c₂, fun a => ?_⟩
  obtain ⟨hs₁, t₁, hhalt₁, hf₁a⟩ := hM₁ a
  obtain ⟨hs₂, t₂, hhalt₂, hf₂a⟩ := hM₂ a
  have hsp : (mulCTM M₁ M₂).toNTM.RunsInSpace (enc a)
      ((c₁ + c₂) * (Nat.log2 (enc a).length + 1)) := by
    have h := runsInSpace_mulCTM M₁ M₂ hs₁ hs₂
    exact h.mono (by rw [Nat.add_mul])
  have hp1 := mulCTM_phase1 M₁ M₂ hhalt₂ hhalt₁
  have hinit : Cfg.init (k := k₁ + k₂) (mulCTM M₁ M₂).initial (enc a) =
      mulPhase1Cfg (Cfg.init M₁.initial (enc a)) := by
    apply Cfg.ext <;> try rfl
    · funext i z
      induction i using Fin.addCases <;> simp [mulPhase1Cfg, mulCfg, Cfg.init]
    · funext i
      induction i using Fin.addCases <;> simp [mulPhase1Cfg, mulCfg, Cfg.init]
  refine ⟨hsp, t₁ + ((enc a).length + 2 + t₂), hinit ▸ hp1.1, ?_⟩
  change f₁ a * f₂ a = _
  rw [hinit, hp1.2, ← hf₁a, ← hf₂a]

/-- `#L` as a subsemiring of the functions to `ℕ`. -/
@[expose] def SharpL.subsemiring (enc : α ↪ List Bool) : Subsemiring (α → ℕ) where
  carrier := SharpL enc
  mul_mem' := SharpL.mul_mem
  one_mem' := SharpL.one_mem
  add_mem' := SharpL.add_mem
  zero_mem' := SharpL.zero_mem

@[simp]
theorem SharpL.coe_subsemiring {enc : α ↪ List Bool} :
    (SharpL.subsemiring enc : Set (α → ℕ)) = SharpL enc :=
  rfl

@[simp]
theorem SharpL.mem_subsemiring {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpL.subsemiring enc ↔ f ∈ SharpL enc :=
  Iff.rfl

end Cslib.Complexity
