/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import Mathlib.Tactic.FinCases

/-!
# Client tests and boundary witnesses for `Reversible`

Verifies via ordinary `import` (no `import all`):
1. `moveInputPos_injective_of_noClamp` and `moveInputPos_clampInputMove` on `n = 0` (`input = []`),
   and `posBd_after_checkBd` at `dAct = .zero`.
2. A concrete 5-state, 1-work-tape halting `MultiTapeTM` proved directly `IsReversible` via
   `IsReversible.of_local` that moves both its input and work heads, writes and cleanly uncomputes
   a non-blank work-tape symbol, and decides the non-constant language
   `headTrueLang = {w | w.head? = some true}` in `CleanRevDTIME encBits (fun _ => 1)` (and hence
   `RevDTIME encBits (fun _ => 1)`), paired with a dirty variant (`dirtyHeadTrueRevTM`) satisfying
   `IsReversible ∧ ComputesFunInTimeAndSpace` while leaving non-blank work-tape garbage and failing
   `ComputesFunTidilyInTimeAndSpace` for all bounds.
3. A concrete 3-state, 1-work-tape irreversible linear-time machine (`¬ M.IsReversible`) that scans
   its entire input (`inputPos` moved from `1` to `n + 1`) and leaves non-blank garbage on its work
   tape at halting, exercising `bennett73TM_isReversible` and `bennett73TM_spec` for clean
   work-tape erasure, head reset, and distinct `[true]` vs `[false]` outputs across accepting,
   rejecting, and empty inputs.
4. Non-constant language membership witnesses exercising `TISP_subset_CleanRevTISP_timeSpace`,
   `CleanRevDTIME_eq_DTIME`, `TISP_subset_RevTISP_timeSpace`, and `RevDTIME_eq_DTIME` in both
   directions.
5. Canonical ordinary-import checks for `BdState`, `normalizeBoundaryTM`, `histWidth`,
   `Bennett73State`, and `bennett73TM` (`DecidableEq`, `Fintype`, `.q₀`/`.tr` equations, and
   `histWidth_le`) on a 1-work-tape multi-state machine.
-/

public section

namespace CslibFrontierTests.Computability.Machines.Turing.MultiTape.Reversible

open _root_.Turing _root_.Turing.MultiTapeTM
open Cslib.Complexity

/-! ### 1. Non-constant languages for reversible witnesses -/

/-- Non-constant language of bitstrings whose first bit is `true`. -/
@[expose] def headTrueLang : Set (List Bool) := {w | w.head? = some true}

/-- Non-constant language of bitstrings containing at least one `true` bit. -/
@[expose] def anyTrueLang : Set (List Bool) := {w | true ∈ w}

/-- `headTrueLang` distinguishes accepting (`[true]`) from rejecting (`[false]`, `[]`) inputs. -/
theorem headTrueLang_nontrivial :
    [true] ∈ headTrueLang ∧ [false] ∉ headTrueLang ∧ ([] : List Bool) ∉ headTrueLang := by
  simp [headTrueLang]

/-- `anyTrueLang` distinguishes accepting (`[false, true]`) from rejecting (`[false, false]`, `[]`)
inputs. -/
theorem anyTrueLang_nontrivial :
    [false, true] ∈ anyTrueLang ∧ [false, false] ∉ anyTrueLang ∧
      ([] : List Bool) ∉ anyTrueLang := by
  simp [anyTrueLang]

/-! ### 2. Input-boundary witnesses -/

/-- Boundary witness for `moveInputPos_injective_of_noClamp` at `n = 0`. -/
theorem moveInputPos_zero_len_inj (p₁ p₂ : Fin 2)
    (heq : moveInputPos p₁ 0 = moveInputPos p₂ 0) : p₁ = p₂ :=
  moveInputPos_injective_of_noClamp
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩ heq

/-- Boundary witness for `moveInputPos_clampInputMove` at `n = 0`. -/
example (pos : Fin 2) (d : SignType) :
    moveInputPos pos (clampInputMove (posBd pos) d) = moveInputPos pos d :=
  moveInputPos_clampInputMove pos d

/-- Boundary witness for `posBd_after_checkBd` at `dAct = .zero`. -/
example {input : List Bool} (pos : Fin (input.length + 2)) (hbd1 : posBd pos = 1) :
    (match inputAt input (moveInputPos pos .zero).val with
      | some _ => (1 : Fin 3)
      | none => if decide ((SignType.zero : SignType) = .pos) then 2 else 0) =
    posBd (moveInputPos pos .zero) :=
  posBd_after_checkBd pos .zero hbd1

/-! ### 3. Direct non-trivial `IsReversible` witness (5 states, 1 work tape) -/

/-- Involution on `Option Bool` swapping `none` with `some b` and fixing `some (!b)`. -/
private def toggleOptBool (b : Bool) : Option Bool → Option Bool
  | none => some b
  | some x => if x = b then none else some x

private theorem toggleOptBool_involutive (b : Bool) : Function.Involutive (toggleOptBool b) := by
  intro x
  cases b <;> cases x with
  | none => rfl
  | some y => cases y <;> rfl

/-- Control states for a 5-state, 1-work-tape direct reversible decider of `headTrueLang`. -/
private inductive HeadTrueRevState where
  | scan
  | rewind (ans : Bool)
  | emit (ans : Bool)
  deriving DecidableEq

private instance : Fintype HeadTrueRevState where
  elems := {.scan, .rewind false, .rewind true, .emit false, .emit true}
  complete := by
    intro q
    cases q with
    | scan => simp
    | rewind b => cases b <;> simp
    | emit b => cases b <;> simp

private def headTrueRevTr :
    HeadTrueRevState → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool HeadTrueRevState
  | .scan, inp, w =>
    let ans := decide (inp = some true)
    { state := some (.rewind ans)
      output := none
      inputTape := .neg
      workTapes := fun _ => (some (toggleOptBool ans (w 0)), .pos) }
  | .rewind ans, _, _ =>
    { state := some (.emit ans)
      output := none
      inputTape := .pos
      workTapes := fun _ => (none, .neg) }
  | .emit ans, _, w =>
    { state := none
      output := some ans
      inputTape := 0
      workTapes := fun _ => (some (toggleOptBool ans (w 0)), 0) }

/-- Concrete 5-state, 1-work-tape reversible machine deciding `headTrueLang`: moves its input head
`1 → 0 → 1` (non-clamping even on `[]`), writes `some ans` to work cell `0` while moving the work
head `0 → 1 → 0`, and reversibly erases cell `0` back to `none` before halting. -/
private noncomputable def headTrueRevTM : MultiTapeTM 1 Bool HeadTrueRevState :=
  ofTr .scan headTrueRevTr

private theorem headTrueRevTM_runFrom_steps (input : List Bool) :
    let ans := decide (input.head? = some true)
    headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 1 =
      Cfg.mk (some (.rewind ans)) ⟨0, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 1) [] ∧
    headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 2 =
      Cfg.mk (some (.emit ans)) ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [] ∧
    headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 3 =
      Cfg.mk none ⟨1, by omega⟩ (fun _ _ => none) (fun _ => 0) [ans] := by
  intro ans
  have hin0 : (headTrueRevTM.initCfg input).inputSymbol = input.head? := by
    rw [Cfg.inputSymbol_eq_inputAt]
    cases input <;> rfl
  have h1 : headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 1 =
      Cfg.mk (some (.rewind ans)) ⟨0, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 1) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .scan) rfl, hin0, headTrueRevTM, tr_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · apply Fin.ext
      have hval : (headTrueRevTM.initCfg input).inputPos.val = 1 := by
        change (1 : Fin (input.length + 2)).val = 1
        rw [Fin.val_one']
        exact Nat.mod_eq_of_lt (by omega)
      change (moveInputPos (headTrueRevTM.initCfg input).inputPos (-1)).val = 0
      rw [val_moveInputPos_neg, hval]
    · funext i z
      simp only [Action.apply_workTapes, headTrueRevTr, MultiTapeNTM.initCfg, Cfg.init,
        Cfg.workTapeSymbols, toggleOptBool]
      by_cases hz : z = 0 <;> simp [hz, ans]
    · funext i
      simp [Action.apply_workTapePos, headTrueRevTr]
  have h2 : headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 2 =
      Cfg.mk (some (.emit ans)) ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
      step_of_state (q := .rewind ans) rfl, headTrueRevTM, tr_ofTr]
    refine Cfg.ext rfl ?_ rfl ?_ rfl
    · apply Fin.ext
      have hpos := val_moveInputPos_pos (n := input.length) ⟨0, by omega⟩
      simpa only [Action.apply_inputPos, headTrueRevTr, SignType.pos_eq_one, Nat.zero_add,
        Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le _))] using hpos
    · funext i
      simp [Action.apply_workTapePos, headTrueRevTr]
  have h3 : headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 3 =
      Cfg.mk none ⟨1, by omega⟩ (fun _ _ => none) (fun _ => 0) [ans] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h2,
      step_of_state (q := .emit ans) rfl, headTrueRevTM, tr_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · apply Fin.ext
      simp [Action.apply_inputPos, headTrueRevTr]
    · funext i z
      simp only [Action.apply_workTapes, headTrueRevTr, Cfg.workTapeSymbols, ↓reduceIte]
      by_cases hz : z = 0
      · subst hz
        simp [toggleOptBool]
      · simp [hz]
    · funext i
      simp [Action.apply_workTapePos, headTrueRevTr]
  exact ⟨h1, h2, h3⟩

private theorem headTrueRevTM_noInputClamp (input : List Bool) (t : ℕ) :
    headTrueRevTM.NoInputClamp (headTrueRevTM.runFrom (headTrueRevTM.initCfg input) t) := by
  obtain ⟨h1, h2, h3⟩ := headTrueRevTM_runFrom_steps input
  match t with
  | 0 =>
    simp only [runFrom, Function.iterate_zero, id_eq, NoInputClamp, MultiTapeNTM.initCfg, Cfg.init,
      headTrueRevTM, tr_ofTr, headTrueRevTr]
    exact ⟨fun h => (by simp at h), fun _ h => (by cases h)⟩
  | 1 =>
    rw [h1]
    simp only [NoInputClamp, headTrueRevTM, tr_ofTr, headTrueRevTr]
    exact ⟨fun _ h => (by cases h), fun h => (by omega)⟩
  | 2 =>
    rw [h2]
    simp only [NoInputClamp, headTrueRevTM, tr_ofTr, headTrueRevTr]
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | t + 3 =>
    have hh : headTrueRevTM.runFrom (headTrueRevTM.initCfg input) (t + 3) =
        headTrueRevTM.runFrom (headTrueRevTM.initCfg input) 3 :=
      runFrom_eq_of_halt headTrueRevTM (headTrueRevTM.initCfg input) (by omega) (by rw [h3])
    rw [hh, h3]
    trivial

private theorem headTrueRevTM_isReversible : headTrueRevTM.IsReversible := by
  refine IsReversible.of_local headTrueRevTM_noInputClamp ?_ ?_ ?_
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst
    cases q₁ <;> cases q₂ <;> simp [headTrueRevTM, tr_ofTr, headTrueRevTr] at hst ⊢
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst _
    cases q₁ <;> cases q₂ <;> simp [headTrueRevTM, tr_ofTr, headTrueRevTr] at hst ⊢
  · intro q₁ q₂ inp w₁ w₂ hst hout hpost
    have h0 := hpost 0
    cases q₁ with
    | scan =>
      cases q₂ with
      | scan =>
        simp only [headTrueRevTM, tr_ofTr, headTrueRevTr, Option.getD_some] at h0
        refine ⟨rfl, funext fun i => ?_⟩
        fin_cases i
        exact (toggleOptBool_involutive _).injective h0
      | rewind _ | emit _ =>
        simp [headTrueRevTM, tr_ofTr, headTrueRevTr] at hst
    | rewind b₁ =>
      cases q₂ with
      | rewind b₂ =>
        simp only [headTrueRevTM, tr_ofTr, headTrueRevTr, Option.some.injEq,
          HeadTrueRevState.emit.injEq] at hst
        simp only [headTrueRevTM, tr_ofTr, headTrueRevTr, Option.getD_none] at h0
        refine ⟨congrArg HeadTrueRevState.rewind hst, funext fun i => ?_⟩
        fin_cases i
        exact h0
      | scan | emit _ =>
        simp [headTrueRevTM, tr_ofTr, headTrueRevTr] at hst
    | emit b₁ =>
      cases q₂ with
      | emit b₂ =>
        simp only [headTrueRevTM, tr_ofTr, headTrueRevTr, Option.some.injEq] at hout
        subst hout
        simp only [headTrueRevTM, tr_ofTr, headTrueRevTr, Option.getD_some] at h0
        refine ⟨rfl, funext fun i => ?_⟩
        fin_cases i
        exact (toggleOptBool_involutive b₁).injective h0
      | scan | rewind _ =>
        simp [headTrueRevTM, tr_ofTr, headTrueRevTr] at hst

private theorem headTrueRevTM_computes (input : List Bool) :
    headTrueRevTM.ComputesInTimeAndSpace input [decide (input.head? = some true)] 3 2 := by
  obtain ⟨h1, h2, h3⟩ := headTrueRevTM_runFrom_steps input
  rw [computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨MultiTapeNTM.RunPath.ofDeterministic headTrueRevTM (headTrueRevTM.initCfg input) 3,
    rfl, ?_, ?_, le_rfl, ?_⟩
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.state h3
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.output h3
  refine (MultiTapeNTM.RunPath.space_le_sum_card (S := fun _ => ({0, 1} : Finset ℤ)) _ ?_).trans
    (by decide)
  rintro _ ⟨idx, rfl⟩ i
  fin_cases i
  change (headTrueRevTM.runFrom (headTrueRevTM.initCfg input) idx.val).workTapePos 0 ∈ _
  have hlt : idx.val < 3 + 1 := idx.isLt
  have hval : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
  rcases hval with h | h | h | h
  · rw [h]
    simp [runFrom]
  · rw [h, h1]
    simp
  · rw [h, h2]
    simp
  · rw [h, h3]
    simp

/-- Direct non-vacuity witness for `IsReversible`: exhibits a 1-work-tape machine with at least 2
states proved directly `IsReversible` via `IsReversible.of_local` that, on `[true]`, moves both its
input and work heads and writes a non-blank work symbol on step 1, then halts cleanly at step 3
with erased work tapes and reset work and input heads, while distinguishing `[true]` from `[false]`
and `[]`. -/
theorem exists_nontrivial_direct_reversible_tm :
    ∃ (State : Type) (_ : Fintype State) (tm : MultiTapeTM 1 Bool State),
      2 ≤ Fintype.card State ∧
      tm.IsReversible ∧
      (tm.runFrom (tm.initCfg [true]) 1).inputPos ≠ (tm.initCfg [true]).inputPos ∧
      (tm.runFrom (tm.initCfg [true]) 1).workTapes 0 0 ≠ none ∧
      (tm.runFrom (tm.initCfg [true]) 1).workTapePos 0 ≠ 0 ∧
      (tm.runFrom (tm.initCfg [true]) 3).Halted ∧
      (tm.runFrom (tm.initCfg [true]) 3).workTapes = (fun _ _ => none) ∧
      (tm.runFrom (tm.initCfg [true]) 3).workTapePos = (fun _ => 0) ∧
      (tm.runFrom (tm.initCfg [true]) 3).inputPos = (tm.initCfg [true]).inputPos ∧
      tm.ComputesInTimeAndSpace [true] [true] 3 2 ∧
      tm.ComputesInTimeAndSpace [false] [false] 3 2 ∧
      tm.ComputesInTimeAndSpace [] [false] 3 2 := by
  have h1 := (headTrueRevTM_runFrom_steps [true]).1
  have h3 := (headTrueRevTM_runFrom_steps [true]).2.2
  refine ⟨HeadTrueRevState, inferInstance, headTrueRevTM, by decide, headTrueRevTM_isReversible,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, headTrueRevTM_computes [true], headTrueRevTM_computes [false],
    headTrueRevTM_computes []⟩
  · rw [h1]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  · rw [h1]
    simp
  · rw [h1]
    decide
  · rw [h3]
  · rw [h3]
  · rw [h3]
  · rw [h3]
    rfl

private theorem headTrueRevTM_computesTidily (input : List Bool) :
    headTrueRevTM.ComputesTidilyInTimeAndSpace input [decide (input.head? = some true)] 3 2 := by
  obtain ⟨-, -, h3⟩ := headTrueRevTM_runFrom_steps input
  rw [computesTidily_iff_runFrom, ← initCfg_eq_wordsCfg]
  refine ⟨?_, space_le_of_runsInSpace (headTrueRevTM_computes input).2.2 3⟩
  rw [h3]
  refine Cfg.ext rfl rfl ?_ rfl rfl
  funext i z
  simp [wordsCfg]

/-- Direct witness that the non-constant language `headTrueLang` lies in
`CleanRevDTIME encBits (fun _ => 1)`. -/
theorem headTrueLang_mem_cleanRevDTIME : headTrueLang ∈ CleanRevDTIME encBits (fun _ => 1) := by
  refine ⟨3, 0, 1, HeadTrueRevState, inferInstance, headTrueRevTM, headTrueRevTM_isReversible,
    fun a => ?_⟩
  have h := headTrueRevTM_computesTidily (encBits a)
  have hind : indicator headTrueLang a = decide (a.head? = some true) := by
    classical
    by_cases ha : a.head? = some true <;> simp [indicator, headTrueLang, ha]
  rw [hind, encBool_apply]
  exact h.mono (by dsimp only; omega) (by dsimp only; omega)

/-- Direct witness that the non-constant language `headTrueLang` lies in
`RevDTIME encBits (fun _ => 1)`. -/
theorem headTrueLang_mem_revDTIME : headTrueLang ∈ RevDTIME encBits (fun _ => 1) :=
  CleanRevTISP_subset_RevTISP headTrueLang_mem_cleanRevDTIME

/-- Client witness applying `RevDTIME_eq_DTIME` in the `RevDTIME → DTIME` direction on the
non-constant language `headTrueLang`. -/
theorem headTrueLang_mem_dtime : headTrueLang ∈ DTIME encBits (fun _ => 1) :=
  RevDTIME_eq_DTIME ▸ headTrueLang_mem_revDTIME

private def dirtyHeadTrueRevTr :
    HeadTrueRevState → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool HeadTrueRevState
  | .emit ans, _, _ =>
    { state := none
      output := some ans
      inputTape := 0
      workTapes := fun _ => (none, 0) }
  | q, inp, w => headTrueRevTr q inp w

/-- Dirty variant of `headTrueRevTM` that omits the final uncomputation write in `.emit ans`: it
remains `IsReversible` and decides `headTrueLang` in 3 steps and 2 cells, but halts with garbage
`some ans` left in work cell `0`. -/
private noncomputable def dirtyHeadTrueRevTM : MultiTapeTM 1 Bool HeadTrueRevState :=
  ofTr .scan dirtyHeadTrueRevTr

private theorem dirtyHeadTrueRevTM_runFrom_steps (input : List Bool) :
    let ans := decide (input.head? = some true)
    dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 1 =
      Cfg.mk (some (.rewind ans)) ⟨0, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 1) [] ∧
    dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 2 =
      Cfg.mk (some (.emit ans)) ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [] ∧
    dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 3 =
      Cfg.mk none ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [ans] := by
  intro ans
  obtain ⟨hc1, hc2, -⟩ := headTrueRevTM_runFrom_steps input
  have h1 : dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 1 =
      Cfg.mk (some (.rewind ans)) ⟨0, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 1) [] := by
    rw [runFrom, Function.iterate_one, step_of_state (q := .scan) rfl, dirtyHeadTrueRevTM, tr_ofTr]
    rw [runFrom, Function.iterate_one, step_of_state (q := .scan) rfl, headTrueRevTM,
      tr_ofTr] at hc1
    exact hc1
  have h2 : dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 2 =
      Cfg.mk (some (.emit ans)) ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
      step_of_state (q := .rewind ans) rfl, dirtyHeadTrueRevTM, tr_ofTr]
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, hc1,
      step_of_state (q := .rewind ans) rfl, headTrueRevTM, tr_ofTr] at hc2
    exact hc2
  have h3 : dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 3 =
      Cfg.mk none ⟨1, by omega⟩
        (fun _ z => if z = 0 then some ans else none) (fun _ => 0) [ans] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h2,
      step_of_state (q := .emit ans) rfl, dirtyHeadTrueRevTM, tr_ofTr]
    refine Cfg.ext rfl ?_ rfl ?_ rfl
    · apply Fin.ext
      simp [Action.apply_inputPos, dirtyHeadTrueRevTr]
    · funext i
      simp [Action.apply_workTapePos, dirtyHeadTrueRevTr]
  exact ⟨h1, h2, h3⟩

private theorem dirtyHeadTrueRevTM_noInputClamp (input : List Bool) (t : ℕ) :
    dirtyHeadTrueRevTM.NoInputClamp
      (dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) t) := by
  obtain ⟨h1, h2, h3⟩ := dirtyHeadTrueRevTM_runFrom_steps input
  match t with
  | 0 =>
    simp only [runFrom, Function.iterate_zero, id_eq, NoInputClamp, MultiTapeNTM.initCfg, Cfg.init,
      dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr]
    exact ⟨fun h => (by simp at h), fun _ h => (by cases h)⟩
  | 1 =>
    rw [h1]
    simp only [NoInputClamp, dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr]
    exact ⟨fun _ h => (by cases h), fun h => (by omega)⟩
  | 2 =>
    rw [h2]
    simp only [NoInputClamp, dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr]
    exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | t + 3 =>
    have hh : dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) (t + 3) =
        dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) 3 :=
      runFrom_eq_of_halt dirtyHeadTrueRevTM (dirtyHeadTrueRevTM.initCfg input) (by omega)
        (by rw [h3])
    rw [hh, h3]
    trivial

private theorem dirtyHeadTrueRevTM_isReversible : dirtyHeadTrueRevTM.IsReversible := by
  refine IsReversible.of_local dirtyHeadTrueRevTM_noInputClamp ?_ ?_ ?_
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst
    cases q₁ <;> cases q₂ <;> simp [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr,
      headTrueRevTr] at hst ⊢
  · intro q₁ q₂ inp₁ inp₂ w₁ w₂ hst _
    cases q₁ <;> cases q₂ <;> simp [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr,
      headTrueRevTr] at hst ⊢
  · intro q₁ q₂ inp w₁ w₂ hst hout hpost
    have h0 := hpost 0
    cases q₁ with
    | scan =>
      cases q₂ with
      | scan =>
        simp only [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr,
          Option.getD_some] at h0
        refine ⟨rfl, funext fun i => ?_⟩
        fin_cases i
        exact (toggleOptBool_involutive _).injective h0
      | rewind _ | emit _ =>
        simp [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr] at hst
    | rewind b₁ =>
      cases q₂ with
      | rewind b₂ =>
        simp only [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr,
          Option.some.injEq, HeadTrueRevState.emit.injEq] at hst
        simp only [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr,
          Option.getD_none] at h0
        refine ⟨congrArg HeadTrueRevState.rewind hst, funext fun i => ?_⟩
        fin_cases i
        exact h0
      | scan | emit _ =>
        simp [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr] at hst
    | emit b₁ =>
      cases q₂ with
      | emit b₂ =>
        simp only [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, Option.some.injEq] at hout
        subst hout
        simp only [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, Option.getD_none] at h0
        refine ⟨rfl, funext fun i => ?_⟩
        fin_cases i
        exact h0
      | scan | rewind _ =>
        simp [dirtyHeadTrueRevTM, tr_ofTr, dirtyHeadTrueRevTr, headTrueRevTr] at hst

private theorem dirtyHeadTrueRevTM_computes (input : List Bool) :
    dirtyHeadTrueRevTM.ComputesInTimeAndSpace input [decide (input.head? = some true)] 3 2 := by
  obtain ⟨h1, h2, h3⟩ := dirtyHeadTrueRevTM_runFrom_steps input
  rw [computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨MultiTapeNTM.RunPath.ofDeterministic dirtyHeadTrueRevTM
      (dirtyHeadTrueRevTM.initCfg input) 3, rfl, ?_, ?_, le_rfl, ?_⟩
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.state h3
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.output h3
  refine (MultiTapeNTM.RunPath.space_le_sum_card (S := fun _ => ({0, 1} : Finset ℤ)) _ ?_).trans
    (by decide)
  rintro _ ⟨idx, rfl⟩ i
  fin_cases i
  change (dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg input) idx.val).workTapePos 0 ∈ _
  have hlt : idx.val < 3 + 1 := idx.isLt
  have hval : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
  rcases hval with h | h | h | h
  · rw [h]
    simp [runFrom]
  · rw [h, h1]
    simp
  · rw [h, h2]
    simp
  · rw [h, h3]
    simp

/-- Negative boundary witness separating `RevDecidableInTimeAndSpace` (dirty halting) from
`CleanRevDecidableInTimeAndSpace` (garbage-free halting): `dirtyHeadTrueRevTM` is globally
`IsReversible` and decides `headTrueLang` in 3 steps and 2 cells, yet leaves non-blank garbage
`some true` in work cell `0` on `[true]` and fails `ComputesFunTidilyInTimeAndSpace` for every
choice of time and space bounds. -/
theorem exists_dirty_reversible_decider_not_tidy :
    ∃ (State : Type) (_ : Fintype State) (tm : MultiTapeTM 1 Bool State),
      tm.IsReversible ∧
      tm.ComputesFunInTimeAndSpace encBits encBool (indicator headTrueLang)
        (fun _ => 3) (fun _ => 2) ∧
      (tm.runFrom (tm.initCfg [true]) 3).Halted ∧
      (tm.runFrom (tm.initCfg [true]) 3).workTapes 0 0 = some true ∧
      ∀ (t s : List Bool → ℕ),
        ¬ tm.ComputesFunTidilyInTimeAndSpace encBits encBool (indicator headTrueLang) t s := by
  refine ⟨HeadTrueRevState, inferInstance, dirtyHeadTrueRevTM, dirtyHeadTrueRevTM_isReversible,
    ?_, ?_, ?_, ?_⟩
  · intro a
    have hind : indicator headTrueLang a = decide (a.head? = some true) := by
      classical
      by_cases ha : a.head? = some true <;> simp [indicator, headTrueLang, ha]
    rw [hind, encBool_apply]
    exact dirtyHeadTrueRevTM_computes (encBits a)
  · rw [(dirtyHeadTrueRevTM_runFrom_steps [true]).2.2]
  · rw [(dirtyHeadTrueRevTM_runFrom_steps [true]).2.2]
    simp
  · intro t s htidy
    have hrun : dirtyHeadTrueRevTM.runFrom (dirtyHeadTrueRevTM.initCfg [true]) (t [true]) =
        wordsCfg [true] none (fun _ => []) (encBool (indicator headTrueLang [true])) :=
      (htidy [true]).runFrom_initCfg_eq
    obtain ⟨h1, h2, h3⟩ := dirtyHeadTrueRevTM_runFrom_steps [true]
    match ht : t [true] with
    | 0 =>
      rw [ht] at hrun
      have hst := congrArg Cfg.state hrun
      simp [runFrom, wordsCfg] at hst
    | 1 =>
      rw [ht, h1] at hrun
      have hst := congrArg Cfg.state hrun
      simp [wordsCfg] at hst
    | 2 =>
      rw [ht, h2] at hrun
      have hst := congrArg Cfg.state hrun
      simp [wordsCfg] at hst
    | m + 3 =>
      rw [ht, runFrom_eq_of_halt dirtyHeadTrueRevTM _ (show 3 ≤ m + 3 by omega) (by rw [h3]),
        h3] at hrun
      have hcell := congrFun (congrFun (congrArg Cfg.workTapes hrun) 0) 0
      simp [wordsCfg] at hcell

/-! ### 4. Multi-step irreversible machine and Bennett (1973) uncomputation witnesses -/

/-- Control states for a 3-state, 1-work-tape irreversible linear-time decider of `anyTrueLang`. -/
private inductive AnyTrueDirtyState where
  | scan
  | finish (ans : Bool)
  deriving DecidableEq

private instance : Fintype AnyTrueDirtyState where
  elems := {.scan, .finish false, .finish true}
  complete := by
    intro q
    cases q with
    | scan => simp
    | finish b => cases b <;> simp

private def anyTrueDirtyTr :
    AnyTrueDirtyState → Option Bool → (Fin 1 → Option Bool) → Action 1 Bool AnyTrueDirtyState
  | .scan, some b, w =>
    { state := some .scan
      output := none
      inputTape := .pos
      workTapes := fun _ => (some (some (b || decide (w 0 = some true))), 0) }
  | .scan, none, w =>
    { state := some (.finish (decide (w 0 = some true)))
      output := none
      inputTape := 0
      workTapes := fun _ => (none, .pos) }
  | .finish ans, _, _ =>
    { state := none
      output := some ans
      inputTape := 0
      workTapes := fun _ => (some (some ans), 0) }

/-- Concrete 3-state, 1-work-tape irreversible linear-time machine deciding `anyTrueLang`:
sweeps its input head from `1` to `input.length + 1`, overwrites work cell `0` on every input bit,
and halts with work head at `1`, input head at `input.length + 1`, and non-blank garbage on work
cells `0` and `1`. -/
private noncomputable def anyTrueDirtyTM : MultiTapeTM 1 Bool AnyTrueDirtyState :=
  ofTr .scan anyTrueDirtyTr

/-- Contents of work cell `0` of `anyTrueDirtyTM` after scanning `j` input bits. -/
private def scanCell0 (input : List Bool) (j : ℕ) : Option Bool :=
  if j = 0 then none else some (decide (true ∈ input.take j))

private theorem scanCell0_eq_some_true_iff (input : List Bool) (j : ℕ) :
    scanCell0 input j = some true ↔ true ∈ input.take j := by
  by_cases hj : j = 0
  · subst hj
    simp [scanCell0]
  · simp [scanCell0, hj]

private theorem anyTrueDirtyTM_runFrom_scan (input : List Bool) (j : ℕ) (hj : j ≤ input.length) :
    anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) j =
      Cfg.mk (some .scan) ⟨j + 1, by omega⟩
        (fun _ z => if z = 0 then scanCell0 input j else none) (fun _ => 0) [] := by
  induction j with
  | zero =>
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i z
    simp [runFrom, scanCell0]
  | succ j ih =>
    have hj_lt : j < input.length := by omega
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, ih (by omega),
      step_of_state (q := .scan) rfl, anyTrueDirtyTM, tr_ofTr]
    let cj : Cfg 1 Bool AnyTrueDirtyState input :=
      Cfg.mk (some .scan) ⟨j + 1, by omega⟩
        (fun _ z => if z = 0 then scanCell0 input j else none) (fun _ => 0) []
    have hpos_j : cj.inputPos.val = 1 + j := Nat.add_comm j 1
    have hin : cj.inputSymbol = some input[j] :=
      inputSymbolInner j hpos_j hj_lt
    change (anyTrueDirtyTr .scan cj.inputSymbol cj.workTapeSymbols).apply cj = _
    rw [hin]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · apply Fin.ext
      have hpos := val_moveInputPos_pos (n := input.length) ⟨j + 1, by omega⟩
      simpa only [Action.apply_inputPos, anyTrueDirtyTr, SignType.pos_eq_one, cj,
        Nat.min_eq_left (show j + 1 + 1 ≤ input.length + 1 by omega)] using hpos
    · funext i z
      simp only [Action.apply_workTapes, anyTrueDirtyTr, Cfg.workTapeSymbols, cj, ↓reduceIte]
      by_cases hz : z = 0
      · subst hz
        simp only [Function.update_self, ↓reduceIte]
        have hnext : scanCell0 input (j + 1) = some (decide (true ∈ input.take (j + 1))) := by
          simp [scanCell0]
        rw [hnext]
        apply congrArg some
        rw [List.take_succ_eq_append_getElem hj_lt]
        have hprev : decide (scanCell0 input j = some true) = decide (true ∈ input.take j) :=
          decide_eq_decide.mpr (scanCell0_eq_some_true_iff input j)
        rw [hprev]
        cases input[j] <;> simp
      · simp [hz]
    · funext i
      simp [Action.apply_workTapePos, anyTrueDirtyTr, cj]

private theorem anyTrueDirtyTM_runFrom_finish (input : List Bool) :
    let ans := decide (true ∈ input)
    anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) (input.length + 1) =
      Cfg.mk (some (.finish ans)) ⟨input.length + 1, by omega⟩
        (fun _ z => if z = 0 then scanCell0 input input.length else none) (fun _ => 1) [] ∧
    anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) (input.length + 2) =
      Cfg.mk none ⟨input.length + 1, by omega⟩
        (fun _ z => if z = 1 then some ans
          else if z = 0 then scanCell0 input input.length else none)
        (fun _ => 1) [ans] := by
  intro ans
  have hscan := anyTrueDirtyTM_runFrom_scan input input.length le_rfl
  have hcell : decide (scanCell0 input input.length = some true) = ans := by
    apply decide_eq_decide.mpr
    simpa only [List.take_length] using scanCell0_eq_some_true_iff input input.length
  have h1 : anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) (input.length + 1) =
      Cfg.mk (some (.finish ans)) ⟨input.length + 1, by omega⟩
        (fun _ z => if z = 0 then scanCell0 input input.length else none) (fun _ => 1) [] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, hscan,
      step_of_state (q := .scan) rfl, anyTrueDirtyTM, tr_ofTr]
    let cend : Cfg 1 Bool AnyTrueDirtyState input :=
      Cfg.mk (some .scan) ⟨input.length + 1, by omega⟩
        (fun _ z => if z = 0 then scanCell0 input input.length else none) (fun _ => 0) []
    have hin : cend.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inr rfl)
    change (anyTrueDirtyTr .scan cend.inputSymbol cend.workTapeSymbols).apply cend = _
    rw [hin]
    refine Cfg.ext ?_ ?_ rfl ?_ rfl
    · simp only [Action.apply_state, anyTrueDirtyTr, Cfg.workTapeSymbols, cend, ↓reduceIte, hcell]
    · apply Fin.ext
      simp [Action.apply_inputPos, anyTrueDirtyTr, cend]
    · funext i
      simp [Action.apply_workTapePos, anyTrueDirtyTr, cend]
  have h2 : anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) (input.length + 2) =
      Cfg.mk none ⟨input.length + 1, by omega⟩
        (fun _ z => if z = 1 then some ans
          else if z = 0 then scanCell0 input input.length else none)
        (fun _ => 1) [ans] := by
    rw [runFrom, Function.iterate_succ_apply', ← runFrom, h1,
      step_of_state (q := .finish ans) rfl, anyTrueDirtyTM, tr_ofTr]
    refine Cfg.ext rfl ?_ ?_ ?_ rfl
    · apply Fin.ext
      simp [Action.apply_inputPos, anyTrueDirtyTr]
    · funext i z
      simp only [Action.apply_workTapes, anyTrueDirtyTr]
      by_cases hz : z = 1 <;> simp [hz]
    · funext i
      simp [Action.apply_workTapePos, anyTrueDirtyTr]
  exact ⟨h1, h2⟩

/-- `anyTrueDirtyTM` is strictly irreversible: two distinct live non-clamping configurations on
`[true, false]` (differing in work cell `0`) overwrite that cell with `some true` and collide
under a single step. -/
private theorem anyTrueDirtyTM_not_reversible : ¬ anyTrueDirtyTM.IsReversible := by
  intro hrev
  let c₁ : Cfg 1 Bool AnyTrueDirtyState [true, false] :=
    Cfg.mk (some .scan) ⟨1, by decide⟩ (fun _ _ => none) (fun _ => 0) []
  let c₂ : Cfg 1 Bool AnyTrueDirtyState [true, false] :=
    Cfg.mk (some .scan) ⟨1, by decide⟩ (fun _ z => if z = 0 then some false else none)
      (fun _ => 0) []
  have hnc₁ : anyTrueDirtyTM.NoInputClamp c₁ :=
    ⟨fun h => (by simp [c₁] at h), fun h => (by simp [c₁] at h)⟩
  have hnc₂ : anyTrueDirtyTM.NoInputClamp c₂ :=
    ⟨fun h => (by simp [c₂] at h), fun h => (by simp [c₂] at h)⟩
  have hin₁ : c₁.inputSymbol = some true := inputSymbolInner 0 rfl (by decide)
  have hin₂ : c₂.inputSymbol = some true := inputSymbolInner 0 rfl (by decide)
  have hstep : anyTrueDirtyTM.step c₁ = anyTrueDirtyTM.step c₂ := by
    rw [step_of_state (q := .scan) rfl, step_of_state (q := .scan) rfl,
      anyTrueDirtyTM, tr_ofTr, tr_ofTr, hin₁, hin₂]
    refine Cfg.ext rfl rfl ?_ rfl rfl
    funext i z
    simp only [Action.apply_workTapes, anyTrueDirtyTr, Bool.true_or, c₁, c₂]
    by_cases hz : z = 0 <;> simp [hz]
  have heq : c₁ = c₂ :=
    hrev.2 (by simp [c₁]) (by simp [c₂]) hnc₁ hnc₂ hstep
  have h0 := congrFun (congrFun (congrArg Cfg.workTapes heq) 0) 0
  simp [c₁, c₂] at h0

private theorem anyTrueDirtyTM_computes (input : List Bool) :
    anyTrueDirtyTM.ComputesInTimeAndSpace input [decide (true ∈ input)] (input.length + 2) 2 := by
  obtain ⟨hfin1, hfin2⟩ := anyTrueDirtyTM_runFrom_finish input
  rw [computesInTimeAndSpace_iff_exists_runPath]
  refine ⟨MultiTapeNTM.RunPath.ofDeterministic anyTrueDirtyTM (anyTrueDirtyTM.initCfg input)
      (input.length + 2),
    rfl, ?_, ?_, le_rfl, ?_⟩
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.state hfin2
  · rw [runPath_last_eq_runFrom]
    exact congrArg Cfg.output hfin2
  refine (MultiTapeNTM.RunPath.space_le_sum_card (S := fun _ => ({0, 1} : Finset ℤ)) _ ?_).trans
    (by decide)
  rintro _ ⟨idx, rfl⟩ i
  fin_cases i
  change (anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg input) idx.val).workTapePos 0 ∈ _
  have hlt : idx.val < input.length + 2 + 1 := idx.isLt
  by_cases hle : idx.val ≤ input.length
  · rw [anyTrueDirtyTM_runFrom_scan input idx.val hle]
    simp
  · have hor : idx.val = input.length + 1 ∨ idx.val = input.length + 2 := by omega
    rcases hor with h | h
    · rw [h, hfin1]
      simp
    · rw [h, hfin2]
      simp

/-- Concrete non-vacuity and clean-uncomputation witness for `bennett73TM_isReversible` and
`bennett73TM_spec`: exhibits a multi-step irreversible 1-work-tape machine (`¬ M.IsReversible`)
that moves its input head across the input and leaves non-blank garbage on work tape `0` at
halting, while `bennett73TM M false` is globally `IsReversible` and halts on every input with
distinct outputs (`[true]` on `[false, true]`, `[false]` on `[false, false]` and `[]`), completely
erased work tapes (`fun _ _ => none`), reset work heads (`fun _ => 0`), and reset input head. -/
theorem bennett73TM_nontrivial_uncomputation_witness :
    ∃ (State : Type) (_ : Fintype State) (M : MultiTapeTM 1 Bool State),
      ¬ M.IsReversible ∧
      (M.runFrom (M.initCfg [false, true]) 4).Halted ∧
      (M.runFrom (M.initCfg [false, true]) 4).output = [true] ∧
      (M.runFrom (M.initCfg [false, true]) 4).inputPos ≠ (M.initCfg [false, true]).inputPos ∧
      (M.runFrom (M.initCfg [false, true]) 4).workTapes 0 0 ≠ none ∧
      (M.runFrom (M.initCfg [false, true]) 4).workTapes 0 1 ≠ none ∧
      (M.runFrom (M.initCfg [false, true]) 4).workTapePos 0 ≠ 0 ∧
      (M.runFrom (M.initCfg [false, false]) 4).Halted ∧
      (M.runFrom (M.initCfg [false, false]) 4).output = [false] ∧
      (bennett73TM M false).IsReversible ∧
      ∀ input : List Bool,
        ∃ T ≤ (4 * histWidth 1 State + 5) * (2 * (input.length + 2) + 2) + 6,
          ((bennett73TM M false).runFrom ((bennett73TM M false).initCfg input) T).Halted ∧
          ((bennett73TM M false).runFrom ((bennett73TM M false).initCfg input) T).output =
            [decide (true ∈ input)] ∧
          ((bennett73TM M false).runFrom ((bennett73TM M false).initCfg input) T).workTapes =
            (fun _ _ => none) ∧
          ((bennett73TM M false).runFrom ((bennett73TM M false).initCfg input) T).workTapePos =
            (fun _ => 0) ∧
          ((bennett73TM M false).runFrom ((bennett73TM M false).initCfg input) T).inputPos =
            ((bennett73TM M false).initCfg input).inputPos := by
  have hacc : anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg [false, true]) 4 = _ :=
    (anyTrueDirtyTM_runFrom_finish [false, true]).2
  have hrej : anyTrueDirtyTM.runFrom (anyTrueDirtyTM.initCfg [false, false]) 4 = _ :=
    (anyTrueDirtyTM_runFrom_finish [false, false]).2
  refine ⟨AnyTrueDirtyState, inferInstance, anyTrueDirtyTM, anyTrueDirtyTM_not_reversible,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, bennett73TM_isReversible anyTrueDirtyTM false, fun input => ?_⟩
  · rw [hacc]
  · rw [hacc]
    decide
  · rw [hacc]
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  · rw [hacc]
    simp [scanCell0]
  · rw [hacc]
    simp
  · rw [hacc]
    decide
  · rw [hrej]
  · rw [hrej]
    decide
  · refine (bennett73TM_spec anyTrueDirtyTM false (anyTrueDirtyTM_computes input) ?_).2
    intro h
    subst h
    rfl

/-! ### 5. Complexity-class witnesses (`CleanRevTISP`, `CleanRevDTIME`, `RevTISP`, `RevDTIME`) -/

/-- `anyTrueLang` is decidable in linear time and constant space (`TISP encBits id (fun _ => 1)`),
witnessed by the irreversible linear-scan machine `anyTrueDirtyTM`. -/
theorem anyTrueLang_mem_TISP : anyTrueLang ∈ TISP encBits id (fun _ => 1) := by
  rw [mem_TISP_iff_computableInO]
  refine ⟨2, ⟨1, AnyTrueDirtyState, inferInstance, anyTrueDirtyTM, fun a => ?_⟩, fun a => ?_⟩
  · have h := anyTrueDirtyTM_computes (encBits a)
    have hind : indicator anyTrueLang a = decide (true ∈ a) := by
      classical
      by_cases ha : true ∈ a <;> simp [indicator, anyTrueLang, ha]
    rw [hind, encBool_apply]
    refine ⟨h.1, h.2.1.mono ?_, h.2.2.mono ?_⟩
    · dsimp only [id_eq]
      omega
    · dsimp only
      omega
  · simp [encBool_apply]

/-- Client witness applying `TISP_subset_CleanRevTISP_timeSpace` on the non-constant linear-time,
constant-space language `anyTrueLang`. -/
theorem anyTrueLang_mem_cleanRevTISP : anyTrueLang ∈ CleanRevTISP encBits id (fun n => n + 1) :=
  TISP_subset_CleanRevTISP_timeSpace anyTrueLang_mem_TISP

/-- Client witness applying `CleanRevDTIME_eq_DTIME` in the `DTIME → CleanRevDTIME` direction on
the non-constant linear-time language `anyTrueLang`. -/
theorem anyTrueLang_mem_cleanRevDTIME : anyTrueLang ∈ CleanRevDTIME encBits id :=
  CleanRevDTIME_eq_DTIME.symm ▸ TISP_subset_DTIME anyTrueLang_mem_TISP

/-- Client witness applying `TISP_subset_RevTISP_timeSpace` on the non-constant linear-time,
constant-space language `anyTrueLang`. -/
theorem anyTrueLang_mem_revTISP : anyTrueLang ∈ RevTISP encBits id (fun n => n + 1) :=
  TISP_subset_RevTISP_timeSpace anyTrueLang_mem_TISP

/-- Client witness applying `RevDTIME_eq_DTIME` in the `DTIME → RevDTIME` direction on the
non-constant linear-time language `anyTrueLang`. -/
theorem anyTrueLang_mem_revDTIME : anyTrueLang ∈ RevDTIME encBits id :=
  RevDTIME_eq_DTIME.symm ▸ TISP_subset_DTIME anyTrueLang_mem_TISP

/-! ### 6. Ordinary-import interface checks -/

/-- Ordinary-import checks for `BdState` and `Bennett73State` `DecidableEq`/`Fintype` instances,
`histWidth_le`, and canonical `.q₀`/`.tr` laws of `normalizeBoundaryTM` and `bennett73TM` on a
multi-state, 1-work-tape machine. -/
example :
    let _ : DecidableEq (BdState AnyTrueDirtyState) := inferInstance
    let _ : Fintype (BdState AnyTrueDirtyState) := inferInstance
    let _ : DecidableEq (Bennett73State 1 AnyTrueDirtyState) := inferInstance
    let _ : Fintype (Bennett73State 1 AnyTrueDirtyState) := inferInstance
    (BdState.init : BdState AnyTrueDirtyState) ≠ BdState.emitHalt false ∧
    Function.Injective (BdState.emitHalt (State := AnyTrueDirtyState)) ∧
    (Bennett73State.boot : Bennett73State 1 AnyTrueDirtyState) ≠ Bennett73State.finishHalt false ∧
    Function.Injective (Bennett73State.finishHalt (k := 1) (State := AnyTrueDirtyState)) ∧
    0 < Fintype.card (BdState AnyTrueDirtyState) ∧
    0 < Fintype.card (Bennett73State 1 AnyTrueDirtyState) ∧
    (normalizeBoundaryTM anyTrueDirtyTM false).q₀ = BdState.init ∧
    ((normalizeBoundaryTM anyTrueDirtyTM false).tr BdState.init none (fun _ => none)).state =
      some (BdState.emitHalt false) ∧
    ((normalizeBoundaryTM anyTrueDirtyTM false).tr (BdState.emitHalt false) none
      (fun _ => none)).state = none ∧
    ((normalizeBoundaryTM anyTrueDirtyTM false).tr BdState.init (some true)
      (fun _ => none)).output = none ∧
    (∀ q inp w, ((normalizeBoundaryTM anyTrueDirtyTM false).tr q inp w).state ≠
      some BdState.init) ∧
    (∀ q inp w,
      (((normalizeBoundaryTM anyTrueDirtyTM false).tr q inp w).state = none ↔
          ∃ ans, q = BdState.emitHalt ans) ∧
        (((normalizeBoundaryTM anyTrueDirtyTM false).tr q inp w).output.isSome = true ↔
          ∃ ans, q = BdState.emitHalt ans)) ∧
    (1 ≤ histWidth 1 AnyTrueDirtyState ∧
      histWidth 1 AnyTrueDirtyState ≤
        2 * 1 + Nat.log2 (15 * Fintype.card AnyTrueDirtyState + 1) + 4) ∧
    (bennett73TM anyTrueDirtyTM false).q₀ = Bennett73State.boot ∧
    ((bennett73TM anyTrueDirtyTM false).tr Bennett73State.boot none
      (fun _ => none)).output = none ∧
    ((bennett73TM anyTrueDirtyTM false).tr (Bennett73State.finishHalt true) none
      (fun _ => none)).output = some true ∧
    (∀ q inp w, ((bennett73TM anyTrueDirtyTM false).tr q inp w).state ≠
      some Bennett73State.boot) ∧
    (∀ q inp w,
      (((bennett73TM anyTrueDirtyTM false).tr q inp w).state = none ↔
          ∃ v, q = Bennett73State.finishHalt v) ∧
        (((bennett73TM anyTrueDirtyTM false).tr q inp w).output.isSome = true ↔
          ∃ v, q = Bennett73State.finishHalt v)) := by
  refine ⟨BdState.init_ne_emitHalt false, BdState.emitHalt_injective,
    Bennett73State.boot_ne_finishHalt false, Bennett73State.finishHalt_injective,
    Fintype.card_pos_iff.mpr ⟨BdState.init⟩,
    Fintype.card_pos_iff.mpr ⟨Bennett73State.boot⟩,
    normalizeBoundaryTM_q₀ _ _, ?_, ?_, ?_,
    normalizeBoundaryTM_tr_state_ne_init _ _,
    normalizeBoundaryTM_tr_halt_and_out_iff _ _,
    ⟨histWidth_pos 1 AnyTrueDirtyState, histWidth_le 1 AnyTrueDirtyState⟩,
    bennett73TM_q₀ _ _, ?_, ?_, bennett73TM_tr_state_ne_boot _ _,
    bennett73TM_tr_halt_and_out_iff _ _⟩
  · rw [normalizeBoundaryTM_tr_init_none]
  · rw [normalizeBoundaryTM_tr_emitHalt]
  · exact (normalizeBoundaryTM_tr_init_some _ _ _ _).2.2.1
  · exact (bennett73TM_tr_boot _ _ _ _).2.2.2.2.1
  · rw [bennett73TM_tr_finishHalt]

end CslibFrontierTests.Computability.Machines.Turing.MultiTape.Reversible
