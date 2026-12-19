/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.AuxPDA.Counting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.AuxPDA.BoundedSurface
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.NondeterministicQueryMachine.Native
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.PushdownPassCompiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native compilation of stack-augmented counting query machines to `CountingAuxPDA`

Compiles an abstract stack-augmented binary-choice query machine (`Turing.CountingStackMachine`)
whose abstract states have `O(log n)` binary encodings, whose local callbacks run in workspace
linear in the encoded state, and whose branches halt within `poly(n)` abstract steps, into a single
native `Turing.CountingAuxPDA` with:

* logarithmic work-tape space `O(log n)` (stack uncharged);
* a uniform polynomial all-branches halting clock (`CountingAuxPDA.HaltsWithin`, derived from
  pigeonhole configuration counting on the deterministic `MultiTapeTM` pass routines);
* exact preservation of accepting branch counts (`CountingAuxPDA.acceptCount = countAccept`).

Unlike `Turing.NondeterministicQueryMachine.Native`, the machine inspects the top stack symbol
`Option BitStackSym` at each boundary, branches only when `branches s = true`, and executes the
state's `AuxPDA.StackOp BitStackSym` (encoded together with the halting/branching flag as a
length-`≤ 3` word on the single flag tape `C` compiled via
`Turing.QueryMachine.compile_pushdownPassTMs`, with empty-stack pops clamped to `.stay` to
guarantee zero underflow) at the end of every pass.

## Main definitions

* `Turing.BitStackSym`: 3-symbol binary-frame stack alphabet (`Option Bool`: `none` = delimiter,
  `some b` = bit `b`).
* `Turing.StepEnv`: local step environment (`readBit`, `topStack`, `choice`) passed to
  `CountingStackMachine.next`.
* `Turing.CountingStackMachine`: abstract stack-augmented counting query machine.
* `Turing.CountingStackMachine.HaltsIn`, `Turing.CountingStackMachine.countAccept`,
  `Turing.CountingStackMachine.Reachable`, `Turing.CountingStackMachine.ReachFrom`: abstract
  all-branches halting, exact accepting branch count, and reachable configurations.

## Main results

* `Turing.CountingStackMachine.exists_countingAuxPDA_logSpace`: end-to-end compilation from
  `ComputableInSpaceWithOutput` callbacks + `O(log n)` state length + `PolyBounded` abstract clock
  into a
  native `CountingAuxPDA` witnessing `CountsInTimeAndSpace` in `O(log n)` work space and `poly(n)`
  all-branches time.
-/

public section

namespace Turing

open MultiTapeTM QueryMachine.Simulation NondeterministicQueryMachine.Native

/-! ### 3-symbol binary-frame stack alphabet and underflow-free operations -/

/-- Elementary stack alphabet for binary-encoded stack frames: `none` delimits frames while
`some false` and `some true` store bits. -/
abbrev BitStackSym : Type := Option Bool

/-- Clamp `.pop` on an empty stack (`top = none`) to `.stay` so no transition ever underflows. -/
@[expose] def safeStackOp (op : AuxPDA.StackOp BitStackSym) (top : Option BitStackSym) :
    AuxPDA.StackOp BitStackSym :=
  match op, top with
  | .pop, none => .stay
  | _, _ => op

/-- Total stack transition corresponding to `safeStackOp`. -/
@[expose] def applySafeStackOp (op : AuxPDA.StackOp BitStackSym) (stk : List BitStackSym) :
    List BitStackSym :=
  match op, stk with
  | .stay, stk => stk
  | .push sym, stk => sym :: stk
  | .pop, [] => []
  | .pop, _ :: rest => rest

theorem apply?_safeStackOp (op : AuxPDA.StackOp BitStackSym) (stk : List BitStackSym) :
    (safeStackOp op stk.head?).apply? stk = some (applySafeStackOp op stk) := by
  cases op <;> cases stk <;> rfl

/-- Binary encoding of `AuxPDA.StackOp BitStackSym` as `0..4`. -/
@[expose] def stackOpCode : AuxPDA.StackOp BitStackSym → ℕ
  | .stay => 0
  | .pop => 1
  | .push none => 2
  | .push (some false) => 3
  | .push (some true) => 4

theorem stackOpCode_injective : Function.Injective stackOpCode := by
  intro a b h
  cases a with
  | stay => cases b with
    | stay => rfl
    | pop => cases h
    | push s => cases s with | none => cases h | some x => cases x <;> cases h
  | pop => cases b with
    | pop => rfl
    | stay => cases h
    | push s => cases s with | none => cases h | some x => cases x <;> cases h
  | push s₁ => cases s₁ with
    | none => cases b with
      | stay | pop => cases h
      | push s₂ => cases s₂ with | none => rfl | some x => cases x <;> cases h
    | some b₁ => cases b₁ <;> cases b with
      | stay | pop => cases h
      | push s₂ => cases s₂ with
        | none => cases h
        | some b₂ => cases b₂ <;> first | rfl | cases h

/-- Canonical binary encoding of `AuxPDA.StackOp BitStackSym`. -/
@[expose] def encStackOp : AuxPDA.StackOp BitStackSym ↪ List Bool :=
  ⟨fun op => encNat (stackOpCode op), encNat.injective.comp stackOpCode_injective⟩

/-- Every encoded stack operation has bit-length at most `3`. -/
theorem length_encStackOp_le (op : AuxPDA.StackOp BitStackSym) :
    (encStackOp op).length ≤ 3 := by
  cases op with
  | stay | pop => decide
  | push s => rcases s with _ | (_ | _) <;> decide

/-- Canonical binary encoding of `Option BitStackSym` (top of stack), using silent option encoding
(`none` as `[]`, `some x` as `true :: enc x`). -/
abbrev encTopStack : Option BitStackSym ↪ List Bool :=
  encSilentOption (encSilentOption encBool)

/-- Local step environment passed to `CountingStackMachine.next`: queried input bit, top stack
symbol, and binary nondeterministic choice bit. -/
@[ext] structure StepEnv where
  /-- Queried input bit, or `none` past the end of input. -/
  readBit : Option Bool
  /-- Top stack symbol, or `none` when the stack is empty. -/
  topStack : Option BitStackSym
  /-- Binary nondeterministic choice bit. -/
  choice : Bool

-- Concrete clients reduce `StepEnv` equality in checked executable examples.
@[expose] section
deriving instance DecidableEq for StepEnv
end

instance : Finite StepEnv :=
  Finite.of_injective (fun e : StepEnv => (e.readBit, e.topStack, e.choice))
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by cases h; rfl

/-- Canonical encoding of `StepEnv` passed to `CountingStackMachine.next`:
delimited `readBit` (`encSilentOption encBool`), followed by delimited `topStack` (`encTopStack`),
followed by the 1-bit `choice` (`encBool`). -/
enc_structure encStepEnv : StepEnv where
  readBit : (encSilentOption encBool),
  topStack : encTopStack,
  choice : encBool

/-! ### Abstract stack-augmented counting query machine -/

/-- Abstract stack-augmented counting query machine over `BitStackSym`.
At each live step, the machine inspects `s` together with the step environment
`⟨input[query s]?, stk.head?, b⟩ : StepEnv` (where `b` is a binary choice when `branches s = true`
and `false` otherwise), transitions to `s' := next (s, env)`, and applies
`applySafeStackOp (stackOp s')` to the pushdown stack. -/
structure CountingStackMachine (σ : Type*) where
  /-- Initial state (may be overridden per input via `start`). -/
  init : σ
  /-- Queried input bit position (`none` past the end of input). -/
  query : σ → ℕ
  /-- Whether `s` is halted. -/
  halted : σ → Bool
  /-- Whether a halted state accepts (ignored while live). -/
  accept : σ → Bool
  /-- Whether a live state takes a binary branch (`true`) or a deterministic step (`false`). -/
  branches : σ → Bool
  /-- Stack operation applied upon entering state `s'`. -/
  stackOp : σ → AuxPDA.StackOp BitStackSym
  /-- Next abstract state given the current state and step environment. -/
  next : σ × StepEnv → σ

namespace CountingStackMachine

variable {σ : Type*} (M : CountingStackMachine σ) (input : List Bool)

/-- One step from `(s, stk)` with choice `b` (for live states). -/
@[expose] def stepState (s : σ) (stk : List BitStackSym) (b : Bool) : σ :=
  M.next (s, ⟨input[M.query s]?, stk.head?, b⟩)

/-- Inductive all-branches halting predicate within `t` abstract steps. -/
inductive HaltsIn : ℕ → σ → List BitStackSym → Prop
  | halt {t s stk} (hh : M.halted s = true) : HaltsIn t s stk
  | det {t s stk} (hlive : M.halted s = false) (hdet : M.branches s = false)
      (hnext : HaltsIn t (M.stepState input s stk false)
        (applySafeStackOp (M.stackOp (M.stepState input s stk false)) stk)) :
      HaltsIn (t + 1) s stk
  | branch {t s stk} (hlive : M.halted s = false) (hbr : M.branches s = true)
      (hnext : ∀ b : Bool,
        HaltsIn t (M.stepState input s stk b)
          (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk)) :
      HaltsIn (t + 1) s stk

/-- Exact accepting branch count within `fuel` abstract steps. -/
@[expose] def countAccept : ℕ → σ → List BitStackSym → ℕ
  | fuel, s, stk =>
    if M.halted s then if M.accept s then 1 else 0
    else match fuel with
      | 0 => 0
      | fuel + 1 =>
        if M.branches s then
          let s0 := M.stepState input s stk false
          let s1 := M.stepState input s stk true
          countAccept fuel s0 (applySafeStackOp (M.stackOp s0) stk) +
          countAccept fuel s1 (applySafeStackOp (M.stackOp s1) stk)
        else
          let s0 := M.stepState input s stk false
          countAccept fuel s0 (applySafeStackOp (M.stackOp s0) stk)

/-- Reachable `(state, stack)` configurations starting from `(start, [])`. -/
inductive Reachable (start : σ) : σ → List BitStackSym → Prop
  | init : Reachable start start []
  | det {s stk} (h : Reachable start s stk) (hlive : M.halted s = false)
      (hdet : M.branches s = false) :
      Reachable start (M.stepState input s stk false)
        (applySafeStackOp (M.stackOp (M.stepState input s stk false)) stk)
  | branch {s stk} (h : Reachable start s stk) (hlive : M.halted s = false)
      (hbr : M.branches s = true) (b : Bool) :
      Reachable start (M.stepState input s stk b)
        (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk)

/-- Left-stepped reachability from `(s0, st0)` in a `CountingStackMachine`. -/
inductive ReachFrom : σ → List BitStackSym → σ → List BitStackSym → Prop
  | refl (s stk) : ReachFrom s stk s stk
  | det {s stk s' stk'} (hlive : M.halted s = false) (hdet : M.branches s = false)
      (hrest : ReachFrom (M.stepState input s stk false)
        (applySafeStackOp (M.stackOp (M.stepState input s stk false)) stk) s' stk') :
      ReachFrom s stk s' stk'
  | branch {s stk s' stk'} (hlive : M.halted s = false) (hbr : M.branches s = true) (b : Bool)
      (hrest : ReachFrom (M.stepState input s stk b)
        (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk) s' stk') :
      ReachFrom s stk s' stk'

/-- Transitivity of `ReachFrom`. -/
theorem ReachFrom.trans {M : CountingStackMachine σ} {input : List Bool}
    {s0 s1 s2 : σ} {st0 st1 st2 : List BitStackSym}
    (h1 : M.ReachFrom input s0 st0 s1 st1) (h2 : M.ReachFrom input s1 st1 s2 st2) :
    M.ReachFrom input s0 st0 s2 st2 := by
  induction h1 with
  | refl => exact h2
  | det hlive hdet _ ih => exact .det hlive hdet (ih h2)
  | branch hlive hbr b _ ih => exact .branch hlive hbr b (ih h2)

/-- Every `CountingStackMachine.Reachable` configuration is `ReachFrom` the initial pair. -/
theorem Reachable.reachFrom {M : CountingStackMachine σ} {input : List Bool}
    {start s : σ} {stk : List BitStackSym} (h : M.Reachable input start s stk) :
    M.ReachFrom input start [] s stk := by
  induction h with
  | init => exact .refl _ _
  | det _ hlive hdet ih => exact ih.trans (.det hlive hdet (.refl _ _))
  | branch _ hlive hbr b ih => exact ih.trans (.branch hlive hbr b (.refl _ _))

theorem HaltsIn.mono {t t' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : M.HaltsIn input t s stk) (hle : t ≤ t') : M.HaltsIn input t' s stk := by
  induction h generalizing t' with
  | halt hh => exact .halt hh
  | det hlive hdet _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Nat.add_right_comm _ 1 d ▸ .det hlive hdet (ih (Nat.le_add_right _ d))
  | branch hlive hbr _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact Nat.add_right_comm _ 1 d ▸ .branch hlive hbr fun b => ih b (Nat.le_add_right _ d)

theorem HaltsIn.countAccept_eq {t t' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : M.HaltsIn input t s stk) (hle : t ≤ t') :
    M.countAccept input t' s stk = M.countAccept input t s stk := by
  induction h generalizing t' with
  | halt hh =>
    unfold countAccept
    simp only [hh, ↓reduceIte]
  | det hlive hdet _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_right_comm]
    simp only [countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hdet]
    exact ih (Nat.le_add_right _ d)
  | branch hlive hbr _ ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_right_comm]
    simp only [countAccept, hlive, Bool.false_eq_true, ↓reduceIte, hbr]
    rw [ih false (Nat.le_add_right _ d), ih true (Nat.le_add_right _ d)]

end CountingStackMachine

/-! ### Deterministic `MultiTapeTM` pigeonhole running-time bound in a fixed window -/

section WindowTimeBound

variable {k : ℕ} {S : Type}

/-- Configurations with identical `inputPos` and `storage` step identically on `inputPos` and
`storage`. -/
private theorem step_storage_eq_of_eq (D : MultiTapeTM k Bool S) {input : List Bool}
    {c₁ c₂ : Cfg k Bool S input} (hip : c₁.inputPos = c₂.inputPos)
    (hst : c₁.storage = c₂.storage) :
    (D.step c₁).inputPos = (D.step c₂).inputPos ∧ (D.step c₁).storage = (D.step c₂).storage := by
  have hst' : c₁.state = c₂.state := congrArg Storage.state hst
  have hwt : c₁.workTapes = c₂.workTapes := congrArg Storage.workTapes hst
  have hwp : c₁.workTapePos = c₂.workTapePos := congrArg Storage.workTapePos hst
  cases hs : c₁.state with
  | none =>
    have hs2 : c₂.state = none := hst'.symm.trans hs
    have h1 : D.step c₁ = c₁ := MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs])
    have h2 : D.step c₂ = c₂ := MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs2])
    rw [h1, h2]
    exact ⟨hip, hst⟩
  | some q =>
    have hs2 : c₂.state = some q := hst'.symm.trans hs
    rw [MultiTapeTM.step_of_state hs, MultiTapeTM.step_of_state hs2]
    have hin : c₁.inputSymbol = c₂.inputSymbol := by simp [Cfg.inputSymbol, hip]
    have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
      funext i; simp [Cfg.workTapeSymbols, hwt, hwp]
    rw [hin, hws]
    refine ⟨by simp [Action.apply, hip], ?_⟩
    apply Storage.ext
    · rfl
    · funext i z
      simp only [Cfg.storage, Action.apply_workTapes, hwt, hwp]
    · funext i
      simp only [Cfg.storage, Action.apply, hwp]

private theorem runFrom_storage_eq_of_eq (D : MultiTapeTM k Bool S) {input : List Bool}
    (d : ℕ) {c₁ c₂ : Cfg k Bool S input} (hip : c₁.inputPos = c₂.inputPos)
    (hst : c₁.storage = c₂.storage) :
    (D.runFrom c₁ d).inputPos = (D.runFrom c₂ d).inputPos ∧
      (D.runFrom c₁ d).storage = (D.runFrom c₂ d).storage := by
  induction d with
  | zero => exact ⟨hip, hst⟩
  | succ d ih =>
    simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    exact step_storage_eq_of_eq D ih.1 ih.2

private theorem runningPath_eq_runFrom (D : MultiTapeTM k Bool S) {input : List Bool}
    (q : RelSeries (D.runningStepRel input)) (i : Fin (q.length + 1)) (d : ℕ)
    (hd : i.val + d < q.length + 1) :
    q ⟨i.val + d, hd⟩ = D.runFrom (q i) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep := q.step ⟨i.val + d, by omega⟩
    have hdet : q ⟨i.val + (d + 1), hd⟩ = D.step (q ⟨i.val + d, by omega⟩) := by
      have h1 : (⟨i.val + (d + 1), hd⟩ : Fin (q.length + 1)) =
          (⟨i.val + d, by omega⟩ : Fin q.length).succ := Fin.ext (by simp; omega)
      rw [h1]
      exact (MultiTapeTM.step_iff.mp hstep.2).symm
    simp only [MultiTapeTM.runFrom, Function.iterate_succ_apply']
    rw [hdet, ih (by omega)]
    rfl

private theorem runningPath_cell_none_outside (D : MultiTapeTM k Bool S) {input : List Bool} {s : ℕ}
    (q : RelSeries (D.runningStepRel input))
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s)
    (hhead : ∀ j z, z ∉ window s → q.head.workTapes j z = none)
    (n : Fin (q.length + 1)) (j : Fin k) (z : ℤ) (hz : z ∉ window s) :
    (q n).workTapes j z = none := by
  rcases n with ⟨n, hn⟩
  induction n with
  | zero => exact hhead j z hz
  | succ n ih =>
    have hstep := q.step ⟨n, by omega⟩
    have hpos : (q ⟨n, by omega⟩).workTapePos j ∈ window s := hwin _ ⟨⟨n, by omega⟩, rfl⟩ j
    have hne : z ≠ (q ⟨n, by omega⟩).workTapePos j := fun heq => hz (heq ▸ hpos)
    have hdet : q ⟨n + 1, hn⟩ = D.step (q ⟨n, by omega⟩) :=
      (MultiTapeTM.step_iff.mp hstep.2).symm
    have hprev := ih (by omega)
    rcases hs : (q ⟨n, by omega⟩).state with _ | state
    · exact absurd hs hstep.1
    · rw [hdet, MultiTapeTM.step_workTapes_of_state hs j]
      cases ((D.tr state (q ⟨n, by omega⟩).inputSymbol
        (q ⟨n, by omega⟩).workTapeSymbols).workTapes j).1 with
      | none => exact hprev
      | some sym => simp [Function.update_of_ne hne, hprev]

/-- **Deterministic window pigeonhole bound**: any halted running path of a finite-state
deterministic `MultiTapeTM` whose heads stay in `window s` and whose initial non-blank cells lie in
`window s` has length at most `(n + 2) * (|S| + 1) * (3 ^ (2*s + 1))^k * (2*s + 1)^k`. -/
theorem runningLength_le_of_inWindow [Fintype S] (D : MultiTapeTM k Bool S) {input : List Bool}
    {s : ℕ} (q : RelSeries (D.runningStepRel input)) (hhalt : q.last.Halted)
    (hwin : ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s)
    (hhead : ∀ j z, z ∉ window s → q.head.workTapes j z = none) :
    q.length ≤ (input.length + 2) * (Fintype.card S + 1) *
      (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
  have hfits (n : Fin (q.length + 1)) : (q n).storage.FitsIn (fun _ => s) := by
    refine ⟨fun j => mem_window.mp (hwin _ ⟨n, rfl⟩ j), fun j z hne => ?_⟩
    by_contra hout
    exact hne (runningPath_cell_none_outside D q hwin hhead n j z (mt mem_window.mp hout))
  let proj : Fin q.length → Fin (input.length + 2) × BoundedStorage Bool S (fun _ => s) :=
    fun i => ((q i.castSucc).inputPos, (q i.castSucc).storage.toBounded (fun _ => s))
  have hno_dup (a b : Fin q.length) (hlt : a.val < b.val) (hab : proj a = proj b) : False := by
    have haLt : a.val < q.length := a.isLt
    have hbLt : b.val < q.length := b.isLt
    obtain ⟨hip, hbd⟩ := Prod.mk.inj hab
    have hst : (q a.castSucc).storage = (q b.castSucc).storage :=
      Storage.toBounded_injOn (fun _ => s) (hfits a.castSucc) (hfits b.castSucc) hbd
    set period := b.val - a.val with hper_def
    have hper_pos : 0 < period := by omega
    have hstep_per : ∀ m : ℕ,
        (D.runFrom (q a.castSucc) (m + period)).inputPos =
          (D.runFrom (q a.castSucc) m).inputPos ∧
        (D.runFrom (q a.castSucc) (m + period)).storage =
          (D.runFrom (q a.castSucc) m).storage := by
      intro m
      have hrunB : D.runFrom (q a.castSucc) period = q b.castSucc := by
        have hlt1 : a.castSucc.val + period < q.length + 1 := by
          simp only [Fin.val_castSucc]; omega
        have := runningPath_eq_runFrom D q a.castSucc period hlt1
        have hidx : (⟨a.castSucc.val + period, hlt1⟩ : Fin (q.length + 1)) = b.castSucc :=
          Fin.ext (by simp [period]; omega)
        rw [hidx] at this
        exact this.symm
      rw [Nat.add_comm m period, MultiTapeTM.runFrom_add, hrunB]
      exact runFrom_storage_eq_of_eq D m hip.symm hst.symm
    have hmod : ∀ d : ℕ,
        (D.runFrom (q a.castSucc) d).storage.state =
          (D.runFrom (q a.castSucc) (d % period)).storage.state := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        by_cases hdp : d < period
        · rw [Nat.mod_eq_of_lt hdp]
        · have hge : period ≤ d := Nat.not_lt.mp hdp
          have hsub : d - period < d := Nat.sub_lt (by omega) hper_pos
          have h1 := congrArg Storage.state (hstep_per (d - period)).2
          rw [Nat.sub_add_cancel hge] at h1
          rw [h1, ih (d - period) hsub, Nat.mod_eq_sub_mod hge]
    set rem := (q.length - a.val) % period
    have hremLt : rem < period := Nat.mod_lt _ hper_pos
    have hlast_eq : q.last = D.runFrom (q a.castSucc) (q.length - a.val) := by
      have hlt2 : a.castSucc.val + (q.length - a.val) < q.length + 1 := by
        simp only [Fin.val_castSucc]; omega
      have := runningPath_eq_runFrom D q a.castSucc (q.length - a.val) hlt2
      have hidx : (⟨a.castSucc.val + (q.length - a.val), hlt2⟩ : Fin (q.length + 1)) =
          Fin.last q.length := Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_last]; omega)
      rw [hidx] at this
      exact this
    have hrem_eq : q ⟨a.val + rem, by omega⟩ = D.runFrom (q a.castSucc) rem := by
      have hlt3 : a.castSucc.val + rem < q.length + 1 := by simp only [Fin.val_castSucc]; omega
      simpa only [Fin.val_castSucc] using runningPath_eq_runFrom D q a.castSucc rem hlt3
    have hst_last : q.last.state = (q ⟨a.val + rem, by omega⟩).state := by
      change q.last.storage.state = (q ⟨a.val + rem, by omega⟩).storage.state
      rw [hlast_eq, hrem_eq]
      exact hmod (q.length - a.val)
    exact (q.step ⟨a.val + rem, by omega⟩).1 (hst_last.symm.trans hhalt)
  have hinj : Function.Injective proj := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hno_dup a b hlt hab
    · exact hno_dup b a hlt hab.symm
  have hcard := Fintype.card_le_of_injective proj hinj
  have hwinCard : Fintype.card (window s) = 2 * s + 1 := by
    rw [Fintype.card_coe]; dsimp only [window]; rw [Int.card_Icc]; omega
  simp only [Fintype.card_fin, Fintype.card_prod, BoundedStorage, Fintype.card_option,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, hwinCard, Fintype.card_bool] at hcard
  calc q.length
      ≤ (input.length + 2) * ((Fintype.card S + 1) * ((3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k)) :=
        hcard
    _ = (input.length + 2) * (Fintype.card S + 1) * (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
        ring

private theorem polynomiallyBounded_windowTime (k mS c : ℕ) :
    Cslib.PolynomiallyBounded fun n =>
      (n + 2) * (mS + 1) * (3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)) ^ k *
        (2 * (c * (Nat.log2 n + 1)) + 1) ^ k :=
  (AuxPDA.boundedSurfaceCard_log_polynomiallyBounded 0 mS k c).mono_of_le fun n => by
    have h :
        (n + 2) * (mS + 1) * (3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)) ^ k *
          (2 * (c * (Nat.log2 n + 1)) + 1) ^ k * 3 =
          AuxPDA.boundedSurfaceCard 0 mS k n (c * (Nat.log2 n + 1)) := by
      unfold AuxPDA.boundedSurfaceCard
      ring
    dsimp only
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (by decide)

/-- Extract a halting `runningStepRel` path whose length obeys the deterministic window pigeonhole
bound from a `TransformsTapes` certificate on tapes whose initial lengths fit in `s`. -/
private theorem transformsTapes_runningPath_le [Fintype S] (D : MultiTapeTM k Bool S)
    {input : List Bool} {ws : Fin k → List Bool} {out : List Bool} {s mS t : ℕ}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (hm : Fintype.card S ≤ mS) (hwsLen : ∀ i, (ws i).length ≤ s)
    (hT : TransformsTapes D (fun inp w => inp = input ∧ w = ws) Q t s) :
    ∃ ws' e, Q input ws ws' e ∧
      ∃ q : RelSeries (D.runningStepRel input),
        q.head = wordsCfg input (some D.q₀) ws out ∧
        q.last = wordsCfg input none ws' (out ++ e) ∧
        q.length ≤ (input.length + 2) * (mS + 1) * (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
  obtain ⟨ws', e, hQ, q₀, hqhead, hqlast, _, hspace⟩ := hT input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hlen := runningLength_le_of_inWindow D q (by rw [hlast', hqlast]; rfl)
    (fun c hc j => hwin c (hmem c hc) j)
    (fun j z hz => by
      rw [hhead', hqhead]
      simp only [wordsCfg, tapeOfList]
      cases z with
      | ofNat n =>
        exact List.getElem?_eq_none (by
          have hle := hwsLen j
          have hnot : ¬(n ≤ s) := fun h => hz (mem_window.mpr (by simpa using h))
          omega)
      | negSucc _ => rfl)
  exact ⟨ws', e, hQ, q, hhead'.trans hqhead, hlast'.trans hqlast,
    hlen.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))))⟩

end WindowTimeBound

/-! ### Native `CountingAuxPDA` control and exact step-by-step simulation -/

namespace StackNative

/-- Length-`≤ 3` flag word on tape `C` encoding `(halted, branches, stackOp)`: `[]` when halted;
otherwise `branches :: opTail`, where `opTail` is `[]` (`.stay`), `[false]` (`.pop`),
`[true]` (`.push none`), `[false, false]` (`.push (some false)`), or `[false, true]`
(`.push (some true)`). -/
private def stackFlagWord (halted branches : Bool) (op : AuxPDA.StackOp BitStackSym) : List Bool :=
  if halted then []
  else branches :: match op with
    | .stay => []
    | .pop => [false]
    | .push none => [true]
    | .push (some false) => [false, false]
    | .push (some true) => [false, true]

/-- Decode the stack operation encoded in cells `1` and `2` of `stackFlagWord`. -/
private def decodeOpCells : Option Bool → Option Bool → AuxPDA.StackOp BitStackSym
  | none, _ => .stay
  | some false, none => .pop
  | some true, _ => .push none
  | some false, some false => .push (some false)
  | some false, some true => .push (some true)

private theorem length_stackFlagWord_le (halted branches : Bool)
    (op : AuxPDA.StackOp BitStackSym) :
    (stackFlagWord halted branches op).length ≤ 3 := by
  cases halted with
  | true => simp [stackFlagWord]
  | false =>
    cases op with
    | stay | pop => simp [stackFlagWord]
    | push sym =>
      cases sym with
      | none => simp [stackFlagWord]
      | some b => cases b <;> simp [stackFlagWord]

private theorem decodeOpCells_stackFlagWord (halted branches : Bool)
    (op : AuxPDA.StackOp BitStackSym) :
    decodeOpCells (stackFlagWord halted branches op)[1]? (stackFlagWord halted branches op)[2]? =
      if halted then .stay else op := by
  cases halted with
  | true => rfl
  | false =>
    cases op with
    | stay | pop => rfl
    | push sym =>
      cases sym with
      | none => rfl
      | some b => cases b <;> rfl

/-- Native finite control for a compiled `CountingStackMachine`. -/
private inductive State (SI : Type) (SP : Option BitStackSym → Bool → Type) (SF : Type) where
  | init (q : SI)
  | check
  | pass (top : Option BitStackSym) (choice : Bool) (q : SP top choice)
  | apply0
  | apply1
  | apply2 (c1 : Option Bool)
  | applyBack
  | finish (q : SF)

private instance {SI SF : Type} {SP : Option BitStackSym → Bool → Type}
    [Finite SI] [∀ top b, Finite (SP top b)] [Finite SF] :
    Finite (State SI SP SF) :=
  Finite.of_injective
    (fun q : State SI SP SF => match q with
      | .init q => (Sum.inl q : SI ⊕ (Unit ⊕ ((Σ p : Option BitStackSym × Bool, SP p.1 p.2) ⊕
          (Unit ⊕ (Unit ⊕ (Option Bool ⊕ (Unit ⊕ SF)))))))
      | .check => .inr (.inl ())
      | .pass top b q => .inr (.inr (.inl ⟨(top, b), q⟩))
      | .apply0 => .inr (.inr (.inr (.inl ())))
      | .apply1 => .inr (.inr (.inr (.inr (.inl ()))))
      | .apply2 c1 => .inr (.inr (.inr (.inr (.inr (.inl c1)))))
      | .applyBack => .inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))
      | .finish q => .inr (.inr (.inr (.inr (.inr (.inr (.inr q)))))))
    (by
      intro q q' h
      cases q <;> cases q' <;> simp_all)

variable {k : ℕ} {SI SF : Type} {SP : Option BitStackSym → Bool → Type}
  (I : MultiTapeTM k Bool SI)
  (P : (top : Option BitStackSym) → (b : Bool) → MultiTapeTM k Bool (SP top b))
  (F : MultiTapeTM k Bool SF) (C : Fin k)

private def initState : Option SI → Option (State SI SP SF) :=
  fun q => some (q.elim .check .init)

private def passState (top : Option BitStackSym) (b : Bool) :
    Option (SP top b) → Option (State SI SP SF) :=
  fun q => some (q.elim .apply0 (.pass top b))

private def finishState : Option SF → Option (State SI SP SF) := Option.map .finish

private def moveAction (C : Fin k) (mv : SignType) (q : Option (State SI SP SF))
    (sop : AuxPDA.StackOp BitStackSym) :
    AuxPDA.Action k Bool BitStackSym (State SI SP SF) :=
  ⟨⟨0, Function.update (fun _ => (none, 0)) C (none, mv), none, q⟩, sop⟩

/-- The compiled native `CountingAuxPDA`. Every transition occurrence is underflow-free. -/
private noncomputable def countingAuxPDA :
    CountingAuxPDA k Bool BitStackSym (State SI SP SF) where
  q₀ := .init I.q₀
  tr q input work top :=
    match q with
    | .init q => [⟨relabelAction initState (I.tr q input work), .stay⟩]
    | .check =>
      match work C with
      | none => [⟨routeAction (some (.finish F.q₀)), .stay⟩]
      | some false => [⟨routeAction (some (.pass top false (P top false).q₀)), .stay⟩]
      | some true =>
        [⟨routeAction (some (.pass top false (P top false).q₀)), .stay⟩,
         ⟨routeAction (some (.pass top true (P top true).q₀)), .stay⟩]
    | .pass top' b q => [⟨relabelAction (passState top' b) ((P top' b).tr q input work), .stay⟩]
    | .apply0 => [moveAction C .pos (some .apply1) .stay]
    | .apply1 => [moveAction C .pos (some (.apply2 (work C))) .stay]
    | .apply2 c1 =>
      [moveAction C .neg (some .applyBack) (safeStackOp (decodeOpCells c1 (work C)) top)]
    | .applyBack => [moveAction C .neg (some .check) .stay]
    | .finish q => [⟨relabelAction finishState (F.tr q input work), .stay⟩]

private theorem auxStep_apply_list {input : List Bool}
    {cfg : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {pairs : List (AuxPDA.Action k Bool BitStackSym (State SI SP SF) ×
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input)}
    (hne : pairs ≠ [])
    (hactions : (countingAuxPDA I P F C).actions cfg = pairs.map Prod.fst)
    (happly : ∀ p ∈ pairs, p.1.apply? cfg = some p.2) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step cfg c' ↔ c' ∈ pairs.map Prod.snd) ∧
    (∀ fuel, (∀ p ∈ pairs, (countingAuxPDA I P F C).HaltsWithin fuel p.2) →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1) cfg =
      (pairs.map fun p => (countingAuxPDA I P F C).acceptCount fuel p.2).sum) := by
  let A := countingAuxPDA I P F C
  have hlive : ¬cfg.Halted := by
    intro hh
    rw [A.actions_of_halted hh] at hactions
    exact hne (List.map_eq_nil_iff.mp hactions.symm)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  have hlen : (A.actions cfg).length = pairs.length := by rw [hactions, List.length_map]
  have hact_get (i : ℕ) (hi : i < (A.actions cfg).length) :
      (A.actions cfg)[i].apply? cfg = some (pairs[i]'(hlen ▸ hi)).2 := by
    have heq : (A.actions cfg)[i] = (pairs[i]'(hlen ▸ hi)).1 := by simp [A, hactions]
    rw [heq]
    exact happly _ (List.getElem_mem (hlen ▸ hi))
  refine ⟨fun c' => ?_, fun fuel hall => ?_, fun fuel => ?_⟩
  · rw [A.step_toAuxPDA_iff hlive]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hlt, ha⟩ := (A.step?_eq_some_iff _ _ _).mp hi
      rw [hact_get i hlt, Option.some.injEq] at ha
      exact List.mem_map.mpr ⟨pairs[i]'(hlen ▸ hlt), List.getElem_mem _, ha⟩
    · intro hc'
      obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
      refine ⟨i, (A.step?_eq_some_iff _ _ _).mpr ⟨hlen.symm ▸ hi, ?_⟩⟩
      rw [hact_get i (hlen.symm ▸ hi), hp]
  · refine CountingAuxPDA.HaltsWithin.step (by rw [hactions]; simp [hne]) (fun idx => ?_)
      (fun idx nextCfg hnext => ?_)
    · rw [hact_get idx.val idx.isLt]
      rfl
    · rw [hact_get idx.val idx.isLt, Option.some.injEq] at hnext
      exact hnext ▸ hall _ (List.getElem_mem (hlen ▸ idx.isLt))
  · unfold CountingAuxPDA.acceptCount
    rw [CountingAuxPDA.branchCount_succ _ _ _ _ q hq]
    trans ∑ idx : Fin pairs.length, A.acceptCount fuel (pairs[idx.val]).2
    · refine Fintype.sum_equiv (finCongr hlen) _ _ fun idx => ?_
      rw [hact_get idx.val idx.isLt]
      rfl
    · rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i h₁ h₂ => by simp [A, CountingAuxPDA.acceptCount]

private theorem auxStep_apply_single {input : List Bool}
    {cfg next : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {act : AuxPDA.Action k Bool BitStackSym (State SI SP SF)}
    (hactions : (countingAuxPDA I P F C).actions cfg = [act])
    (happly : act.apply? cfg = some next) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step cfg c' ↔ c' = next) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel next →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1) cfg =
      (countingAuxPDA I P F C).acceptCount fuel next) := by
  have h := auxStep_apply_list I P F C (pairs := [(act, next)]) (by simp)
    (by simpa using hactions) (by simpa using happly)
  exact ⟨fun c' => by simpa using h.1 c', fun fuel hn => h.2.1 fuel (by simpa using hn),
    fun fuel => by simpa using h.2.2 fuel⟩

private theorem auxStep_apply_pair {input : List Bool}
    {cfg next0 next1 : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
    {act0 act1 : AuxPDA.Action k Bool BitStackSym (State SI SP SF)}
    (hactions : (countingAuxPDA I P F C).actions cfg = [act0, act1])
    (happly0 : act0.apply? cfg = some next0) (happly1 : act1.apply? cfg = some next1) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step cfg c' ↔ c' = next0 ∨ c' = next1) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel next0 →
      (countingAuxPDA I P F C).HaltsWithin fuel next1 →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1) cfg) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1) cfg =
      (countingAuxPDA I P F C).acceptCount fuel next0 +
      (countingAuxPDA I P F C).acceptCount fuel next1) := by
  have h := auxStep_apply_list I P F C (pairs := [(act0, next0), (act1, next1)]) (by simp)
    (by simpa using hactions) fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
  exact ⟨fun c' => by simpa using h.1 c',
    fun fuel h0 h1 => h.2.1 fuel fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption,
    fun fuel => by simpa [add_zero] using h.2.2 fuel⟩

private lemma apply?_routeAction_stay {input : List Bool} (q q' : Option (State SI SP SF))
    (ws : Fin k → List Bool) (out : List Bool) (stk : List BitStackSym) :
    (⟨routeAction q', .stay⟩ :
        AuxPDA.Action k Bool BitStackSym (State SI SP SF)).apply?
      ⟨wordsCfg input q ws out, stk⟩ =
      some ⟨wordsCfg input q' ws out, stk⟩ := by
  rw [AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some, apply_routeAction,
    withState_wordsCfg]

private def cfgAt {input : List Bool} (C : Fin k) (ws : Fin k → List Bool) (out : List Bool)
    (q : State SI SP SF) (pos : ℤ) : Cfg k Bool (State SI SP SF) input :=
  { wordsCfg input (some q) ws out with workTapePos := Function.update (fun _ => 0) C pos }

private lemma cfgAt_zero {input : List Bool} (C : Fin k) (ws : Fin k → List Bool) (out : List Bool)
    (q : State SI SP SF) :
    cfgAt C ws out q 0 = wordsCfg input (some q) ws out := by
  refine Cfg.ext rfl rfl rfl (funext fun j => ?_) rfl
  simp only [cfgAt, wordsCfg]
  by_cases hj : j = C <;> simp [hj]

private lemma cfgAt_workTapeSymbols_C {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : State SI SP SF) (n : ℕ) :
    (cfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q n).workTapeSymbols C =
      (ws C)[n]? := by
  simp [Cfg.workTapeSymbols, cfgAt, wordsCfg, tapeOfList]

private lemma cfgAt_workTapePos_mem {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q : State SI SP SF) {pos : ℤ} (hp : pos.natAbs ≤ 2) (i : Fin k) :
    (cfgAt (SI := SI) (SP := SP) (SF := SF) (input := input) C ws out q pos).workTapePos i ∈
      window 2 := by
  simp only [cfgAt, mem_window]
  by_cases hi : i = C <;> simp [hi, hp]

private lemma apply?_moveAction {input : List Bool} (C : Fin k) (ws : Fin k → List Bool)
    (out : List Bool) (q q' : State SI SP SF) (pos : ℤ) (mv : SignType)
    (op : AuxPDA.StackOp BitStackSym) (stk : List BitStackSym) :
    (moveAction C mv (some q') (safeStackOp op stk.head?)).apply?
      ⟨cfgAt (input := input) C ws out q pos, stk⟩ =
      some ⟨cfgAt (input := input) C ws out q' (pos + mv), applySafeStackOp op stk⟩ := by
  simp only [AuxPDA.Action.apply?, moveAction, apply?_safeStackOp, Option.map_some]
  refine congrArg some (AuxPDA.Cfg.ext ?_ rfl)
  refine Cfg.ext rfl rfl (funext fun j => ?_) (funext fun j => ?_)
    (by simp [Action.apply, cfgAt, wordsCfg])
  · simp only [Action.apply, cfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]
  · simp only [Action.apply, cfgAt, wordsCfg]
    by_cases hj : j = C <;> simp [hj]

private theorem move_single {input : List Bool} (ws : Fin k → List Bool) (out : List Bool)
    (q q' : State SI SP SF) (pos pos' : ℤ) (mv : SignType) (op : AuxPDA.StackOp BitStackSym)
    (stk : List BitStackSym) (hpos : pos + mv = pos')
    (hact : (countingAuxPDA I P F C).actions ⟨cfgAt (input := input) C ws out q pos, stk⟩ =
      [moveAction C mv (some q') (safeStackOp op stk.head?)]) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step ⟨cfgAt (input := input) C ws out q pos, stk⟩ c' ↔
      c' = ⟨cfgAt (input := input) C ws out q' pos', applySafeStackOp op stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel
        ⟨cfgAt (input := input) C ws out q' pos', applySafeStackOp op stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1)
        ⟨cfgAt (input := input) C ws out q pos, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1)
        ⟨cfgAt (input := input) C ws out q pos, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel
        ⟨cfgAt (input := input) C ws out q' pos', applySafeStackOp op stk⟩) :=
  auxStep_apply_single I P F C hact
    (hpos ▸ apply?_moveAction (input := input) C ws out q q' pos mv op stk)

/-- Deterministic 4-step scan of cells `1` and `2` of tape `C` from `.apply0` back to `.check`,
staying inside `window 2` and applying `decodeOpCells (ws C)[1]? (ws C)[2]?` to the stack. -/
private theorem applyOp_fourSteps {input : List Bool} (ws : Fin k → List Bool)
    (out : List Bool) (stk : List BitStackSym) :
    let op := decodeOpCells (ws C)[1]? (ws C)[2]?
    let cfg0 : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
      ⟨wordsCfg input (some .apply0) ws out, stk⟩
    let cfg4 : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
      ⟨wordsCfg input (some .check) ws out, applySafeStackOp op stk⟩
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel cfg4 →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 4) cfg0) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 4) cfg0 =
      (countingAuxPDA I P F C).acceptCount fuel cfg4) ∧
    (∀ (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input), p.head = cfg0 →
      (∀ (j : Fin (p.length + 1)), j.val ≤ 4 → ∀ i, (p j).tapes.workTapePos i ∈ window 2) ∧
      (∀ (h4 : 4 < p.length + 1), p ⟨4, h4⟩ = cfg4)) := by
  let c1 := (ws C)[1]?
  let op := decodeOpCells c1 (ws C)[2]?
  let stk' := applySafeStackOp op stk
  have h0 := move_single I P F C (input := input) ws out .apply0 .apply1 0 1 .pos .stay stk rfl rfl
  have h1 := move_single I P F C (input := input) ws out .apply1 (.apply2 c1) 1 2 .pos .stay stk
    rfl (by
      simp only [CountingAuxPDA.actions, countingAuxPDA]
      exact congrArg (fun x => [moveAction C .pos (some (.apply2 x)) .stay])
        (cfgAt_workTapeSymbols_C C ws out .apply1 1))
  have h2 := move_single I P F C (input := input) ws out (.apply2 c1) .applyBack 2 1 .neg op stk
    rfl (by
      simp only [CountingAuxPDA.actions, countingAuxPDA, AuxPDA.Cfg.topSym]
      exact congrArg (fun x => [moveAction C .neg (some .applyBack)
          (safeStackOp (decodeOpCells c1 x) stk.head?)])
        (cfgAt_workTapeSymbols_C C ws out (.apply2 c1) 2))
  have h3 := move_single I P F C (input := input) ws out .applyBack .check 1 0 .neg .stay stk'
    rfl rfl
  simp only [cfgAt_zero] at h0 h3
  simp only [applySafeStackOp] at h0 h1 h3
  refine ⟨fun fuel h => h0.2.1 _ (h1.2.1 _ (h2.2.1 _ (h3.2.1 _ h))),
    fun fuel => by rw [h0.2.2, h1.2.2, h2.2.2, h3.2.2], fun p hp0 => ?_⟩
  have stepEq {n : ℕ} {c c' : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
      (hs : ∀ x, (countingAuxPDA I P F C).toAuxPDA.Step c x ↔ x = c')
      (hn : n + 1 < p.length + 1) (hcur : p ⟨n, by omega⟩ = c) : p ⟨n + 1, hn⟩ = c' :=
    (hs _).mp (hcur ▸ p.step ⟨n, by omega⟩)
  have hp1 (h : 1 < p.length + 1) := stepEq h0.1 h hp0
  have hp2 (h : 2 < p.length + 1) := stepEq h1.1 h (hp1 (by omega))
  have hp3 (h : 3 < p.length + 1) := stepEq h2.1 h (hp2 (by omega))
  have hp4 (h : 4 < p.length + 1) := stepEq h3.1 h (hp3 (by omega))
  refine ⟨fun ⟨j, hlt⟩ hj i => ?_, hp4⟩
  match j, hlt, hj with
  | 0, hlt, _ =>
    rw [show p ⟨0, hlt⟩ = p.head from rfl, hp0]
    simp [wordsCfg, mem_window]
  | 1, hlt, _ =>
    rw [hp1 hlt]
    exact cfgAt_workTapePos_mem C ws out _ (by decide) i
  | 2, hlt, _ =>
    rw [hp2 hlt]
    exact cfgAt_workTapePos_mem C ws out _ (by decide) i
  | 3, hlt, _ =>
    rw [hp3 hlt]
    exact cfgAt_workTapePos_mem C ws out _ (by decide) i
  | 4, hlt, _ =>
    rw [hp4 hlt]
    simp [wordsCfg, mem_window]

/-- Helper running a deterministic `MultiTapeTM` prefix inside `countingAuxPDA` with constant stack
`stk`, propagating `HaltsWithin`, `acceptCount`, and exact `toAuxPDA.RunPath` prefix agreement. -/
private theorem run_det_routine {S : Type} {input : List Bool}
    (D : MultiTapeTM k Bool S) (φ : Option S → Option (State SI SP SF))
    (hstep_act : ∀ (c : Cfg k Bool S input) (_hlive : ¬c.Halted) (stk : List BitStackSym),
      ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState φ, stk⟩ = [act] ∧
        act.apply? ⟨c.mapState φ, stk⟩ = some ⟨(D.step c).mapState φ, stk⟩)
    (q : RelSeries (D.runningStepRel input)) (stk : List BitStackSym) :
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel ⟨q.last.mapState φ, stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin (q.length + fuel) ⟨q.head.mapState φ, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (q.length + fuel) ⟨q.head.mapState φ, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel ⟨q.last.mapState φ, stk⟩) ∧
    (∀ (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input),
      p.head = ⟨q.head.mapState φ, stk⟩ →
      ∀ n (hn : n < p.length + 1) (hq : n < q.length + 1),
        p ⟨n, hn⟩ = ⟨(q ⟨n, hq⟩).mapState φ, stk⟩) := by
  have hsingle (c : Cfg k Bool S input) (hlive : ¬c.Halted) :=
    let ⟨act, ha, happ⟩ := hstep_act c hlive stk
    auxStep_apply_single I P F C ha happ
  refine ⟨?_, ?_, ?_⟩
  · intro fuel hlast
    induction q using RelSeries.inductionOn with
    | singleton c => simpa using hlast
    | cons q c hrel ih =>
      have hdet := MultiTapeTM.step_iff.mp hrel.2
      rw [RelSeries.cons_length, RelSeries.head_cons, Nat.add_right_comm]
      exact (hsingle c hrel.1).2.1 _ (by simpa only [hdet] using ih (by simpa using hlast))
  · intro fuel
    induction q using RelSeries.inductionOn with
    | singleton c => simp
    | cons q c hrel ih =>
      have hdet := MultiTapeTM.step_iff.mp hrel.2
      rw [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons, Nat.add_right_comm]
      rw [(hsingle c hrel.1).2.2 _]
      simpa only [hdet] using ih
  · intro p hhead n hn hq
    induction n with
    | zero => exact hhead
    | succ n ih =>
      have hrel := q.step ⟨n, by omega⟩
      have hdet : D.step (q ⟨n, by omega⟩) = q ⟨n + 1, hq⟩ := MultiTapeTM.step_iff.mp hrel.2
      have hstep : (countingAuxPDA I P F C).toAuxPDA.Step
          (p ⟨n, by omega⟩) (p ⟨n + 1, hn⟩) := p.step ⟨n, by omega⟩
      rw [ih (by omega) (by omega)] at hstep
      have hres := ((hsingle _ hrel.1).1 _).mp hstep
      exact hres.trans (congrArg (fun x : Cfg k Bool S input =>
        (⟨x.mapState φ, stk⟩ : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input)) hdet)

private theorem relabel_step_act {S : Type} {input : List Bool}
    (D : MultiTapeTM k Bool S) (φ : Option S → Option (State SI SP SF))
    (c : Cfg k Bool S input) (hlive : ¬c.Halted) (stk : List BitStackSym)
    (hact : ∀ q : S, c.state = some q →
      (countingAuxPDA I P F C).actions ⟨c.mapState φ, stk⟩ =
        [⟨relabelAction φ (D.tr q c.inputSymbol c.workTapeSymbols), .stay⟩]) :
    ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState φ, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState φ, stk⟩ = some ⟨(D.step c).mapState φ, stk⟩ := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  refine ⟨_, hact q hq, ?_⟩
  rw [AuxPDA.Action.apply?, AuxPDA.StackOp.apply?_stay, Option.map_some,
    MultiTapeTM.step_of_state hq]
  rfl

private theorem init_step_act {input : List Bool} (c : Cfg k Bool SI input) (hlive : ¬c.Halted)
    (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState initState, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState initState, stk⟩ = some ⟨(I.step c).mapState initState, stk⟩ :=
  relabel_step_act I P F C I initState c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, initState, hq,
      Option.elim_some]
    rfl

private theorem pass_step_act {input : List Bool} (top : Option BitStackSym) (b : Bool)
    (c : Cfg k Bool (SP top b) input) (hlive : ¬c.Halted) (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState (passState top b), stk⟩ = [act] ∧
      act.apply? ⟨c.mapState (passState top b), stk⟩ =
        some ⟨((P top b).step c).mapState (passState top b), stk⟩ :=
  relabel_step_act I P F C (P top b) (passState top b) c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, passState, hq,
      Option.elim_some]
    rfl

private theorem finish_step_act {input : List Bool} (c : Cfg k Bool SF input) (hlive : ¬c.Halted)
    (stk : List BitStackSym) :
    ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState finishState, stk⟩ = [act] ∧
      act.apply? ⟨c.mapState finishState, stk⟩ = some ⟨(F.step c).mapState finishState, stk⟩ :=
  relabel_step_act I P F C F finishState c hlive stk fun q hq => by
    simp only [CountingAuxPDA.actions, countingAuxPDA, Cfg.mapState, finishState, hq,
      Option.map_some]
    rfl

private theorem check_actions_none {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = none) (stk : List BitStackSym) :
    (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.finish F.q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero, hC]

private theorem check_actions_false {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = some false) (stk : List BitStackSym) :
    (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero,
    AuxPDA.Cfg.topSym, hC]

private theorem check_actions_true {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = some true) (stk : List BitStackSym) :
    (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩,
       ⟨routeAction (some (.pass stk.head? true (P stk.head? true).q₀)), .stay⟩] := by
  simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols, tapeOfList_zero,
    AuxPDA.Cfg.topSym, hC]

/-- Every work-tape position along an `AuxPDA.RunPath` lies in `window s`. -/
private def AuxInWindow {input : List Bool}
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input) (s : ℕ) : Prop :=
  ∀ c ∈ p, ∀ i : Fin k, c.tapes.workTapePos i ∈ window s

private theorem auxSpace_le_of_inWindow {input : List Bool}
    {p : (countingAuxPDA I P F C).toAuxPDA.RunPath input} {s : ℕ}
    (h : AuxInWindow I P F C p s) : p.space ≤ k * (2 * s + 1) := by
  unfold AuxPDA.RunPath.space AuxPDA.RunPath.spaceUsedByTape
  calc ∑ i : Fin k, (p.visitedByTapeHead i).card
      ≤ ∑ _ : Fin k, (window s).card := Finset.sum_le_sum fun i _ =>
        Finset.card_le_card fun z hz => by
          obtain ⟨c, hc, rfl⟩ := (AuxPDA.RunPath.mem_visitedByTapeHead p).mp hz
          exact h c hc i
    _ = k * (2 * s + 1) := by
        simp [window, Int.card_Icc]
        omega

private theorem auxInWindow_of_drop {input : List Bool}
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input) (cut : Fin (p.length + 1)) {s : ℕ}
    (hpre : ∀ j : Fin (p.length + 1), j.val < cut.val →
      ∀ i, (p j).tapes.workTapePos i ∈ window s)
    (htail : AuxInWindow I P F C (p.drop cut) s) :
    AuxInWindow I P F C p s := by
  rintro _ ⟨j, rfl⟩ i
  by_cases hj : j.val < cut.val
  · exact hpre j hj i
  · have hidx : j.val - cut.val < (p.drop cut).length + 1 := by
      simp only [RelSeries.drop_length]
      omega
    simpa [RelSeries.drop, Nat.sub_add_cancel (Nat.not_lt.mp hj)] using
      htail _ ⟨⟨j.val - cut.val, hidx⟩, rfl⟩ i

private theorem finish_inWindow {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    {stk : List BitStackSym} {t s : ℕ}
    (hF : TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s)
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input)
    (hhead : p.head = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩) :
    AuxInWindow I P F C p s := by
  obtain ⟨ws', e, _, q₀, hqhead, hqlast, _, hspace⟩ := hF input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C F finishState (finish_step_act I P F C) q stk).2.2
  have hpHead : p.head = ⟨q.head.mapState finishState, stk⟩ :=
    hhead.trans (by simp [hhead', hqhead, mapState_wordsCfg, finishState])
  rintro _ ⟨n, rfl⟩ i
  by_cases hn : n.val ≤ q.length
  · rw [hrun p hpHead n n.isLt (by omega)]
    exact hwin _ (hmem _ ⟨_, rfl⟩) i
  · have hq : q.length < p.length + 1 := by omega
    have hfinal : p ⟨q.length, hq⟩ = ⟨wordsCfg input none ws' (out ++ e), stk⟩ := by
      have h := hrun p hpHead q.length hq (Nat.lt_succ_self _)
      have hql : q ⟨q.length, Nat.lt_succ_self _⟩ = q.last := rfl
      rw [hql, hlast', hqlast] at h
      simpa [mapState_wordsCfg, finishState] using h
    have hhalt : (p ⟨q.length, hq⟩).Halted := by rw [hfinal]; rfl
    have heq : p n = p ⟨q.length, hq⟩ :=
      AuxPDA.RunPath.last_eq_of_halted (p.take n) ⟨q.length, by simp; omega⟩
        (show ((p.take n) ⟨q.length, by simp; omega⟩).Halted from hhalt)
    simp [heq, hfinal, mem_window]

/-- Along a single live `.pass` + 4-step `.applyOp` round from `.check`, any `RunPath` prefix
either remains within `window s` throughout, or reaches `.check` again at a strictly positive cut
with `Inv` preserved and every earlier configuration within `window s`. -/
private theorem check_pass_inWindow {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s tP : ℕ} (hs2 : 2 ≤ s)
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input)
    {ws : Fin k → List Bool} {out : List Bool} {stk : List BitStackSym} {b : Bool}
    (hone : 1 < p.length + 1)
    (hhead : p.head = ⟨wordsCfg input (some .check) ws out, stk⟩)
    (hb : p ⟨1, hone⟩ =
      ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) ws out, stk⟩)
    (htP : TransformsTapes (P stk.head? b) (fun inp w => inp = input ∧ w = ws)
      (fun _ _ w' _ => Inv w' (applySafeStackOp (decodeOpCells (w' C)[1]? (w' C)[2]?) stk)) tP s) :
    AuxInWindow I P F C p s ∨
      ∃ (cut : Fin (p.length + 1)) (ws' : Fin k → List Bool) (out' : List Bool)
        (stk' : List BitStackSym),
        0 < cut.val ∧
        (∀ j : Fin (p.length + 1), j < cut → ∀ i, (p j).tapes.workTapePos i ∈ window s) ∧
        Inv ws' stk' ∧
        (p.drop cut).head = ⟨wordsCfg input (some .check) ws' out', stk'⟩ := by
  let p₁ := p.drop ⟨1, hone⟩
  obtain ⟨ws', e, hInv', q₀, hqhead, hqlast, _, hspace⟩ := htP input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C (P stk.head? b) (passState stk.head? b)
    (pass_step_act I P F C stk.head? b) q stk).2.2
  have hp1Head : p₁.head = ⟨q.head.mapState (passState stk.head? b), stk⟩ := by
    rw [show p₁.head = p ⟨1, hone⟩ from rfl, hb, hhead', hqhead, mapState_wordsCfg]
    rfl
  have hstep (j : ℕ) (hj : j + 1 < p.length + 1) (hj' : j < q.length + 1) :
      p ⟨j + 1, hj⟩ = ⟨(q ⟨j, hj'⟩).mapState (passState stk.head? b), stk⟩ := by
    have hpj : p ⟨j + 1, hj⟩ = p₁ ⟨j, by simp only [p₁, RelSeries.drop_length]; omega⟩ :=
      congrArg p (Fin.ext (by dsimp [p₁, RelSeries.drop]))
    exact hpj.trans (hrun p₁ hp1Head j (by simp only [p₁, RelSeries.drop_length]; omega) hj')
  have hbefore (j : ℕ) (hj : j < p.length + 1) (hj' : j ≤ q.length + 1) :
      ∀ i, (p ⟨j, hj⟩).tapes.workTapePos i ∈ window s := by
    cases j with
    | zero =>
      intro i
      rw [show p ⟨0, hj⟩ = p.head from rfl, hhead]
      simp [wordsCfg, mem_window]
    | succ j =>
      intro i
      rw [hstep j hj (Nat.lt_of_succ_le hj')]
      exact hwin _ (hmem _ ⟨_, rfl⟩) i
  by_cases hshort : p.length ≤ q.length + 1
  · exact Or.inl fun _ ⟨j, hj⟩ i => hj ▸ hbefore j j.isLt (by omega) i
  let p₂ := p.drop ⟨q.length + 1, by omega⟩
  have hp2Head : p₂.head = ⟨wordsCfg input (some .apply0) ws' (out ++ e), stk⟩ := by
    rw [show p₂.head = p ⟨q.length + 1, by omega⟩ from
        congrArg p (Fin.ext (by simp [p₂, RelSeries.drop])),
      hstep q.length (by omega) (Nat.lt_succ_self _),
      show q ⟨q.length, Nat.lt_succ_self _⟩ = q.last from rfl, hlast', hqlast, mapState_wordsCfg]
    rfl
  obtain ⟨h4win, h4end⟩ := (applyOp_fourSteps I P F C ws' (out ++ e) stk).2.2 p₂ hp2Head
  have hpre5 (j : ℕ) (hj : j < p.length + 1) (hhi : j ≤ q.length + 5) (i : Fin k) :
      (p ⟨j, hj⟩).tapes.workTapePos i ∈ window s := by
    by_cases hle : j ≤ q.length + 1
    · exact hbefore j hj hle i
    · have hlt2 : j - (q.length + 1) < p₂.length + 1 := by
        simp only [p₂, RelSeries.drop_length]
        omega
      rw [show p ⟨j, hj⟩ = p₂ ⟨j - (q.length + 1), hlt2⟩ from
        congrArg p (Fin.ext (by dsimp [p₂, RelSeries.drop]; omega))]
      exact mem_window.mpr ((mem_window.mp (h4win ⟨j - (q.length + 1), hlt2⟩
        (by dsimp only; omega) i)).trans hs2)
  by_cases hshort2 : p.length ≤ q.length + 4
  · exact Or.inl fun _ ⟨j, hj⟩ i => hj ▸ hpre5 j.val j.isLt (by omega) i
  have h4lt : 4 < p₂.length + 1 := by
    simp only [p₂, RelSeries.drop_length]
    omega
  exact Or.inr ⟨⟨q.length + 5, by omega⟩, ws', out ++ e,
    applySafeStackOp (decodeOpCells (ws' C)[1]? (ws' C)[2]?) stk, Nat.succ_pos _,
    fun j hj i => hpre5 j.val j.isLt (Nat.le_of_lt hj) i, hInv',
    (congrArg p (Fin.ext (by
      simp only [Nat.zero_mod]
      omega))).trans (h4end h4lt)⟩

/-- **Common window for every `countingAuxPDA` prefix from `.check`**, independent of stack height
or step count. -/
private theorem check_inWindow {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s : ℕ} (hs2 : 2 ≤ s)
    (hP : ∀ top b ws stk, Inv ws stk → top = stk.head? →
      (((ws C).head? = some false ∧ b = false) ∨ (ws C).head? = some true) →
      ∃ t, TransformsTapes (P top b) (fun inp w => inp = input ∧ w = ws)
        (fun _ _ w' _ => Inv w' (applySafeStackOp (decodeOpCells (w' C)[1]? (w' C)[2]?) stk)) t s)
    (hF : ∀ ws stk, Inv ws stk →
      ∃ t, TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s)
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input)
    {ws : Fin k → List Bool} {out : List Bool} {stk : List BitStackSym}
    (hInv : Inv ws stk) (hhead : p.head = ⟨wordsCfg input (some .check) ws out, stk⟩) :
    AuxInWindow I P F C p s := by
  generalize hlen : p.length = n
  induction n using Nat.strong_induction_on generalizing p ws out stk with
  | ind n ih =>
    have hheadWin (i : Fin k) : (p 0).tapes.workTapePos i ∈ window s := by
      rw [show p 0 = p.head from rfl, hhead]
      simp [wordsCfg, mem_window]
    by_cases hzero : p.length = 0
    · rintro _ ⟨j, rfl⟩ i
      obtain rfl : j = 0 := by omega
      exact hheadWin i
    have hone : 1 < p.length + 1 := by omega
    have hfirst : (countingAuxPDA I P F C).toAuxPDA.Step p.head (p ⟨1, hone⟩) :=
      p.step ⟨0, by omega⟩
    cases hC : (ws C).head? with
    | none =>
      have hact := check_actions_none I P F C (input := input) (out := out) hC stk
      have h1 : p ⟨1, hone⟩ = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩ :=
        ((auxStep_apply_single I P F C hact
          (apply?_routeAction_stay (some .check) (some (.finish F.q₀)) ws out stk)).1 _).mp
          (hhead ▸ hfirst)
      obtain ⟨tF, htF⟩ := hF ws stk hInv
      exact auxInWindow_of_drop I P F C p ⟨1, hone⟩
        (fun j hj i => (Fin.ext (Nat.lt_one_iff.mp hj) : j = 0).symm ▸ hheadWin i)
        (finish_inWindow I P F C htF (p.drop ⟨1, hone⟩) (by simpa using h1))
    | some br =>
      have hb : ∃ b : Bool,
          (((ws C).head? = some false ∧ b = false) ∨ (ws C).head? = some true) ∧
          p ⟨1, hone⟩ =
            ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) ws out, stk⟩ := by
        cases br with
        | false =>
          have hact := check_actions_false I P F C (input := input) (out := out) hC stk
          exact ⟨false, Or.inl ⟨hC, rfl⟩,
            ((auxStep_apply_single I P F C hact
              (apply?_routeAction_stay (some .check)
                (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)).1 _).mp
              (hhead ▸ hfirst)⟩
        | true =>
          have hactT := check_actions_true I P F C (input := input) (out := out) hC stk
          have hpair := (auxStep_apply_pair I P F C hactT
            (apply?_routeAction_stay (some .check)
              (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)
            (apply?_routeAction_stay (some .check)
              (some (.pass stk.head? true (P stk.head? true).q₀)) ws out stk)).1
          rcases (hpair _).mp (hhead ▸ hfirst) with h0 | h1
          · exact ⟨false, Or.inr hC, h0⟩
          · exact ⟨true, Or.inr hC, h1⟩
      obtain ⟨b, hbrC, hb⟩ := hb
      obtain ⟨tP, htP⟩ := hP stk.head? b ws stk hInv rfl hbrC
      rcases check_pass_inWindow I P F C Inv hs2 p hone hhead hb htP with
        hwin | ⟨cut, ws', out', stk', hpos, hpre, hInv', hdrop⟩
      · exact hwin
      · have hlt : (p.drop cut).length < n := by
          rw [RelSeries.drop_length, ← hlen]
          exact Nat.sub_lt (Nat.pos_of_ne_zero hzero) hpos
        exact auxInWindow_of_drop I P F C p cut hpre (ih _ hlt (p.drop cut) hInv' hdrop rfl)

private lemma initCfg_eq {input : List Bool} :
    (countingAuxPDA I P F C).toAuxPDA.initCfg input =
      ⟨wordsCfg input (initState (some I.q₀)) (fun _ => []) [], []⟩ := by
  simp [CountingAuxPDA.toAuxPDA, countingAuxPDA, AuxPDA.initCfg, AuxPDA.Cfg.init,
    initState, wordsCfg]

/-- Complete space bound for `countingAuxPDA` starting from `initCfg`. -/
private theorem runsInSpace_of_transforms {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s tI : ℕ} (hs2 : 2 ≤ s)
    (hI : TransformsTapes I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' _ => Inv ws' []) tI s)
    (hP : ∀ top b ws stk, Inv ws stk → top = stk.head? →
      (((ws C).head? = some false ∧ b = false) ∨ (ws C).head? = some true) →
      ∃ t, TransformsTapes (P top b) (fun inp w => inp = input ∧ w = ws)
        (fun _ _ w' _ => Inv w' (applySafeStackOp (decodeOpCells (w' C)[1]? (w' C)[2]?) stk)) t s)
    (hF : ∀ ws stk, Inv ws stk →
      ∃ t, TransformsTapes F (fun inp w => inp = input ∧ w = ws) (fun _ _ _ _ => True) t s) :
    (countingAuxPDA I P F C).toAuxPDA.RunsInSpace input (k * (2 * s + 1)) := by
  intro p
  obtain ⟨ws, e, hInv, q₀, hqhead, hqlast, _, hspace⟩ := hI input (fun _ => []) [] ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (by rw [hqlast]; rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  have hrun := (run_det_routine I P F C I initState (init_step_act I P F C) q []).2.2
  have hmap : p.head = ⟨q.head.mapState initState, []⟩ := by
    rw [p.head_eq, initCfg_eq, hhead', hqhead, mapState_wordsCfg]
  have hpre (j : Fin (p.length + 1)) (hj : j.val ≤ q.length) :
      ∀ i, (p.toRunPath j).tapes.workTapePos i ∈ window s := fun i => by
    rw [hrun p.toRunPath hmap j j.isLt (by omega)]
    exact hwin _ (hmem _ ⟨_, rfl⟩) i
  refine auxSpace_le_of_inWindow I P F C ?_
  by_cases hq : q.length < p.length + 1
  · let cut : Fin (p.length + 1) := ⟨q.length, hq⟩
    have hcfg : p.toRunPath cut = ⟨wordsCfg input (some .check) ws e, []⟩ := by
      have h := hrun p.toRunPath hmap q.length hq (Nat.lt_succ_self _)
      have hql : q ⟨q.length, Nat.lt_succ_self _⟩ = q.last := rfl
      rw [hql, hlast', hqlast] at h
      simpa [cut, mapState_wordsCfg, initState] using h
    exact auxInWindow_of_drop I P F C p.toRunPath cut (fun j hj => hpre j hj.le)
      (check_inWindow I P F C Inv hs2 hP hF (p.toRunPath.drop cut) hInv
        (by simpa [cut] using hcfg))
  · rintro _ ⟨j, rfl⟩
    exact hpre j (by omega)

/-- Propagate `HaltsWithin` and `acceptCount` across a deterministic `MultiTapeTM` subroutine
running between `wordsCfg` boundary configurations in `≤ T` steps. -/
private theorem run_det_wordsCfg {S : Type} {input : List Bool}
    (D : MultiTapeTM k Bool S) (φ : Option S → Option (State SI SP SF))
    (hstep_act : ∀ (c : Cfg k Bool S input) (_hlive : ¬c.Halted) (stk : List BitStackSym),
      ∃ act, (countingAuxPDA I P F C).actions ⟨c.mapState φ, stk⟩ = [act] ∧
        act.apply? ⟨c.mapState φ, stk⟩ = some ⟨(D.step c).mapState φ, stk⟩)
    {ws ws' : Fin k → List Bool} {out out' : List Bool}
    {q : RelSeries (D.runningStepRel input)} {T : ℕ}
    (hqhead : q.head = wordsCfg input (some D.q₀) ws out)
    (hqlast : q.last = wordsCfg input none ws' out') (hqlen : q.length ≤ T)
    (stk : List BitStackSym) {fuel : ℕ}
    (hlast : (countingAuxPDA I P F C).HaltsWithin fuel ⟨wordsCfg input (φ none) ws' out', stk⟩) :
    (countingAuxPDA I P F C).HaltsWithin (T + fuel)
      ⟨wordsCfg input (φ (some D.q₀)) ws out, stk⟩ ∧
    (countingAuxPDA I P F C).acceptCount (T + fuel)
      ⟨wordsCfg input (φ (some D.q₀)) ws out, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel ⟨wordsCfg input (φ none) ws' out', stk⟩ := by
  have hdet := run_det_routine I P F C D φ hstep_act q stk
  have hHeadEq : (⟨q.head.mapState φ, stk⟩ :
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
      ⟨wordsCfg input (φ (some D.q₀)) ws out, stk⟩ := by
    rw [hqhead, mapState_wordsCfg]
  have hLastEq : (⟨q.last.mapState φ, stk⟩ :
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
      ⟨wordsCfg input (φ none) ws' out', stk⟩ := by
    rw [hqlast, mapState_wordsCfg]
  have hHalt := hHeadEq ▸ hdet.1 fuel (hLastEq ▸ hlast)
  have hle : q.length + fuel ≤ T + fuel := Nat.add_le_add_right hqlen fuel
  refine ⟨hHalt.mono hle, ?_⟩
  rw [CountingAuxPDA.acceptCount, hHalt.branchCount_eq hle, ← CountingAuxPDA.acceptCount,
    ← hHeadEq, hdet.2.1 fuel, hLastEq]

/-- Exact `HaltsWithin` and `acceptCount` simulation from `.check`, by structural induction on
`M.HaltsIn`. Physical stack `stkP` matches `stk` whenever `s` is live. -/
private theorem check_haltsWithin_and_acceptCount {σ : Type*} (M : CountingStackMachine σ)
    {input : List Bool} (start : σ) (boundary : σ → Fin k → List Bool)
    (hC_eq : ∀ s, boundary s C = stackFlagWord (M.halted s) (M.branches s) (M.stackOp s))
    {T_pass T_fin : ℕ}
    (hP_run : ∀ s stk b, M.Reachable input start s stk → M.halted s = false →
      (M.branches s = false ∧ b = false ∨ M.branches s = true) →
      ∃ q : RelSeries ((P stk.head? b).runningStepRel input),
        q.head = wordsCfg input (some (P stk.head? b).q₀) (boundary s) [] ∧
        q.last = wordsCfg input none (boundary (M.stepState input s stk b)) [] ∧
        q.length ≤ T_pass)
    (hF_run : ∀ s stk, M.Reachable input start s stk → M.halted s = true →
      ∃ q : RelSeries (F.runningStepRel input),
        q.head = wordsCfg input (some F.q₀) (boundary s) [] ∧
        ∃ ws', q.last = wordsCfg input none ws' [M.accept s] ∧
        q.length ≤ T_fin) :
    ∀ {t s stk stkP}, M.Reachable input start s stk → M.HaltsIn input t s stk →
      (M.halted s = false → stkP = stk) →
      let cfg : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
        ⟨wordsCfg input (some .check) (boundary s) [], stkP⟩
      (countingAuxPDA I P F C).HaltsWithin (t * (T_pass + 5) + (T_fin + 1)) cfg ∧
      (countingAuxPDA I P F C).acceptCount (t * (T_pass + 5) + (T_fin + 1)) cfg =
        M.countAccept input t s stk := by
  let A := countingAuxPDA I P F C
  have hpass_step (s : σ) (stk : List BitStackSym) (b : Bool)
      (hreach : M.Reachable input start s stk) (hlive : M.halted s = false)
      (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true)
      {fuel : ℕ}
      (hhalt' : A.HaltsWithin fuel
        ⟨wordsCfg input (some .check) (boundary (M.stepState input s stk b)) [],
          applySafeStackOp
            (if M.halted (M.stepState input s stk b) then .stay
             else M.stackOp (M.stepState input s stk b)) stk⟩) :
      A.HaltsWithin (T_pass + 4 + fuel)
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ ∧
      A.acceptCount (T_pass + 4 + fuel)
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩ =
        A.acceptCount fuel
          ⟨wordsCfg input (some .check) (boundary (M.stepState input s stk b)) [],
            applySafeStackOp
              (if M.halted (M.stepState input s stk b) then .stay
               else M.stackOp (M.stepState input s stk b)) stk⟩ := by
    let s' := M.stepState input s stk b
    obtain ⟨q, hqhead, hqlast, hqlen⟩ := hP_run s stk b hreach hlive hbr
    have h4 := applyOp_fourSteps I P F C (input := input) (boundary s') [] stk
    rw [hC_eq s', decodeOpCells_stackFlagWord] at h4
    have hrun := run_det_wordsCfg I P F C (P stk.head? b) (passState stk.head? b)
      (pass_step_act I P F C stk.head? b) hqhead hqlast hqlen stk (h4.1 fuel hhalt')
    rw [show T_pass + (fuel + 4) = T_pass + 4 + fuel by omega] at hrun
    exact ⟨hrun.1, hrun.2.trans (h4.2.1 fuel)⟩
  intro t s stk stkP hreach hH hstk
  induction hH generalizing stkP with
  | @halt t s stk hh =>
    dsimp only
    obtain ⟨q, hqhead, ws', hqlast, hqlen⟩ := hF_run s stk hreach hh
    have hfin := run_det_wordsCfg I P F C F finishState (finish_step_act I P F C)
      hqhead hqlast hqlen stkP (CountingAuxPDA.HaltsWithin.halt (fuel := 0) rfl)
    simp only [finishState, Option.map_some, Option.map_none, add_zero] at hfin
    have hact := check_actions_none I P F C (input := input) (ws := boundary s) (out := [])
      (by simp [hC_eq s, stackFlagWord, hh]) stkP
    have happ := auxStep_apply_single I P F C hact
      (apply?_routeAction_stay (some .check) (some (.finish F.q₀)) (boundary s) [] stkP)
    have hHaltSmall := happ.2.1 _ hfin.1
    have hle : T_fin + 1 ≤ t * (T_pass + 5) + (T_fin + 1) := by omega
    refine ⟨hHaltSmall.mono hle, ?_⟩
    rw [CountingAuxPDA.acceptCount, hHaltSmall.branchCount_eq hle, ← CountingAuxPDA.acceptCount,
      happ.2.2 _, hfin.2]
    unfold CountingAuxPDA.acceptCount CountingAuxPDA.branchCount CountingStackMachine.countAccept
    rw [A.branches_of_halted rfl, Finset.card_filter, Finset.sum_singleton,
      CountingAuxPDA.runBranch_nil]
    cases M.accept s <;> simp [wordsCfg, hh]
  | @det t s stk hlive hdet_br hnext ih =>
    have hstkEq : stkP = stk := hstk hlive
    subst stkP
    dsimp only at ih ⊢
    obtain ⟨ihHalt, ihCnt⟩ := ih
      (stkP := applySafeStackOp (if M.halted (M.stepState input s stk false) then .stay
        else M.stackOp (M.stepState input s stk false)) stk)
      (CountingStackMachine.Reachable.det hreach hlive hdet_br) (fun h => by simp [h])
    obtain ⟨hP_halt, hP_cnt⟩ := hpass_step s stk false hreach hlive (Or.inl ⟨hdet_br, rfl⟩) ihHalt
    have happ := auxStep_apply_single I P F C
      (check_actions_false I P F C (input := input) (ws := boundary s) (out := [])
        (by simp [hC_eq s, stackFlagWord, hlive, hdet_br]) stk)
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? false (P stk.head? false).q₀)) (boundary s) [] stk)
    rw [show (t + 1) * (T_pass + 5) + (T_fin + 1) =
        (T_pass + 4 + (t * (T_pass + 5) + (T_fin + 1))) + 1 by ring]
    refine ⟨happ.2.1 _ hP_halt, ?_⟩
    rw [happ.2.2 _, hP_cnt, ihCnt]
    simp [CountingStackMachine.countAccept, hlive, hdet_br]
  | @branch t s stk hlive hbr hnext ih =>
    have hstkEq : stkP = stk := hstk hlive
    subst stkP
    dsimp only at ih ⊢
    have hih (b : Bool) := ih b
      (stkP := applySafeStackOp (if M.halted (M.stepState input s stk b) then .stay
        else M.stackOp (M.stepState input s stk b)) stk)
      (CountingStackMachine.Reachable.branch hreach hlive hbr b) (fun h => by simp [h])
    obtain ⟨hP0_halt, hP0_cnt⟩ := hpass_step s stk false hreach hlive (Or.inr hbr) (hih false).1
    obtain ⟨hP1_halt, hP1_cnt⟩ := hpass_step s stk true hreach hlive (Or.inr hbr) (hih true).1
    have hpair := auxStep_apply_pair I P F C
      (check_actions_true I P F C (input := input) (ws := boundary s) (out := [])
        (by simp [hC_eq s, stackFlagWord, hlive, hbr]) stk)
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? false (P stk.head? false).q₀)) (boundary s) [] stk)
      (apply?_routeAction_stay (some .check)
        (some (.pass stk.head? true (P stk.head? true).q₀)) (boundary s) [] stk)
    rw [show (t + 1) * (T_pass + 5) + (T_fin + 1) =
        (T_pass + 4 + (t * (T_pass + 5) + (T_fin + 1))) + 1 by ring]
    refine ⟨hpair.2.1 _ hP0_halt hP1_halt, ?_⟩
    rw [hpair.2.2 _, hP0_cnt, hP1_cnt, (hih false).2, (hih true).2]
    simp [CountingStackMachine.countAccept, hlive, hbr]

end StackNative

/-! ### Compilation via `Turing.QueryMachine.PushdownPassCompiler` -/

section Compiler

/-- Fixed-`(top, b)` `QueryMachine` view of a `CountingStackMachine`. -/
private def toQueryMachine {σ : Type*} (M : CountingStackMachine σ)
    (top : Option BitStackSym) (b : Bool) : QueryMachine σ where
  init := M.init
  query := M.query
  next p := M.next (p.1, ⟨p.2, top, b⟩)
  emit _ := []
  halted := M.halted
  finish s := [M.accept s]

private theorem reachable_step_of_live {σ : Type*} {M : CountingStackMachine σ}
    {input : List Bool} {start s : σ} {stk : List BitStackSym} {b : Bool}
    (hreach : M.Reachable input start s stk) (hlive : M.halted s = false)
    (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) :
    M.Reachable input start (M.stepState input s stk b)
      (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk) := by
  rcases hbr with ⟨hdet, rfl⟩ | hbrt
  · exact .det hreach hlive hdet
  · exact .branch hreach hlive hbrt b

/-- **End-to-end native compilation of a logarithmic-space, polynomial-time
`CountingStackMachine` to a native `CountingAuxPDA`.** -/
public theorem CountingStackMachine.exists_countingAuxPDA_logSpace {α σ : Type}
    {enc : α ↪ List Bool} {encS : σ ↪ List Bool}
    (M : CountingStackMachine σ)
    (hquery : ComputableInSpaceWithOutput M.query encS encNat fun s => (encS s).length)
    (hhalted : ComputableInSpaceWithOutput M.halted encS encBool fun s => (encS s).length)
    (haccept : ComputableInSpaceWithOutput M.accept encS encBool fun s => (encS s).length)
    (hbranches : ComputableInSpaceWithOutput M.branches encS encBool fun s => (encS s).length)
    (hstackOp : ComputableInSpaceWithOutput M.stackOp encS encStackOp fun s => (encS s).length)
    (hnext : ComputableInSpaceWithOutput M.next (encProd encS encStepEnv) encS
      fun p => (encProd encS encStepEnv p).length)
    (start : α → σ)
    (hstart : ComputableInSpaceWithOutput start enc encS fun a => Nat.log2 (enc a).length + 1)
    (hsize : ∃ c, ∀ a s stk, M.Reachable (enc a) (start a) s stk →
      (encS s).length ≤ c * (Nat.log2 (enc a).length + 1))
    (time : α → ℕ)
    (hpoly : PolyBounded (fun a => (enc a).length) time)
    (hhalt : ∀ a, M.HaltsIn (enc a) (time a) (start a) []) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State)
      (A : CountingAuxPDA k Bool BitStackSym State) (c : ℕ) (tNat : α → ℕ),
      PolyBounded (fun a => (enc a).length) tNat ∧
      A.CountsInTimeAndSpace enc
        (fun a => M.countAccept (enc a) (time a) (start a) [])
        (fun a => c * (Nat.log2 (enc a).length + 1)) tNat := by
  classical
  obtain ⟨cS, hS⟩ := hsize
  let S : α → ℕ := fun a => Nat.log2 (enc a).length + 1
  let spec : QueryMachine.PassMachineSpec (Option BitStackSym × Bool) enc encS start S := {
    qm₀ := toQueryMachine M none false
    qm := fun p => toQueryMachine M p.1 p.2
    nextState := fun a s p => M.next (s, ⟨(enc a)[M.query s]?, p.1, p.2⟩)
    flagWord := fun s => StackNative.stackFlagWord (M.halted s) (M.branches s) (M.stackOp s)
    acc := M.accept
    flagBound := 3
    hflagBound := by decide
    hflag_len := fun s => StackNative.length_stackFlagWord_le _ _ _
    hqm₀_finish := fun _ => rfl
    hend := fun a s p hlive => by
      rw [QueryMachine.Simulation.streamState_passNext_length]
      simp [QueryMachine.Simulation.passEnd, QueryMachine.read, toQueryMachine,
        show M.halted s = false from hlive]
    hpassNext := QueryMachine.Simulation.passNext_inSpace (M' := toQueryMachine M none false) hquery
    hpassEnd := fun p =>
      QueryMachine.Simulation.passEnd_inSpace (M' := toQueryMachine M p.1 p.2)
        (by space [toQueryMachine]) hhalted
    hflag := ComputableInSpaceWithOutput.budget_finite (encC := encBits)
      (fun ⟨h, b, op⟩ => StackNative.stackFlagWord h b op)
      (show ComputableInSpaceWithOutput
        (fun p : PassState σ => (M.halted p.state, M.branches p.state, M.stackOp p.state))
        (encPass encS) (encProd encBool (encProd encBool encStackOp))
        fun p => (encPass encS p).length by space)
    hpassFinish := QueryMachine.Simulation.passFinish_inSpace (M' := toQueryMachine M none false)
      (haccept.of_enc_eq fun _ => rfl)
    hstart }
  obtain ⟨C⟩ := QueryMachine.compile_pushdownPassTMs spec (fun _ => le_rfl) cS
  let : Finite C.SI := C.finiteI
  let : ∀ top b, Finite (C.SP (top, b)) := fun top b => C.finiteP (top, b)
  let : Finite C.SF := C.finiteF
  let _ : Fintype C.SI := Fintype.ofFinite C.SI
  let _ : Fintype C.SF := Fintype.ofFinite C.SF
  let P (top : Option BitStackSym) (b : Bool) := C.P (top, b)
  let B (s : σ) : Fin C.k → List Bool :=
    passTapes C.V C.C (delimit (encPass encS (⟨s, 0, none⟩ : PassState σ))) (spec.flagWord s)
  let A_nat := StackNative.countingAuxPDA C.I P C.F C.C
  let M_max := max (max (Fintype.card C.SI) (Fintype.card C.SF))
    (Finset.univ.sup fun p : Option BitStackSym × Bool =>
      @Fintype.card (C.SP p) (Fintype.ofFinite (C.SP p)))
  let polyDet (n : ℕ) : ℕ :=
    (n + 2) * (M_max + 1) * (3 ^ (2 * (C.c * (Nat.log2 n + 1)) + 1)) ^ C.k *
      (2 * (C.c * (Nat.log2 n + 1)) + 1) ^ C.k
  have hpolyDet : PolyBounded (fun a => (enc a).length) (fun a => polyDet (enc a).length) :=
    PolyBounded.of_polynomiallyBounded _ (polynomiallyBounded_windowTime C.k M_max C.c)
  let tNat (a : α) : ℕ := polyDet (enc a).length + (time a * (polyDet (enc a).length + 5) +
    (polyDet (enc a).length + 1))
  refine ⟨C.k, _, inferInstance, A_nat, C.k * (2 * C.c + 5), tNat,
    hpolyDet.add ((hpoly.mul (hpolyDet.add (.const 5))).add (hpolyDet.add (.const 1))), fun a => ?_⟩
  let hPass {s stk b} (hr : M.Reachable (enc a) (start a) s stk) (hl : M.halted s = false)
      (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) :=
    C.pass_spec a s (stk.head?, b) (hS a s stk hr) (hS a _ _ (reachable_step_of_live hr hl hbr))
      hl (spec.flagWord s) (spec.hflag_len s)
  let hFin {s stk} (hr : M.Reachable (enc a) (start a) s stk) :=
    C.final_spec a s (hS a s stk hr) (spec.flagWord s) (spec.hflag_len s)
  let hWB {s stk} (hr : M.Reachable (enc a) (start a) s stk) :=
    C.wordBound (hS a s stk hr) (spec.flagWord s) (spec.hflag_len s)
  let Inv (ws : Fin C.k → List Bool) (stkP : List BitStackSym) : Prop :=
    ∃ s stk, M.Reachable (enc a) (start a) s stk ∧ (M.halted s = false → stkP = stk) ∧ ws = B s
  have hSpace : A_nat.toAuxPDA.RunsInSpace (enc a) (C.k * (2 * C.c + 5) * S a) := by
    refine (StackNative.runsInSpace_of_transforms C.I P C.F C.C Inv (s := max (C.c * S a) 2)
      (le_max_right _ _)
      ((C.initial_spec a (hS a _ _ .init)).choose_spec.imp (fun _ _ h => h)
        (fun _ _ _ _ _ ⟨hws, _⟩ => ⟨start a, [], .init, fun _ => rfl, hws⟩)
        le_rfl (le_max_left _ _))
      (by
        rintro top b ws stkP ⟨s, stk, hreach, hstk, rfl⟩ rfl hbr
        have hlive : M.halted s = false := by
          cases hh : M.halted s <;>
            simp [B, passTapes, spec, StackNative.stackFlagWord, hh] at hbr ⊢
        cases hstk hlive
        have hbr' : M.branches s = false ∧ b = false ∨ M.branches s = true := by
          simpa [B, passTapes, spec, StackNative.stackFlagWord, hlive] using hbr
        obtain ⟨tP, htP⟩ := hPass hreach hlive hbr'
        refine ⟨tP, htP.imp (fun _ _ h => h) (fun _ _ _ _ _ ⟨hws', _⟩ => ?_)
          le_rfl (le_max_left _ _)⟩
        refine ⟨M.stepState (enc a) s stkP b,
          applySafeStackOp (M.stackOp (M.stepState (enc a) s stkP b)) stkP,
          reachable_step_of_live hreach hlive hbr', fun hl' => ?_, hws'⟩
        simp only [hws', passTapes, Function.update_self, spec,
          StackNative.decodeOpCells_stackFlagWord]
        simp only [CountingStackMachine.stepState] at hl'
        simp [hl', CountingStackMachine.stepState])
      (by
        rintro ws _ ⟨s, stk, hreach, _, rfl⟩
        obtain ⟨tF, htF⟩ := hFin hreach
        exact ⟨tF, htF.imp (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial)
          le_rfl (le_max_left _ _)⟩)).mono ?_
    have hS1 : 1 ≤ S a := Nat.succ_pos _
    have hm : 2 * max (C.c * S a) 2 + 1 ≤ (2 * C.c + 5) * S a := by
      cases max_cases (C.c * S a) 2 <;> nlinarith
    exact (Nat.mul_le_mul_left C.k hm).trans_eq (by ring)
  have hCheck := StackNative.check_haltsWithin_and_acceptCount C.I P C.F C.C M (start a) B
    (fun s => by simp [B, passTapes, spec])
    (T_pass := polyDet (enc a).length) (T_fin := polyDet (enc a).length)
    (fun s stk b hreach hlive hbr => by
      obtain ⟨tP, htP⟩ := hPass hreach hlive hbr
      let _ : Fintype (C.SP (stk.head?, b)) := Fintype.ofFinite (C.SP (stk.head?, b))
      obtain ⟨ws', e, ⟨hws', he⟩, q, hqhead, hqlast, hqlen⟩ :=
        transformsTapes_runningPath_le (mS := M_max) (P stk.head? b)
          ((Finset.le_sup (f := fun p : Option BitStackSym × Bool =>
              @Fintype.card (C.SP p) (Fintype.ofFinite (C.SP p)))
            (Finset.mem_univ (stk.head?, b))).trans (le_max_right _ _))
          (hWB hreach) htP
      exact ⟨q, hqhead, by simpa [B, spec, CountingStackMachine.stepState, hws', he] using hqlast,
        hqlen⟩)
    (fun s stk hreach _ => by
      obtain ⟨tF, htF⟩ := hFin hreach
      obtain ⟨ws', e, he, q, hqhead, hqlast, hqlen⟩ :=
        transformsTapes_runningPath_le (mS := M_max) C.F
          ((le_max_right _ _).trans (le_max_left _ _)) (hWB hreach) htF
      exact ⟨q, hqhead, ws', by simpa [he] using hqlast, hqlen⟩)
    .init (hhalt a) (fun _ => rfl)
  obtain ⟨tI, htI⟩ := C.initial_spec a (hS a _ _ .init)
  obtain ⟨wsI, eI', ⟨hwsI, heI'⟩, qI, hqIhead, hqIlast, hqIlen⟩ :=
    transformsTapes_runningPath_le (mS := M_max) C.I
      ((le_max_left _ _).trans (le_max_left _ _))
      (ws := fun _ => []) (out := []) (fun _ => Nat.zero_le _) htI
  have hInit := StackNative.run_det_wordsCfg C.I P C.F C.C C.I StackNative.initState
    (StackNative.init_step_act C.I P C.F C.C) hqIhead
    (by simpa [B, hwsI, heI'] using hqIlast) hqIlen [] hCheck.1
  rw [← StackNative.initCfg_eq C.I P C.F C.C] at hInit
  exact ⟨hSpace, hInit.1, (hInit.2.trans hCheck.2).symm⟩

end Compiler

end Turing
