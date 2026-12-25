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
  rintro (_ | (_ | _ | _) | _) (_ | (_ | _ | _) | _) h <;> first | rfl | cases h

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
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
      cases h
      rfl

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
    rw [show D.step c₁ = c₁ from MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs]),
      show D.step c₂ = c₂ from MultiTapeTM.step_iff.mp (by simp [MultiTapeNTM.Step, hs2])]
    exact ⟨hip, hst⟩
  | some q =>
    rw [MultiTapeTM.step_of_state hs, MultiTapeTM.step_of_state (hst'.symm.trans hs),
      show c₁.inputSymbol = c₂.inputSymbol by simp [Cfg.inputSymbol, hip],
      show c₁.workTapeSymbols = c₂.workTapeSymbols from
        funext fun i => by simp [Cfg.workTapeSymbols, hwt, hwp]]
    refine ⟨by simp [Action.apply, hip],
      Storage.ext rfl (funext fun i => funext fun z => by simp [Cfg.storage, hwt, hwp])
        (funext fun i => by simp [Cfg.storage, Action.apply, hwp])⟩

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
    (q : RelSeries (D.runningStepRel input)) (i d : ℕ) (hd : i + d < q.length + 1) :
    q ⟨i + d, hd⟩ = D.runFrom (q ⟨i, by omega⟩) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hdet : q ⟨i + (d + 1), hd⟩ = D.step (q ⟨i + d, by omega⟩) :=
      (MultiTapeTM.step_iff.mp (q.step ⟨i + d, by omega⟩).2).symm
    rw [hdet, MultiTapeTM.runFrom_succ, ← ih (by omega)]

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
  have hfits (n : Fin (q.length + 1)) : (q n).storage.FitsIn (fun _ => s) :=
    ⟨fun j => mem_window.mp (hwin _ ⟨n, rfl⟩ j), fun j z hne => by
      by_contra hout
      exact hne (runningPath_cell_none_outside D q hwin hhead n j z (mt mem_window.mp hout))⟩
  let proj : Fin q.length → Fin (input.length + 2) × BoundedStorage Bool S (fun _ => s) :=
    fun i => ((q i.castSucc).inputPos, (q i.castSucc).storage.toBounded (fun _ => s))
  have hno_dup (a b : Fin q.length) (hlt : a.val < b.val) (hab : proj a = proj b) : False := by
    have haLt := a.isLt
    have hbLt := b.isLt
    obtain ⟨hip, hbd⟩ := Prod.mk.inj hab
    have hst : (q a.castSucc).storage = (q b.castSucc).storage :=
      Storage.toBounded_injOn (fun _ => s) (hfits a.castSucc) (hfits b.castSucc) hbd
    set period := b.val - a.val
    have hper_pos : 0 < period := by omega
    have hrunB : D.runFrom (q a.castSucc) period = q b.castSucc :=
      (runningPath_eq_runFrom D q a.val period (by omega)).symm.trans
        (congrArg q (Fin.ext (by
          dsimp only [Fin.val_castSucc, period]
          omega)))
    have hstep_per (m : ℕ) :
        (D.runFrom (q a.castSucc) (m + period)).inputPos =
          (D.runFrom (q a.castSucc) m).inputPos ∧
        (D.runFrom (q a.castSucc) (m + period)).storage =
          (D.runFrom (q a.castSucc) m).storage := by
      rw [Nat.add_comm m period, MultiTapeTM.runFrom_add, hrunB]
      exact runFrom_storage_eq_of_eq D m hip.symm hst.symm
    have hmod (d : ℕ) :
        (D.runFrom (q a.castSucc) d).state = (D.runFrom (q a.castSucc) (d % period)).state := by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        by_cases hdp : d < period
        · rw [Nat.mod_eq_of_lt hdp]
        · have hge : period ≤ d := Nat.not_lt.mp hdp
          have h1 := congrArg Storage.state (hstep_per (d - period)).2
          rw [Nat.sub_add_cancel hge] at h1
          exact h1.trans ((ih (d - period) (Nat.sub_lt (by omega) hper_pos)).trans
            (by rw [Nat.mod_eq_sub_mod hge]))
    set rem := (q.length - a.val) % period
    have hremLt : rem < period := Nat.mod_lt _ hper_pos
    have hlast_eq : q.last = D.runFrom (q a.castSucc) (q.length - a.val) :=
      (congrArg q (Fin.ext (by dsimp only [Fin.val_last]; omega))).trans
        (runningPath_eq_runFrom D q a.val (q.length - a.val) (by omega))
    have hrem_eq : q ⟨a.val + rem, by omega⟩ = D.runFrom (q a.castSucc) rem :=
      runningPath_eq_runFrom D q a.val rem (by omega)
    exact (q.step ⟨a.val + rem, by omega⟩).1
      ((hrem_eq ▸ hlast_eq ▸ (hmod (q.length - a.val)).symm).trans hhalt)
  have hinj : Function.Injective proj := fun a b hab => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hno_dup a b hlt hab
    · exact hno_dup b a hlt hab.symm
  have hcard := Fintype.card_le_of_injective proj hinj
  have hwinCard : Fintype.card (window s) = 2 * s + 1 := by
    rw [Fintype.card_coe,
      show (window s).card = ((s : ℤ) + 1 - -(s : ℤ)).toNat from Int.card_Icc ..]
    omega
  simp only [Fintype.card_fin, Fintype.card_prod, BoundedStorage, Fintype.card_option,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, hwinCard, Fintype.card_bool] at hcard
  exact hcard.trans_eq (by ring)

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

/-- Extract a halting `runningStepRel` path staying inside `window s` from a `TransformsTapes`
certificate. -/
private theorem transformsTapes_running (D : MultiTapeTM k Bool S)
    {input : List Bool} {ws : Fin k → List Bool} {out : List Bool} {t s : ℕ}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (hT : TransformsTapes D (fun inp w => inp = input ∧ w = ws) Q t s) :
    ∃ ws' e, Q input ws ws' e ∧
      ∃ q : RelSeries (D.runningStepRel input),
        q.head = wordsCfg input (some D.q₀) ws out ∧
        q.last = wordsCfg input none ws' (out ++ e) ∧
        ∀ c ∈ q, ∀ j, c.workTapePos j ∈ window s := by
  obtain ⟨ws', e, hQ, q₀, hqhead, hqlast, _, hspace⟩ := hT input ws out ⟨rfl, rfl⟩
  obtain ⟨q, hhead', hlast', _, hmem⟩ := q₀.exists_running (hqlast.symm ▸ rfl)
  have hwin := MultiTapeNTM.RunPath.inWindow_of_space_le (p := q₀) (by simp [hqhead]) hspace
  exact ⟨ws', e, hQ, q, hhead'.trans hqhead, hlast'.trans hqlast, fun c hc => hwin c (hmem c hc)⟩

/-- Extract a halting `runningStepRel` path whose length obeys the deterministic window pigeonhole
bound from a `TransformsTapes` certificate on tapes whose initial lengths fit in `s`. -/
private theorem transformsTapes_runningPath_le [Finite S] (D : MultiTapeTM k Bool S)
    {input : List Bool} {ws : Fin k → List Bool} {out : List Bool} {s mS : ℕ}
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (hm : Nat.card S ≤ mS) (hwsLen : ∀ i, (ws i).length ≤ s)
    (hT : ∃ t, TransformsTapes D (fun inp w => inp = input ∧ w = ws) Q t s) :
    ∃ ws' e, Q input ws ws' e ∧
      ∃ q : RelSeries (D.runningStepRel input),
        q.head = wordsCfg input (some D.q₀) ws out ∧
        q.last = wordsCfg input none ws' (out ++ e) ∧
        q.length ≤ (input.length + 2) * (mS + 1) * (3 ^ (2 * s + 1)) ^ k * (2 * s + 1) ^ k := by
  let _ := Fintype.ofFinite S
  obtain ⟨_, hT'⟩ := hT
  obtain ⟨ws', e, hQ, q, hhead, hlast, hwin⟩ := transformsTapes_running D hT'
  have hlen := runningLength_le_of_inWindow D q (hlast.symm ▸ rfl) hwin fun j z hz => by
    rw [hhead]
    cases z with
    | ofNat n =>
      have hle := hwsLen j
      have hnot : ¬(n ≤ s) := fun h => hz (mem_window.mpr (by simpa using h))
      exact List.getElem?_eq_none (by omega)
    | negSucc _ => rfl
  rw [Nat.card_eq_fintype_card] at hm
  exact ⟨ws', e, hQ, q, hhead, hlast, hlen.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))))⟩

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
  have hlive : ¬cfg.Halted := fun hh =>
    hne (List.map_eq_nil_iff.mp ((A.actions_of_halted hh).symm.trans hactions).symm)
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hlive
  have hlen : (A.actions cfg).length = pairs.length := by rw [hactions, List.length_map]
  have hact_get (i : ℕ) (hi : i < (A.actions cfg).length) :
      (A.actions cfg)[i].apply? cfg = some (pairs[i]'(hlen ▸ hi)).2 := by
    rw [show (A.actions cfg)[i] = (pairs[i]'(hlen ▸ hi)).1 by simp [A, hactions]]
    exact happly _ (List.getElem_mem (hlen ▸ hi))
  refine ⟨fun c' => (A.step_toAuxPDA_iff hlive).trans ⟨?_, ?_⟩, fun fuel hall => ?_, fun fuel => ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨hlt, ha⟩ := (A.step?_eq_some_iff _ _ _).mp hi
    exact List.mem_map.mpr ⟨_, List.getElem_mem _, Option.some.inj ((hact_get i hlt).symm.trans ha)⟩
  · intro hc'
    obtain ⟨p, hmem, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hmem
    exact ⟨i, (A.step?_eq_some_iff _ _ _).mpr
      ⟨hlen.symm ▸ hi, (hact_get i (hlen.symm ▸ hi)).trans (congrArg (some ∘ Prod.snd) hp)⟩⟩
  · exact .step (hactions.symm ▸ mt List.map_eq_nil_iff.mp hne)
      (fun idx => (hact_get idx.val idx.isLt).symm ▸ rfl) fun idx _ hnext =>
        (Option.some.inj ((hact_get idx.val idx.isLt).symm.trans hnext)) ▸
          hall _ (List.getElem_mem (hlen ▸ idx.isLt))
  · unfold CountingAuxPDA.acceptCount
    rw [CountingAuxPDA.branchCount_succ _ _ _ _ q hq]
    refine (Fintype.sum_equiv (finCongr hlen) _ (fun idx => A.acceptCount fuel pairs[idx.val].2)
      fun idx => by
        rw [hact_get idx.val idx.isLt]
        rfl).trans ?_
    rw [← List.sum_ofFn]
    exact congrArg List.sum
      (List.ext_getElem (by simp) fun _ _ _ => by simp [A, CountingAuxPDA.acceptCount])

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
  obtain ⟨hs, hh, hc⟩ := auxStep_apply_list I P F C (pairs := [(act, next)]) (by simp)
    (by simpa using hactions) (by simpa using happly)
  exact ⟨fun c' => by simpa using hs c', fun fuel hn => hh fuel (by simpa using hn),
    fun fuel => by simpa using hc fuel⟩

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
  obtain ⟨hs, hh, hc⟩ := auxStep_apply_list I P F C (pairs := [(act0, next0), (act1, next1)])
    (by simp) (by simpa using hactions) fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption
  exact ⟨fun c' => by simpa using hs c',
    fun fuel h0 h1 => hh fuel fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption,
    fun fuel => by simpa [add_zero] using hc fuel⟩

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
  obtain ⟨hs0, hh0, hc0⟩ :=
    move_single I P F C (input := input) ws out .apply0 .apply1 0 1 .pos .stay stk rfl rfl
  obtain ⟨hs1, hh1, hc1⟩ :=
    move_single I P F C (input := input) ws out .apply1 (.apply2 c1) 1 2 .pos .stay stk rfl (by
      simp only [CountingAuxPDA.actions, countingAuxPDA]
      exact congrArg (fun x => [moveAction C .pos (some (.apply2 x)) .stay])
        (cfgAt_workTapeSymbols_C C ws out .apply1 1))
  obtain ⟨hs2, hh2, hc2⟩ :=
    move_single I P F C (input := input) ws out (.apply2 c1) .applyBack 2 1 .neg op stk rfl (by
      simp only [CountingAuxPDA.actions, countingAuxPDA, AuxPDA.Cfg.topSym]
      exact congrArg (fun x => [moveAction C .neg (some .applyBack)
          (safeStackOp (decodeOpCells c1 x) stk.head?)])
        (cfgAt_workTapeSymbols_C C ws out (.apply2 c1) 2))
  obtain ⟨hs3, hh3, hc3⟩ :=
    move_single I P F C (input := input) ws out .applyBack .check 1 0 .neg .stay
      (applySafeStackOp op stk) rfl rfl
  simp only [cfgAt_zero] at hs0 hh0 hc0 hs3 hh3 hc3
  simp only [applySafeStackOp] at hs0 hh0 hc0 hs1 hh1 hc1
  have hstay : applySafeStackOp .stay (applySafeStackOp op stk) = applySafeStackOp op stk := rfl
  rw [hstay] at hs3 hh3 hc3
  refine ⟨fun _ h => hh0 _ (hh1 _ (hh2 _ (hh3 _ h))),
    fun _ => by rw [hc0, hc1, hc2, hc3], fun p hp0 => ?_⟩
  have stepEq {n : ℕ} {c c' : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input}
      (hs : ∀ x, (countingAuxPDA I P F C).toAuxPDA.Step c x ↔ x = c')
      (hn : n + 1 < p.length + 1) (hcur : p ⟨n, by omega⟩ = c) : p ⟨n + 1, hn⟩ = c' :=
    (hs _).mp (hcur ▸ p.step ⟨n, by omega⟩)
  have hp1 (h : 1 < p.length + 1) := stepEq hs0 h hp0
  have hp2 (h : 2 < p.length + 1) := stepEq hs1 h (hp1 (by omega))
  have hp3 (h : 3 < p.length + 1) := stepEq hs2 h (hp2 (by omega))
  have hp4 (h : 4 < p.length + 1) := stepEq hs3 h (hp3 (by omega))
  refine ⟨fun ⟨j, hlt⟩ hj i => ?_, hp4⟩
  match j, hlt, hj with
  | 0, hlt, _ =>
    rw [show p ⟨0, hlt⟩ = p.head from rfl, hp0]
    simp [wordsCfg, mem_window]
  | 1, hlt, _ => exact hp1 hlt ▸ cfgAt_workTapePos_mem C ws out _ (by decide) i
  | 2, hlt, _ => exact hp2 hlt ▸ cfgAt_workTapePos_mem C ws out _ (by decide) i
  | 3, hlt, _ => exact hp3 hlt ▸ cfgAt_workTapePos_mem C ws out _ (by decide) i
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
    let ⟨_, ha, happ⟩ := hstep_act c hlive stk
    auxStep_apply_single I P F C ha happ
  refine ⟨fun fuel hlast => ?_, fun fuel => ?_, fun p hhead n hn hq => ?_⟩
  · induction q using RelSeries.inductionOn with
    | singleton c => simpa using hlast
    | cons q c hrel ih =>
      obtain ⟨_, hh, _⟩ := hsingle c hrel.1
      rw [RelSeries.cons_length, RelSeries.head_cons, Nat.add_right_comm]
      exact hh _ (by simpa only [MultiTapeTM.step_iff.mp hrel.2] using ih (by simpa using hlast))
  · induction q using RelSeries.inductionOn with
    | singleton c => simp
    | cons q c hrel ih =>
      obtain ⟨_, _, hc⟩ := hsingle c hrel.1
      rw [RelSeries.cons_length, RelSeries.head_cons, RelSeries.last_cons, Nat.add_right_comm, hc]
      simpa only [MultiTapeTM.step_iff.mp hrel.2] using ih
  · induction n with
    | zero => exact hhead
    | succ n ih =>
      have hrel := q.step ⟨n, by omega⟩
      have hstep : (countingAuxPDA I P F C).toAuxPDA.Step
          (p ⟨n, by omega⟩) (p ⟨n + 1, hn⟩) := p.step ⟨n, by omega⟩
      rw [ih (by omega) (by omega)] at hstep
      exact (((hsingle _ hrel.1).1 _).mp hstep).trans
        (congrArg (fun x : Cfg k Bool S input =>
          (⟨x.mapState φ, stk⟩ : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input))
          (MultiTapeTM.step_iff.mp hrel.2))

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

private theorem check_step_none {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = none) (stk : List BitStackSym) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step ⟨wordsCfg input (some .check) ws out, stk⟩ c' ↔
      c' = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel
        ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel
        ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩) :=
  auxStep_apply_single I P F C
    (show (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.finish F.q₀)), .stay⟩] by
      simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols,
        tapeOfList_zero, hC])
    (apply?_routeAction_stay (some .check) (some (.finish F.q₀)) ws out stk)

private theorem check_step_false {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = some false) (stk : List BitStackSym) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step ⟨wordsCfg input (some .check) ws out, stk⟩ c' ↔
      c' = ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel
        ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel
        ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩) :=
  auxStep_apply_single I P F C
    (show (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩] by
      simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols,
        tapeOfList_zero, AuxPDA.Cfg.topSym, hC])
    (apply?_routeAction_stay (some .check)
      (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)

private theorem check_step_true {input : List Bool} {ws : Fin k → List Bool} {out : List Bool}
    (hC : (ws C).head? = some true) (stk : List BitStackSym) :
    (∀ c', (countingAuxPDA I P F C).toAuxPDA.Step ⟨wordsCfg input (some .check) ws out, stk⟩ c' ↔
      c' = ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩ ∨
      c' = ⟨wordsCfg input (some (.pass stk.head? true (P stk.head? true).q₀)) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).HaltsWithin fuel
        ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin fuel
        ⟨wordsCfg input (some (.pass stk.head? true (P stk.head? true).q₀)) ws out, stk⟩ →
      (countingAuxPDA I P F C).HaltsWithin (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩) ∧
    (∀ fuel, (countingAuxPDA I P F C).acceptCount (fuel + 1)
        ⟨wordsCfg input (some .check) ws out, stk⟩ =
      (countingAuxPDA I P F C).acceptCount fuel
        ⟨wordsCfg input (some (.pass stk.head? false (P stk.head? false).q₀)) ws out, stk⟩ +
      (countingAuxPDA I P F C).acceptCount fuel
        ⟨wordsCfg input (some (.pass stk.head? true (P stk.head? true).q₀)) ws out, stk⟩) :=
  auxStep_apply_pair I P F C
    (show (countingAuxPDA I P F C).actions ⟨wordsCfg input (some .check) ws out, stk⟩ =
      [⟨routeAction (some (.pass stk.head? false (P stk.head? false).q₀)), .stay⟩,
       ⟨routeAction (some (.pass stk.head? true (P stk.head? true).q₀)), .stay⟩] by
      simp [CountingAuxPDA.actions, countingAuxPDA, wordsCfg, Cfg.workTapeSymbols,
        tapeOfList_zero, AuxPDA.Cfg.topSym, hC])
    (apply?_routeAction_stay (some .check)
      (some (.pass stk.head? false (P stk.head? false).q₀)) ws out stk)
    (apply?_routeAction_stay (some .check)
      (some (.pass stk.head? true (P stk.head? true).q₀)) ws out stk)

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
    {Q : List Bool → (Fin k → List Bool) → (Fin k → List Bool) → List Bool → Prop}
    (hF : TransformsTapes F (fun inp w => inp = input ∧ w = ws) Q t s)
    (p : (countingAuxPDA I P F C).toAuxPDA.RunPath input)
    (hhead : p.head = ⟨wordsCfg input (some (.finish F.q₀)) ws out, stk⟩) :
    AuxInWindow I P F C p s := by
  obtain ⟨ws', e, _, q, hhead', hlast', hwin⟩ := transformsTapes_running F hF
  obtain ⟨_, _, hrun⟩ := run_det_routine I P F C F finishState (finish_step_act I P F C) q stk
  have hpHead : p.head = ⟨q.head.mapState finishState, stk⟩ := by
    rw [hhead, hhead', mapState_wordsCfg]
    rfl
  rintro _ ⟨n, rfl⟩ i
  by_cases hn : n.val ≤ q.length
  · rw [hrun p hpHead n n.isLt (by omega)]
    exact hwin _ ⟨_, rfl⟩ i
  · have hq : q.length < p.length + 1 := by omega
    have hfinal : p ⟨q.length, hq⟩ = ⟨wordsCfg input none ws' (out ++ e), stk⟩ := by
      simpa [show q ⟨q.length, Nat.lt_succ_self _⟩ = q.last from rfl, hlast',
        mapState_wordsCfg, finishState] using hrun p hpHead q.length hq (Nat.lt_succ_self _)
    have hidx : q.length < (p.take n).length + 1 := by
      simp only [RelSeries.take_length]
      omega
    have heq : p n = p ⟨q.length, hq⟩ :=
      AuxPDA.RunPath.last_eq_of_halted (p.take n) ⟨q.length, hidx⟩
        (show (p ⟨q.length, hq⟩).Halted from hfinal.symm ▸ rfl)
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
  obtain ⟨ws', e, hInv', q, hhead', hlast', hwin⟩ := transformsTapes_running (P stk.head? b) htP
  obtain ⟨_, _, hrun⟩ := run_det_routine I P F C (P stk.head? b) (passState stk.head? b)
    (pass_step_act I P F C stk.head? b) q stk
  have hp1Head : p₁.head = ⟨q.head.mapState (passState stk.head? b), stk⟩ := by
    rw [show p₁.head = p ⟨1, hone⟩ from rfl, hb, hhead', mapState_wordsCfg]
    rfl
  have hstep (j : ℕ) (hj : j + 1 < p.length + 1) (hj' : j < q.length + 1) :
      p ⟨j + 1, hj⟩ = ⟨(q ⟨j, hj'⟩).mapState (passState stk.head? b), stk⟩ :=
    (congrArg p (Fin.ext (by dsimp [p₁, RelSeries.drop])) :
      p ⟨j + 1, hj⟩ = p₁ ⟨j, by simp only [p₁, RelSeries.drop_length]; omega⟩).trans
      (hrun p₁ hp1Head j (by simp only [p₁, RelSeries.drop_length]; omega) hj')
  have hbefore (j : ℕ) (hj : j < p.length + 1) (hj' : j ≤ q.length + 1) (i : Fin k) :
      (p ⟨j, hj⟩).tapes.workTapePos i ∈ window s := by
    cases j with
    | zero =>
      rw [show p ⟨0, hj⟩ = p.head from rfl, hhead]
      simp [wordsCfg, mem_window]
    | succ j => exact hstep j hj (Nat.lt_of_succ_le hj') ▸ hwin _ ⟨_, rfl⟩ i
  by_cases hshort : p.length ≤ q.length + 1
  · exact Or.inl fun _ ⟨j, hj⟩ i => hj ▸ hbefore j j.isLt (by omega) i
  let p₂ := p.drop ⟨q.length + 1, by omega⟩
  have hp2Head : p₂.head = ⟨wordsCfg input (some .apply0) ws' (out ++ e), stk⟩ := by
    rw [show p₂.head = p ⟨q.length + 1, by omega⟩ from
        congrArg p (Fin.ext (by simp [p₂, RelSeries.drop])),
      hstep q.length (by omega) (Nat.lt_succ_self _),
      show q ⟨q.length, Nat.lt_succ_self _⟩ = q.last from rfl, hlast', mapState_wordsCfg]
    rfl
  obtain ⟨_, _, h4⟩ := applyOp_fourSteps I P F C ws' (out ++ e) stk
  obtain ⟨h4win, h4end⟩ := h4 p₂ hp2Head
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
  exact Or.inr ⟨⟨q.length + 5, by omega⟩, ws', out ++ e,
    applySafeStackOp (decodeOpCells (ws' C)[1]? (ws' C)[2]?) stk, Nat.succ_pos _,
    fun j hj i => hpre5 j.val j.isLt (Nat.le_of_lt hj) i, hInv',
    (congrArg p (Fin.ext (by simp only [Nat.zero_mod]; omega))).trans
      (h4end (by simp only [p₂, RelSeries.drop_length]; omega))⟩

/-- **Common window for every `countingAuxPDA` prefix from `.check`**, independent of stack height
or step count. -/
private theorem check_inWindow {input : List Bool}
    (Inv : (Fin k → List Bool) → List BitStackSym → Prop) {s : ℕ} (hs2 : 2 ≤ s)
    (hP : ∀ top b ws stk, Inv ws stk → top = stk.head? →
      (((ws C).head? = some false ∧ b = false) ∨ (ws C).head? = some true) →
      ∃ t, TransformsTapes (P top b) (fun inp w => inp = input ∧ w = ws)
        (fun _ _ w' _ => Inv w' (applySafeStackOp (decodeOpCells (w' C)[1]? (w' C)[2]?) stk)) t s)
    (hF : ∀ ws stk, Inv ws stk →
      ∃ t Q, TransformsTapes F (fun inp w => inp = input ∧ w = ws) Q t s)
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
      have h1 := ((check_step_none I P F C (input := input) (out := out) hC stk).1 _).mp
        (hhead ▸ hfirst)
      obtain ⟨_, _, htF⟩ := hF ws stk hInv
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
          exact ⟨false, .inl ⟨hC, rfl⟩,
            ((check_step_false I P F C (input := input) (out := out) hC stk).1 _).mp
              (hhead ▸ hfirst)⟩
        | true =>
          rcases ((check_step_true I P F C (input := input) (out := out) hC stk).1 _).mp
              (hhead ▸ hfirst) with h0 | h1
          · exact ⟨false, .inr hC, h0⟩
          · exact ⟨true, .inr hC, h1⟩
      obtain ⟨b, hbrC, hb⟩ := hb
      obtain ⟨_, htP⟩ := hP stk.head? b ws stk hInv rfl hbrC
      rcases check_pass_inWindow I P F C Inv hs2 p hone hhead hb htP with
        hwin | ⟨cut, ws', out', stk', hpos, hpre, hInv', hdrop⟩
      · exact hwin
      · exact auxInWindow_of_drop I P F C p cut hpre
          (ih _ (by
              rw [RelSeries.drop_length, ← hlen]
              exact Nat.sub_lt (Nat.pos_of_ne_zero hzero) hpos)
            (p.drop cut) hInv' hdrop rfl)

private lemma initCfg_eq {input : List Bool} :
    (countingAuxPDA I P F C).toAuxPDA.initCfg input =
      ⟨wordsCfg input (initState (some I.q₀)) (fun _ => []) [], []⟩ := by
  simp [CountingAuxPDA.toAuxPDA, countingAuxPDA, AuxPDA.initCfg, AuxPDA.Cfg.init,
    initState, wordsCfg]

private theorem reachable_step_of_live {σ : Type*} {M : CountingStackMachine σ}
    {input : List Bool} {start s : σ} {stk : List BitStackSym} {b : Bool}
    (hreach : M.Reachable input start s stk) (hlive : M.halted s = false)
    (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) :
    M.Reachable input start (M.stepState input s stk b)
      (applySafeStackOp (M.stackOp (M.stepState input s stk b)) stk) := by
  rcases hbr with ⟨hdet, rfl⟩ | hbrt
  · exact .det hreach hlive hdet
  · exact .branch hreach hlive hbrt b

/-- Complete space bound for `countingAuxPDA` starting from `initCfg`. -/
private theorem runsInSpace_of_transforms {σ : Type*} (M : CountingStackMachine σ)
    {input : List Bool} (start : σ) (boundary : σ → Fin k → List Bool)
    (hC_eq : ∀ u, boundary u C = stackFlagWord (M.halted u) (M.branches u) (M.stackOp u)) {s : ℕ}
    (hI : ∃ t, TransformsTapes I (fun inp ws => inp = input ∧ ws = fun _ => [])
      (fun _ _ ws' e => ws' = boundary start ∧ e = []) t s)
    (hP : ∀ u stk b, M.Reachable input start u stk → M.halted u = false →
      (M.branches u = false ∧ b = false ∨ M.branches u = true) →
      ∃ t, TransformsTapes (P stk.head? b) (fun inp w => inp = input ∧ w = boundary u)
        (fun _ _ w' e => w' = boundary (M.stepState input u stk b) ∧ e = []) t s)
    (hF : ∀ u stk, M.Reachable input start u stk →
      ∃ t, TransformsTapes F (fun inp w => inp = input ∧ w = boundary u)
        (fun _ _ _ e => e = [M.accept u]) t s) :
    (countingAuxPDA I P F C).toAuxPDA.RunsInSpace input (k * (2 * s + 5)) := by
  let s' := max s 2
  have hs' : s ≤ s' := le_max_left s 2
  let Inv (ws : Fin k → List Bool) (stkP : List BitStackSym) : Prop :=
    ∃ u stk, M.Reachable input start u stk ∧ (M.halted u = false → stkP = stk) ∧ ws = boundary u
  intro p
  obtain ⟨_, hI'⟩ := hI
  obtain ⟨ws, e, ⟨hws0, _⟩, q, hhead', hlast', hwin⟩ :=
    transformsTapes_running I (hI'.imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hs')
  obtain ⟨_, _, hrun⟩ := run_det_routine I P F C I initState (init_step_act I P F C) q []
  have hmap : p.head = ⟨q.head.mapState initState, []⟩ := by
    rw [p.head_eq, initCfg_eq, hhead', mapState_wordsCfg]
  have hpre (j : Fin (p.length + 1)) (hj : j.val ≤ q.length) (i : Fin k) :
      (p.toRunPath j).tapes.workTapePos i ∈ window s' := by
    rw [hrun p.toRunPath hmap j j.isLt (by omega)]
    exact hwin _ ⟨_, rfl⟩ i
  refine (auxSpace_le_of_inWindow I P F C (s := s') ?_).trans (Nat.mul_le_mul_left k (by omega))
  by_cases hq : q.length < p.length + 1
  · have hcfg : p.toRunPath ⟨q.length, hq⟩ = ⟨wordsCfg input (some .check) ws e, []⟩ := by
      simpa [show q ⟨q.length, Nat.lt_succ_self _⟩ = q.last from rfl, hlast',
        mapState_wordsCfg, initState] using hrun p.toRunPath hmap q.length hq (Nat.lt_succ_self _)
    refine auxInWindow_of_drop I P F C p.toRunPath ⟨q.length, hq⟩ (fun j hj => hpre j hj.le)
      (check_inWindow I P F C Inv (le_max_right s 2)
        (fun top b _ stkP ⟨u, stk, hr, hstk, hws⟩ htop hbr => by
          subst hws htop
          have ⟨hlive, hbr'⟩ : M.halted u = false ∧
              (M.branches u = false ∧ b = false ∨ M.branches u = true) := by
            cases hh : M.halted u with
            | true => simp [hC_eq, stackFlagWord, hh] at hbr
            | false => exact ⟨rfl, by simpa [hC_eq, stackFlagWord, hh] using hbr⟩
          obtain rfl := hstk hlive
          obtain ⟨tP, htP⟩ := hP u stkP b hr hlive hbr'
          exact ⟨tP, htP.imp (fun _ _ h => h) (fun _ _ _ _ _ ⟨hws', _⟩ =>
            ⟨_, _, reachable_step_of_live hr hlive hbr', fun hl' => by
              rw [hws', hC_eq, decodeOpCells_stackFlagWord]
              simp [hl'], hws'⟩) le_rfl hs'⟩)
        (fun _ _ ⟨u, stk, hr, _, hws⟩ =>
          let ⟨tF, htF⟩ := hF u stk hr
          ⟨tF, _, hws ▸ htF.imp (fun _ _ h => h) (fun _ _ _ _ _ h => h) le_rfl hs'⟩)
        (p.toRunPath.drop ⟨q.length, hq⟩) ⟨start, [], .init, fun _ => rfl, hws0⟩
        (by simpa using hcfg))
  · exact fun _ ⟨j, hj⟩ => hj ▸ hpre j (by omega)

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
  obtain ⟨hh, hc, _⟩ := run_det_routine I P F C D φ hstep_act q stk
  have hHeadEq : (⟨q.head.mapState φ, stk⟩ :
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
      ⟨wordsCfg input (φ (some D.q₀)) ws out, stk⟩ := by rw [hqhead, mapState_wordsCfg]
  have hLastEq : (⟨q.last.mapState φ, stk⟩ :
      AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input) =
      ⟨wordsCfg input (φ none) ws' out', stk⟩ := by rw [hqlast, mapState_wordsCfg]
  have hHalt := hHeadEq ▸ hh fuel (hLastEq ▸ hlast)
  have hle : q.length + fuel ≤ T + fuel := Nat.add_le_add_right hqlen fuel
  refine ⟨hHalt.mono hle, ?_⟩
  rw [CountingAuxPDA.acceptCount, hHalt.branchCount_eq hle, ← CountingAuxPDA.acceptCount,
    ← hHeadEq, hc fuel, hLastEq]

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
  have hfuel (t : ℕ) : (t + 1) * (T_pass + 5) + (T_fin + 1) =
      T_pass + ((t * (T_pass + 5) + (T_fin + 1)) + 4) + 1 := by ring
  let chk (s : σ) (stk : List BitStackSym) : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
    ⟨wordsCfg input (some .check) (boundary s) [], stk⟩
  let nextStk (s : σ) (stk : List BitStackSym) (b : Bool) := applySafeStackOp (if M.halted
    (M.stepState input s stk b) then .stay else M.stackOp (M.stepState input s stk b)) stk
  have hpass_step {s stk} (b : Bool) (hr : M.Reachable input start s stk) (hl : M.halted s = false)
      (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) {f : ℕ}
      (hh' : A.HaltsWithin f (chk (M.stepState input s stk b) (nextStk s stk b))) :
      let pcfg : AuxPDA.Cfg k Bool BitStackSym (State SI SP SF) input :=
        ⟨wordsCfg input (some (.pass stk.head? b (P stk.head? b).q₀)) (boundary s) [], stk⟩
      A.HaltsWithin (T_pass + (f + 4)) pcfg ∧
      A.acceptCount (T_pass + (f + 4)) pcfg =
        A.acceptCount f (chk (M.stepState input s stk b) (nextStk s stk b)) := by
    obtain ⟨q, hqhead, hqlast, hqlen⟩ := hP_run s stk b hr hl hbr
    obtain ⟨hh4, hc4, _⟩ := applyOp_fourSteps I P F C (input := input)
      (boundary (M.stepState input s stk b)) [] stk
    rw [hC_eq _, decodeOpCells_stackFlagWord] at hh4 hc4
    have hrun := run_det_wordsCfg I P F C (P stk.head? b) (passState stk.head? b)
      (pass_step_act I P F C stk.head? b) hqhead hqlast hqlen stk (hh4 f hh')
    exact ⟨hrun.1, hrun.2.trans (hc4 f)⟩
  intro t s stk stkP hreach hH hstk
  induction hH generalizing stkP with
  | @halt t s stk hh =>
    obtain ⟨q, hqhead, ws', hqlast, hqlen⟩ := hF_run s stk hreach hh
    have hfin := run_det_wordsCfg I P F C F finishState (finish_step_act I P F C)
      hqhead hqlast hqlen stkP (.halt (fuel := 0) rfl)
    obtain ⟨_, hhApp, hcApp⟩ := check_step_none I P F C (input := input) (ws := boundary s)
      (out := []) (by simp [hC_eq s, stackFlagWord, hh]) stkP
    refine ⟨(hhApp _ hfin.1).mono (by omega), ?_⟩
    rw [CountingAuxPDA.acceptCount, (hhApp _ hfin.1).branchCount_eq (by omega),
      ← CountingAuxPDA.acceptCount, hcApp (T_fin + 0)]
    refine hfin.2.trans ?_
    rw [CountingAuxPDA.acceptCount, CountingAuxPDA.branchCount, A.branches_of_halted rfl,
      Finset.card_filter, Finset.sum_singleton, CountingAuxPDA.runBranch_nil]
    unfold CountingStackMachine.countAccept
    cases M.accept s <;> simp [wordsCfg, hh]
  | @det t s stk hlive hdet_br _ ih =>
    obtain rfl := (hstk hlive).symm
    obtain ⟨ihHalt, ihCnt⟩ :=
      ih (stkP := nextStk s stk false) (.det hreach hlive hdet_br) fun h => by simp [nextStk, h]
    obtain ⟨hP_halt, hP_cnt⟩ := hpass_step false hreach hlive (.inl ⟨hdet_br, rfl⟩) ihHalt
    obtain ⟨_, hhApp, hcApp⟩ := check_step_false I P F C (input := input) (ws := boundary s)
      (out := []) (by simp [hC_eq s, stackFlagWord, hlive, hdet_br]) stk
    exact (hfuel t).symm ▸ ⟨hhApp _ hP_halt, (hcApp _).trans (hP_cnt.trans (ihCnt.trans
      (by simp [CountingStackMachine.countAccept, hlive, hdet_br])))⟩
  | @branch t s stk hlive hbr _ ih =>
    obtain rfl := (hstk hlive).symm
    have hih (b : Bool) :=
      ih b (stkP := nextStk s stk b) (.branch hreach hlive hbr b) fun h => by simp [nextStk, h]
    obtain ⟨hP0_halt, hP0_cnt⟩ := hpass_step false hreach hlive (.inr hbr) (hih false).1
    obtain ⟨hP1_halt, hP1_cnt⟩ := hpass_step true hreach hlive (.inr hbr) (hih true).1
    obtain ⟨_, hhPair, hcPair⟩ := check_step_true I P F C (input := input) (ws := boundary s)
      (out := []) (by simp [hC_eq s, stackFlagWord, hlive, hbr]) stk
    exact (hfuel t).symm ▸ ⟨hhPair _ hP0_halt hP1_halt, (hcPair _).trans ((congrArg₂ (· + ·)
      (hP0_cnt.trans (hih false).2) (hP1_cnt.trans (hih true).2)).trans
      (by simp [CountingStackMachine.countAccept, hlive, hbr]))⟩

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
  let spec : QueryMachine.PassMachineSpec (Option BitStackSym × Bool) enc encS start
      (fun a => Nat.log2 (enc a).length + 1) := {
    qm₀ := toQueryMachine M none false
    qm := fun p => toQueryMachine M p.1 p.2
    nextState := fun a s p => M.next (s, ⟨(enc a)[M.query s]?, p.1, p.2⟩)
    flagWord := fun s => StackNative.stackFlagWord (M.halted s) (M.branches s) (M.stackOp s)
    acc := M.accept
    flagBound := 3
    hflagBound := by decide
    hflag_len := fun _ => StackNative.length_stackFlagWord_le _ _ _
    hqm₀_finish := fun _ => rfl
    hend := fun _ s _ hlive => by
      rw [QueryMachine.Simulation.streamState_passNext_length]
      simp [QueryMachine.Simulation.passEnd, QueryMachine.read, toQueryMachine,
        show M.halted s = false from hlive]
    hpassNext := QueryMachine.Simulation.passNext_inSpace (M' := toQueryMachine M none false) hquery
    hpassEnd := fun p => QueryMachine.Simulation.passEnd_inSpace (M' := toQueryMachine M p.1 p.2)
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
  have ⟨_, _, _⟩ : Finite C.SI ∧ (∀ p, Finite (C.SP p)) ∧ Finite C.SF :=
    ⟨C.finiteI, C.finiteP, C.finiteF⟩
  let P top b := C.P (top, b)
  let B (s : σ) := passTapes C.V C.C (delimit (encPass encS ⟨s, 0, none⟩)) (spec.flagWord s)
  let M_max := max (max (Nat.card C.SI) (Nat.card C.SF))
    (Finset.univ.sup fun p => Nat.card (C.SP p))
  let polyDet (n : ℕ) := (n + 2) * (M_max + 1) * (3 ^ (2 * (C.c * (Nat.log2 n + 1)) + 1)) ^ C.k *
    (2 * (C.c * (Nat.log2 n + 1)) + 1) ^ C.k
  have hpolyDet : PolyBounded (fun a => (enc a).length) (fun a => polyDet (enc a).length) :=
    PolyBounded.of_polynomiallyBounded _ (polynomiallyBounded_windowTime C.k M_max C.c)
  refine ⟨C.k, _, inferInstance, StackNative.countingAuxPDA C.I P C.F C.C, C.k * (2 * C.c + 5),
    fun a => polyDet (enc a).length + (time a * (polyDet (enc a).length + 5) +
      (polyDet (enc a).length + 1)),
    hpolyDet.add ((hpoly.mul (hpolyDet.add (.const 5))).add (hpolyDet.add (.const 1))), fun a => ?_⟩
  let L := Nat.log2 (enc a).length + 1
  let T := polyDet (enc a).length
  have hBC (s) : B s C.C = StackNative.stackFlagWord (M.halted s) (M.branches s) (M.stackOp s) :=
    Function.update_self ..
  let hPass {s stk b} (hr : M.Reachable (enc a) (start a) s stk) (hl : M.halted s = false)
      (hbr : M.branches s = false ∧ b = false ∨ M.branches s = true) :=
    C.pass_spec a s (stk.head?, b) (hS a s stk hr)
      (hS a _ _ (StackNative.reachable_step_of_live hr hl hbr)) hl _ (spec.hflag_len s)
  have hSpace := (StackNative.runsInSpace_of_transforms C.I P C.F C.C M (start a) B hBC
    (C.initial_spec a (hS a _ _ .init)) (fun _ _ _ hr hl hbr => hPass hr hl hbr)
    (fun s stk hr => C.final_spec a s (hS a s stk hr) _ (spec.hflag_len s))).mono
      ((Nat.mul_le_mul_left C.k (show 2 * (C.c * L) + 5 ≤ (2 * C.c + 5) * L from
        (Nat.add_le_add_left (Nat.le_mul_of_pos_right 5 (show 0 < L from Nat.succ_pos _))
          _).trans_eq (by ring))).trans_eq (Nat.mul_assoc ..).symm)
  have hCheck := StackNative.check_haltsWithin_and_acceptCount C.I P C.F C.C M (start a) B hBC
    (T_pass := T) (T_fin := T)
    (fun s stk b hr hlive hbr => by
      obtain ⟨_, _, ⟨(hws' : _ = B (M.stepState (enc a) s stk b)), he⟩, q, hqhead, hqlast, hqlen⟩ :=
        transformsTapes_runningPath_le (mS := M_max) (P stk.head? b)
          ((Finset.le_sup (f := fun p => Nat.card (C.SP p)) (Finset.mem_univ _)).trans
            (le_max_right _ _)) (C.wordBound (hS a s stk hr) _ (spec.hflag_len s))
          (hPass hr hlive hbr)
      exact ⟨q, hqhead, by simpa [hws', he] using hqlast, hqlen⟩)
    (fun s stk hr _ => by
      obtain ⟨_, _, he, q, hqhead, hqlast, hqlen⟩ := transformsTapes_runningPath_le (mS := M_max)
        C.F ((le_max_right _ _).trans (le_max_left _ _))
        (C.wordBound (hS a s stk hr) _ (spec.hflag_len s))
        (C.final_spec a s (hS a s stk hr) _ (spec.hflag_len s))
      exact ⟨q, hqhead, _, by simpa [spec, he] using hqlast, hqlen⟩)
    .init (hhalt a) (fun _ => rfl)
  obtain ⟨_, _, ⟨hwsI, heI'⟩, qI, hqIhead, hqIlast, hqIlen⟩ := transformsTapes_runningPath_le
    (mS := M_max) C.I ((le_max_left _ _).trans (le_max_left _ _)) (ws := fun _ => []) (out := [])
    (fun _ => Nat.zero_le _) (C.initial_spec a (hS a _ _ .init))
  have hInit := StackNative.run_det_wordsCfg C.I P C.F C.C C.I StackNative.initState
    (StackNative.init_step_act C.I P C.F C.C) hqIhead
    (by simpa [B, hwsI, heI'] using hqIlast) hqIlen [] hCheck.1
  rw [← StackNative.initCfg_eq C.I P C.F C.C] at hInit
  exact ⟨hSpace, hInit.1, (hInit.2.trans hCheck.2).symm⟩

end Compiler

end Turing
