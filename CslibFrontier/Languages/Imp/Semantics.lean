/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Languages.Imp.Syntax

/-!
# Big-Step Operational Semantics and Fuel-Bounded Execution of IMP

This module defines canonical normalized program states `State` (zero-trimmed integer arrays),
deterministic big-step operational semantics `EvalStmt` for `IMP`, a monotone fuel-bounded
interpreter `execStmt`, and the finite-trace characterization of `while` loops.

## Main definitions

* `Cslib.Languages.Imp.State`: normalized total map `ℕ → ℤ` of finite support.
* `Cslib.Languages.Imp.evalAExp`, `evalBExp`: expression evaluators.
* `Cslib.Languages.Imp.EvalStmt`: inductive big-step operational semantics.
* `Cslib.Languages.Imp.execStmt`: fuel-bounded total evaluator.

## Main results

* `Cslib.Languages.Imp.evalStmt_deterministic`: determinism of `EvalStmt`.
* `Cslib.Languages.Imp.evalStmt_iff_exists_execStmt`: equivalence of big-step semantics
  and fuel-bounded execution.
* `Cslib.Languages.Imp.evalStmt_while_iff_exists_seq`: finite-trace characterization of
  `while` loops.
-/

public section

namespace Cslib.Languages.Imp

/-! ### Program states -/

private def trimZeros : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    let ys := trimZeros xs
    if ys = [] ∧ x = 0 then [] else x :: ys

private theorem trimZeros_no_trailing_zero : ∀ l : List ℤ, (trimZeros l).getLast? ≠ some 0
  | [] => by simp [trimZeros]
  | x :: xs => by
    simp only [trimZeros]
    split_ifs with h
    · simp
    · cases hys : trimZeros xs with
      | nil =>
        have hx : x ≠ 0 := by intro hx0; exact h ⟨hys, hx0⟩
        simp [hx]
      | cons y ys' =>
        have ih := trimZeros_no_trailing_zero xs
        rw [hys] at ih
        simpa [List.getLast?_cons_cons] using ih

private theorem getD_trimZeros : ∀ (l : List ℤ) (v : ℕ), (trimZeros l).getD v 0 = l.getD v 0
  | [], _ => rfl
  | x :: xs, v => by
    simp only [trimZeros]
    split_ifs with h
    · rcases h with ⟨hys, rfl⟩
      cases v with
      | zero => rfl
      | succ k =>
        have ih := getD_trimZeros xs k
        rw [hys] at ih
        simpa using ih
    · cases v with
      | zero => rfl
      | succ k => simpa using getD_trimZeros xs k

/-- Normalized finite-support integer state mapping variables (`ℕ`) to integer values (`ℤ`),
stored as a trailing-zero-free list of values (canonically bijective with `ℕ →₀ ℤ`). -/
@[ext]
structure State where
  /-- List of values for variables `0, 1, ..., vals.length - 1`, with no trailing zeros. -/
  vals : List ℤ
  /-- Canonical normalization: no trailing zero. -/
  no_trailing_zero : vals.getLast? ≠ some 0
  deriving DecidableEq, Repr

/-- The all-zero state. -/
@[expose]
def State.empty : State :=
  ⟨[], by simp⟩

/-- Look up the value of variable `v` in state `σ` (defaulting to `0`). -/
@[expose]
def State.get (σ : State) (v : ℕ) : ℤ :=
  σ.vals.getD v 0

private def setList (l : List ℤ) (v : ℕ) (z : ℤ) : List ℤ :=
  match v, l with
  | 0, [] => [z]
  | 0, _ :: xs => z :: xs
  | k + 1, [] => 0 :: setList [] k z
  | k + 1, x :: xs => x :: setList xs k z

private theorem getD_setList_self : ∀ (l : List ℤ) (v : ℕ) (z : ℤ),
    (setList l v z).getD v 0 = z
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], k + 1, z => by simpa [setList] using getD_setList_self [] k z
  | _ :: xs, k + 1, z => by simpa [setList] using getD_setList_self xs k z

private theorem getD_setList_ne : ∀ (l : List ℤ) {v w : ℕ}, w ≠ v → ∀ (z : ℤ),
    (setList l v z).getD w 0 = l.getD w 0
  | [], 0, 0, h, _ => absurd rfl h
  | [], 0, k + 1, _, _ => rfl
  | _ :: _, 0, 0, h, _ => absurd rfl h
  | _ :: _, 0, k + 1, _, _ => rfl
  | [], k + 1, 0, _, _ => rfl
  | [], k + 1, j + 1, h, z => by
    simpa [setList] using getD_setList_ne [] (fun hjk ↦ h (congrArg Nat.succ hjk)) z
  | _ :: _, k + 1, 0, _, _ => rfl
  | _ :: xs, k + 1, j + 1, h, z => by
    simpa [setList] using getD_setList_ne xs (fun hjk ↦ h (congrArg Nat.succ hjk)) z

/-- Construct a canonical `State` from a list of register values by trimming trailing zeros. -/
def State.ofList (l : List ℤ) : State :=
  ⟨trimZeros l, trimZeros_no_trailing_zero l⟩

/-- Reading register `v` from `State.ofList l` returns `l.getD v 0`. -/
@[simp]
theorem State.get_ofList (l : List ℤ) (v : ℕ) : (State.ofList l).get v = l.getD v 0 :=
  getD_trimZeros l v

/-- Update variable `v` to value `z` in state `σ`. -/
def State.set (σ : State) (v : ℕ) (z : ℤ) : State :=
  State.ofList (setList σ.vals v z)

/-- Reading the updated variable returns the assigned value. -/
@[simp]
theorem State.get_set_self (σ : State) (v : ℕ) (z : ℤ) : (σ.set v z).get v = z := by
  rw [State.set, State.get_ofList, getD_setList_self]

/-- Reading any other variable is unchanged by `State.set`. -/
theorem State.get_set_ne (σ : State) {v w : ℕ} (h : w ≠ v) (z : ℤ) :
    (σ.set v z).get w = σ.get w := by
  rw [State.set, State.get_ofList, getD_setList_ne _ h, State.get]

/-- Reading any variable in `State.empty` returns `0`. -/
@[simp]
theorem State.get_empty (v : ℕ) : State.empty.get v = 0 := by
  simp [State.empty, State.get]

private theorem eq_nil_of_getD_eq_zero {l : List ℤ} (hl : l.getLast? ≠ some 0)
    (h : ∀ k, l.getD k 0 = 0) : l = [] := by
  cases l with
  | nil => rfl
  | cons x xs =>
    exfalso
    apply hl
    rw [List.getLast?_eq_getElem?]
    have hlt : (x :: xs).length - 1 < (x :: xs).length := by simp
    have hgetk := h ((x :: xs).length - 1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hgetk
    rw [List.getElem?_eq_getElem hlt, hgetk]

/-- Pointwise extensionality for `State`: two states are equal iff they agree on every variable. -/
theorem State.ext_get {σ₁ σ₂ : State} (h : ∀ v, σ₁.get v = σ₂.get v) : σ₁ = σ₂ := by
  rcases σ₁ with ⟨l₁, h₁⟩
  rcases σ₂ with ⟨l₂, h₂⟩
  suffices l₁ = l₂ by subst this; rfl
  have hget : ∀ v, l₁.getD v 0 = l₂.getD v 0 := h
  clear h
  induction l₁ generalizing l₂ with
  | nil => exact (eq_nil_of_getD_eq_zero h₂ fun k ↦ (hget k).symm).symm
  | cons x xs ih =>
    cases l₂ with
    | nil => exact eq_nil_of_getD_eq_zero h₁ hget
    | cons y ys =>
      have hxy : x = y := by simpa using hget 0
      subst hxy
      have htail : ∀ k, xs.getD k 0 = ys.getD k 0 := fun k ↦ by simpa using hget (k + 1)
      have h1' : xs.getLast? ≠ some 0 := by
        cases xs with
        | nil => simp
        | cons a as => simpa [List.getLast?_cons_cons] using h₁
      have h2' : ys.getLast? ≠ some 0 := by
        cases ys with
        | nil => simp
        | cons a as => simpa [List.getLast?_cons_cons] using h₂
      rw [ih h1' (l₂ := ys) h2' htail]

/-- Setting a variable to its current value leaves the state unchanged. -/
@[simp]
theorem State.set_get_self (σ : State) (v : ℕ) : σ.set v (σ.get v) = σ := by
  apply State.ext_get
  intro w
  by_cases h : w = v
  · subst h; simp
  · simp [State.get_set_ne σ h]

/-- Overwriting the same variable discards the earlier assignment. -/
@[simp]
theorem State.set_set_same (σ : State) (v : ℕ) (z₁ z₂ : ℤ) :
    (σ.set v z₁).set v z₂ = σ.set v z₂ := by
  apply State.ext_get
  intro w
  by_cases h : w = v
  · subst h; simp
  · simp [State.get_set_ne _ h]

/-- Initial state storing a single integer input `z` in variable `0` and `0` elsewhere. -/
@[expose]
def State.init (z : ℤ) : State :=
  State.empty.set 0 z

/-- Initial state storing a natural number input `n` in variable `0`. -/
@[expose]
def State.initNat (n : ℕ) : State :=
  State.init (n : ℤ)

/-! ### Operational semantics of IMP -/

/-- Big-step evaluation of arithmetic expressions in state `σ`. -/
@[expose]
def evalAExp (σ : State) : AExp → ℤ
  | .zero => 0
  | .one => 1
  | .var v => σ.get v
  | .add e₁ e₂ => evalAExp σ e₁ + evalAExp σ e₂
  | .sub e₁ e₂ => evalAExp σ e₁ - evalAExp σ e₂
  | .mul e₁ e₂ => evalAExp σ e₁ * evalAExp σ e₂
  | .div e₁ e₂ => evalAExp σ e₁ / evalAExp σ e₂

/-- Big-step evaluation of Boolean expressions in state `σ`. -/
@[expose]
def evalBExp (σ : State) : BExp → Bool
  | .tt => true
  | .ff => false
  | .not b => !(evalBExp σ b)
  | .and b₁ b₂ => evalBExp σ b₁ && evalBExp σ b₂
  | .lt e₁ e₂ => decide (evalAExp σ e₁ < evalAExp σ e₂)
  | .eq e₁ e₂ => decide (evalAExp σ e₁ = evalAExp σ e₂)

/-- Big-step operational semantics `EvalStmt s σ π` (`⟨s, σ⟩ ⇓ π`). -/
inductive EvalStmt : Stmt → State → State → Prop
  /-- Assignment updates variable `v` with the value of `e`. -/
  | assign (v : ℕ) (e : AExp) (σ : State) :
      EvalStmt (.assign v e) σ (σ.set v (evalAExp σ e))
  /-- Sequential composition runs `s₁` then `s₂`. -/
  | seq {s₁ s₂ : Stmt} {σ τ π : State} :
      EvalStmt s₁ σ τ → EvalStmt s₂ τ π → EvalStmt (.seq s₁ s₂) σ π
  /-- Conditional with true guard runs the body `s`. -/
  | ifTrue {b : BExp} {s : Stmt} {σ π : State} :
      evalBExp σ b = true → EvalStmt s σ π → EvalStmt (.ifThen b s) σ π
  /-- Conditional with false guard leaves the state unchanged. -/
  | ifFalse {b : BExp} {s : Stmt} {σ : State} :
      evalBExp σ b = false → EvalStmt (.ifThen b s) σ σ
  /-- Loop with false guard terminates immediately. -/
  | whileFalse {b : BExp} {s : Stmt} {σ : State} :
      evalBExp σ b = false → EvalStmt (.whileDo b s) σ σ
  /-- Loop with true guard executes `s` once and repeats. -/
  | whileTrue {b : BExp} {s : Stmt} {σ τ π : State} :
      evalBExp σ b = true → EvalStmt s σ τ → EvalStmt (.whileDo b s) τ π →
      EvalStmt (.whileDo b s) σ π

/-- `Stmt.noop` preserves every state. -/
theorem evalStmt_noop (σ : State) : EvalStmt Stmt.noop σ σ := by
  simpa [Stmt.noop, evalAExp] using EvalStmt.assign 0 (.var 0) σ

/-- `EvalStmt` is deterministic: each statement and input state determines at most one output
state. -/
theorem evalStmt_deterministic {s : Stmt} {σ π₁ π₂ : State}
    (h₁ : EvalStmt s σ π₁) (h₂ : EvalStmt s σ π₂) : π₁ = π₂ := by
  induction h₁ generalizing π₂ with
  | assign v e σ =>
    cases h₂; rfl
  | seq h11 h12 ih1 ih2 =>
    cases h₂ with
    | seq h21 h22 => exact ih2 (ih1 h21 ▸ h22)
  | ifTrue hb h1 ih =>
    cases h₂ with
    | ifTrue _ h2 => exact ih h2
    | ifFalse hb' => simp [hb] at hb'
  | ifFalse hb =>
    cases h₂ with
    | ifTrue hb' _ => simp [hb] at hb'
    | ifFalse _ => rfl
  | whileFalse hb =>
    cases h₂ with
    | whileFalse _ => rfl
    | whileTrue hb' _ _ => simp [hb] at hb'
  | whileTrue hb h1 h1' ih1 ih2 =>
    cases h₂ with
    | whileFalse hb' => simp [hb] at hb'
    | whileTrue _ h2 h2' => exact ih2 (ih1 h2 ▸ h2')

/-! ### Fuel-bounded total evaluator -/

/-- Fuel-bounded big-step evaluator for `IMP` statements. -/
@[expose]
def execStmt : ℕ → Stmt → State → Option State
  | 0, _, _ => none
  | _ + 1, .assign v e, σ => some (σ.set v (evalAExp σ e))
  | fuel + 1, .seq s₁ s₂, σ =>
    match execStmt fuel s₁ σ with
    | some τ => execStmt fuel s₂ τ
    | none => none
  | fuel + 1, .ifThen b s, σ =>
    if evalBExp σ b then execStmt fuel s σ else some σ
  | fuel + 1, .whileDo b s, σ =>
    if evalBExp σ b then
      match execStmt fuel s σ with
      | some τ => execStmt fuel (.whileDo b s) τ
      | none => none
    else some σ

/-- Monotonicity of `execStmt` in the fuel parameter. -/
theorem execStmt_mono {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {s : Stmt} {σ π : State}
    (h : execStmt k₁ s σ = some π) : execStmt k₂ s σ = some π := by
  induction k₁ generalizing k₂ s σ π with
  | zero => simp [execStmt] at h
  | succ k ih =>
    cases k₂ with
    | zero => omega
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ hle
      cases s with
      | assign v e => simpa [execStmt] using h
      | seq s₁ s₂ =>
        simp only [execStmt] at h ⊢
        cases h1 : execStmt k s₁ σ with
        | none => simp [h1] at h
        | some τ =>
          simp only [h1] at h
          rw [ih hkm h1]
          exact ih hkm h
      | ifThen b s =>
        simp only [execStmt] at h ⊢
        split_ifs at h ⊢
        · exact ih hkm h
        · exact h
      | whileDo b s =>
        simp only [execStmt] at h ⊢
        split_ifs at h ⊢
        · cases h1 : execStmt k s σ with
          | none => simp [h1] at h
          | some τ =>
            simp only [h1] at h
            rw [ih hkm h1]
            exact ih hkm h
        · exact h

private theorem evalStmt_of_execStmt {fuel : ℕ} {s : Stmt} {σ π : State}
    (h : execStmt fuel s σ = some π) : EvalStmt s σ π := by
  induction fuel generalizing s σ π with
  | zero => simp [execStmt] at h
  | succ k ih =>
    cases s with
    | assign v e =>
      simp only [execStmt, Option.some.injEq] at h
      subst h
      exact EvalStmt.assign v e σ
    | seq s₁ s₂ =>
      simp only [execStmt] at h
      cases h1 : execStmt k s₁ σ with
      | none => simp [h1] at h
      | some τ =>
        simp only [h1] at h
        exact EvalStmt.seq (ih h1) (ih h)
    | ifThen b s =>
      simp only [execStmt] at h
      cases hb : evalBExp σ b with
      | true =>
        simp only [hb, ↓reduceIte] at h
        exact EvalStmt.ifTrue hb (ih h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact EvalStmt.ifFalse hb
    | whileDo b s =>
      simp only [execStmt] at h
      cases hb : evalBExp σ b with
      | true =>
        simp only [hb, ↓reduceIte] at h
        cases h1 : execStmt k s σ with
        | none => simp [h1] at h
        | some τ =>
          simp only [h1] at h
          exact EvalStmt.whileTrue hb (ih h1) (ih h)
      | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact EvalStmt.whileFalse hb

private theorem exists_execStmt_of_evalStmt {s : Stmt} {σ π : State}
    (h : EvalStmt s σ π) : ∃ fuel, execStmt fuel s σ = some π := by
  induction h with
  | assign v e σ => exact ⟨1, rfl⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨k₁, hk₁⟩ := ih1
    obtain ⟨k₂, hk₂⟩ := ih2
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [execStmt, execStmt_mono (le_max_left k₁ k₂) hk₁,
      execStmt_mono (le_max_right k₁ k₂) hk₂]
  | ifTrue hb _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by simp [execStmt, hb, hk]⟩
  | ifFalse hb =>
    exact ⟨1, by simp [execStmt, hb]⟩
  | whileFalse hb =>
    exact ⟨1, by simp [execStmt, hb]⟩
  | whileTrue hb _ _ ih1 ih2 =>
    obtain ⟨k₁, hk₁⟩ := ih1
    obtain ⟨k₂, hk₂⟩ := ih2
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [execStmt, hb, ↓reduceIte, execStmt_mono (le_max_left k₁ k₂) hk₁,
      execStmt_mono (le_max_right k₁ k₂) hk₂]

/-- Big-step termination equals existence of a fuel bound for `execStmt`. -/
theorem evalStmt_iff_exists_execStmt {s : Stmt} {σ π : State} :
    EvalStmt s σ π ↔ ∃ fuel, execStmt fuel s σ = some π :=
  ⟨exists_execStmt_of_evalStmt, fun ⟨_, h⟩ ↦ evalStmt_of_execStmt h⟩

/-! ### Finite-trace characterization of `while` loops -/

/-- Finite-trace characterization of `while`: `while b do s` maps `σ` to `π` iff there exists
a finite sequence of states `σ = σ₀, σ₁, ..., σ_k = π` such that `b` holds at each `σ_i`
(`i < k`), `s` maps `σ_i` to `σ_{i+1}`, and `b` is false at `σ_k = π`. -/
theorem evalStmt_while_iff_exists_seq {b : BExp} {s : Stmt} {σ π : State} :
    EvalStmt (.whileDo b s) σ π ↔
      ∃ (k : ℕ) (states : Fin (k + 1) → State),
        states 0 = σ ∧
        states ⟨k, Nat.lt_succ_self k⟩ = π ∧
        (∀ i : Fin k, evalBExp (states i.castSucc) b = true ∧
          EvalStmt s (states i.castSucc) (states i.succ)) ∧
        evalBExp π b = false := by
  constructor
  · intro h
    generalize hw : Stmt.whileDo b s = w at h
    induction h with
    | whileFalse hb =>
      cases hw
      exact ⟨0, fun _ ↦ _, rfl, rfl, fun i ↦ Fin.elim0 i, hb⟩
    | whileTrue hb hs _ _ ih2 =>
      cases hw
      obtain ⟨k, states, h0, hk, hstep, hfalse⟩ := ih2 rfl
      refine ⟨k + 1, Fin.cons _ states, rfl, ?_, ?_, hfalse⟩
      · rw [← Fin.succ_mk, Fin.cons_succ]
        exact hk
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact ⟨hb, by simpa [h0] using hs⟩
        · intro j
          simpa using hstep j
    | _ => cases hw
  · rintro ⟨k, states, h0, hk, hstep, hfalse⟩
    induction k generalizing σ with
    | zero =>
      have hEq : σ = π := h0.symm.trans hk
      subst hEq
      exact EvalStmt.whileFalse hfalse
    | succ m ih =>
      have hfirst := hstep 0
      simp only [Fin.castSucc_zero] at hfirst
      rw [h0] at hfirst
      have htail : EvalStmt (.whileDo b s) (states ⟨1, by omega⟩) π := by
        refine ih (fun j ↦ states j.succ) rfl hk (fun j ↦ ?_)
        simpa using hstep j.succ
      exact EvalStmt.whileTrue hfirst.1 hfirst.2 htail

end Cslib.Languages.Imp
