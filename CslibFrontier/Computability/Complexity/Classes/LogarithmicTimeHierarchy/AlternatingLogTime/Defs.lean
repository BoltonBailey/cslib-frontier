/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.Basic.Sign.Defs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix

/-!
# Random-access alternating Turing machines and little-endian tape encodings

Core machine model and tape-encoding API for bounded-alternation logarithmic random-access time
(`Cslib.Complexity.BoundedAltLogTime`) [BarringtonImmermanStraubing1990],
[Immerman1999, Theorem 5.30].

## Main definitions

* `Cslib.Complexity.AltStateKind`: state mode (`existential`, `universal`, `accept`, `reject`).
* `Cslib.Complexity.RandomAccessAltAction`, `Cslib.Complexity.RandomAccessAltMachine`,
  `Cslib.Complexity.RandomAccessAltCfg`: random-access alternating Turing machines and their
  configurations.
* `Cslib.Complexity.BoundedAltLogTime`: languages decided in `O(1)` alternations and `O(log n)`
  random-access time.
* `Cslib.Complexity.tapeBits`, `Cslib.Complexity.updateCmp`, `Cslib.Complexity.foldCmp`:
  canonical `L`-bit little-endian tape images and LSB-first streaming comparison.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990].
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 5.30 (Section 5.5, p. 112).
-/

public section

open Cslib Cslib.BitString

namespace Cslib.Complexity

/-! ### Random-access alternating Turing machines -/

/-- Control-state classification for a random-access alternating Turing machine. -/
inductive AltStateKind where
  /-- Existential branching state (`∃`). -/
  | existential
  /-- Universal branching state (`∀`). -/
  | universal
  /-- Halting accepting state. -/
  | accept
  /-- Halting rejecting state. -/
  | reject
  deriving DecidableEq, Repr

/-- One step action of a `k`-work-tape random-access alternating machine. -/
structure RandomAccessAltAction (k : ℕ) (State : Type) where
  /-- Next control state. -/
  nextState : State
  /-- Symbol written to the index tape at the current index head position. -/
  indexWrite : Option Bool
  /-- Head movement on the index tape (`-1`, `0`, or `+1`). -/
  indexDir : SignType
  /-- Symbol written to each work tape at its current head position. -/
  workWrite : Fin k → Option Bool
  /-- Head movement on each work tape (`-1`, `0`, or `+1`). -/
  workDir : Fin k → SignType

namespace RandomAccessAltAction

/-- No-op action transitioning to `q'`, preserving all tape symbols and head positions. -/
@[expose] def stay {k : ℕ} {State : Type} (q' : State)
    (is : Option Bool) (ws : Fin k → Option Bool) : RandomAccessAltAction k State :=
  { nextState := q', indexWrite := is, indexDir := 0, workWrite := ws, workDir := fun _ => 0 }

/-- Lift an action's next state along a state map `f : S₁ → S₂`. -/
@[expose] def mapState {k : ℕ} {S₁ S₂ : Type} (f : S₁ → S₂)
    (a : RandomAccessAltAction k S₁) : RandomAccessAltAction k S₂ :=
  { nextState := f a.nextState, indexWrite := a.indexWrite, indexDir := a.indexDir,
    workWrite := a.workWrite, workDir := a.workDir }

end RandomAccessAltAction

/-- A finite-state random-access alternating Turing machine with `k` binary work tapes and one
binary index (address) tape [BarringtonImmermanStraubing1990],
[Immerman1999, Theorem 5.30]. -/
structure RandomAccessAltMachine (k : ℕ) (State : Type) where
  /-- Initial control state. -/
  q₀ : State
  /-- Classification of each state as existential, universal, accept, or reject. -/
  kind : State → AltStateKind
  /-- Transition function taking current state, random-access input query `x[addr]?`, symbol under
  the index head, symbols under the `k` work heads, and the binary branch choice `b : Bool`. -/
  tr : State → Option Bool → Option Bool → (Fin k → Option Bool) → Bool →
    RandomAccessAltAction k State

/-- Configuration of a `k`-work-tape random-access alternating machine. -/
@[ext]
structure RandomAccessAltCfg (k : ℕ) (State : Type) where
  /-- Current control state. -/
  state : State
  /-- Contents of the index (address) tape (`none` = blank). -/
  indexTape : ℤ → Option Bool
  /-- Head position on the index tape. -/
  indexPos : ℤ
  /-- Contents of the `k` work tapes (`none` = blank). -/
  workTapes : Fin k → ℤ → Option Bool
  /-- Head positions on the `k` work tapes. -/
  workTapePos : Fin k → ℤ
  /-- Number of steps elapsed since initialization (bounds the non-blank support of `indexTape`). -/
  steps : ℕ

/-- Read the maximal contiguous non-blank prefix of `tape` starting at cell `i`, bounded by `fuel`.
-/
@[expose] def readIndexBits (tape : ℤ → Option Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, i => match tape i with
    | none => []
    | some b => b :: readIndexBits tape fuel (i + 1)

/-- Zero-fuel index-tape read yields the empty bit list. -/
@[simp]
theorem readIndexBits_zero (tape : ℤ → Option Bool) (i : ℕ) :
    readIndexBits tape 0 i = [] := rfl

namespace RandomAccessAltCfg

/-- The natural-number address currently encoded on the index tape in little-endian binary. -/
@[expose] def indexAddr {k : ℕ} {State : Type} (cfg : RandomAccessAltCfg k State) : ℕ :=
  lsbValue (readIndexBits cfg.indexTape (cfg.steps + 1) 0)

/-- Lift a configuration's control state along a map `f : S₁ → S₂`, preserving all tapes and
head positions. -/
@[expose] def mapState {k : ℕ} {S₁ S₂ : Type} (f : S₁ → S₂)
    (cfg : RandomAccessAltCfg k S₁) : RandomAccessAltCfg k S₂ :=
  { state := f cfg.state, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
    workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps }

end RandomAccessAltCfg

namespace RandomAccessAltMachine

variable {k : ℕ} {State : Type}

/-- Whether state `q` is a halting (`accept` or `reject`) state. -/
@[expose] def IsHalted (M : RandomAccessAltMachine k State) (q : State) : Prop :=
  M.kind q = .accept ∨ M.kind q = .reject

/-- Initial configuration with blank tapes, heads at `0`, and `steps = 0`. -/
@[expose] def initCfg (M : RandomAccessAltMachine k State) : RandomAccessAltCfg k State :=
  { state := M.q₀, indexTape := fun _ => none, indexPos := 0,
    workTapes := fun _ _ => none, workTapePos := fun _ => 0, steps := 0 }

/-- Execute one step of `M` on `input` with alternating choice bit `b : Bool`. Halted
configurations remain fixed. -/
@[expose] def next (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    (cfg : RandomAccessAltCfg k State) : RandomAccessAltCfg k State :=
  match M.kind cfg.state with
  | .accept | .reject => cfg
  | .existential | .universal =>
    let act := M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b
    { state := act.nextState
      indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite
      indexPos := cfg.indexPos + (act.indexDir : ℤ)
      workTapes := fun i => Function.update (cfg.workTapes i) (cfg.workTapePos i) (act.workWrite i)
      workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ)
      steps := cfg.steps + 1 }

/-- Replay a sequence of alternating choice bits starting from `cfg`. -/
@[expose] def stepCoins (M : RandomAccessAltMachine k State) (input : List Bool) :
    List Bool → RandomAccessAltCfg k State → RandomAccessAltCfg k State
  | [], cfg => cfg
  | b :: bs, cfg => M.stepCoins input bs (M.next input b cfg)

/-- Empty coin replay leaves the configuration unchanged. -/
@[simp]
theorem stepCoins_nil (M : RandomAccessAltMachine k State) (input : List Bool)
    (cfg : RandomAccessAltCfg k State) : M.stepCoins input [] cfg = cfg := rfl

/-- Cons coin replay executes one step followed by the tail. -/
@[simp]
theorem stepCoins_cons (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    (bs : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.stepCoins input (b :: bs) cfg = M.stepCoins input bs (M.next input b cfg) := rfl

/-- Number of alternations (`0` or `1`) incurred by transitioning from `q` to `q'`. -/
@[expose] def altStep (M : RandomAccessAltMachine k State) (q q' : State) : ℕ :=
  match M.kind q, M.kind q' with
  | .existential, .universal => 1
  | .universal, .existential => 1
  | _, _ => 0

/-- Total number of alternations along the path `coins` starting at `cfg`. -/
@[expose] def altCount (M : RandomAccessAltMachine k State) (input : List Bool) :
    List Bool → RandomAccessAltCfg k State → ℕ
  | [], _ => 0
  | b :: bs, cfg =>
    M.altStep cfg.state (M.next input b cfg).state + M.altCount input bs (M.next input b cfg)

/-- Empty coin path incurs zero alternations. -/
@[simp]
theorem altCount_nil (M : RandomAccessAltMachine k State) (input : List Bool)
    (cfg : RandomAccessAltCfg k State) : M.altCount input [] cfg = 0 := rfl

/-- Cons coin path adds the first step's alternation to the tail's count. -/
@[simp]
theorem altCount_cons (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    (bs : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.altCount input (b :: bs) cfg =
      M.altStep cfg.state (M.next input b cfg).state + M.altCount input bs (M.next input b cfg) :=
  rfl

/-- Exact alternating acceptance of `cfg` within `t` steps on `input`. -/
@[expose] def AcceptsWithin (M : RandomAccessAltMachine k State) (input : List Bool) :
    ℕ → RandomAccessAltCfg k State → Prop
  | 0, cfg => M.kind cfg.state = .accept
  | t + 1, cfg =>
    match M.kind cfg.state with
    | .accept => True
    | .reject => False
    | .existential => ∃ b : Bool, M.AcceptsWithin input t (M.next input b cfg)
    | .universal => ∀ b : Bool, M.AcceptsWithin input t (M.next input b cfg)

/-- Zero-step acceptance holds iff the configuration is already in an accepting state. -/
@[simp]
theorem acceptsWithin_zero (M : RandomAccessAltMachine k State) (input : List Bool)
    (cfg : RandomAccessAltCfg k State) :
    M.AcceptsWithin input 0 cfg ↔ M.kind cfg.state = .accept := Iff.rfl

/-- Every branch of length `t` from `initCfg` halts and incurs at most `alt` alternations. -/
@[expose] def RunsInTimeAndAlt (M : RandomAccessAltMachine k State) (input : List Bool)
    (t alt : ℕ) : Prop :=
  ∀ coins : List Bool, coins.length = t →
    M.IsHalted (M.stepCoins input coins M.initCfg).state ∧
    M.altCount input coins M.initCfg ≤ alt

/-- `M` decides `A` (under encoding `enc`) within time `t` and alternation bound `alt`. -/
@[expose] def DecidesInTimeAndAlt {α : Type} (M : RandomAccessAltMachine k State)
    (enc : α ↪ List Bool) (A : Set α) (t : α → ℕ) (alt : ℕ) : Prop :=
  ∀ a, M.RunsInTimeAndAlt (enc a) (t a) alt ∧
    (a ∈ A ↔ M.AcceptsWithin (enc a) (t a) M.initCfg)

/-- A halted configuration is fixed by `RandomAccessAltMachine.next`. -/
theorem next_of_halted (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.next input b cfg = cfg := by
  rcases h with h | h <;> simp only [RandomAccessAltMachine.next, h]

/-- Explicit transition formula for `RandomAccessAltMachine.next` on a live (non-halted) state. -/
theorem next_of_live (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    {cfg : RandomAccessAltCfg k State}
    (h : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal) :
    let act := M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b
    M.next input b cfg =
      { state := act.nextState, indexPos := cfg.indexPos + (act.indexDir : ℤ),
        indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite,
        workTapes := fun i =>
          Function.update (cfg.workTapes i) (cfg.workTapePos i) (act.workWrite i),
        workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ),
        steps := cfg.steps + 1 } := by
  unfold RandomAccessAltMachine.next; rcases h with h | h <;> simp only [h]

/-- Any state matching mode `isUniv` (`universal` or `existential`) is live. -/
theorem isLive_of_mode (M : RandomAccessAltMachine k State) {isUniv : Bool} {q : State}
    (hk : M.kind q = if isUniv then .universal else .existential) :
    M.kind q = .existential ∨ M.kind q = .universal := by
  cases isUniv <;> simp_all

/-- Compute `M.next` directly from an explicit transition action `act` on a live state. -/
theorem next_eq (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    {cfg : RandomAccessAltCfg k State} {act : RandomAccessAltAction k State}
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (htr : M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b = act) :
    M.next input b cfg =
      { state := act.nextState, indexPos := cfg.indexPos + (act.indexDir : ℤ),
        indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite,
        workTapes := fun i =>
          Function.update (cfg.workTapes i) (cfg.workTapePos i) (act.workWrite i),
        workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ),
        steps := cfg.steps + 1 } := by
  rw [M.next_of_live input b hlive, htr]

/-- Executing an action that preserves all tape symbols updates only `state`, head positions, and
`steps`. -/
theorem next_move (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    {cfg : RandomAccessAltCfg k State} {q' : State} {dI : SignType} {dW : Fin k → SignType}
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (htr : M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b =
      { nextState := q', indexWrite := cfg.indexTape cfg.indexPos, indexDir := dI,
        workWrite := fun i => cfg.workTapes i (cfg.workTapePos i), workDir := dW }) :
    M.next input b cfg =
      { state := q', indexTape := cfg.indexTape, indexPos := cfg.indexPos + (dI : ℤ),
        workTapes := cfg.workTapes, workTapePos := fun i => cfg.workTapePos i + (dW i : ℤ),
        steps := cfg.steps + 1 } := by
  rw [M.next_eq input b hlive htr]
  simp only [Function.update_eq_self]

/-- Executing a `RandomAccessAltAction.stay` action updates only `state` and `steps`. -/
theorem next_stay (M : RandomAccessAltMachine k State) (input : List Bool) (b : Bool)
    {cfg : RandomAccessAltCfg k State} {q' : State}
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (htr : M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b =
      .stay q' (cfg.indexTape cfg.indexPos) (fun i => cfg.workTapes i (cfg.workTapePos i))) :
    M.next input b cfg = { cfg with state := q', steps := cfg.steps + 1 } := by
  simpa only [SignType.coe_zero, add_zero] using M.next_move input b hlive htr

/-- A halted configuration is fixed by `RandomAccessAltMachine.stepCoins`. -/
theorem stepCoins_of_halted (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.stepCoins input coins cfg = cfg := by
  induction coins with
  | nil => rfl
  | cons b bs ih => rw [stepCoins_cons, next_of_halted M input b h, ih]

/-- `RandomAccessAltMachine.stepCoins` composes along list concatenation. -/
@[simp]
theorem stepCoins_append (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.stepCoins input (l₁ ++ l₂) cfg = M.stepCoins input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- `RandomAccessAltMachine.altCount` adds along list concatenation. -/
@[simp]
theorem altCount_append (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.altCount input (l₁ ++ l₂) cfg =
      M.altCount input l₁ cfg + M.altCount input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => simp only [List.nil_append, altCount_nil, zero_add, stepCoins_nil]
  | cons b bs ih => simp only [List.cons_append, altCount_cons, stepCoins_cons, ih, Nat.add_assoc]

/-- Each single step incurs at most `1` alternation. -/
theorem altStep_le_one (M : RandomAccessAltMachine k State) (q₁ q₂ : State) :
    M.altStep q₁ q₂ ≤ 1 := by
  unfold altStep; cases M.kind q₁ <;> cases M.kind q₂ <;> decide

/-- Staying within the same branching mode incurs zero alternations. -/
theorem altStep_same_mode (M : RandomAccessAltMachine k State) {isUniv : Bool} {q₁ q₂ : State}
    (h₁ : M.kind q₁ = if isUniv then .universal else .existential)
    (h₂ : M.kind q₂ = if isUniv then .universal else .existential) :
    M.altStep q₁ q₂ = 0 := by
  cases isUniv <;> simp only [altStep, h₁, h₂, Bool.false_eq_true, ↓reduceIte]

/-- A halted configuration incurs zero further alternations. -/
theorem altCount_of_halted (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.altCount input coins cfg = 0 := by
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    rw [altCount_cons, next_of_halted M input b h, ih]
    rcases h with h | h <;> simp only [altStep, h, Nat.add_zero]

/-- Accepting states accept within any step bound. -/
theorem acceptsWithin_of_accept (M : RandomAccessAltMachine k State)
    (input : List Bool) (t : ℕ) {cfg : RandomAccessAltCfg k State}
    (h : M.kind cfg.state = .accept) : M.AcceptsWithin input t cfg := by
  cases t <;> simp only [AcceptsWithin, h]

/-- Rejecting states do not accept within any step bound. -/
theorem not_acceptsWithin_of_reject
    (M : RandomAccessAltMachine k State) (input : List Bool) (t : ℕ)
    {cfg : RandomAccessAltCfg k State} (h : M.kind cfg.state = .reject) :
    ¬ M.AcceptsWithin input t cfg := by
  cases t <;> simp only [AcceptsWithin, h, reduceCtorEq, not_false_eq_true]

/-- Acceptance within `t₁` steps is monotone in the time bound `t₁ ≤ t₂`. -/
theorem acceptsWithin_mono (M : RandomAccessAltMachine k State)
    (input : List Bool) {t₁ t₂ : ℕ} {cfg : RandomAccessAltCfg k State}
    (ht : t₁ ≤ t₂) (h : M.AcceptsWithin input t₁ cfg) : M.AcceptsWithin input t₂ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero => exact acceptsWithin_of_accept M input t₂ h
  | succ t₁ ih =>
    obtain ⟨t₂, rfl⟩ : ∃ m, t₂ = m + 1 := ⟨t₂ - 1, by omega⟩
    simp only [AcceptsWithin] at h ⊢
    cases hq : M.kind cfg.state <;> simp only [hq] at h ⊢
    · exact h.imp fun b hb => ih (by omega) hb
    · exact fun b => ih (by omega) (h b)

/-- If every `t₁`-coin path from `cfg` halts, then acceptance within any `t₂` steps already holds
within `t₁` steps. -/
theorem acceptsWithin_of_halted_stepCoins
    (M : RandomAccessAltMachine k State) (input : List Bool) {t₁ t₂ : ℕ}
    {cfg : RandomAccessAltCfg k State}
    (hhalt : ∀ coins : List Bool,
      coins.length = t₁ → M.IsHalted (M.stepCoins input coins cfg).state)
    (h : M.AcceptsWithin input t₂ cfg) : M.AcceptsWithin input t₁ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero =>
    exact (hhalt [] rfl).elim id fun hr => absurd h (not_acceptsWithin_of_reject M input t₂ hr)
  | succ t₁ ih =>
    cases hq : M.kind cfg.state with
    | accept => exact acceptsWithin_of_accept M input (t₁ + 1) hq
    | reject => exact absurd h (not_acceptsWithin_of_reject M input t₂ hq)
    | existential | universal =>
      cases t₂ with
      | zero => simp only [AcceptsWithin, hq, reduceCtorEq] at h
      | succ t₂ =>
        simp only [AcceptsWithin, hq] at h ⊢
        first
        | exact h.imp fun b hb => ih (fun bs hbs => hhalt (b :: bs) (by grind)) hb
        | exact fun b => ih (fun bs hbs => hhalt (b :: bs) (by grind)) (h b)

/-- Once every `t₁`-coin path from `cfg` halts, acceptance within any `t₂ ≥ t₁` steps is equivalent
to acceptance within `t₁` steps. -/
theorem acceptsWithin_iff_of_halted (M : RandomAccessAltMachine k State) (input : List Bool)
    {t₁ t₂ : ℕ} {cfg : RandomAccessAltCfg k State} (ht : t₁ ≤ t₂)
    (hhalt : ∀ coins : List Bool,
      coins.length = t₁ → M.IsHalted (M.stepCoins input coins cfg).state) :
    M.AcceptsWithin input t₂ cfg ↔ M.AcceptsWithin input t₁ cfg :=
  ⟨M.acceptsWithin_of_halted_stepCoins input hhalt, M.acceptsWithin_mono input ht⟩

/-- Extend a machine's time bound from `t₁` to `t₂ ≥ t₁` once every `t₁`-coin path halts within
`alt` alternations. -/
theorem stepCoins_altCount_extend
    (M : RandomAccessAltMachine k State) (input : List Bool) {t₁ t₂ alt : ℕ}
    {cfg : RandomAccessAltCfg k State} (ht : t₁ ≤ t₂)
    (h : ∀ coins : List Bool, coins.length = t₁ →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt) :
    ∀ coins : List Bool, coins.length = t₂ →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt := by
  intro coins hlen
  obtain ⟨hh, ha⟩ := h (coins.take t₁) (by simp only [List.length_take]; omega)
  rw [← List.take_append_drop t₁ coins, stepCoins_append, stepCoins_of_halted M input _ hh,
    altCount_append, altCount_of_halted M input _ hh, Nat.add_zero]
  exact ⟨hh, ha⟩

/-- One step increments the `steps` counter by at most `1`. -/
theorem next_steps_le (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State) :
    (M.next input b cfg).steps ≤ cfg.steps + 1 := by
  unfold next; cases M.kind cfg.state <;> simp only [le_rfl, Nat.le_succ]

/-- One step preserves the index-tape support invariant (`indexPos ≤ steps` and blank above
`steps`). -/
private theorem index_support_invariant (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.next input b cfg).indexPos ≤ (M.next input b cfg).steps ∧
    ∀ z : ℤ, ((M.next input b cfg).steps : ℤ) ≤ z → (M.next input b cfg).indexTape z = none := by
  unfold next
  cases M.kind cfg.state with
  | accept | reject => exact ⟨hpos, hsupp⟩
  | existential | universal =>
    have hd : ((M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b).indexDir : ℤ) ≤ 1 := by
      cases (M.tr _ _ _ _ _).indexDir <;> decide
    exact ⟨by dsimp only; push_cast; omega, fun z hz => by
      dsimp only at hz ⊢; rw [Function.update_of_ne (by push_cast at hz; omega)]
      exact hsupp z (by push_cast at hz; omega)⟩

/-- Multi-step coin replay preserves the index-tape support invariant. -/
theorem stepCoins_index_support (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.stepCoins input coins cfg).indexPos ≤ (M.stepCoins input coins cfg).steps ∧
    ∀ z : ℤ, ((M.stepCoins input coins cfg).steps : ℤ) ≤ z →
      (M.stepCoins input coins cfg).indexTape z = none := by
  induction coins generalizing cfg with
  | nil => exact ⟨hpos, hsupp⟩
  | cons b bs ih =>
    obtain ⟨hp', hs'⟩ := M.index_support_invariant input b cfg hpos hsupp
    exact ih _ hp' hs'

/-- Simulation along a state embedding: if `M₂` embeds `M₁` via `f` preserving `kind` and `tr`,
then `next`, `stepCoins`, `altCount`, and `AcceptsWithin` commute with `mapState f`. -/
theorem embed_sim {S₁ S₂ : Type}
    (M₁ : RandomAccessAltMachine k S₁) (M₂ : RandomAccessAltMachine k S₂) (f : S₁ → S₂)
    (hkind : ∀ q, M₂.kind (f q) = M₁.kind q)
    (htr : ∀ q ib is ws b, M₂.tr (f q) ib is ws b = (M₁.tr q ib is ws b).mapState f)
    (input : List Bool) :
    (∀ b cfg, M₂.next input b (cfg.mapState f) = (M₁.next input b cfg).mapState f) ∧
    (∀ coins cfg, M₂.stepCoins input coins (cfg.mapState f) =
      (M₁.stepCoins input coins cfg).mapState f) ∧
    (∀ coins cfg, M₂.altCount input coins (cfg.mapState f) = M₁.altCount input coins cfg) ∧
    (∀ t cfg, M₂.AcceptsWithin input t (cfg.mapState f) ↔ M₁.AcceptsWithin input t cfg) := by
  have hnext (b : Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.next input b (cfg.mapState f) = (M₁.next input b cfg).mapState f := by
    unfold next; simp only [RandomAccessAltCfg.mapState, hkind]
    cases M₁.kind cfg.state with
    | accept | reject => rfl
    | existential | universal =>
      simp only [RandomAccessAltCfg.indexAddr]; rw [htr]; rfl
  refine ⟨hnext, fun coins cfg => ?_, fun coins cfg => ?_, fun t cfg => ?_⟩
  · induction coins generalizing cfg with
    | nil => rfl | cons b bs ih => simp only [stepCoins_cons, hnext, ih]
  · induction coins generalizing cfg with
    | nil => rfl
    | cons b bs ih =>
      rw [altCount_cons, altCount_cons, hnext, ih]
      simp only [altStep, RandomAccessAltCfg.mapState, hkind]
  · induction t generalizing cfg with
    | zero => simp only [acceptsWithin_zero, RandomAccessAltCfg.mapState, hkind]
    | succ t ih =>
      simp only [AcceptsWithin, RandomAccessAltCfg.mapState, hkind]
      cases M₁.kind cfg.state with
      | accept | reject => exact Iff.rfl
      | existential => exact exists_congr fun b => by rw [← RandomAccessAltCfg.mapState, hnext, ih]
      | universal => exact forall_congr' fun b => by rw [← RandomAccessAltCfg.mapState, hnext, ih]

end RandomAccessAltMachine

/-- **Bounded-alternation logarithmic random-access time (`ATIME_{O(1)}(O(log n))`)**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
languages decided by a finite-state random-access alternating machine in `O(log n)` steps and
`O(1)` alternations along every computation path. -/
@[expose] def BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (M : RandomAccessAltMachine k State) (c₁ c₂ alt : ℕ),
    M.DecidesInTimeAndAlt enc A (fun a => c₁ * (Nat.log2 (enc a).length + 1) + c₂) alt}

/-! ### Index-tape decoding properties -/

/-- Every bit returned by `readIndexBits` at offset `j` equals `tape (i + j)`. -/
private theorem readIndexBits_getElem?_eq (tape : ℤ → Option Bool) (fuel i j : ℕ) {b : Bool}
    (hj : (readIndexBits tape fuel i)[j]? = some b) :
    tape (i + j : ℕ) = some b := by
  induction fuel generalizing i j with
  | zero => simp only [readIndexBits_zero, List.getElem?_nil, reduceCtorEq] at hj
  | succ fuel ih =>
    simp only [readIndexBits] at hj
    cases hti : tape i with
    | none => simp only [hti, List.getElem?_nil, reduceCtorEq] at hj
    | some a =>
      cases j with
      | zero => simp_all
      | succ j =>
        simp only [hti, List.getElem?_cons_succ] at hj
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using ih (i + 1) j hj

/-- Indexing `readIndexBits` within its length recovers the corresponding tape cell. -/
theorem readIndexBits_getElem_eq (tape : ℤ → Option Bool) (fuel i j : ℕ)
    (hj : j < (readIndexBits tape fuel i).length) :
    tape (i + j : ℕ) = some ((readIndexBits tape fuel i)[j]'hj) :=
  readIndexBits_getElem?_eq tape fuel i j (List.getElem?_eq_getElem hj)

/-- If some cell within `fuel` steps of `i` is blank, `readIndexBits` stops at a blank cell. -/
theorem readIndexBits_end_eq_none (tape : ℤ → Option Bool) (fuel i : ℕ)
    (hnone : ∃ m < fuel, tape (i + m : ℕ) = none) :
    tape (i + (readIndexBits tape fuel i).length : ℕ) = none := by
  induction fuel generalizing i with
  | zero => obtain ⟨_, hm, _⟩ := hnone; omega
  | succ fuel ih =>
    obtain ⟨m, hm, htm⟩ := hnone; simp only [readIndexBits]
    cases ht : tape i with
    | none => simp only [List.length_nil, Nat.add_zero, ht]
    | some _ =>
      cases m with
      | zero => simp_all
      | succ m =>
        simp only [List.length_cons]
        simpa only [Nat.add_assoc, Nat.add_comm 1] using
          ih (i + 1) ⟨m, by omega, by simpa only [Nat.add_assoc, Nat.add_comm 1 m] using htm⟩

/-- Uniqueness of the maximal non-blank prefix decoded by `readIndexBits`. -/
theorem readIndexBits_spec_unique (tape : ℤ → Option Bool) (fuel : ℕ)
    (L : ℕ) (hL : L < fuel) (hEnd : tape (L : ℤ) = none)
    (hPre : ∀ c < L, tape (c : ℤ) ≠ none) :
    (readIndexBits tape fuel 0).length = L ∧
    ∀ c < L, tape (c : ℤ) = some ((readIndexBits tape fuel 0).getD c false) := by
  have hlen : (readIndexBits tape fuel 0).length = L := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hPre _ hlt (by simpa only [zero_add] using
        readIndexBits_end_eq_none tape fuel 0 ⟨L, hL, by simpa only [zero_add] using hEnd⟩)
    · have h1 := readIndexBits_getElem_eq tape fuel 0 L hgt
      simp only [zero_add, hEnd, reduceCtorEq] at h1
  refine ⟨hlen, fun c hc => ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hc), Option.getD_some]
  simpa only [zero_add] using readIndexBits_getElem_eq tape fuel 0 c (hlen ▸ hc)

/-! ### Little-endian tape encoding (`tapeBits`) and streaming comparison (`foldCmp`) -/

/-- Canonical `L`-bit little-endian tape image of `v : ℕ` on cells `0 .. L - 1` (`none` elsewhere).
-/
@[expose] def tapeBits (L v : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < L then some (v.testBit z.toNat) else none

/-- Zero-width `tapeBits` is blank everywhere. -/
@[simp]
theorem tapeBits_zero (v : ℕ) : tapeBits 0 v = fun _ => none :=
  funext fun _ => by simp only [tapeBits, ite_eq_right_iff]; omega

/-- Reading `tapeBits L v` at `i < L` yields `v.testBit i`. -/
@[simp]
theorem tapeBits_at {L v i : ℕ} (hi : i < L) :
    tapeBits L v (i : ℤ) = some (v.testBit i) := by
  simp only [tapeBits, Int.natCast_nonneg, Int.ofNat_lt.mpr hi, and_self, ↓reduceIte,
    Int.toNat_natCast]

/-- Reading `tapeBits L v` outside `[0, L)` yields `none`. -/
theorem tapeBits_none {L v : ℕ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < L)) :
    tapeBits L v z = none := ite_eq_right_iff.mpr fun h => absurd h hz

/-- Reading `tapeBits L v` with fuel `hf : L ≤ fuel` yields its `L` little-endian bits. -/
theorem readIndexBits_tapeBits (L v fuel : ℕ) (hf : L ≤ fuel) :
    readIndexBits (tapeBits L v) fuel 0 = List.ofFn (fun i : Fin L => v.testBit i.val) := by
  have aux (m : ℕ) : ∀ i k : ℕ, k ≤ m →
      readIndexBits (tapeBits (i + k) v) m i =
        List.ofFn (fun j : Fin k => v.testBit (i + j.val)) := by
    induction m with
    | zero => intro i k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; rfl
    | succ m ih =>
      rintro i (_ | k) hk
      · simp only [readIndexBits, List.ofFn_zero,
          tapeBits_none (by omega : ¬ (0 ≤ (i : ℤ) ∧ (i : ℤ) < (i + 0 : ℕ)))]
      · simp only [readIndexBits, tapeBits_at (by omega : i < i + (k + 1)), List.ofFn_succ,
          Fin.val_zero, Nat.add_zero, Fin.val_succ]
        rw [show i + (k + 1) = (i + 1) + k by omega, ih (i + 1) k (by omega)]
        exact congrArg (v.testBit i :: ·) (congrArg List.ofFn (funext fun j => by congr 1; omega))
  simpa only [Nat.zero_add] using aux fuel 0 L hf

/-- `lsbValue` of `readIndexBits` over `tapeBits L v` recovers `v` when `v < 2 ^ L`. -/
@[simp]
theorem lsbValue_readIndexBits_tapeBits {L v fuel : ℕ} (hf : L ≤ fuel) (hv : v < 2 ^ L) :
    lsbValue (readIndexBits (tapeBits L v) fuel 0) = v := by
  rw [readIndexBits_tapeBits L v fuel hf, ← lowBits_eq_ofFn, lsbValue_lowBits hv]

/-- `tapeBits L` depends only on the residue modulo `2 ^ L`. -/
theorem tapeBits_eq_of_mod_eq {L u v : ℕ} (h : u % 2 ^ L = v % 2 ^ L) :
    tapeBits L u = tapeBits L v := funext fun z => by
  simp only [tapeBits]; split_ifs with hz
  · have hr (x : ℕ) : x.testBit z.toNat = (x % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : z.toNat < L), Bool.true_and]
    rw [hr u, hr v, h]
  · rfl

/-- Writing bit `i` of `v` at cell `i` extends `tapeBits i v` to `tapeBits (i + 1) v`. -/
@[simp]
theorem tapeBits_update_bit {i v : ℕ} :
    Function.update (tapeBits i v) (i : ℤ) (some (v.testBit i)) = tapeBits (i + 1) v :=
  funext fun z => by
    by_cases hz : z = (i : ℤ)
    · simp only [hz, Function.update_self, tapeBits_at (Nat.lt_succ_self i)]
    · rw [Function.update_of_ne hz]
      simp only [tapeBits, show (0 ≤ z ∧ z < (i : ℕ)) ↔ (0 ≤ z ∧ z < (i + 1 : ℕ)) by omega]

/-- Erasing cell `i` shrinks `tapeBits (i + 1) v` back to `tapeBits i v`. -/
@[simp]
theorem tapeBits_update_none {i v : ℕ} :
    Function.update (tapeBits (i + 1) v) (i : ℤ) none = tapeBits i v :=
  funext fun z => by
    by_cases hz : z = (i : ℤ)
    · subst hz; rw [Function.update_self, tapeBits_none (by omega)]
    · rw [Function.update_of_ne hz]
      simp only [tapeBits, show (0 ≤ z ∧ z < (i + 1 : ℕ)) ↔ (0 ≤ z ∧ z < (i : ℕ)) by omega]

/-- Updating a single cell `j < L` transitions `tapeBits L u` to `tapeBits L v`. -/
theorem tapeBits_update_cell {L u v j : ℕ} {b : Bool} (hj : j < L)
    (hb : v.testBit j = b) (hrest : ∀ i < L, i ≠ j → v.testBit i = u.testBit i) :
    Function.update (tapeBits L u) (j : ℤ) (some b) = tapeBits L v :=
  funext fun z => by
    by_cases hz : z = (j : ℤ)
    · subst hz; rw [Function.update_self, tapeBits_at hj, hb]
    · rw [Function.update_of_ne hz]
      by_cases hL : 0 ≤ z ∧ z < (L : ℕ)
      · simp only [tapeBits, hL, hrest z.toNat (by omega) (by omega)]
      · simp only [tapeBits_none hL]

/-- Writing `true` at cell `r` of a zero-filled `r`-bit tape yields `tapeBits (r + 1) (2 ^ r)`. -/
theorem tapeBits_update_pow_two (r : ℕ) :
    Function.update (tapeBits r 0) (r : ℤ) (some true) = tapeBits (r + 1) (2 ^ r) := by
  rw [tapeBits_eq_of_mod_eq (v := 2 ^ r) (by simp only [Nat.zero_mod, Nat.mod_self]),
    ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ r).testBit r = true),
    tapeBits_update_bit]

/-- LSB-first streaming comparison update (`b₁` vs `b₂`, higher bits override lower bits). -/
@[expose] def updateCmp (cmp : Ordering) (b₁ b₂ : Bool) : Ordering :=
  if b₁ = b₂ then cmp else if b₁ then .gt else .lt

/-- Little-endian `k`-bit fold producing `Ord.compare (u % 2 ^ k) (v % 2 ^ k)`. -/
@[expose] def foldCmp (u v : ℕ) : ℕ → Ordering
  | 0 => .eq
  | k + 1 => updateCmp (foldCmp u v k) (u.testBit k) (v.testBit k)

/-- Zero-bit `foldCmp` returns `Ordering.eq`. -/
@[simp]
theorem foldCmp_zero (u v : ℕ) : foldCmp u v 0 = .eq := rfl

/-- Step equation for `foldCmp`. -/
@[simp]
theorem foldCmp_succ (u v k : ℕ) :
    foldCmp u v (k + 1) = updateCmp (foldCmp u v k) (u.testBit k) (v.testBit k) := rfl

/-- `foldCmp u v k` equals `Ord.compare (u % 2 ^ k) (v % 2 ^ k)`. -/
theorem foldCmp_eq_compare (u v k : ℕ) :
    foldCmp u v k = Ord.compare (u % 2 ^ k) (v % 2 ^ k) := by
  induction k with
  | zero => simp only [foldCmp_zero, pow_zero, Nat.mod_one]; rfl
  | succ k ih =>
    rw [foldCmp_succ, ih, Nat.mod_two_pow_succ_testBit, Nat.mod_two_pow_succ_testBit]
    have hu_lt : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hv_lt : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    cases u.testBit k <;> cases v.testBit k <;>
      simp only [updateCmp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, Ord.compare,
        compareOfLessAndEq] <;>
      split_ifs <;> first | rfl | omega

/-! ### Tape-head shift helper -/

/-- Shifting head positions on all tapes satisfying predicate `P` by `d`, leaving others fixed. -/
theorem workPos_shift_pred {k : ℕ} (P : Fin k → Prop) [DecidablePred P]
    (p r : ℤ) (q : Fin k → ℤ) (d : SignType) (h : p + (d : ℤ) = r) :
    (fun j : Fin k => (if P j then p else q j) + ((if P j then d else 0 : SignType) : ℤ)) =
      fun j => if P j then r else q j := funext fun _ => by
  split_ifs <;> simp only [h, SignType.coe_zero, add_zero]

end Cslib.Complexity
