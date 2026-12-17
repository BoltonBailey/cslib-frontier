/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy
public import CslibFrontier.Foundations.Data.BitString.Counter
public import Mathlib.Basic.Sign.Defs
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import CslibFrontier.Logics.FirstOrder.Ordered.BitSum
import CslibFrontier.Logics.FirstOrder.Ordered.Division
import CslibFrontier.Logics.FirstOrder.Ordered.Packing
import CslibFrontier.Tactic.FirstOrder
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Random-access alternating logarithmic time (`BoundedAltLogTime = LH`)

This module formalizes random-access alternating Turing machines with bounded alternations and
logarithmic time (`Cslib.Complexity.RandomAccessAltMachine`, `Cslib.Complexity.BoundedAltLogTime`),
matching [BarringtonImmermanStraubing1990] and [Immerman1999, Theorem 5.30], and
proves the complete Barrington–Immerman–Straubing machine characterization of the logarithmic-time
hierarchy `BoundedAltLogTime enc = LH enc` (`Cslib.Complexity.BoundedAltLogTime_eq_LH`).

## Machine model

A `RandomAccessAltMachine k State` has `k` binary read-write work tapes, one binary read-write
index (address) tape over `Option Bool` (where `none` is blank), and a finite state set whose
states are classified as `existential`, `universal`, `accept`, or `reject`. Unlike sequential
multi-tape machines (`Turing.MultiTapeATM`), the input `x : List Bool` is accessed solely by
random-access query `x[addr]?`, where `addr : ℕ` is the little-endian natural number encoded by
the maximal contiguous non-blank prefix on the index tape starting at cell `0`.

A language lies in `BoundedAltLogTime enc` when some finite-state `RandomAccessAltMachine`
decides it within time `c₁ * (Nat.log2 |enc a| + 1) + c₂` and at most `alt` alternations between
`existential` and `universal` states along every computation path.

## Proof outline

1. **Internal `FO(≤, BIT)` packed-stream engine**:
   in a canonical ordered universe `Fin n` with `h = Nat.log2 (n - 1)`, a fixed tuple of `B`
   universe elements stores `B * h = Ω(log n)` bits via `Ordered.packedBit`. Using `Ordered.bitSum`
   on per-word masked prefixes, prefix-counting formulas count set bits in `[0, t)`, which computes
   exact tape head positions `R(t) - L(t)` and last-write cell contents in plain `FO(≤, BIT)`.
2. **`BoundedAltLogTime ⊆ LH`**:
   decompose an `alt`-alternation `O(log n)`-step computation into `alt + 1` single-mode phases.
   Each phase existentially or universally quantifies a packed trace `tr` on `[0, t_next]`
   extending the previous phase's trace `[0, t_prev]`, checking transition legality, work/index tape
   last-write consistency, and random-access queries `x[addr]?` via `Ordered.bit` and
   `wordLanguage`.
   Finitely many small lengths `2 ≤ n < N₀` are handled by a finite disjunction `smallWordFormula`.
3. **`LH ⊆ BoundedAltLogTime`**:
   convert an ordered first-order sentence over `language (wordLanguage Bool)` to negation normal
   form (`NNF`) and compile it compositionally into a `RandomAccessAltMachine`. On `n ≥ 2`, the
   machine first computes `n - 1` in little-endian binary via exponential doubling plus binary
   search
   in `O(log n)` deterministic steps, then evaluates `∃`/`∀` by guessing `L`-bit values `≤ n - 1`,
   `∧`/`∨` by single universal/existential branches, and atomic `=`, `≤`, `<`, `P_b`, and `BIT`
   deterministically in `O(log n)` steps (evaluating `BIT(u, v)` via an amortized `O(L)` binary
   decrement counter).

## Main definitions

* `Cslib.Complexity.AltStateKind`: state mode (`existential`, `universal`, `accept`, `reject`).
* `Cslib.Complexity.RandomAccessAltAction`, `Cslib.Complexity.RandomAccessAltMachine`,
  `Cslib.Complexity.RandomAccessAltCfg`: random-access alternating Turing machines and their
  configurations.
* `Cslib.Complexity.BoundedAltLogTime`: languages decided in `O(1)` alternations and `O(log n)`
  random-access time.
* `Cslib.Complexity.DetRun`, `Cslib.Complexity.DetExRun`, `Cslib.Complexity.GuessRun`:
  deterministic phase and coin-guessing run combinators.
* `Cslib.Complexity.tapeBits`, `Cslib.Complexity.updateCmp`, `Cslib.Complexity.foldCmp`:
  little-endian tape encodings and streaming comparison.
* `Cslib.Complexity.FindMaxSt`, `Cslib.Complexity.FindMaxSpec`:
  shared `O(log n)` input-length discovery prefix.

## Main results

* `Cslib.Complexity.BoundedAltLogTime_eq_LH`: `BoundedAltLogTime enc = LH enc` for every binary
  encoding `enc : α ↪ List Bool` (in particular `BoundedAltLogTime encBits = LH encBits`), the
  binary-word (`wordLanguage Bool`) case of [Immerman1999, Theorem 5.30].

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990].
* [N. Immerman, *Descriptive Complexity*][Immerman1999], Theorem 5.30 (Section 5.5, p. 112).
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999].
-/

public section

open FirstOrder Language Structure
open Cslib Cslib.BitString Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO (wordLanguage wordStructure)
open scoped BigOperators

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

namespace RandomAccessAltCfg

/-- The natural-number address currently encoded on the index tape in little-endian binary. -/
@[expose] def indexAddr {k : ℕ} {State : Type} (cfg : RandomAccessAltCfg k State) : ℕ :=
  lsbValue (readIndexBits cfg.indexTape (cfg.steps + 1) 0)

end RandomAccessAltCfg

namespace RandomAccessAltMachine

variable {k : ℕ} {State : Type}

/-- Whether state `q` is a halting (`accept` or `reject`) state. -/
@[expose] def IsHalted (M : RandomAccessAltMachine k State) (q : State) : Prop :=
  M.kind q = .accept ∨ M.kind q = .reject

/-- Initial configuration with blank tapes, heads at `0`, and `steps = 0`. -/
@[expose] def initCfg (M : RandomAccessAltMachine k State) : RandomAccessAltCfg k State where
  state := M.q₀
  indexTape := fun _ => none
  indexPos := 0
  workTapes := fun _ _ => none
  workTapePos := fun _ => 0
  steps := 0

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
  unfold RandomAccessAltMachine.next
  rcases h with h | h <;> simp only [h]

/-- A halted configuration is fixed by `RandomAccessAltMachine.stepCoins`. -/
theorem stepCoins_of_halted (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.stepCoins input coins cfg = cfg := by
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    rw [RandomAccessAltMachine.stepCoins, next_of_halted M input b h, ih]

/-- `RandomAccessAltMachine.stepCoins` composes along list concatenation. -/
theorem stepCoins_append (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.stepCoins input (l₁ ++ l₂) cfg = M.stepCoins input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- `RandomAccessAltMachine.altCount` adds along list concatenation. -/
theorem altCount_append (M : RandomAccessAltMachine k State)
    {input : List Bool} (l₁ l₂ : List Bool) (cfg : RandomAccessAltCfg k State) :
    M.altCount input (l₁ ++ l₂) cfg =
      M.altCount input l₁ cfg + M.altCount input l₂ (M.stepCoins input l₁ cfg) := by
  induction l₁ generalizing cfg with
  | nil => simp only [List.nil_append, RandomAccessAltMachine.altCount, zero_add,
      RandomAccessAltMachine.stepCoins]
  | cons b bs ih =>
    simp only [List.cons_append, RandomAccessAltMachine.altCount, RandomAccessAltMachine.stepCoins,
      ih, Nat.add_assoc]

/-- A halted configuration incurs zero further alternations. -/
theorem altCount_of_halted (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) {cfg : RandomAccessAltCfg k State}
    (h : M.IsHalted cfg.state) : M.altCount input coins cfg = 0 := by
  induction coins with
  | nil => rfl
  | cons b bs ih =>
    rw [RandomAccessAltMachine.altCount, next_of_halted M input b h, ih]
    rcases h with h | h <;> simp only [RandomAccessAltMachine.altStep, h, Nat.add_zero]

/-- Accepting states accept within any step bound. -/
theorem acceptsWithin_of_accept (M : RandomAccessAltMachine k State)
    (input : List Bool) (t : ℕ) {cfg : RandomAccessAltCfg k State}
    (h : M.kind cfg.state = .accept) : M.AcceptsWithin input t cfg := by
  cases t with
  | zero => exact h
  | succ t => simp only [RandomAccessAltMachine.AcceptsWithin, h]

/-- Rejecting states do not accept within any step bound. -/
theorem not_acceptsWithin_of_reject
    (M : RandomAccessAltMachine k State) (input : List Bool) (t : ℕ)
    {cfg : RandomAccessAltCfg k State} (h : M.kind cfg.state = .reject) :
    ¬ M.AcceptsWithin input t cfg := by
  cases t with
  | zero => simp only [RandomAccessAltMachine.AcceptsWithin, h, reduceCtorEq, not_false_eq_true]
  | succ t => simp only [RandomAccessAltMachine.AcceptsWithin, h, not_false_eq_true]

/-- Acceptance within `t₁` steps is monotone in the time bound `t₁ ≤ t₂`. -/
theorem acceptsWithin_mono (M : RandomAccessAltMachine k State)
    (input : List Bool) {t₁ t₂ : ℕ} {cfg : RandomAccessAltCfg k State}
    (ht : t₁ ≤ t₂) (h : M.AcceptsWithin input t₁ cfg) : M.AcceptsWithin input t₂ cfg := by
  induction t₁ generalizing t₂ cfg with
  | zero => exact acceptsWithin_of_accept M input t₂ h
  | succ t₁ ih =>
    obtain ⟨t₂, rfl⟩ : ∃ m, t₂ = m + 1 := ⟨t₂ - 1, by omega⟩
    simp only [RandomAccessAltMachine.AcceptsWithin] at h ⊢
    cases hq : M.kind cfg.state with
    | accept => trivial
    | reject => simp only [hq] at h
    | existential =>
      simp only [hq] at h
      exact h.imp fun b hb => ih (by omega) hb
    | universal =>
      simp only [hq] at h
      exact fun b => ih (by omega) (h b)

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
    rcases hhalt [] rfl with ha | hr
    · exact ha
    · exact absurd h (not_acceptsWithin_of_reject M input t₂ hr)
  | succ t₁ ih =>
    cases hq : M.kind cfg.state with
    | accept => exact acceptsWithin_of_accept M input (t₁ + 1) hq
    | reject => exact absurd h (not_acceptsWithin_of_reject M input t₂ hq)
    | existential =>
      cases t₂ with
      | zero => simp only [RandomAccessAltMachine.AcceptsWithin, hq, reduceCtorEq] at h
      | succ t₂ =>
        simp only [RandomAccessAltMachine.AcceptsWithin, hq] at h ⊢
        obtain ⟨b, hb⟩ := h
        exact ⟨b, ih (fun bs hbs => hhalt (b :: bs) (by simp only [List.length_cons, hbs])) hb⟩
    | universal =>
      cases t₂ with
      | zero => simp only [RandomAccessAltMachine.AcceptsWithin, hq, reduceCtorEq] at h
      | succ t₂ =>
        simp only [RandomAccessAltMachine.AcceptsWithin, hq] at h ⊢
        intro b
        exact ih (fun bs hbs => hhalt (b :: bs) (by simp only [List.length_cons, hbs])) (h b)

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
  have hsp : coins = coins.take t₁ ++ coins.drop t₁ := (List.take_append_drop t₁ coins).symm
  have hlen1 : (coins.take t₁).length = t₁ := by rw [List.length_take]; omega
  obtain ⟨hh, ha⟩ := h _ hlen1
  rw [hsp, stepCoins_append, stepCoins_of_halted M input _ hh, altCount_append,
    altCount_of_halted M input _ hh, Nat.add_zero]
  exact ⟨hh, ha⟩

end RandomAccessAltMachine

open RandomAccessAltMachine (next_of_halted stepCoins_of_halted stepCoins_append altCount_append
  altCount_of_halted acceptsWithin_mono acceptsWithin_of_halted_stepCoins
  stepCoins_altCount_extend acceptsWithin_of_accept not_acceptsWithin_of_reject)

/-- **Bounded-alternation logarithmic random-access time (`ATIME_{O(1)}(O(log n))`)**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
languages decided by a finite-state random-access alternating machine in `O(log n)` steps and
`O(1)` alternations along every computation path. -/
@[expose] def BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (M : RandomAccessAltMachine k State) (c₁ c₂ alt : ℕ),
    M.DecidesInTimeAndAlt enc A (fun a => c₁ * (Nat.log2 (enc a).length + 1) + c₂) alt}

/-! ### Basic properties of index-tape decoding and `RandomAccessAltMachine` runs -/

private theorem readIndexBits_getElem?_eq (tape : ℤ → Option Bool) (fuel i j : ℕ) {b : Bool}
    (hj : (readIndexBits tape fuel i)[j]? = some b) :
    tape (i + j : ℕ) = some b := by
  induction fuel generalizing i j with
  | zero => simp only [readIndexBits, List.getElem?_nil, reduceCtorEq] at hj
  | succ fuel ih =>
    simp only [readIndexBits] at hj
    cases hti : tape i with
    | none => simp only [hti, List.getElem?_nil, reduceCtorEq] at hj
    | some a =>
      simp only [hti] at hj
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        simp only [Nat.add_zero, hti, hj]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        have hrec := ih (i + 1) j hj
        have heq : (i + 1 + j : ℕ) = (i + (j + 1) : ℕ) := by omega
        rwa [heq] at hrec

private theorem readIndexBits_getElem_eq (tape : ℤ → Option Bool) (fuel i j : ℕ)
    (hj : j < (readIndexBits tape fuel i).length) :
    tape (i + j : ℕ) = some ((readIndexBits tape fuel i)[j]'hj) :=
  readIndexBits_getElem?_eq tape fuel i j (List.getElem?_eq_getElem hj)

private theorem readIndexBits_end_eq_none (tape : ℤ → Option Bool) (fuel i : ℕ)
    (hnone : ∃ m < fuel, tape (i + m : ℕ) = none) :
    tape (i + (readIndexBits tape fuel i).length : ℕ) = none := by
  induction fuel generalizing i with
  | zero => obtain ⟨m, hm, _⟩ := hnone; omega
  | succ fuel ih =>
    obtain ⟨m, hm, htm⟩ := hnone
    simp only [readIndexBits]
    cases ht : tape i with
    | none => simp only [List.length_nil, Nat.add_zero, ht]
    | some b =>
      cases m with
      | zero => simp only [Nat.add_zero] at htm; rw [ht] at htm; cases htm
      | succ m =>
        simp only [List.length_cons]
        have hrec := ih (i + 1) ⟨m, by omega, by
          simpa only [Nat.add_assoc, Nat.add_comm 1 m] using htm⟩
        simpa only [Nat.add_assoc, Nat.add_comm 1] using hrec

private theorem readIndexBits_spec_unique (tape : ℤ → Option Bool) (fuel : ℕ)
    (L : ℕ) (hL : L < fuel) (hEnd : tape (L : ℤ) = none)
    (hPre : ∀ c < L, tape (c : ℤ) ≠ none) :
    (readIndexBits tape fuel 0).length = L ∧
    ∀ c < L, tape (c : ℤ) = some ((readIndexBits tape fuel 0).getD c false) := by
  have hlen : (readIndexBits tape fuel 0).length = L := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h0 := readIndexBits_end_eq_none tape fuel 0 ⟨L, hL, by simpa only [zero_add] using hEnd⟩
      simp only [zero_add] at h0
      exact hPre _ hlt h0
    · have h1 := readIndexBits_getElem_eq tape fuel 0 L hgt
      simp only [zero_add] at h1
      rw [hEnd] at h1
      cases h1
  refine ⟨hlen, fun c hc => ?_⟩
  have hcl : c < (readIndexBits tape fuel 0).length := hlen ▸ hc
  have hg := readIndexBits_getElem_eq tape fuel 0 c hcl
  simp only [zero_add] at hg
  rw [List.getD_eq_getElem _ _ hcl]
  exact hg

private theorem next_steps_le {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State) :
    (M.next input b cfg).steps ≤ cfg.steps + 1 := by
  unfold RandomAccessAltMachine.next
  cases M.kind cfg.state <;> simp only [le_rfl, Nat.le_succ]

private theorem index_support_invariant {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.next input b cfg).indexPos ≤ (M.next input b cfg).steps ∧
    ∀ z : ℤ, ((M.next input b cfg).steps : ℤ) ≤ z → (M.next input b cfg).indexTape z = none := by
  unfold RandomAccessAltMachine.next
  cases M.kind cfg.state with
  | accept | reject => exact ⟨hpos, hsupp⟩
  | existential | universal =>
    dsimp only
    constructor
    · have hd : (((M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) b).indexDir : ℤ)) ≤ 1 := by
        cases (M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) b).indexDir <;> decide
      push_cast
      omega
    · intro z hz
      have hne : z ≠ cfg.indexPos := by push_cast at hz; omega
      rw [Function.update_of_ne hne]
      exact hsupp z (by push_cast at hz; omega)

private theorem stepCoins_index_support {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (coins : List Bool) (cfg : RandomAccessAltCfg k State)
    (hpos : cfg.indexPos ≤ cfg.steps)
    (hsupp : ∀ z : ℤ, (cfg.steps : ℤ) ≤ z → cfg.indexTape z = none) :
    (M.stepCoins input coins cfg).indexPos ≤ (M.stepCoins input coins cfg).steps ∧
    ∀ z : ℤ, ((M.stepCoins input coins cfg).steps : ℤ) ≤ z →
      (M.stepCoins input coins cfg).indexTape z = none := by
  induction coins generalizing cfg with
  | nil => exact ⟨hpos, hsupp⟩
  | cons b bs ih =>
    obtain ⟨hp', hs'⟩ := index_support_invariant M input b cfg hpos hsupp
    exact ih _ hp' hs'

/-! ### Internal `FO(≤, BIT)` packed-stream prefix counting and tape-tracking helpers -/

namespace LogTimeFO

/-- Realization of `packedBit` in terms of `readPackedBit`. -/
private theorem realize_packedBit_iff {L : Language} {n B : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {α : Type*} (h : (language L).Term α)
    (w : Fin B → (language L).Term α) (a : (language L).Term α) (v : α → Fin n) :
    (packedBit L h w a).Realize v ↔
      readPackedBit (h.realize v).val (fun r => ((w r).realize v).val) (a.realize v).val = true :=
        by
  rw [realize_packedBit, readPackedBit, decide_eq_true_eq]
  constructor
  · rintro ⟨r, b, heq, hbh, hbit⟩
    exact ⟨r, ⟨b.val, hbh⟩, heq, hbit⟩
  · rintro ⟨r, b, heq, hbit⟩
    exact ⟨r, ⟨b.val, lt_trans b.isLt (h.realize v).isLt⟩, heq, b.isLt, hbit⟩

/-- Fixed-arity sum formula `z = ∑ r : Fin B, c r` over `Ordered.addEq`. -/
private noncomputable def sumFinEq (L : Language) :
    (B : ℕ) → {α : Type*} → (Fin B → (language L).Term α) → (language L).Term α →
      (language L).Formula α
  | 0, _, _, z => natEq L 0 z
  | B + 1, _, c, z => Formula.iExs Unit
      (sumFinEq L B (fun r => (c r.castSucc).relabel Sum.inl) (.var (.inr ())) ⊓
        addEq L (.var (.inr ())) ((c (Fin.last B)).relabel Sum.inl) (z.relabel Sum.inl))

/-- Realization of `sumFinEq`: exact natural-number sum over `Fin B`. -/
private theorem realize_sumFinEq {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (c : Fin B → (language L).Term α) (z : (language L).Term α)
    (v : α → Fin n) :
    (sumFinEq L B c z).Realize v ↔ (z.realize v).val = ∑ r : Fin B, ((c r).realize v).val := by
  induction B generalizing α with
  | zero =>
    fo_simp [sumFinEq, Finset.univ_eq_empty, Finset.sum_empty]
  | succ B ih =>
    fo_simp [sumFinEq, ih, Fin.sum_univ_castSucc]
    constructor
    · rintro ⟨a, ha, hadd⟩
      omega
    · intro hz
      have hlt : (∑ r : Fin B, ((c r.castSucc).realize v).val) < n := by
        have := (z.realize v).isLt
        omega
      exact ⟨fun _ => ⟨_, hlt⟩, rfl, by dsimp only; omega⟩

/-- Count set bits strictly below index `t` across `B` packed words `w : Fin B → Term α` of width
`h`, using `Ordered.bitSum` on each per-word masked prefix. -/
private noncomputable def packedPrefixCount (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (w : Fin B → (language L).Term α)
    (t z : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin B ⊕ Fin B) (
    let m := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inl r))
    let c := fun r : Fin B => Term.var (α := α ⊕ (Fin B ⊕ Fin B)) (.inr (.inr r))
    (Formula.iInf fun r : Fin B =>
      Formula.iAlls Unit (
        (bit L ((m r).relabel Sum.inl) (.var (.inr ()))).iff (
          (le L (h.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not ⊓
          bit L ((w r).relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ())) ⊓
          Formula.iExs (Fin 2) (
            scaleEq L r.val (h.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 0)) ⊓
            addEq L (.var (.inr 0)) (.var (.inl (.inr ()))) (.var (.inr 1)) ⊓
            (le L (t.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr 1))).not))) ⊓
      (bitSum L).subst ![m r, c r]) ⊓
    sumFinEq L B c (z.relabel Sum.inl))

/-- Exact prefix popcount of a `B`-word packed bit stream up to index `t`. -/
private def packedPrefixCountVal {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat

private theorem packedPrefixCount_mask_iff {B n hv tv : ℕ} (hhv_lt : hv < n)
    (hspace : B * hv < n) (wv : Fin B → ℕ) (r : Fin B) (m : Fin n) :
    (∀ b : Fin n, m.val.testBit b.val = true ↔
      b.val < hv ∧ (wv r).testBit b.val = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b.val = (u 1).val ∧
          (u 1).val < tv) ↔
    m.val = Nat.ofBits (fun b : Fin hv =>
      decide (r.val * hv + b.val < tv) && (wv r).testBit b.val) := by
  have hbit_iff {b : ℕ} (hb : b < hv) :
      (b < hv ∧ (wv r).testBit b = true ∧
        ∃ u : Fin 2 → Fin n, r.val * hv = (u 0).val ∧ (u 0).val + b = (u 1).val ∧
          (u 1).val < tv) ↔
      (decide (r.val * hv + b < tv) && (wv r).testBit b) = true := by
    have hrh : r.val * hv < n := lt_of_le_of_lt (Nat.mul_le_mul_right hv r.isLt.le) hspace
    have hrhb : r.val * hv + b < n := by
      have : r.val * hv + b < (r.val + 1) * hv := by
        rw [Nat.succ_mul]
        omega
      exact (lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)).trans hspace
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, hwb, u, h0, h1, h2⟩
      have hsum : r.val * hv + b = (u 1).val := by rw [h0, h1]
      exact ⟨hsum.symm ▸ h2, hwb⟩
    · rintro ⟨hlt, hwb⟩
      exact ⟨hb, hwb, ![⟨_, hrh⟩, ⟨_, hrhb⟩], rfl, rfl, hlt⟩
  constructor
  · intro hm
    apply Nat.eq_of_testBit_eq
    intro b
    apply Bool.eq_iff_iff.mpr
    by_cases hb : b < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hm ⟨b, lt_trans hb hhv_lt⟩, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      refine ⟨fun hbit => ?_, fun h => by cases h⟩
      have hbn : b < n := lt_trans (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.ge_two_pow_of_testBit hbit)) m.isLt
      exact absurd ((hm ⟨b, hbn⟩).mp hbit).1 hb
  · intro hm b
    rw [hm]
    by_cases hb : b.val < hv
    · rw [Nat.testBit_ofBits_lt _ _ hb, hbit_iff hb]
    · rw [Nat.testBit_ofBits_ge _ _ (Nat.le_of_not_gt hb)]
      exact ⟨fun h => (by cases h), fun ⟨h1, _⟩ => absurd h1 hb⟩

private theorem packedPrefixCount_sum_eq {B hv tv : ℕ} (hhpos : 0 < hv) (ht : tv ≤ B * hv)
    (wv : Fin B → ℕ) :
    (∑ r : Fin B,
      (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length) =
    packedPrefixCountVal hv wv tv := by
  have hdivmod (r b : ℕ) (hb : b < hv) :
      (r * hv + b) / hv = r ∧ (r * hv + b) % hv = b := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_add_div hhpos, Nat.div_eq_of_lt hb, Nat.add_zero]
    · rw [Nat.mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb]
  have hterm (r : Fin B) :
      (Nat.ofBits (fun b : Fin hv =>
        decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length =
      ∑ b ∈ Finset.range hv,
        (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat := by
    rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Nat.testBit_ofBits_lt _ _ (Finset.mem_range.mp hb)]
  simp only [hterm, packedPrefixCountVal]
  have hsplit : ∑ r : Fin B, ∑ b ∈ Finset.range hv,
      (decide (r.val * hv + b < tv) && (wv r).testBit b).toNat =
      ∑ s ∈ Finset.range (B * hv), (decide (s < tv) && readPackedBit hv wv s).toNat := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : Fin B × ℕ) _ => p.1.val * hv + p.2) ?_ ?_ ?_ ?_
    · rintro ⟨r, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp ⊢
      have : r.val * hv + b < (r.val + 1) * hv := by
        rw [Nat.succ_mul]
        omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)
    · rintro ⟨r₁, b₁⟩ hp₁ ⟨r₂, b₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp₁ hp₂
      obtain ⟨hq₁, hr₁⟩ := hdivmod r₁.val b₁ hp₁
      obtain ⟨hq₂, hr₂⟩ := hdivmod r₂.val b₂ hp₂
      exact Prod.ext (Fin.ext (by rw [← hq₁, ← hq₂, heq])) (by rw [← hr₁, ← hr₂, heq])
    · intro s hs
      refine ⟨(⟨s / hv, (Nat.div_lt_iff_lt_mul hhpos).mpr (Finset.mem_range.mp hs)⟩, s % hv), ?_,
        by simpa only [Nat.mul_comm] using Nat.div_add_mod s hv⟩
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range]
      exact Nat.mod_lt s hhpos
    · rintro ⟨r, b⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range] at hp
      have ha : r.val * hv + b < B * hv := by
        have : r.val * hv + b < (r.val + 1) * hv := by
          rw [Nat.succ_mul]
          omega
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right hv r.isLt)
      obtain ⟨hq, hr⟩ := hdivmod r.val b hp
      rw [readPackedBit_eq_word wv ha,
        show (⟨(r.val * hv + b) / hv, _⟩ : Fin B) = r from Fin.ext hq, hr]
  rw [hsplit, ← Finset.sum_subset (Finset.range_mono ht)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_range.mp hs, decide_true, Bool.true_and]
  · intro s _ hs
    rw [Finset.mem_range] at hs
    simp only [hs, decide_false, Bool.false_and, Bool.toNat_false]

/-- Realization of `packedPrefixCount` whenever `0 < h`, `2 ^ h < n`, `B * h < n`, and
`t ≤ B * h`. -/
private theorem realize_packedPrefixCount {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α) (w : Fin B → (language L).Term α)
    (t z : (language L).Term α) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val)
    (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B h w t z).Realize v ↔
      (z.realize v).val =
        packedPrefixCountVal (h.realize v).val (fun r => ((w r).realize v).val)
          (t.realize v).val := by
  set hv := (h.realize v).val
  set wv : Fin B → ℕ := fun r => ((w r).realize v).val
  set tv := (t.realize v).val
  have hmask_iff := packedPrefixCount_mask_iff (tv := tv) (h.realize v).isLt hspace wv
  have hsum_eq := packedPrefixCount_sum_eq hhpos ht wv
  fo_simp [packedPrefixCount, realize_sumFinEq, not_le, and_assoc]
  constructor
  · rintro ⟨u, hall, hz⟩
    have hmc (r : Fin B) :
        (u (.inr r)).val =
          (Nat.ofBits (fun b : Fin hv =>
            decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)).bitIndices.length := by
      obtain ⟨hm, hc⟩ := hall r
      have hm' : ∀ b : Fin n, (u (.inl r)).val.testBit b.val = true ↔
          b.val < hv ∧ (wv r).testBit b.val = true ∧
            ∃ u' : Fin 2 → Fin n, r.val * hv = (u' 0).val ∧ (u' 0).val + b.val = (u' 1).val ∧
              (u' 1).val < tv := fun b => by
        simpa only [Fin.lt_def, hv, wv, tv] using hm (fun _ => b)
      rw [hc, (hmask_iff r (u (.inl r))).mp hm']
    rw [hz]
    simpa only [hmc] using hsum_eq
  · intro hz
    let mVal (r : Fin B) : ℕ :=
      Nat.ofBits (fun b : Fin hv => decide (r.val * hv + b.val < tv) && (wv r).testBit b.val)
    have hmLt (r : Fin B) : mVal r < n := lt_trans (Nat.ofBits_lt_two_pow _) hpow
    have hcLt (r : Fin B) : (mVal r).bitIndices.length < n := by
      have hle : (mVal r).bitIndices.length ≤ hv := by
        rw [← Nat.sum_testBit_eq_length_bitIndices (Nat.ofBits_lt_two_pow _)]
        calc ∑ b ∈ Finset.range hv, ((mVal r).testBit b).toNat
            ≤ ∑ _b ∈ Finset.range hv,
              1 := Finset.sum_le_sum fun _ _ => by cases (mVal r).testBit _ <;> decide
          _ = hv := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      exact lt_of_le_of_lt hle (h.realize v).isLt
    let u : Fin B ⊕ Fin B → Fin n := Sum.elim (fun r => ⟨mVal r, hmLt r⟩)
      (fun r => ⟨(mVal r).bitIndices.length, hcLt r⟩)
    refine ⟨u, fun r => ⟨fun b => ?_, rfl⟩, ?_⟩
    · have := (hmask_iff r ⟨mVal r, hmLt r⟩).mpr rfl (b ())
      simpa only [u, Sum.elim_inl, Fin.lt_def, hv, wv, tv] using this
    · change (z.realize v).val = ∑ r : Fin B, (mVal r).bitIndices.length
      rw [hz, ← hsum_eq]

/-- Two steps `s` and `t` have the same head position on a tape driven by packed `moveRight` /
`moveLeft` streams: `R(s) + L(t) = R(t) + L(s)`. -/
private noncomputable def sameTapePos (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (s t : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 5) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr 1)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 2)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 3)) ⊓
    addEq L (.var (.inr 0)) (.var (.inr 3)) (.var (.inr 4)) ⊓
    addEq L (.var (.inr 2)) (.var (.inr 1)) (.var (.inr 4)))

private theorem packedPrefixCountVal_succ {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w (t + 1) = packedPrefixCountVal h w t + (readPackedBit h w t).toNat :=
  Finset.sum_range_succ _ t

private theorem packedPrefixCountVal_le {B : ℕ} (h : ℕ) (w : Fin B → ℕ) (t : ℕ) :
    packedPrefixCountVal h w t ≤ t := by
  unfold packedPrefixCountVal
  calc ∑ s ∈ Finset.range t, (readPackedBit h w s).toNat
      ≤ ∑ _s ∈ Finset.range t,
        1 := Finset.sum_le_sum fun _ _ => by cases readPackedBit h w _ <;> decide
    _ = t := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private theorem realize_packedPrefixCount_relabel {L : Language} {n : ℕ} [Fact (2 ≤ n)]
    [L.Structure (Fin n)] {B : ℕ} {α γ : Type*} (h : (language L).Term α)
    (ws : Fin B → (language L).Term α) (tm : (language L).Term α) (v : α → Fin n)
    (u : γ → Fin n) (i : γ)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n) (htm : (tm.realize v).val ≤ B * (h.realize v).val) :
    (packedPrefixCount L B (h.relabel Sum.inl) (fun r => (ws r).relabel Sum.inl)
      (tm.relabel Sum.inl) (.var (.inr i))).Realize (Sum.elim v u) ↔
    (u i).val = packedPrefixCountVal (h.realize v).val (fun r => ((ws r).realize v).val)
      (tm.realize v).val := by
  rw [realize_packedPrefixCount _ _ _ _ _ (by simpa using hhpos) (by simpa using hpow)
    (by simpa using hspace) (by simpa using htm)]
  fo_simp

/-- Realization of `sameTapePos`: `R(s) - L(s) = R(t) - L(t)` as integers. -/
private theorem realize_sameTapePos {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (s t : (language L).Term α)
    (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (hs : (s.realize v).val ≤ B * (h.realize v).val)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (sameTapePos L B h moveR moveL s t).Realize v ↔
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (s.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (s.realize
          v).val : ℤ) =
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
          v).val : ℤ) := by
  have hspace : B * (h.realize v).val < n := by omega
  fo_simp [sameTapePos, and_assoc]
  set Rs := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (s.realize
      v).val
  set Ls := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (s.realize
      v).val
  set Rt := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
      v).val
  set Lt := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
      v).val
  have hRs : Rs < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans hs) hspace
  have hLs : Ls < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans hs) hspace
  have hRt : Rt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hLt : Lt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hsum : Rs + Lt < n := by
    have := (packedPrefixCountVal_le (h.realize v).val (fun r => ((moveR r).realize v).val)
        (s.realize v).val).trans hs
    have := (packedPrefixCountVal_le (h.realize v).val (fun r => ((moveL r).realize v).val)
        (t.realize v).val).trans ht
    omega
  constructor
  · rintro ⟨u, h0, h1, h2, h3, h4, h5⟩
    rw [realize_packedPrefixCount_relabel h moveR s v u 0 hhpos hpow hspace hs] at h0
    rw [realize_packedPrefixCount_relabel h moveL s v u 1 hhpos hpow hspace hs] at h1
    rw [realize_packedPrefixCount_relabel h moveR t v u 2 hhpos hpow hspace ht] at h2
    rw [realize_packedPrefixCount_relabel h moveL t v u 3 hhpos hpow hspace ht] at h3
    omega
  · intro heq
    let u : Fin 5 → Fin n := ![⟨Rs, hRs⟩, ⟨Ls, hLs⟩, ⟨Rt, hRt⟩, ⟨Lt, hLt⟩, ⟨Rs + Lt, hsum⟩]
    refine ⟨u,
      (realize_packedPrefixCount_relabel h moveR s v u 0 hhpos hpow hspace hs).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL s v u 1 hhpos hpow hspace hs).mpr rfl,
      (realize_packedPrefixCount_relabel h moveR t v u 2 hhpos hpow hspace ht).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL t v u 3 hhpos hpow hspace ht).mpr rfl, rfl, ?_⟩
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega

/-- Head position at step `t` equals the nonnegative integer `c`: `L(t) + c = R(t)`. -/
private noncomputable def tapePosEqNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α) (moveR moveL : Fin B → (language L).Term α)
    (t c : (language L).Term α) : (language L).Formula α :=
  Formula.iExs (Fin 2) (
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveR r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 0)) ⊓
    packedPrefixCount L B (h.relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (t.relabel Sum.inl) (.var (.inr 1)) ⊓
    addEq L (.var (.inr 1)) (c.relabel Sum.inl) (.var (.inr 0)))

/-- Realization of `tapePosEqNat`: `(R(t) : ℤ) - L(t) = c`. -/
private theorem realize_tapePosEqNat {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL : Fin B → (language L).Term α) (t c : (language L).Term α)
    (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (tapePosEqNat L B h moveR moveL t c).Realize v ↔
      (packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
        v).val : ℤ) -
        (packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
          v).val : ℤ) =
      ((c.realize v).val : ℤ) := by
  fo_simp [tapePosEqNat, and_assoc]
  set Rt := packedPrefixCountVal (h.realize v).val (fun r => ((moveR r).realize v).val) (t.realize
      v).val
  set Lt := packedPrefixCountVal (h.realize v).val (fun r => ((moveL r).realize v).val) (t.realize
      v).val
  have hRt : Rt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  have hLt : Lt < n := lt_of_le_of_lt ((packedPrefixCountVal_le ..).trans ht) hspace
  constructor
  · rintro ⟨u, h0, h1, hadd⟩
    rw [realize_packedPrefixCount_relabel h moveR t v u 0 hhpos hpow hspace ht] at h0
    rw [realize_packedPrefixCount_relabel h moveL t v u 1 hhpos hpow hspace ht] at h1
    omega
  · intro heq
    let u : Fin 2 → Fin n := ![⟨Rt, hRt⟩, ⟨Lt, hLt⟩]
    refine ⟨u,
      (realize_packedPrefixCount_relabel h moveR t v u 0 hhpos hpow hspace ht).mpr rfl,
      (realize_packedPrefixCount_relabel h moveL t v u 1 hhpos hpow hspace ht).mpr rfl, ?_⟩
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

/-- Test that a 2-bit `(present, bit)` channel at step `s` equals a concrete `sym : Option Bool`. -/
private noncomputable def optBoolAt (L : Language) {B : ℕ} {α : Type*}
    (h : (language L).Term α) (pres bitW : Fin B → (language L).Term α)
    (s : (language L).Term α) : Option Bool → (language L).Formula α
  | none => (packedBit L h pres s).not
  | some false => packedBit L h pres s ⊓ (packedBit L h bitW s).not
  | some true => packedBit L h pres s ⊓ packedBit L h bitW s

/-- Decode a 2-bit `(present, bit)` packed stream at step `s` to `Option Bool`. -/
private def readOptBool {B : ℕ} (h : ℕ) (pres bitW : Fin B → ℕ) (s : ℕ) : Option Bool :=
  if readPackedBit h pres s then some (readPackedBit h bitW s) else none

/-- Realization of `optBoolAt`. -/
private theorem realize_optBoolAt {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (pres bitW : Fin B → (language L).Term α) (s : (language L).Term α)
    (sym : Option Bool) (v : α → Fin n) :
    (optBoolAt L h pres bitW s sym).Realize v ↔
      readOptBool (h.realize v).val (fun r => ((pres r).realize v).val)
        (fun r => ((bitW r).realize v).val) (s.realize v).val = sym := by
  have hpb (w : Fin B → (language L).Term α) := realize_packedBit_iff h w s v
  unfold optBoolAt readOptBool
  cases sym with
  | none =>
    fo_simp [hpb]
    cases readPackedBit (h.realize v).val (fun r => ((pres r).realize v).val) (s.realize v).val <;>
      simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, reduceCtorEq, ↓reduceIte]
  | some b =>
    cases b <;> fo_simp [hpb] <;>
      cases readPackedBit (h.realize v).val (fun r => ((pres r).realize v).val) (s.realize
        v).val <;>
      cases readPackedBit (h.realize v).val (fun r => ((bitW r).realize v).val) (s.realize
        v).val <;>
      simp only [Bool.false_eq_true, not_false_eq_true, not_true_eq_false, reduceCtorEq, ↓reduceIte,
        Option.some.injEq, and_self, and_false, and_true]

/-- The symbol under the tape head at step `t` (determined by the last previous step `s < t` at
the same head position, or `none` if never previously visited) equals `sym`. -/
private noncomputable def lastTapeWrite (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  (Formula.iExs Unit (
    (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
    sameTapePos L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (t.relabel Sum.inl) ⊓
    Formula.iAlls Unit (
      ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
       (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
      (sameTapePos L B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveR r).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveL r).relabel (Sum.inl ∘ Sum.inl))
        (.var (.inr ())) (t.relabel (Sum.inl ∘ Sum.inl))).not) ⊓
    optBoolAt L (h.relabel Sum.inl)
      (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
      (.var (.inr ())) sym)) ⊔
  (match sym with
   | none =>
     Formula.iAlls Unit (
       (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp
       (sameTapePos L B (h.relabel Sum.inl)
         (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
         (.var (.inr ())) (t.relabel Sum.inl)).not)
   | some _ => ⊥)

/-- The symbol at nonnegative cell `c` on a tape at step `t` equals `sym`. -/
private noncomputable def cellAtNat (L : Language) (B : ℕ) {α : Type*}
    (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) : (language L).Formula α :=
  (Formula.iExs Unit (
    (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
    tapePosEqNat L B (h.relabel Sum.inl)
      (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
      (.var (.inr ())) (c.relabel Sum.inl) ⊓
    Formula.iAlls Unit (
      ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
       (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
      (tapePosEqNat L B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveR r).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (moveL r).relabel (Sum.inl ∘ Sum.inl))
        (.var (.inr ())) (c.relabel (Sum.inl ∘ Sum.inl))).not) ⊓
    optBoolAt L (h.relabel Sum.inl)
      (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
      (.var (.inr ())) sym)) ⊔
  (match sym with
   | none =>
     Formula.iAlls Unit (
       (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp
       (tapePosEqNat L B (h.relabel Sum.inl)
         (fun r => (moveR r).relabel Sum.inl) (fun r => (moveL r).relabel Sum.inl)
         (.var (.inr ())) (c.relabel Sum.inl)).not)
   | some _ => ⊥)

/-- Reconstruct the tape contents at step `t` from a sequence of positions and writes. -/
private def replayTape (pos : ℕ → ℤ) (write : ℕ → Option Bool) : ℕ → ℤ → Option Bool
  | 0 => fun _ => none
  | t + 1 => Function.update (replayTape pos write t) (pos t) (write t)

/-- `replayTape` at `(t, z)` is determined by the last `s < t` with `pos s = z`, or `none`. -/
private theorem replayTape_eq_iff (pos : ℕ → ℤ) (write : ℕ → Option Bool) (t : ℕ) (z : ℤ)
    (sym : Option Bool) :
    replayTape pos write t z = sym ↔
      (∃ s < t, pos s = z ∧ (∀ u, s < u → u < t → pos u ≠ z) ∧ write s = sym) ∨
      ((∀ s < t, pos s ≠ z) ∧ sym = none) := by
  induction t with
  | zero =>
    simp only [replayTape, Nat.not_lt_zero, false_and, exists_false, false_or, IsEmpty.forall_iff,
      implies_true, true_and, eq_comm]
  | succ t ih =>
    simp only [replayTape]
    by_cases hz : z = pos t
    · rw [hz, Function.update_self]
      constructor
      · intro h
        exact Or.inl ⟨t, Nat.lt_succ_self t, rfl, fun u hu1 hu2 => by omega, h⟩
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, _⟩)
        · have hst : s = t := by
            by_contra hne
            exact hlast t (by omega) (Nat.lt_succ_self t) rfl
          exact hst ▸ hws
        · exact absurd rfl (hnone t (Nat.lt_succ_self t))
    · rw [Function.update_of_ne hz, ih]
      constructor
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, hsym⟩)
        · refine Or.inl ⟨s, Nat.lt_succ_of_lt hs, hps, fun u hu1 hu2 => ?_, hws⟩
          by_cases hut : u = t
          · exact hut ▸ Ne.symm hz
          · exact hlast u hu1 (by omega)
        · refine Or.inr ⟨fun s hs => ?_, hsym⟩
          by_cases hst : s = t
          · exact hst ▸ Ne.symm hz
          · exact hnone s (by omega)
      · rintro (⟨s, hs, hps, hlast, hws⟩ | ⟨hnone, hsym⟩)
        · have hst : s < t := by
            by_contra hge
            have : s = t := by omega
            exact hz (this ▸ hps).symm
          exact Or.inl ⟨s, hst, hps, fun u hu1 hu2 => hlast u hu1 (Nat.lt_succ_of_lt hu2), hws⟩
        · exact Or.inr ⟨fun s hs => hnone s (Nat.lt_succ_of_lt hs), hsym⟩

/-- Head position at step `s` decoded from packed `moveR`/`moveL` streams. -/
private def tapePosOf {B : ℕ} (h : ℕ) (moveR moveL : Fin B → ℕ) (s : ℕ) : ℤ :=
  (packedPrefixCountVal h moveR s : ℤ) - (packedPrefixCountVal h moveL s : ℤ)

/-- Generic realization lemma unifying `lastTapeWrite` and `cellAtNat`: given a 1-step predicate
`posAt1`/`posAt2` checking `pos s = target`, the last-write disjunction equals `replayTape`. -/
private theorem realize_lastWriteFormula {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (pos : ℕ → ℤ) (target : ℤ)
    (posAt1 : (language L).Formula (α ⊕ Unit))
    (posAt2 : (language L).Formula ((α ⊕ Unit) ⊕ Unit))
    (hpos1 : ∀ (u : Unit → Fin n), (u ()).val < (t.realize v).val →
      (posAt1.Realize (Sum.elim v u) ↔ pos (u ()).val = target))
    (hpos2 : ∀ (u₁ u₂ : Unit → Fin n), (u₂ ()).val < (t.realize v).val →
      (posAt2.Realize (Sum.elim (Sum.elim v u₁) u₂) ↔ pos (u₂ ()).val = target)) :
    ((Formula.iExs Unit (
      (le L (t.relabel Sum.inl) (.var (.inr ()))).not ⊓
      posAt1 ⊓
      Formula.iAlls Unit (
        ((le L (.var (.inr ())) (.var (.inl (.inr ())))).not ⊓
         (le L (t.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ()))).not).imp
        posAt2.not) ⊓
      optBoolAt L (h.relabel Sum.inl)
        (fun r => (cellPres r).relabel Sum.inl) (fun r => (cellBit r).relabel Sum.inl)
        (.var (.inr ())) sym)) ⊔
    (match sym with
     | none =>
       Formula.iAlls Unit (
         (le L (t.relabel Sum.inl) (.var (.inr ()))).not.imp posAt1.not)
     | some _ => ⊥)).Realize v ↔
      replayTape pos
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val target = sym := by
  rw [replayTape_eq_iff, Formula.realize_sup]
  refine or_congr ?_ ?_
  · fo_simp [not_le, and_assoc]
    constructor
    · rintro ⟨s, hst, hsp, hlast, hwr⟩
      rw [hpos1 s hst] at hsp
      rw [realize_optBoolAt] at hwr
      fo_simp at hwr
      refine ⟨(s ()).val, hst, hsp, fun u hu1 hu2 => ?_, hwr⟩
      have hun : u < n := lt_trans hu2 (t.realize v).isLt
      have := hlast (fun _ => ⟨u, hun⟩) ⟨hu1, hu2⟩
      rwa [hpos2 s (fun _ => ⟨u, hun⟩) hu2] at this
    · rintro ⟨s, hst, hsp, hlast, hwr⟩
      have hsn : s < n := lt_trans hst (t.realize v).isLt
      refine ⟨fun _ => ⟨s, hsn⟩, hst, (hpos1 _ hst).mpr hsp, fun u ⟨hu1, hu2⟩ => ?_, ?_⟩
      · rw [hpos2 _ u hu2]
        exact hlast (u ()).val hu1 hu2
      · rw [realize_optBoolAt]
        fo_simp
        exact hwr
  · cases sym with
    | some _ => simp only [Formula.realize_bot, reduceCtorEq, and_false]
    | none =>
      fo_simp [not_le]
      constructor
      · intro hall s hst
        have hsn : s < n := lt_trans hst (t.realize v).isLt
        have := hall (fun _ => ⟨s, hsn⟩) hst
        rwa [hpos1 _ hst] at this
      · intro hall s hst
        rw [hpos1 s hst]
        exact hall (s ()).val hst

/-- Realization of `lastTapeWrite` equals `replayTape` at `(t, pos t)`. -/
private theorem realize_lastTapeWrite {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (h2space : 2 * (B * (h.realize v).val) < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (lastTapeWrite L B h moveR moveL cellPres cellBit t sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val) (t.realize v).val) = sym := by
  rw [lastTapeWrite.eq_def]
  refine realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ _ (fun u hu => ?_)
    (fun u₁ u₂ hu => ?_)
  · rw [realize_sameTapePos _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact h2space) (by fo_simp; exact le_trans hu.le ht) (by fo_simp; exact ht)]
    fo_simp [tapePosOf]
  · rw [realize_sameTapePos _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact h2space) (by fo_simp; exact le_trans hu.le ht) (by fo_simp; exact ht)]
    fo_simp [tapePosOf]

/-- Realization of `cellAtNat` equals `replayTape` at `(t, c)`. -/
private theorem realize_cellAtNat {L : Language} {n : ℕ} [Fact (2 ≤ n)] [L.Structure (Fin n)]
    {B : ℕ} {α : Type*} (h : (language L).Term α)
    (moveR moveL cellPres cellBit : Fin B → (language L).Term α)
    (t c : (language L).Term α) (sym : Option Bool) (v : α → Fin n)
    (hhpos : 0 < (h.realize v).val) (hpow : 2 ^ (h.realize v).val < n)
    (hspace : B * (h.realize v).val < n)
    (ht : (t.realize v).val ≤ B * (h.realize v).val) :
    (cellAtNat L B h moveR moveL cellPres cellBit t c sym).Realize v ↔
      replayTape
        (tapePosOf (h.realize v).val (fun r => ((moveR r).realize v).val)
          (fun r => ((moveL r).realize v).val))
        (readOptBool (h.realize v).val (fun r => ((cellPres r).realize v).val)
          (fun r => ((cellBit r).realize v).val))
        (t.realize v).val ((c.realize v).val : ℤ) = sym := by
  rw [cellAtNat.eq_def]
  refine realize_lastWriteFormula h cellPres cellBit t sym v _ _ _ _ (fun u hu => ?_)
    (fun u₁ u₂ hu => ?_)
  · rw [realize_tapePosEqNat _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact hspace) (by fo_simp; exact le_trans hu.le ht)]
    fo_simp [tapePosOf]
  · rw [realize_tapePosEqNat _ _ _ _ _ _ (by fo_simp; exact hhpos) (by fo_simp; exact hpow)
      (by fo_simp; exact hspace) (by fo_simp; exact le_trans hu.le ht)]
    fo_simp [tapePosOf]

/-- Finite disjunction sentence over all words of length `2 ≤ n < N₀` belonging to `A`. -/
private noncomputable def smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) :
    (language (wordLanguage Bool)).Sentence :=
  letI := Classical.propDecidable
  Formula.iSup fun n : Fin N₀ =>
    if 2 ≤ n.val then
      Formula.iSup fun w : Fin n.val → Bool =>
        if List.ofFn w ∈ A then
          natEq (wordLanguage Bool) (n.val - 1) (max (wordLanguage Bool)) ⊓
          Formula.iInf fun i : Fin n.val =>
            Formula.iExs Unit (
              natEq (wordLanguage Bool) i.val (.var (.inr ())) ⊓
              Relations.formula₁
                ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
                  (wordLanguage.letterSymb (w i)))
                (.var (.inr ())))
        else ⊥
    else ⊥

/-- `smallWordFormula A N₀` holds on `ofWord w hw` iff `w.length < N₀` and `w ∈ A`. -/
private theorem realize_smallWordFormula (A : Set (List Bool)) (N₀ : ℕ) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (smallWordFormula A N₀).Realize (ofWord w hw) ↔ w.length < N₀ ∧ w ∈ A := by
  classical
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (smallWordFormula A N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [smallWordFormula]
  constructor
  · rintro ⟨n, h⟩
    split_ifs at h with hn2
    · fo_simp at h
      obtain ⟨f, hf⟩ := h
      split_ifs at hf with hfA
      · fo_simp at hf
        obtain ⟨hmax, hpos⟩ := hf
        have hlen : w.length = n.val := by omega
        have heq : List.ofFn f = w := by
          refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun i hi _ => ?_
          rw [List.getElem_ofFn]
          obtain ⟨u, hu, hlet⟩ := hpos ⟨i, by omega⟩
          rw [LHom.map_onRelation] at hlet
          have hlet' : w[u ()] = f ⟨i, by omega⟩ :=
            (wordStructure.relMap_letterSymb w (f ⟨i, by omega⟩) _).mp hlet
          have hui : (u ()).val = i := hu
          rw [← hlet']
          simp only [Fin.getElem_fin, hui]
        exact ⟨hlen ▸ n.isLt, heq ▸ hfA⟩
      · exact False.elim hf
    · exact False.elim h
  · rintro ⟨hlt, hwA⟩
    refine ⟨⟨w.length, hlt⟩, ?_⟩
    simp only [hw, ↓reduceIte]
    fo_simp
    let f : Fin w.length → Bool := fun i => w[i]
    have hof : List.ofFn f = w := List.ofFn_getElem
    refine ⟨f, ?_⟩
    simp only [hof, hwA, ↓reduceIte]
    fo_simp
    refine fun i => ⟨fun _ => i, rfl, ?_⟩
    rw [LHom.map_onRelation]
    exact (wordStructure.relMap_letterSymb w (f i) _).mpr rfl

/-- Sentence asserting `N₀ ≤ w.length` on `ofWord w hw`. -/
private noncomputable def largeLengthSentence (N₀ : ℕ) : (language (wordLanguage Bool)).Sentence :=
  (ltNat (wordLanguage Bool) (N₀ - 1) (max (wordLanguage Bool))).not

/-- `largeLengthSentence N₀` holds on `ofWord w hw` iff `N₀ ≤ w.length` (for `1 ≤ N₀`). -/
private theorem realize_largeLengthSentence {N₀ : ℕ} (hN : 1 ≤ N₀) (w : List Bool)
    (hw : 2 ≤ w.length) :
    (largeLengthSentence N₀).Realize (ofWord w hw) ↔ N₀ ≤ w.length := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  change Formula.Realize (largeLengthSentence N₀) (default : Empty → Fin w.length) ↔ _
  fo_simp [largeLengthSentence]
  omega

/-- Elementary growth bound: `2 * B * m + 2 < 2 ^ m` for `m ≥ 2 * B + 4`. -/
private theorem two_mul_add_two_lt_two_pow (B m : ℕ) (hm : 2 * B + 4 ≤ m) :
    2 * B * m + 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base =>
    induction B with
    | zero => decide
    | succ B ih =>
      have h1 : 2 * (B + 1) + 4 = (2 * B + 4) + 2 := by omega
      rw [h1, pow_add]
      have h2 : 2 ^ 2 = 4 := by decide
      rw [h2]
      have h3 : (2 * B + 4) ≤ 2 ^ (2 * B + 4) := Nat.lt_two_pow_self.le
      nlinarith
  | succ m hm ih =>
    rw [pow_succ]
    have h4 : 2 * B ≤ 2 ^ m := by
      have : 2 * B < m := by omega
      exact lt_trans this Nat.lt_two_pow_self |>.le
    nlinarith

/-- Explicit threshold `N₀ ≥ 5` such that for all `n ≥ N₀`, letting `h = Nat.log2 (n - 1)`,
we have `2 ≤ h`, `2 ^ h < n`, `Nat.log2 n + 1 ≤ 2 * h`, and `2 * (B * h) + 2 < n`. -/
private theorem exists_large_threshold (B : ℕ) :
    ∃ N₀ : ℕ, 5 ≤ N₀ ∧ ∀ n ≥ N₀,
      let h := Nat.log2 (n - 1)
      2 ≤ h ∧ 2 ^ h < n ∧ Nat.log2 n + 1 ≤ 2 * h ∧ 2 * (B * h) + 2 < n := by
  have h16 : 16 ≤ 2 ^ (2 * B + 4) := by
    have : 2 ^ 4 ≤ 2 ^ (2 * B + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine ⟨2 ^ (2 * B + 4) + 1, by omega, fun n hn => ?_⟩
  intro h
  have hn1 : n - 1 ≠ 0 := by omega
  have hhge : 2 * B + 4 ≤ h := (Nat.le_log2 hn1).mpr (by omega)
  have h2h : 2 ^ h ≤ n - 1 := Nat.log2_self_le hn1
  have hlt : n - 1 < 2 ^ (h + 1) := (Nat.log2_lt hn1).mp (by omega)
  have hlogn : Nat.log2 n ≤ h + 1 := by
    by_cases hn0 : n = 0
    · omega
    · exact Nat.le_of_lt_succ ((Nat.log2_lt hn0).mpr (by rw [pow_succ]; omega))
  have hbound := two_mul_add_two_lt_two_pow B h hhge
  refine ⟨by omega, by omega, by omega, ?_⟩
  have : 2 * (B * h) = 2 * B * h := by ring
  omega

end LogTimeFO

/-! ### `BoundedAltLogTime ⊆ LH` via constant-alternation packed-trace simulation -/

section MachineToFO

open LogTimeFO

variable {k : ℕ} {State : Type} [Finite State] (M : RandomAccessAltMachine k State)

/-- Tape indices: `inl ()` is the index tape, `inr i` is work tape `i`. -/
private abbrev TapeIdx (k : ℕ) := Unit ⊕ Fin k

/-- Channels stored in a packed trace of `B` words of `h` bits each:
* `stateBit b`: bit `b` of the state index (`Fin S`),
* `tapeMoveR t`, `tapeMoveL t`: head movement bits `+1` / `-1` for each tape `t : TapeIdx k`,
* `tapeWritePres t`, `tapeWriteBit t`: written symbol (`Option Bool`) on each tape `t`,
* `choice`: alternating branch bit at each step,
* `inPres`, `inBit`: queried random-access input bit `x[addr]?` at each step. -/
private inductive TraceChan (k S : ℕ) where
  | stateBit (b : Fin S)
  | tapeMoveR (t : TapeIdx k)
  | tapeMoveL (t : TapeIdx k)
  | tapeWritePres (t : TapeIdx k)
  | tapeWriteBit (t : TapeIdx k)
  | choice
  | inPres
  | inBit
  deriving DecidableEq

private instance (k S : ℕ) : Fintype (TraceChan k S) :=
  Fintype.ofEquiv
    (Fin S ⊕ (TapeIdx k ⊕ TapeIdx k ⊕ TapeIdx k ⊕ TapeIdx k) ⊕ Fin 3)
    { toFun
        | .inl b => .stateBit b
        | .inr (.inl (.inl t)) => .tapeMoveR t
        | .inr (.inl (.inr (.inl t))) => .tapeMoveL t
        | .inr (.inl (.inr (.inr (.inl t)))) => .tapeWritePres t
        | .inr (.inl (.inr (.inr (.inr t)))) => .tapeWriteBit t
        | .inr (.inr 0) => .choice
        | .inr (.inr 1) => .inPres
        | .inr (.inr 2) => .inBit
      invFun
        | .stateBit b => .inl b
        | .tapeMoveR t => .inr (.inl (.inl t))
        | .tapeMoveL t => .inr (.inl (.inr (.inl t)))
        | .tapeWritePres t => .inr (.inl (.inr (.inr (.inl t))))
        | .tapeWriteBit t => .inr (.inl (.inr (.inr (.inr t))))
        | .choice => .inr (.inr 0)
        | .inPres => .inr (.inr 1)
        | .inBit => .inr (.inr 2)
      left_inv := by
        rintro (b | ((t | (t | (t | t))) | i))
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := by
        rintro (b | t | t | t | t | _ | _ | _) <;> rfl }

/-- Variable type for a packed trace of `B` words per channel. -/
private abbrev TraceVar (k S B : ℕ) := TraceChan k S × Fin B

private noncomputable def traceStream {α : Type*} {k S B : ℕ}
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (ch : TraceChan k S) : Fin B → (language (wordLanguage Bool)).Term α :=
  fun r => tr (ch, r)

/-- Formula asserting that step `s` of trace `tr` has control state `q`. -/
private noncomputable def stateAtFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (q : State) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iInf fun b : Fin S =>
    if (eState q).val.testBit b.val then
      packedBit (wordLanguage Bool) h (traceStream tr (.stateBit b)) s
    else
      (packedBit (wordLanguage Bool) h (traceStream tr (.stateBit b)) s).not

omit [Finite State] in
private theorem realize_stateAtFormula {n Q S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (q : State) (v : α → Fin n) :
    (stateAtFormula (k := k) eState h tr s q).Realize v ↔
      ∀ b : Fin S,
        readPackedBit (h.realize v).val
          (fun r => ((tr (.stateBit b, r)).realize v).val) (s.realize v).val =
          (eState q).val.testBit b.val := by
  fo_simp [stateAtFormula]
  refine forall_congr' fun b => ?_
  cases htb : (eState q).val.testBit b.val
  · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
      traceStream]
    exact Bool.eq_false_iff.symm
  · simp only [↓reduceIte, realize_packedBit_iff, traceStream]

/-- Formula asserting that step `s` has a state of the given `AltStateKind`. -/
private noncomputable def kindAtFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) (kd : AltStateKind) :
    (language (wordLanguage Bool)).Formula α :=
  letI : Fintype State := Fintype.ofFinite State
  Formula.iSup fun q : State =>
    if M.kind q = kd then stateAtFormula (k := k) eState h tr s q else ⊥

/-- Formula asserting that the direction channel `(moveR, moveL)` at step `s` matches `d :
SignType`. -/
private noncomputable def dirAtFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tp : TapeIdx k) (s : (language (wordLanguage Bool)).Term α) :
    SignType → (language (wordLanguage Bool)).Formula α
  | .pos => packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s ⊓
      (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s).not
  | .neg => (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s).not ⊓
      packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s
  | .zero => (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveR tp)) s).not ⊓
      (packedBit (wordLanguage Bool) h (traceStream tr (.tapeMoveL tp)) s).not

private theorem realize_dirAtFormula {n S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tp : TapeIdx k) (s : (language (wordLanguage Bool)).Term α) (d : SignType) (v : α → Fin n) :
    (dirAtFormula (k := k) h tr tp s d).Realize v ↔
      readPackedBit (h.realize v).val (fun r => ((tr (.tapeMoveR tp, r)).realize v).val)
          (s.realize v).val = decide (d = .pos) ∧
      readPackedBit (h.realize v).val (fun r => ((tr (.tapeMoveL tp, r)).realize v).val)
          (s.realize v).val = decide (d = .neg) := by
  cases d with
  | zero =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.zero = .pos) = false from rfl,
      show decide (SignType.zero = .neg) = false from rfl, Bool.eq_false_iff, ne_eq]
  | neg =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.neg = .pos) = false from rfl]
    exact and_congr Bool.eq_false_iff.symm Iff.rfl
  | pos =>
    simp only [dirAtFormula, Formula.realize_inf, Formula.realize_not, realize_packedBit_iff,
      traceStream, show decide (SignType.pos = .neg) = false from rfl]
    exact and_congr Iff.rfl Bool.eq_false_iff.symm

/-- Formula asserting that the random-access input query at step `s` (reading the index tape of `tr`
at step `s` and querying the word structure `w`) agrees with `(inPres, inBit)` at step `s`. -/
private noncomputable def indexQueryFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s : (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iExs Unit (
    -- `L` (`var (.inr ())`) is the first blank index cell `≥ 0` at step `s`.
    cellAtNat (wordLanguage Bool) B (h.relabel Sum.inl)
      (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel Sum.inl)
      (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel Sum.inl)
      (s.relabel Sum.inl) (.var (.inr ())) none ⊓
    Formula.iAlls Unit (
      (le (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).not.imp
      (cellAtNat (wordLanguage Bool) B (h.relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl))
        (s.relabel (Sum.inl ∘ Sum.inl)) (.var (.inr ())) none).not) ⊓
    -- Either `∃ a < n` whose bits match the length-`L` index tape and `w[a]` matches `(inPres,
    -- inBit)`,
    -- or no such `a < n` exists and `(inPres, inBit) = none`.
    let addrEq : (language (wordLanguage Bool)).Formula ((α ⊕ Unit) ⊕ Unit) :=
      Formula.iAlls Unit (
        (bit (wordLanguage Bool) (.var (.inl (.inr ()))) (.var (.inr ()))).iff (
          (le (wordLanguage Bool) (.var (.inl (.inl (.inr ())))) (.var (.inr ()))).not ⊓
          cellAtNat (wordLanguage Bool) B (h.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (fun r => (tr (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl))
            (s.relabel (Sum.inl ∘ Sum.inl ∘ Sum.inl)) (.var (.inr ())) (some true)))
    (Formula.iExs Unit (
      addrEq ⊓
      ((Relations.formula₁
          ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
            (wordLanguage.letterSymb true))
          (.var (.inr ())) ⊓
        optBoolAt (wordLanguage Bool) (h.relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inPres, r)).relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inBit, r)).relabel (Sum.inl ∘ Sum.inl))
          (s.relabel (Sum.inl ∘ Sum.inl)) (some true)) ⊔
       (Relations.formula₁
          ((LHom.sumInl : wordLanguage Bool →ᴸ language (wordLanguage Bool)).onRelation
            (wordLanguage.letterSymb false))
          (.var (.inr ())) ⊓
        optBoolAt (wordLanguage Bool) (h.relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inPres, r)).relabel (Sum.inl ∘ Sum.inl))
          (fun r => (tr (.inBit, r)).relabel (Sum.inl ∘ Sum.inl))
          (s.relabel (Sum.inl ∘ Sum.inl)) (some false))))) ⊔
    ((Formula.iExs Unit addrEq).not ⊓
      optBoolAt (wordLanguage Bool) (h.relabel Sum.inl)
        (fun r => (tr (.inPres, r)).relabel Sum.inl)
        (fun r => (tr (.inBit, r)).relabel Sum.inl)
        (s.relabel Sum.inl) none))

/-- One-step transition legality formula at step `s` (`s + 1 = s'`), checking state transition,
read symbols, written symbols, head movements, and the random-access input query. -/
private noncomputable def stepValidFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h : (language (wordLanguage Bool)).Term α)
    (tr : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (s s' : (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  letI : Fintype State := Fintype.ofFinite State
  indexQueryFormula (k := k) h tr s ⊓
  Formula.iSup fun q : State =>
    Formula.iSup fun ib : Option Bool =>
      Formula.iSup fun idxSym : Option Bool =>
        Formula.iSup fun wSyms : Fin k → Option Bool =>
          Formula.iSup fun b : Bool =>
            let act := M.tr q ib idxSym wSyms b
            stateAtFormula (k := k) eState h tr s q ⊓
            optBoolAt (wordLanguage Bool) h (traceStream tr .inPres) (traceStream tr .inBit) s ib ⊓
            (if b then packedBit (wordLanguage Bool) h (traceStream tr .choice) s
             else (packedBit (wordLanguage Bool) h (traceStream tr .choice) s).not) ⊓
            lastTapeWrite (wordLanguage Bool) B h
              (traceStream tr (.tapeMoveR (.inl ()))) (traceStream tr (.tapeMoveL (.inl ())))
              (traceStream tr (.tapeWritePres (.inl ()))) (traceStream tr (.tapeWriteBit (.inl ())))
              s idxSym ⊓
            (Formula.iInf fun i : Fin k =>
              lastTapeWrite (wordLanguage Bool) B h
                (traceStream tr (.tapeMoveR (.inr i))) (traceStream tr (.tapeMoveL (.inr i)))
                (traceStream tr (.tapeWritePres (.inr i))) (traceStream tr (.tapeWriteBit (.inr i)))
                s (wSyms i)) ⊓
            stateAtFormula (k := k) eState h tr s' act.nextState ⊓
            dirAtFormula (k := k) h tr (.inl ()) s act.indexDir ⊓
            optBoolAt (wordLanguage Bool) h
              (traceStream tr (.tapeWritePres (.inl ()))) (traceStream tr (.tapeWriteBit (.inl ())))
              s act.indexWrite ⊓
            (Formula.iInf fun i : Fin k =>
              dirAtFormula (k := k) h tr (.inr i) s (act.workDir i) ⊓
              optBoolAt (wordLanguage Bool) h
                (traceStream tr (.tapeWritePres (.inr i))) (traceStream tr (.tapeWriteBit (.inr i)))
                s (act.workWrite i))

/-- Agreement of two packed traces `tr₁` and `tr₂` on all steps `s < tPrev` and on the state at
step `tPrev`. -/
private noncomputable def traceAgreeFormula {α : Type*} {S B : ℕ}
    (h : (language (wordLanguage Bool)).Term α)
    (tPrev : (language (wordLanguage Bool)).Term α)
    (tr₁ tr₂ : TraceVar k S B → (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ()))).not.imp
      (Formula.iInf fun ch : TraceChan k S =>
        (packedBit (wordLanguage Bool) (h.relabel Sum.inl)
          (fun r => (tr₁ (ch, r)).relabel Sum.inl) (.var (.inr ()))).iff
        (packedBit (wordLanguage Bool) (h.relabel Sum.inl)
          (fun r => (tr₂ (ch, r)).relabel Sum.inl) (.var (.inr ()))))) ⊓
  Formula.iInf fun b : Fin S =>
    (packedBit (wordLanguage Bool) h (traceStream tr₁ (.stateBit b)) tPrev).iff
    (packedBit (wordLanguage Bool) h (traceStream tr₂ (.stateBit b)) tPrev)

/-- Validity of extending `(tPrev, trPrev)` through a single phase in mode `mode`
(`false` = existential, `true` = universal) to `(tNext, trNext)` with `tPrev ≤ tNext ≤ T`. -/
private noncomputable def validPhaseFormula {α : Type*} {Q S B : ℕ}
    (eState : State ≃ Fin Q)
    (h T : (language (wordLanguage Bool)).Term α)
    (mode : Bool)
    (tPrev : (language (wordLanguage Bool)).Term α)
    (trPrev : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (tNext : (language (wordLanguage Bool)).Term α)
    (trNext : TraceVar k S B → (language (wordLanguage Bool)).Term α) :
    (language (wordLanguage Bool)).Formula α :=
  let phaseKind : AltStateKind := if mode then .universal else .existential
  le (wordLanguage Bool) tPrev tNext ⊓
  le (wordLanguage Bool) tNext T ⊓
  traceAgreeFormula (k := k) h tPrev trPrev trNext ⊓
  Formula.iAlls Unit (
    (le (wordLanguage Bool) (tPrev.relabel Sum.inl) (.var (.inr ())) ⊓
     (le (wordLanguage Bool) (tNext.relabel Sum.inl) (.var (.inr ()))).not).imp (
      kindAtFormula M eState (h.relabel Sum.inl)
        (fun p => (trNext p).relabel Sum.inl) (.var (.inr ())) phaseKind ⊓
      Formula.iExs Unit (
        addEq (wordLanguage Bool) (.var (.inl (.inr ()))) (one (wordLanguage Bool)) (.var (.inr
          ())) ⊓
        stepValidFormula M eState (h.relabel (Sum.inl ∘ Sum.inl))
          (fun p => (trNext p).relabel (Sum.inl ∘ Sum.inl))
          (.var (.inl (.inr ()))) (.var (.inr ()))))) ⊓
  (kindAtFormula M eState h trNext tNext phaseKind).not

/-- Recursive alternating phase formula with `remAlt` remaining alternations, parameterized by
`(h, T, tPrev, trPrev)`. -/
private noncomputable def phaseFormula {Q S B : ℕ} (eState : State ≃ Fin Q) :
    ℕ → Bool → (language (wordLanguage Bool)).Formula (Fin 3 ⊕ TraceVar k S B)
  | 0, mode =>
    let h := Term.var (L := language (wordLanguage Bool)) (α :=
        (Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) (.inl (.inl 0))
    let T := Term.var (.inl (.inl 1))
    let tPrev := Term.var (.inl (.inl 2))
    let trPrev := fun p => Term.var (.inl (.inr p))
    let tNext := Term.var (.inr (.inl ()))
    let trNext := fun p => Term.var (.inr (.inr p))
    let valid := validPhaseFormula M eState h T mode tPrev trPrev tNext trNext
    let acc := kindAtFormula M eState h trNext tNext .accept
    if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp acc)
    else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ acc)
  | remAlt + 1, mode =>
    let h := Term.var (L := language (wordLanguage Bool)) (α :=
        (Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)) (.inl (.inl 0))
    let T := Term.var (.inl (.inl 1))
    let tPrev := Term.var (.inl (.inl 2))
    let trPrev := fun p => Term.var (.inl (.inr p))
    let tNext := Term.var (.inr (.inl ()))
    let trNext := fun p => Term.var (.inr (.inr p))
    let valid := validPhaseFormula M eState h T mode tPrev trPrev tNext trNext
    let acc := kindAtFormula M eState h trNext tNext .accept
    let nextKind : AltStateKind := if !mode then .universal else .existential
    let cont : (language (wordLanguage Bool)).Formula ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar
        k S B)) :=
      (phaseFormula eState remAlt (!mode)).relabel fun
        | .inl 0 => .inl (.inl 0)
        | .inl 1 => .inl (.inl 1)
        | .inl 2 => .inr (.inl ())
        | .inr p => .inr (.inr p)
    let body := acc ⊔ (kindAtFormula M eState h trNext tNext nextKind ⊓ cont)
    if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp body)
    else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ body)

/-- Mode-parameterized `FO(≤, BIT)` simulation sentence for a non-halted initial state
(`mode = false` existential, `mode = true` universal). -/
private noncomputable def largeMachineModeSentence {Q S : ℕ} (eState : State ≃ Fin Q)
    (B alt : ℕ) (mode : Bool) : (language (wordLanguage Bool)).Sentence :=
  Formula.iExs (Fin 3 ⊕ TraceVar k S B) (
    let h : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
      .var (.inr (.inl 0))
    let T : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
      .var (.inr (.inl 1))
    let t0 : (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
      .var (.inr (.inl 2))
    let tr0 : TraceVar k S B →
        (language (wordLanguage Bool)).Term (Empty ⊕ (Fin 3 ⊕ TraceVar k S B)) :=
      fun p => .var (.inr (.inr p))
    highestBit (wordLanguage Bool) (max (wordLanguage Bool)) h ⊓
    Formula.iExs Unit (scaleEq (wordLanguage Bool) B (h.relabel Sum.inl) (.var (.inr ())) ⊓
      addEq (wordLanguage Bool) (T.relabel Sum.inl) (one (wordLanguage Bool)) (.var (.inr ()))) ⊓
    t0.equal (zero (wordLanguage Bool)) ⊓
    stateAtFormula (k := k) eState h tr0 t0 M.q₀ ⊓
    (phaseFormula M eState alt mode).relabel Sum.inr)

/-- Top-level `FO(≤, BIT)` sentence simulating `M` for `T = B * h - 1` steps and `alt` alternations
on words of length `n ≥ N₀`. -/
private noncomputable def largeMachineSentence {Q S : ℕ} (eState : State ≃ Fin Q)
    (B alt : ℕ) : (language (wordLanguage Bool)).Sentence :=
  match M.kind M.q₀ with
  | .accept => ⊤
  | .reject => ⊥
  | .existential => largeMachineModeSentence M (S := S) eState B alt false
  | .universal => largeMachineModeSentence M (S := S) eState B alt true

/-- Extract the step-by-step configuration history along a coin sequence `coins : ℕ → Bool`. -/
private def runAt (input : List Bool) (coins : ℕ → Bool) : ℕ → RandomAccessAltCfg k State
  | 0 => M.initCfg
  | t + 1 => M.next input (coins t) (runAt input coins t)

omit [Finite State] in
private theorem runAt_add (input : List Bool) (coins : ℕ → Bool) (t d : ℕ) :
    runAt M input coins (t + d) =
      M.stepCoins input (List.ofFn fun i : Fin d => coins (t + i.val)) (runAt M input coins t) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [show t + (d + 1) = (t + 1) + d by omega, ih (t + 1), List.ofFn_succ]
    simp [RandomAccessAltMachine.stepCoins, runAt, Nat.add_assoc, Nat.add_comm 1]

omit [Finite State] in
private theorem runAt_eq_stepCoins (input : List Bool) (coins : ℕ → Bool) (t : ℕ) :
    runAt M input coins t =
      M.stepCoins input (List.ofFn fun i : Fin t => coins i.val) M.initCfg := by
  simpa only [Nat.zero_add, runAt] using runAt_add M input coins 0 t

omit [Finite State] in
private theorem runAt_congr (input : List Bool) {c₁ c₂ : ℕ → Bool} {t : ℕ}
    (hc : ∀ s < t, c₁ s = c₂ s) : runAt M input c₁ t = runAt M input c₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [runAt, ih (fun s hs => hc s (Nat.lt_succ_of_lt hs)), hc t (Nat.lt_succ_self t)]

/-- Predicate saying a packed trace `trVal : TraceVar k S B → Fin n` encodes the exact live
computation `runAt M w coins` on steps `[0, tEnd]`. -/
private def TraceMatchesRun {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (coins : ℕ → Bool) (tEnd : ℕ)
    (trVal : TraceVar k S B → Fin n) : Prop :=
  (∀ s ≤ tEnd, ∀ b : Fin S,
    readPackedBit h (fun r => (trVal (.stateBit b, r)).val) s =
      (eState (runAt M w coins s).state).val.testBit b.val) ∧
  (∀ s < tEnd,
    ¬ M.IsHalted (runAt M w coins s).state ∧
    let cfg := runAt M w coins s
    let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
    readPackedBit h (fun r => (trVal (.choice, r)).val) s = coins s ∧
    readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
      w[cfg.indexAddr]? ∧
    readPackedBit h (fun r => (trVal (.tapeMoveR (.inl ()),
      r)).val) s = decide (act.indexDir = .pos) ∧
    readPackedBit h (fun r => (trVal (.tapeMoveL (.inl ()),
      r)).val) s = decide (act.indexDir = .neg) ∧
    readOptBool h (fun r => (trVal (.tapeWritePres (.inl ()), r)).val)
      (fun r => (trVal (.tapeWriteBit (.inl ()), r)).val) s = act.indexWrite ∧
    ∀ i : Fin k,
      readPackedBit h (fun r => (trVal (.tapeMoveR (.inr i),
        r)).val) s = decide (act.workDir i = .pos) ∧
      readPackedBit h (fun r => (trVal (.tapeMoveL (.inr i),
        r)).val) s = decide (act.workDir i = .neg) ∧
      readOptBool h (fun r => (trVal (.tapeWritePres (.inr i), r)).val)
        (fun r => (trVal (.tapeWriteBit (.inr i), r)).val) s = act.workWrite i)

omit [Finite State] in
private theorem traceMatchesRun_pos_and_tapes {n Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} {h : ℕ} {coins : ℕ → Bool} {tEnd : ℕ}
    {trVal : TraceVar k S B → Fin n}
    (hmatch : TraceMatchesRun M eState w h coins tEnd trVal) :
    ∀ s ≤ tEnd,
      tapePosOf h (fun r => (trVal (.tapeMoveR (.inl ()), r)).val)
        (fun r => (trVal (.tapeMoveL (.inl ()), r)).val) s =
        (runAt M w coins s).indexPos ∧
      replayTape
        (tapePosOf h (fun r => (trVal (.tapeMoveR (.inl ()), r)).val)
          (fun r => (trVal (.tapeMoveL (.inl ()), r)).val))
        (readOptBool h (fun r => (trVal (.tapeWritePres (.inl ()), r)).val)
          (fun r => (trVal (.tapeWriteBit (.inl ()), r)).val))
        s = (runAt M w coins s).indexTape ∧
      ∀ i : Fin k,
        tapePosOf h (fun r => (trVal (.tapeMoveR (.inr i), r)).val)
          (fun r => (trVal (.tapeMoveL (.inr i), r)).val) s =
          (runAt M w coins s).workTapePos i ∧
        replayTape
          (tapePosOf h (fun r => (trVal (.tapeMoveR (.inr i), r)).val)
            (fun r => (trVal (.tapeMoveL (.inr i), r)).val))
          (readOptBool h (fun r => (trVal (.tapeWritePres (.inr i), r)).val)
            (fun r => (trVal (.tapeWriteBit (.inr i), r)).val))
          s = (runAt M w coins s).workTapes i := by
  intro s hs
  induction s with
  | zero =>
    refine ⟨by simp only [tapePosOf, packedPrefixCountVal, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_self, runAt, RandomAccessAltMachine.initCfg],
      rfl, fun i => ⟨by simp only [tapePosOf, packedPrefixCountVal, Finset.range_zero,
        Finset.sum_empty, Nat.cast_zero, sub_self, runAt, RandomAccessAltMachine.initCfg], rfl⟩⟩
  | succ s ih =>
    obtain ⟨hipos, hitape, hwork⟩ := ih (Nat.le_of_succ_le hs)
    obtain ⟨hnhalt, _, _, hidxR, hidxL, hidxW, hwi⟩ := hmatch.2 s hs
    have hdirSign (d : SignType) :
        ((decide (d = .pos)).toNat : ℤ) - ((decide (d = .neg)).toNat : ℤ) = (d : ℤ) := by
      cases d <;> decide
    have hstep : runAt M w coins (s + 1) = M.next w (coins s) (runAt M w coins s) := rfl
    have hkind : M.kind (runAt M w coins s).state = .existential ∨
        M.kind (runAt M w coins s).state = .universal := by
      cases hk : M.kind (runAt M w coins s).state with
      | accept => exact absurd (Or.inl hk) hnhalt
      | reject => exact absurd (Or.inr hk) hnhalt
      | existential => exact Or.inl rfl
      | universal => exact Or.inr rfl
    have hnext_eq : M.next w (coins s) (runAt M w coins s) =
        let cfg := runAt M w coins s
        let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
        { state := act.nextState
          indexTape := Function.update cfg.indexTape cfg.indexPos act.indexWrite
          indexPos := cfg.indexPos + (act.indexDir : ℤ)
          workTapes := fun i => Function.update (cfg.workTapes i) (cfg.workTapePos i)
            (act.workWrite i)
          workTapePos := fun i => cfg.workTapePos i + (act.workDir i : ℤ)
          steps := cfg.steps + 1 } := by
      unfold RandomAccessAltMachine.next
      rcases hkind with hk | hk <;> simp only [hk]
    rw [hstep, hnext_eq]
    dsimp only
    set act := M.tr (runAt M w coins s).state (w[(runAt M w coins s).indexAddr]?)
      ((runAt M w coins s).indexTape (runAt M w coins s).indexPos)
      (fun i => (runAt M w coins s).workTapes i ((runAt M w coins s).workTapePos i)) (coins s)
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · simp only [tapePosOf] at hipos ⊢
      rw [packedPrefixCountVal_succ, packedPrefixCountVal_succ, Nat.cast_add, Nat.cast_add,
        hidxR, hidxL, ← hipos, ← hdirSign act.indexDir]
      ring
    · simp only [replayTape, hipos, hitape, hidxW]
    · obtain ⟨hwpos, _⟩ := hwork i
      obtain ⟨hwR, hwL, _⟩ := hwi i
      simp only [tapePosOf] at hwpos ⊢
      rw [packedPrefixCountVal_succ, packedPrefixCountVal_succ, Nat.cast_add, Nat.cast_add,
        hwR, hwL, ← hwpos, ← hdirSign (act.workDir i)]
      ring
    · obtain ⟨hwpos, hwtape⟩ := hwork i
      obtain ⟨_, _, hwW⟩ := hwi i
      simp only [replayTape, hwpos, hwtape, hwW]

/-- Channel bit function unpacked from `runAt M w coins`. -/
private def runTraceBit {Q S : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (coins : ℕ → Bool) (ch : TraceChan k S) (s : ℕ) : Bool :=
  let cfg := runAt M w coins s
  let act := M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
    (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins s)
  match ch with
  | .stateBit b => (eState cfg.state).val.testBit b.val
  | .choice => coins s
  | .inPres => (w[cfg.indexAddr]?).isSome
  | .inBit => (w[cfg.indexAddr]?).getD false
  | .tapeMoveR (.inl ()) => decide (act.indexDir = .pos)
  | .tapeMoveR (.inr i) => decide (act.workDir i = .pos)
  | .tapeMoveL (.inl ()) => decide (act.indexDir = .neg)
  | .tapeMoveL (.inr i) => decide (act.workDir i = .neg)
  | .tapeWritePres (.inl ()) => act.indexWrite.isSome
  | .tapeWritePres (.inr i) => (act.workWrite i).isSome
  | .tapeWriteBit (.inl ()) => act.indexWrite.getD false
  | .tapeWriteBit (.inr i) => (act.workWrite i).getD false

/-- Pack a live computation `runAt M w coins` on `[0, tEnd]` into a concrete `Fin n`-valued trace.
-/
private def packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool) :
    TraceVar k S B → Fin n := fun (ch, r) =>
  ⟨packWords (runTraceBit M eState w coins ch) h B r, lt_trans (packWords_lt ..) hpow⟩

omit [Finite State] in
private theorem readPackedBit_packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool)
    (ch : TraceChan k S) {s : ℕ} (hs : s < B * h) :
    readPackedBit h (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (ch,
      r)).val) s =
      runTraceBit M eState w coins ch s :=
  readPackedBit_packWords (runTraceBit M eState w coins ch) hs

omit [Finite State] in
private theorem traceMatchesRun_packRunTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (coins : ℕ → Bool) (tEnd : ℕ)
    (ht : tEnd < B * h)
    (hlive : ∀ s < tEnd, ¬ M.IsHalted (runAt M w coins s).state) :
    TraceMatchesRun M (S := S) (B := B) eState w h coins tEnd
      (packRunTrace M (S := S) (B := B) eState w h hpow coins) := by
  have hrb (ch : TraceChan k S) {s : ℕ} (hs : s < B * h) :=
    readPackedBit_packRunTrace M (S := S) (B := B) eState w h hpow coins ch hs
  have hopt (c1 c2 : TraceChan k S) {s : ℕ} (hs : s < B * h) (o : Option Bool)
      (h1 : runTraceBit M eState w coins c1 s = o.isSome)
      (h2 : runTraceBit M eState w coins c2 s = o.getD false) :
      readOptBool h
        (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (c1, r)).val)
        (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins (c2, r)).val) s = o := by
    unfold readOptBool
    rw [hrb c1 hs, hrb c2 hs, h1, h2]
    cases o <;> rfl
  refine ⟨fun s hs b => hrb (.stateBit b) (lt_of_le_of_lt hs ht), fun s hs => ?_⟩
  have hsb : s < B * h := lt_trans hs ht
  exact ⟨hlive s hs, hrb .choice hsb, hopt .inPres .inBit hsb _ rfl rfl,
    hrb (.tapeMoveR (.inl ())) hsb, hrb (.tapeMoveL (.inl ())) hsb,
    hopt (.tapeWritePres (.inl ())) (.tapeWriteBit (.inl ())) hsb _ rfl rfl,
    fun i => ⟨hrb (.tapeMoveR (.inr i)) hsb, hrb (.tapeMoveL (.inr i)) hsb,
      hopt (.tapeWritePres (.inr i)) (.tapeWriteBit (.inr i)) hsb _ rfl rfl⟩⟩

omit [Finite State] in
private theorem runAt_steps_le (input : List Bool) (coins : ℕ → Bool) (s : ℕ) :
    (runAt M input coins s).steps ≤ s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => exact (next_steps_le M input (coins s) _).trans (Nat.add_le_add_right ih 1)

omit [Finite State] in
private theorem runAt_index_support (input : List Bool) (coins : ℕ → Bool) (s : ℕ) :
    (runAt M input coins s).indexPos ≤ (runAt M input coins s).steps ∧
    ∀ z : ℤ, ((runAt M input coins s).steps : ℤ) ≤ z →
      (runAt M input coins s).indexTape z = none := by
  rw [runAt_eq_stepCoins]
  exact stepCoins_index_support M input _ M.initCfg (by simp only [RandomAccessAltMachine.initCfg,
    Nat.cast_zero, le_rfl]) (fun _ _ => rfl)

omit [Finite State] in
/-- Pure arithmetic characterization of the index-tape length `L0` and decoded address
`cfg.indexAddr` at step `s` of `runAt M w coins s`. -/
private theorem indexTape_length_and_addr_iff {w : List Bool} {coins : ℕ → Bool} {s : ℕ}
    (hs : s < w.length) :
    let cfg := runAt M w coins s
    let L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
    L0 < w.length ∧
    (∀ L : Fin w.length,
      (cfg.indexTape (L.val : ℤ) = none ∧ ∀ c : Fin w.length,
        c.val < L.val → cfg.indexTape (c.val : ℤ) ≠ none) ↔ L.val = L0) ∧
    (∀ a : Fin w.length,
      (∀ c : Fin w.length, a.val.testBit c.val = true ↔
        c.val < L0 ∧ cfg.indexTape (c.val : ℤ) = some true) ↔ a.val = cfg.indexAddr) := by
  intro cfg L0
  have hsteps_le : cfg.steps ≤ s := runAt_steps_le M w coins s
  have hsupp := (runAt_index_support M w coins s).2
  have hL0_le : L0 ≤ cfg.steps := by
    by_contra hgt
    have h1 := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 cfg.steps (by omega)
    simp only [zero_add] at h1
    rw [hsupp (cfg.steps : ℤ) le_rfl] at h1
    cases h1
  have hL0_lt : L0 < w.length := lt_of_le_of_lt (hL0_le.trans hsteps_le) hs
  have hL0_none : cfg.indexTape (L0 : ℤ) = none := by
    have := readIndexBits_end_eq_none cfg.indexTape (cfg.steps + 1) 0
      ⟨cfg.steps, Nat.lt_succ_self _, by simpa only [zero_add] using hsupp (cfg.steps : ℤ) le_rfl⟩
    simpa only [zero_add] using this
  have hL0_pre (c : ℕ) (hc : c < L0) : cfg.indexTape (c : ℤ) ≠ none := by
    have := readIndexBits_getElem_eq cfg.indexTape (cfg.steps + 1) 0 c hc
    simp only [zero_add] at this
    rw [this]
    exact Option.some_ne_none _
  refine ⟨hL0_lt, fun L => ⟨?_, fun heq => heq ▸ ⟨hL0_none, fun c hc => hL0_pre c.val hc⟩⟩,
    fun a => ?_⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hL0_pre L.val hlt h1
    · exact h2 ⟨L0, hL0_lt⟩ hgt hL0_none
  · have hspec := readIndexBits_spec_unique cfg.indexTape (cfg.steps + 1) L0 (by omega)
      hL0_none hL0_pre
    have hbit (c : ℕ) : cfg.indexAddr.testBit c = true ↔
        c < L0 ∧ cfg.indexTape (c : ℤ) = some true := by
      rw [RandomAccessAltCfg.indexAddr, testBit_lsbValue]
      by_cases hc : c < L0
      · rw [hspec.2 c hc]
        simp only [hc, true_and, Option.some.injEq]
      · rw [List.getD_eq_default _ _ (by omega)]
        simp only [Bool.false_eq_true, hc, false_and]
    refine ⟨fun ha => Nat.eq_of_testBit_eq fun c => Bool.eq_iff_iff.mpr ?_,
      fun ha c => by rw [ha, hbit c.val]⟩
    by_cases hc : c < w.length
    · rw [ha ⟨c, hc⟩, hbit c]
    · have h1 : a.val.testBit c = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le a.isLt
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))))
      have h2 : cfg.indexAddr.testBit c = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq, hbit c]
        rintro ⟨hcl, _⟩
        omega
      simp only [h1, h2]

omit [Finite State] in
/-- Realization of `indexQueryFormula` at arbitrary terms `(hT, trT, sT)` evaluating to
`(h, trVal, s)` on a trace matching `runAt` up to `s`. -/
private theorem realize_indexQueryFormula.{u} {Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} (hw : 2 ≤ w.length)
    {h : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (hspace : B * h < w.length)
    {coins : ℕ → Bool} {s : ℕ} (hs : s < B * h)
    {trVal : TraceVar k S B → Fin w.length}
    (hmatch : TraceMatchesRun M eState w h coins s trVal)
    {α : Type u} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = s → (∀ p, (trT p).realize v = trVal p) →
    ((indexQueryFormula (k := k) hT trT sT).Realize v ↔
      readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
        w[(runAt M w coins s).indexAddr]?) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv htrv
  obtain ⟨-, hitape, -⟩ := traceMatchesRun_pos_and_tapes M hmatch s le_rfl
  set cfg := runAt M w coins s
  set L0 := (readIndexBits cfg.indexTape (cfg.steps + 1) 0).length
  obtain ⟨hL0_lt, hL_unique, haddr_iff⟩ := indexTape_length_and_addr_iff M (lt_trans hs hspace)
  let mkCell {β : Type u} (g : α → β) (v' : β → Fin w.length) (sym : Option Bool)
      (u : Unit → Fin w.length) : Prop :=
    (cellAtNat (wordLanguage Bool) B (hT.relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeMoveR (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeMoveL (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeWritePres (.inl ()), r)).relabel (Sum.inl ∘ g))
      (fun r => (trT (.tapeWriteBit (.inl ()), r)).relabel (Sum.inl ∘ g))
      (sT.relabel (Sum.inl ∘ g)) (.var (.inr ())) sym).Realize (Sum.elim v' u)
  have hcell {β : Type u} (g : α → β) (v' : β → Fin w.length) (hg : ∀ x, v' (g x) = v x)
      (sym : Option Bool) (u : Unit → Fin w.length) :
      mkCell g v' sym u ↔ cfg.indexTape ((u ()).val : ℤ) = sym := by
    have hr (tm : (language (wordLanguage Bool)).Term α) :
        (tm.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u) = tm.realize v := by
      rw [Term.realize_relabel]
      exact congrArg (Term.realize · tm) (funext fun x => by simp [hg])
    have hhr : ((hT.relabel (Sum.inl ∘ g)).realize (Sum.elim v' u)).val = h := by rw [hr, hhv]
    dsimp only [mkCell]
    rw [realize_cellAtNat _ _ _ _ _ _ _ _ _ (hhr ▸ hhpos) (hhr ▸ hpow) (hhr ▸ hspace)
      (by rw [hr, hhr, hsv]; exact hs.le)]
    simp only [hr, hhv, hsv, htrv, Term.realize_var, Sum.elim_inr]
    exact iff_of_eq (congrArg (· = sym) (congrFun hitape ((u ()).val : ℤ)))
  fo_simp [indexQueryFormula, not_le, and_assoc]
  have hL_branch (uL : Unit → Fin w.length) :
      mkCell id v none uL ∧
      (∀ uc : Unit → Fin w.length, (uc ()).val < (uL ()).val →
        ¬ mkCell Sum.inl (Sum.elim v uL) none uc) ↔ (uL ()).val = L0 := by
    simp_rw [hcell id v (fun _ => rfl) none, hcell Sum.inl (Sum.elim v uL) (fun _ => rfl) none]
    rw [← hL_unique (uL ())]
    exact and_congr_right fun _ => ⟨fun h c hc => h (fun _ => c) hc, fun h uc => h (uc ())⟩
  have haEq (uL : Unit → Fin w.length) (hLeq : (uL ()).val = L0) (ua : Unit → Fin w.length) :
      (∀ uc : Unit → Fin w.length,
        (ua ()).val.testBit (uc ()).val = true ↔
          (uc ()).val < (uL ()).val ∧
          mkCell (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.elim v uL) ua) (some true) uc) ↔
      (ua ()).val = cfg.indexAddr := by
    simp_rw [hLeq, hcell (Sum.inl ∘ Sum.inl) (Sum.elim (Sum.elim v uL) ua) (fun _ => rfl)
      (some true)]
    rw [← haddr_iff (ua ())]
    exact ⟨fun h c => h (fun _ => c), fun h uc => h (uc ())⟩
  have hletOpt (uL ua : Unit → Fin w.length) (b : Bool) :
      ((wordStructure w).RelMap (wordLanguage.letterSymb b) ![ua ()] ∧
        (optBoolAt (wordLanguage Bool) (hT.relabel (fun x => Sum.inl (Sum.inl x)))
          (fun r => (trT (.inPres, r)).relabel (fun x => Sum.inl (Sum.inl x)))
          (fun r => (trT (.inBit, r)).relabel (fun x => Sum.inl (Sum.inl x)))
          (sT.relabel (fun x => Sum.inl (Sum.inl x))) (some b)).Realize
            (Sum.elim (Sum.elim v uL) ua)) ↔
      w[(ua ()).val] = b ∧
        readOptBool h (fun r => (trVal (.inPres, r)).val) (fun r => (trVal (.inBit, r)).val) s =
          some b := by
    rw [realize_optBoolAt]
    fo_simp [hhv, hsv, htrv]
    exact and_congr_left fun _ => wordStructure.relMap_letterSymb w b _
  constructor
  · rintro ⟨uL, hL1, hL2, hcase⟩
    have hLeq : (uL ()).val = L0 := (hL_branch uL).mp ⟨hL1, hL2⟩
    rcases hcase with ⟨ua, ha, hres⟩ | ⟨hnoa, hnone⟩
    · have haVal : (ua ()).val = cfg.indexAddr := (haEq uL hLeq ua).mp ha
      rw [List.getElem?_eq_getElem (haVal ▸ (ua ()).isLt)]
      rcases hres with h | h <;>
        · obtain ⟨hb, hopt⟩ := (hletOpt uL ua _).mp (by simpa only [LHom.map_onRelation] using h)
          exact hopt.trans (congrArg some (by simpa only [haVal] using hb.symm))
    · rw [realize_optBoolAt] at hnone
      fo_simp [hhv, hsv, htrv] at hnone
      have hge : w.length ≤ cfg.indexAddr := by
        by_contra hlt
        exact hnoa ⟨fun _ => ⟨cfg.indexAddr, by omega⟩,
          (haEq uL hLeq (fun _ => ⟨cfg.indexAddr, by omega⟩)).mpr rfl⟩
      rw [hnone, List.getElem?_eq_none hge]
  · intro hin
    let uL : Unit → Fin w.length := fun _ => ⟨L0, hL0_lt⟩
    obtain ⟨hL1, hL2⟩ := (hL_branch uL).mpr rfl
    refine ⟨uL, hL1, hL2, ?_⟩
    by_cases hlt : cfg.indexAddr < w.length
    · left
      let ua : Unit → Fin w.length := fun _ => ⟨cfg.indexAddr, hlt⟩
      refine ⟨ua, (haEq uL rfl ua).mpr rfl, ?_⟩
      rw [List.getElem?_eq_getElem hlt] at hin
      cases hb : w[cfg.indexAddr]
      · exact Or.inr (by simpa only [LHom.map_onRelation] using
          (hletOpt uL ua false).mpr ⟨hb, hin.trans (congrArg some hb)⟩)
      · exact Or.inl (by simpa only [LHom.map_onRelation] using
          (hletOpt uL ua true).mpr ⟨hb, hin.trans (congrArg some hb)⟩)
    · right
      refine ⟨fun ⟨ua, hua⟩ => hlt ((haEq uL rfl ua).mp hua ▸ (ua ()).isLt), ?_⟩
      rw [realize_optBoolAt]
      fo_simp [hhv, hsv, htrv]
      exact hin.trans (List.getElem?_eq_none (by omega))

omit [Finite State] in
private theorem stateAt_unique {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (h s : ℕ)
    (w : Fin S → Fin B → ℕ) {q₁ q₂ : State}
    (h₁ : ∀ b : Fin S, readPackedBit h (w b) s = (eState q₁).val.testBit b.val)
    (h₂ : ∀ b : Fin S, readPackedBit h (w b) s = (eState q₂).val.testBit b.val) : q₁ = q₂ := by
  apply eState.injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < S
  · rw [← h₁ ⟨b, hb⟩, h₂ ⟨b, hb⟩]
  · have hge : S ≤ b := Nat.le_of_not_gt hb
    have h1 : (eState q₁).val.testBit b = false :=
      Nat.testBit_lt_two_pow ((hS q₁).trans_le (Nat.pow_le_pow_right (by decide) hge))
    have h2 : (eState q₂).val.testBit b = false :=
      Nat.testBit_lt_two_pow ((hS q₂).trans_le (Nat.pow_le_pow_right (by decide) hge))
    rw [h1, h2]

private theorem realize_kindAtFormula {n Q S B : ℕ} [Fact (2 ≤ n)]
    [(wordLanguage Bool).Structure (Fin n)] {α : Type*}
    (eState : State ≃ Fin Q) (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {h : (language (wordLanguage Bool)).Term α}
    {tr : TraceVar k S B → (language (wordLanguage Bool)).Term α}
    {s : (language (wordLanguage Bool)).Term α} {kd : AltStateKind} {v : α → Fin n}
    {hv sv : ℕ} {trv : TraceVar k S B → Fin n} {q0 : State}
    (hq0 : ∀ b : Fin S,
      readPackedBit hv (fun r => (trv (.stateBit b, r)).val) sv = (eState q0).val.testBit b.val)
    (hh : (h.realize v).val = hv) (hs : (s.realize v).val = sv)
    (htr : ∀ p, (tr p).realize v = trv p) :
    (kindAtFormula M eState h tr s kd).Realize v ↔ M.kind q0 = kd := by
  let : Fintype State := Fintype.ofFinite State
  have hq0' : ∀ b : Fin S,
      readPackedBit (h.realize v).val (fun r => ((tr (.stateBit b, r)).realize v).val)
        (s.realize v).val = (eState q0).val.testBit b.val := by
    intro b
    rw [hh, hs]
    simpa only [htr] using hq0 b
  fo_simp [kindAtFormula]
  constructor
  · rintro ⟨q, hq⟩
    split_ifs at hq with hkq
    · rw [realize_stateAtFormula] at hq
      have heq := stateAt_unique eState hS (h.realize v).val (s.realize v).val
        (fun b r => ((tr (.stateBit b, r)).realize v).val) hq0' hq
      exact heq ▸ hkq
    · exact False.elim hq
  · intro hkd
    refine ⟨q0, ?_⟩
    simp only [hkd, ↓reduceIte]
    exact (realize_stateAtFormula eState h tr s q0 v).mpr hq0'

omit [Finite State] in
/-- Transfer single-step trace-matching fields at step `s` between two traces that agree on all
channels at `s`, given matching configurations and coins. -/
private theorem traceMatchesRun_step_congr {Q S B : ℕ} {eState : State ≃ Fin Q}
    {w : List Bool} {h s : ℕ} {coins₁ coins₂ : ℕ → Bool}
    {tr₁ tr₂ : TraceVar k S B → Fin w.length}
    (hrun : runAt M w coins₂ s = runAt M w coins₁ s) (hcoin : coins₂ s = coins₁ s)
    (hch : ∀ ch : TraceChan k S,
      readPackedBit h (fun r => (tr₂ (ch, r)).val) s =
        readPackedBit h (fun r => (tr₁ (ch, r)).val) s)
    {t₁ : ℕ} (hs : s < t₁) (hmatch : TraceMatchesRun M eState w h coins₁ t₁ tr₁) :
    let cfg := runAt M w coins₂ s
    let act := M.tr cfg.state w[cfg.indexAddr]? (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins₂ s)
    ¬ M.IsHalted cfg.state ∧
    readPackedBit h (fun r => (tr₂ (.choice, r)).val) s = coins₂ s ∧
    readOptBool h (fun r => (tr₂ (.inPres, r)).val) (fun r => (tr₂ (.inBit, r)).val) s =
      w[cfg.indexAddr]? ∧
    readPackedBit h (fun r => (tr₂ (.tapeMoveR (.inl ()), r)).val) s =
      decide (act.indexDir = .pos) ∧
    readPackedBit h (fun r => (tr₂ (.tapeMoveL (.inl ()), r)).val) s =
      decide (act.indexDir = .neg) ∧
    readOptBool h (fun r => (tr₂ (.tapeWritePres (.inl ()), r)).val)
      (fun r => (tr₂ (.tapeWriteBit (.inl ()), r)).val) s = act.indexWrite ∧
    ∀ i : Fin k,
      readPackedBit h (fun r => (tr₂ (.tapeMoveR (.inr i), r)).val) s =
        decide (act.workDir i = .pos) ∧
      readPackedBit h (fun r => (tr₂ (.tapeMoveL (.inr i), r)).val) s =
        decide (act.workDir i = .neg) ∧
      readOptBool h (fun r => (tr₂ (.tapeWritePres (.inr i), r)).val)
        (fun r => (tr₂ (.tapeWriteBit (.inr i), r)).val) s = act.workWrite i := by
  have hro (c1 c2 : TraceChan k S) :
      readOptBool h (fun r => (tr₂ (c1, r)).val) (fun r => (tr₂ (c2, r)).val) s =
        readOptBool h (fun r => (tr₁ (c1, r)).val) (fun r => (tr₁ (c2, r)).val) s := by
    simp only [readOptBool, hch c1, hch c2]
  have hp := hmatch.2 s hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · simpa only [hrun] using hp.1
  · simpa only [hcoin, hch .choice] using hp.2.1
  · simpa only [hrun, hro .inPres .inBit] using hp.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveR (.inl ()))] using hp.2.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveL (.inl ()))] using hp.2.2.2.2.1
  · simpa only [hrun, hcoin, hro (.tapeWritePres (.inl ())) (.tapeWriteBit (.inl ()))] using
      hp.2.2.2.2.2.1
  · simpa only [hrun, hcoin, hch (.tapeMoveR (.inr i))] using (hp.2.2.2.2.2.2 i).1
  · simpa only [hrun, hcoin, hch (.tapeMoveL (.inr i))] using (hp.2.2.2.2.2.2 i).2.1
  · simpa only [hrun, hcoin, hro (.tapeWritePres (.inr i)) (.tapeWriteBit (.inr i))] using
      (hp.2.2.2.2.2.2 i).2.2

/-- Soundness of a single `stepValidFormula` transition step `m → m + 1` inside `validPhase_sound`.
-/
private theorem stepValidFormula_sound {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h m : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hmB : m < B * h) {mode : Bool} {coins' : ℕ → Bool}
    {trNext : TraceVar k S B → Fin w.length}
    (hmatchM : TraceMatchesRun M eState w h coins' m trNext)
    (hkm : M.kind (runAt M w coins' m).state = (if mode then .universal else .existential))
    (hcoinM : coins' m = readPackedBit h (fun r => (trNext (.choice, r)).val) m)
    {α : Type*} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT sNextT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = m → (sNextT.realize v).val = m + 1 →
    (∀ p, (trT p).realize v = trNext p) →
    (stepValidFormula M eState hT trT sT sNextT).Realize v →
    TraceMatchesRun M eState w h coins' (m + 1) trNext := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv hsNv htrv hsvF
  have hnhaltM : ¬ M.IsHalted (runAt M w coins' m).state := by
    cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkm <;>
      simp only [RandomAccessAltMachine.IsHalted, hkm, reduceCtorEq, or_self, not_false_eq_true]
  rw [stepValidFormula, Formula.realize_inf] at hsvF
  obtain ⟨hiq, htr⟩ := hsvF
  have hinM : readOptBool h (fun r => (trNext (.inPres, r)).val)
      (fun r => (trNext (.inBit, r)).val) m = w[(runAt M w coins' m).indexAddr]? :=
    (realize_indexQueryFormula M (eState := eState) hw hhpos hpow (by omega) hmB hmatchM
      hT trT sT v hhv hsv htrv).mp hiq
  let : Fintype State := Fintype.ofFinite State
  simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf] at htr
  obtain ⟨q, ib, idxSym, wSyms, b, ⟨⟨⟨⟨⟨⟨⟨⟨hqst, hib⟩, hchb⟩, hidxR⟩, hwR⟩, hqnext⟩, hidxDir⟩,
    hidxWr⟩, hwWr⟩⟩ := htr
  rw [realize_stateAtFormula] at hqst hqnext
  simp only [hhv, hsv, hsNv, htrv] at hqst hqnext
  have hqeq : q = (runAt M w coins' m).state :=
    (stateAt_unique eState hS h m (fun b' r => (trNext (.stateBit b', r)).val)
      (hmatchM.1 m le_rfl) hqst).symm
  subst hqeq
  rw [realize_optBoolAt] at hib
  simp only [traceStream, hhv, hsv, htrv] at hib
  have hib_eq : ib = w[(runAt M w coins' m).indexAddr]? := by
    rw [← hinM]
    exact hib.symm
  subst hib_eq
  have hch_eq : b = coins' m := by
    rw [hcoinM]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
        traceStream, hhv, hsv, htrv] at hchb
      exact (Bool.eq_false_iff.mpr hchb).symm
    · simp only [↓reduceIte, realize_packedBit_iff, traceStream, hhv, hsv, htrv] at hchb
      exact hchb.symm
  subst hch_eq
  obtain ⟨hipos, hitape, hwork⟩ := traceMatchesRun_pos_and_tapes M hmatchM m le_rfl
  rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
    (hhv ▸ hsv ▸ hmB.le)] at hidxR
  have hidxSym_eq : idxSym = (runAt M w coins' m).indexTape (runAt M w coins' m).indexPos := by
    rw [← hidxR]
    simp only [traceStream, hhv, hsv, htrv, hipos, hitape]
  subst hidxSym_eq
  have hwSyms_eq : wSyms =
      fun i => (runAt M w coins' m).workTapes i ((runAt M w coins' m).workTapePos i) := by
    funext i
    have hi := hwR i
    rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
      (hhv ▸ hsv ▸ hmB.le)] at hi
    obtain ⟨hwpos, hwtape⟩ := hwork i
    rw [← hi]
    simp only [traceStream, hhv, hsv, htrv, hwpos, hwtape]
  subst hwSyms_eq
  rw [realize_dirAtFormula] at hidxDir
  rw [realize_optBoolAt] at hidxWr
  simp only [traceStream, hhv, hsv, htrv] at hidxDir hidxWr
  have hnextState : (runAt M w coins' (m + 1)).state =
      (M.tr (runAt M w coins' m).state (w[(runAt M w coins' m).indexAddr]?)
        ((runAt M w coins' m).indexTape (runAt M w coins' m).indexPos)
        (fun i => (runAt M w coins' m).workTapes i ((runAt M w coins' m).workTapePos i))
        (coins' m)).nextState := by
    change (M.next w (coins' m) (runAt M w coins' m)).state = _
    unfold RandomAccessAltMachine.next
    cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hkm <;> simp only [hkm]
  refine ⟨fun s hs b' => ?_, fun s hs => ?_⟩
  · by_cases hsm : s ≤ m
    · exact hmatchM.1 s hsm b'
    · have heq : s = m + 1 := by omega
      rw [heq, hnextState]
      exact hqnext b'
  · by_cases hsm : s < m
    · exact hmatchM.2 s hsm
    · have heq : s = m := by omega
      rw [heq]
      refine ⟨hnhaltM, hcoinM.symm, hinM, hidxDir.1, hidxDir.2, hidxWr, fun i => ?_⟩
      obtain ⟨hdw, hww⟩ := hwWr i
      rw [realize_dirAtFormula] at hdw
      rw [realize_optBoolAt] at hww
      simp only [traceStream, hhv, hsv, htrv] at hdw hww
      exact ⟨hdw.1, hdw.2, hww⟩

/-- Soundness of `validPhaseFormula`: any satisfying `(tNext, trNext)` defines a coin extension
whose single-mode run matches `trNext` through `tNext`. -/
private theorem validPhase_sound {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h)
    {mode : Bool} {tPrev : ℕ} (htPrev : tPrev ≤ T)
    {coins : ℕ → Bool}
    {trPrev trNext : TraceVar k S B → Fin w.length}
    {tNext : Fin w.length}
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hvalid :
      letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
      letI : Fact (2 ≤ w.length) := ⟨hw⟩
      (validPhaseFormula M eState
        (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
        (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p)))
        (.var (.inr (.inl ()))) (fun p => .var (.inr (.inr p)))).Realize
        (Sum.elim
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
            trPrev)
          (Sum.elim (fun _ => tNext) trNext))) :
    let coins' : ℕ → Bool := fun s =>
      if s < tPrev then coins s else readPackedBit h (fun r => (trNext (.choice, r)).val) s
    let phaseKind : AltStateKind := if mode then .universal else .existential
    tPrev ≤ tNext.val ∧ tNext.val ≤ T ∧
    (∀ s < tPrev, coins' s = coins s) ∧
    (∀ s, tPrev ≤ s → s < tNext.val → M.kind (runAt M w coins' s).state = phaseKind) ∧
    M.kind (runAt M w coins' tNext.val).state ≠ phaseKind ∧
    TraceMatchesRun M eState w h coins' tNext.val trNext := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro coins' phaseKind
  rw [validPhaseFormula] at hvalid
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var,
    Fin.le_def] at hvalid
  obtain ⟨⟨⟨⟨hpt, htT⟩, hagree⟩, hsteps⟩, hnotEnd⟩ := hvalid
  change tPrev ≤ tNext.val at hpt
  change tNext.val ≤ T at htT
  have hcoins_lt : ∀ s < tPrev, coins' s = coins s := fun s hs => by
    simp only [coins', hs, ↓reduceIte]
  have hrun_prev : ∀ s ≤ tPrev, runAt M w coins' s = runAt M w coins s := fun s hs =>
    runAt_congr M w fun u hu => hcoins_lt u (lt_of_lt_of_le hu hs)
  rw [traceAgreeFormula] at hagree
  simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
    realize_le, Term.realize_relabel, Term.realize_var, Fin.le_def, not_le,
    Formula.realize_iInf, Formula.realize_iff, realize_packedBit_iff, traceStream] at hagree
  have hch_agree (s : ℕ) (hs : s < tPrev) (ch : TraceChan k S) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (trPrev (ch, r)).val) s := by
    have hsn : s < w.length := lt_trans (lt_trans hs (lt_of_le_of_lt htPrev hTB)) (by omega)
    exact Bool.eq_iff_iff.mpr (hagree.1 (fun _ => ⟨s, hsn⟩) hs ch).symm
  have hst_agree (b : Fin S) :
      readPackedBit h (fun r => (trNext (.stateBit b, r)).val) tPrev =
        readPackedBit h (fun r => (trPrev (.stateBit b, r)).val) tPrev :=
    Bool.eq_iff_iff.mpr (hagree.2 b).symm
  have hmatch_at (m : ℕ) (hm1 : tPrev ≤ m) (hm2 : m ≤ tNext.val) :
      TraceMatchesRun M eState w h coins' m trNext ∧
      (∀ s, tPrev ≤ s → s < m → M.kind (runAt M w coins' s).state = phaseKind) := by
    induction m, hm1 using Nat.le_induction with
    | base =>
      refine ⟨⟨fun s hs b => ?_, fun s hs => traceMatchesRun_step_congr M (hrun_prev s hs.le)
        (hcoins_lt s hs) (hch_agree s hs) hs hmatchPrev⟩, fun s hs1 hs2 => by omega⟩
      rw [hrun_prev s hs]
      by_cases hslt : s < tPrev
      · rw [hch_agree s hslt (.stateBit b)]
        exact hmatchPrev.1 s hs b
      · have heq : s = tPrev := by omega
        rw [heq, hst_agree b]
        exact hmatchPrev.1 tPrev le_rfl b
    | succ m hm1 ih =>
      obtain ⟨hmatchM, hkM⟩ := ih (Nat.le_of_succ_le hm2)
      have hmn : m < w.length := lt_trans (lt_of_lt_of_le hm2 (htT.trans hTB.le)) (by omega)
      have hmB : m < B * h := lt_of_lt_of_le hm2 (htT.trans hTB.le)
      rw [Formula.realize_iAlls] at hsteps
      have hstepM := hsteps (fun _ => ⟨m, hmn⟩)
      simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, realize_le,
        Term.realize_relabel, Term.realize_var, Sum.elim_inr, Fin.le_def, not_le] at hstepM
      obtain ⟨hkindM, hstepEx⟩ := hstepM ⟨hm1, hm2⟩
      have hkm : M.kind (runAt M w coins' m).state = phaseKind :=
        (realize_kindAtFormula M eState hS (hmatchM.1 m le_rfl) rfl rfl (fun _ => rfl)).mp hkindM
      rw [Formula.realize_iExs] at hstepEx
      obtain ⟨uSucc, hstepInf⟩ := hstepEx
      rw [Formula.realize_inf] at hstepInf
      obtain ⟨hadd, hsv⟩ := hstepInf
      simp only [realize_addEq, realize_one_val, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr] at hadd
      have hmatchNext := stepValidFormula_sound M eState hS hw hhpos hpow h2space hmB
        hmatchM hkm (by simp only [coins', show ¬ m < tPrev by omega, ↓reduceIte])
        _ _ _ _ _ rfl rfl (by simpa only [Term.realize_var, Sum.elim_inr] using hadd.symm)
        (fun _ => rfl) hsv
      refine ⟨hmatchNext, fun s hs1 hs2 => ?_⟩
      by_cases hsm : s < m
      · exact hkM s hs1 hsm
      · exact (show s = m by omega) ▸ hkm
  obtain ⟨hmatchEnd, hkindRange⟩ := hmatch_at tNext.val hpt le_rfl
  have hnotEnd' : M.kind (runAt M w coins' tNext.val).state ≠ phaseKind := fun hkeq =>
    hnotEnd ((realize_kindAtFormula M eState hS
      (hmatchEnd.1 tNext.val le_rfl) rfl rfl (fun _ => rfl)).mpr hkeq)
  exact ⟨hpt, htT, hcoins_lt, hkindRange, hnotEnd', hmatchEnd⟩

/-- Pack an extension of `trPrev` (keeping `trPrev` verbatim for `s < tPrev` and packing
`runAt M w coins'` for `s ≥ tPrev`). -/
private def packExtTrace {n Q S B : ℕ} (eState : State ≃ Fin Q)
    (w : List Bool) (h : ℕ) (hpow : 2 ^ h < n) (tPrev : ℕ)
    (trPrev : TraceVar k S B → Fin n) (coins' : ℕ → Bool) :
    TraceVar k S B → Fin n := fun (ch, r) =>
  let fresh : TraceVar k S B → Fin n := packRunTrace M (S := S) (B := B) eState w h hpow coins'
  let f : ℕ → Bool := fun s =>
    if s < tPrev then readPackedBit h (fun r' => (trPrev (ch, r')).val) s
    else readPackedBit h (fun r' => (fresh (ch, r')).val) s
  ⟨packWords f h B r, lt_trans (packWords_lt f h B r) hpow⟩

/-- Completeness of a single `stepValidFormula` transition step at `s < tNext`. -/
private theorem stepValidFormula_complete {Q S B : ℕ} (eState : State ≃ Fin Q)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h s tNext : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hs2 : s < tNext) (hsB : s < B * h) {mode : Bool} {coins' : ℕ → Bool}
    {trNext : TraceVar k S B → Fin w.length}
    (hmatchNext : TraceMatchesRun M eState w h coins' tNext trNext)
    (hks : M.kind (runAt M w coins' s).state = (if mode then .universal else .existential))
    {α : Type*} (hT : (language (wordLanguage Bool)).Term α)
    (trT : TraceVar k S B → (language (wordLanguage Bool)).Term α)
    (sT sNextT : (language (wordLanguage Bool)).Term α) (v : α → Fin w.length) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    (hT.realize v).val = h → (sT.realize v).val = s → (sNextT.realize v).val = s + 1 →
    (∀ p, (trT p).realize v = trNext p) →
    (stepValidFormula M eState hT trT sT sNextT).Realize v := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  intro hhv hsv hsNv htrv
  rw [stepValidFormula, Formula.realize_inf]
  refine ⟨?_, ?_⟩
  · have hmatchS : TraceMatchesRun M eState w h coins' s trNext :=
      ⟨fun u hu => hmatchNext.1 u (hu.trans hs2.le), fun u hu => hmatchNext.2 u (lt_trans hu hs2)⟩
    exact (realize_indexQueryFormula M (eState := eState) hw hhpos hpow (by omega) hsB hmatchS
      hT trT sT v hhv hsv htrv).mpr (hmatchNext.2 s hs2).2.2.1
  · let : Fintype State := Fintype.ofFinite State
    simp only [Formula.realize_iSup, Formula.realize_inf, Formula.realize_iInf]
    set cfg := runAt M w coins' s
    refine ⟨cfg.state, w[cfg.indexAddr]?, cfg.indexTape cfg.indexPos,
      fun i => cfg.workTapes i (cfg.workTapePos i), coins' s, ?_⟩
    obtain ⟨_, hch, hin, hidxR, hidxL, hidxW, hwi⟩ := hmatchNext.2 s hs2
    obtain ⟨hipos, hitape, hwork⟩ := traceMatchesRun_pos_and_tapes M hmatchNext s hs2.le
    have hnextState : (runAt M w coins' (s + 1)).state =
        (M.tr cfg.state (w[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
          (fun i => cfg.workTapes i (cfg.workTapePos i)) (coins' s)).nextState := by
      change (M.next w (coins' s) cfg).state = _
      unfold RandomAccessAltMachine.next
      cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hks <;> simp only [hks]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [realize_stateAtFormula]
      simpa only [hhv, hsv, htrv] using hmatchNext.1 s hs2.le
    · rw [realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using hin
    · cases hb : coins' s
      · simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_not, realize_packedBit_iff,
          traceStream, hhv, hsv, htrv]
        rw [hb] at hch
        exact Bool.eq_false_iff.mp hch
      · simp only [↓reduceIte, realize_packedBit_iff, traceStream, hhv, hsv, htrv]
        rw [hb] at hch
        exact hch
    · rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
        (hhv ▸ hsv ▸ hsB.le)]
      simp only [traceStream, hhv, hsv, htrv, hipos, hitape, cfg]
    · intro i
      rw [realize_lastTapeWrite _ _ _ _ _ _ _ _ (hhv ▸ hhpos) (hhv ▸ hpow) (by rw [hhv]; omega)
        (hhv ▸ hsv ▸ hsB.le)]
      obtain ⟨hwpos, hwtape⟩ := hwork i
      simp only [traceStream, hhv, hsv, htrv, hwpos, hwtape, cfg]
    · rw [realize_stateAtFormula, ← hnextState]
      simpa only [hhv, hsNv, htrv] using hmatchNext.1 (s + 1) hs2
    · rw [realize_dirAtFormula]
      simpa only [traceStream, hhv, hsv, htrv] using ⟨hidxR, hidxL⟩
    · rw [realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using hidxW
    · intro i
      rw [realize_dirAtFormula, realize_optBoolAt]
      simpa only [traceStream, hhv, hsv, htrv] using ⟨⟨(hwi i).1, (hwi i).2.1⟩, (hwi i).2.2⟩

/-- Completeness of `validPhaseFormula`: any valid coin extension halting by `T` produces a
satisfying `(tNext, trNext)` at the first exit from `mode`. -/
private theorem validPhase_complete {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h)
    {mode : Bool} {tPrev tNext : ℕ} (htPrev : tPrev ≤ tNext) (htNext : tNext ≤ T)
    {coins coins' : ℕ → Bool}
    (hcoins : ∀ s < tPrev, coins' s = coins s)
    {trPrev : TraceVar k S B → Fin w.length}
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hstay : ∀ s, tPrev ≤ s → s < tNext →
      M.kind (runAt M w coins' s).state = (if mode then .universal else .existential))
    (hexit : M.kind (runAt M w coins' tNext).state ≠ (if mode then .universal else .existential)) :
    let trNext := packExtTrace M eState w h hpow tPrev trPrev coins'
    TraceMatchesRun M eState w h coins' tNext trNext ∧
    (letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
     letI : Fact (2 ≤ w.length) := ⟨hw⟩
     (validPhaseFormula M eState
       (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
       (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p)))
       (.var (.inr (.inl ()))) (fun p => .var (.inr (.inr p)))).Realize
       (Sum.elim
         (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
           ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev,
             lt_trans (lt_of_le_of_lt (htPrev.trans htNext) hTB) (by omega)⟩]
           trPrev)
         (Sum.elim (fun _ => ⟨tNext,
           lt_trans (lt_of_le_of_lt htNext hTB) (by omega)⟩) trNext))) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  set trNext := packExtTrace M eState w h hpow tPrev trPrev coins'
  have hrun_prev : ∀ s ≤ tPrev, runAt M w coins' s = runAt M w coins s := fun s hs =>
    runAt_congr M w fun u hu => hcoins u (lt_of_lt_of_le hu hs)
  have hlive : ∀ s < tNext, ¬ M.IsHalted (runAt M w coins' s).state := by
    intro s hs
    by_cases hsp : s < tPrev
    · rw [hrun_prev s hsp.le]
      exact (hmatchPrev.2 s hsp).1
    · have hk := hstay s (by omega) hs
      cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hk <;>
        simp only [RandomAccessAltMachine.IsHalted, hk, reduceCtorEq, or_self, not_false_eq_true]
  have hfresh := traceMatchesRun_packRunTrace M (S := S) (B := B) eState w h hpow coins' tNext
    (lt_of_le_of_lt htNext hTB) hlive
  have hbit_lt (ch : TraceChan k S) {s : ℕ} (hs : s < tPrev) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (trPrev (ch, r)).val) s := by
    have hsb : s < B * h := lt_of_lt_of_le hs (htPrev.trans (htNext.trans hTB.le))
    dsimp only [trNext, packExtTrace]
    rw [readPackedBit_packWords _ hsb]
    simp only [hs, ↓reduceIte]
  have hbit_ge (ch : TraceChan k S) {s : ℕ} (hs1 : tPrev ≤ s) (hs2 : s < B * h) :
      readPackedBit h (fun r => (trNext (ch, r)).val) s =
        readPackedBit h (fun r => (packRunTrace M (S := S) (B := B) eState w h hpow coins' (ch,
          r)).val) s := by
    dsimp only [trNext, packExtTrace]
    rw [readPackedBit_packWords _ hs2]
    simp only [show ¬ s < tPrev by omega, ↓reduceIte]
  have hmatchNext : TraceMatchesRun M eState w h coins' tNext trNext := by
    refine ⟨fun s hs b => ?_, fun s hs => ?_⟩
    · by_cases hsp : s < tPrev
      · rw [hbit_lt (.stateBit b) hsp, hrun_prev s hsp.le]
        exact hmatchPrev.1 s hsp.le b
      · rw [hbit_ge (.stateBit b) (by omega) (lt_of_le_of_lt hs (lt_of_le_of_lt htNext hTB))]
        exact hfresh.1 s hs b
    · by_cases hsp : s < tPrev
      · exact traceMatchesRun_step_congr M (hrun_prev s hsp.le) (hcoins s hsp)
          (fun ch => hbit_lt ch hsp) hsp hmatchPrev
      · have hsb : s < B * h := lt_trans hs (lt_of_le_of_lt htNext hTB)
        exact traceMatchesRun_step_congr M rfl rfl (fun ch => hbit_ge ch (by omega) hsb) hs hfresh
  refine ⟨hmatchNext, ?_⟩
  rw [validPhaseFormula]
  simp only [Formula.realize_inf, Formula.realize_not, realize_le, Term.realize_var, Fin.le_def]
  refine ⟨⟨⟨⟨htPrev, htNext⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [traceAgreeFormula]
    simp only [Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_not,
      realize_le, Term.realize_relabel, Term.realize_var, Sum.elim_inl, Sum.elim_inr, Fin.le_def,
      not_le, Formula.realize_iInf, Formula.realize_iff, realize_packedBit_iff, traceStream]
    refine ⟨fun u hu ch => ?_, fun b => ?_⟩
    · simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      rw [hbit_lt ch hu]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val]
      have h1 := hmatchPrev.1 tPrev le_rfl b
      have h2 := hmatchNext.1 tPrev htPrev b
      rw [hrun_prev tPrev le_rfl] at h2
      rw [h1, h2]
  · rw [Formula.realize_iAlls]
    intro us
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_not, realize_le,
      Term.realize_relabel, Term.realize_var, Sum.elim_inr, Fin.le_def, not_le]
    rintro ⟨hs1, hs2⟩
    set s := (us ()).val
    have hsB : s < B * h := lt_trans hs2 (lt_of_le_of_lt htNext hTB)
    have hs1n : s + 1 < w.length :=
      lt_trans (lt_of_le_of_lt hs2 (lt_of_le_of_lt htNext hTB)) (by omega)
    refine ⟨(realize_kindAtFormula M eState hS
      (hmatchNext.1 s hs2.le) rfl rfl (fun _ => rfl)).mpr (hstay s hs1 hs2), ?_⟩
    rw [Formula.realize_iExs]
    refine ⟨fun _ => ⟨s + 1, hs1n⟩, ?_⟩
    rw [Formula.realize_inf]
    refine ⟨?_, stepValidFormula_complete M eState hw hhpos hpow h2space hs2 hsB hmatchNext
      (hstay s hs1 hs2) _ _ _ _ _ rfl rfl rfl (fun _ => rfl)⟩
    simp only [realize_addEq, realize_one_val, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
    rfl
  · intro hkeq
    exact hexit ((realize_kindAtFormula M eState hS
      (hmatchNext.1 tNext le_rfl) rfl rfl (fun _ => rfl)).mp hkeq)

omit [Finite State] in
private theorem altCount_ge_one_of_mode_switch {input : List Bool} {coins : List Bool}
    {cfg : RandomAccessAltCfg k State} {kd₁ kd₂ : AltStateKind}
    (hsw : (kd₁ = .existential ∧ kd₂ = .universal) ∨ (kd₁ = .universal ∧ kd₂ = .existential))
    (hstart : M.kind cfg.state = kd₁)
    (hend : M.kind (M.stepCoins input coins cfg).state = kd₂) :
    1 ≤ M.altCount input coins cfg := by
  induction coins generalizing cfg with
  | nil =>
    simp only [RandomAccessAltMachine.stepCoins] at hend
    rw [hstart] at hend
    rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hend
  | cons b bs ih =>
    simp only [RandomAccessAltMachine.altCount, RandomAccessAltMachine.stepCoins] at hend ⊢
    cases hk' : M.kind (M.next input b cfg).state with
    | accept =>
      rw [stepCoins_of_halted M input bs (Or.inl hk')] at hend
      rw [hk'] at hend
      rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hend
    | reject =>
      rw [stepCoins_of_halted M input bs (Or.inr hk')] at hend
      rw [hk'] at hend
      rcases hsw with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hend
    | existential =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := ih hk' hend; omega
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
    | universal =>
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [RandomAccessAltMachine.altStep, hstart, hk']; omega
      · have := ih hk' hend; omega

omit [Finite State] in
private theorem acceptsWithin_phase_stay {input : List Bool} {coins : ℕ → Bool}
    {mode : Bool} {tPrev tNext T : ℕ} (h1 : tPrev ≤ tNext) (h2 : tNext ≤ T)
    (hstay : ∀ s, tPrev ≤ s → s < tNext →
      M.kind (runAt M input coins s).state = if mode then .universal else .existential) :
    if mode then
      M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) →
        M.AcceptsWithin input (T - tNext) (runAt M input coins tNext)
    else
      M.AcceptsWithin input (T - tNext) (runAt M input coins tNext) →
        M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) := by
  obtain ⟨d, rfl⟩ : ∃ d, tNext = tPrev + d := ⟨tNext - tPrev, by omega⟩
  clear h1
  induction d generalizing tPrev with
  | zero => cases mode <;> exact fun h => by simpa only [Nat.add_zero] using h
  | succ d ih =>
    have hstep : T - tPrev = (T - (tPrev + 1)) + 1 := by omega
    have hih := ih (tPrev := tPrev + 1) (by omega) (fun s hs1 hs2 => hstay s (by omega) (by omega))
    cases mode with
    | false =>
      intro hacc
      rw [hstep, RandomAccessAltMachine.AcceptsWithin, hstay tPrev le_rfl (by omega)]
      exact ⟨coins tPrev, hih (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hacc)⟩
    | true =>
      intro hacc
      rw [hstep, RandomAccessAltMachine.AcceptsWithin, hstay tPrev le_rfl (by omega)] at hacc
      simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hih (hacc (coins tPrev))

omit [Finite State] in
private theorem isHalted_ne_mode {q : State} (h : M.IsHalted q) (mode : Bool) :
    M.kind q ≠ if mode then .universal else .existential := by
  rcases h with h | h <;> cases mode <;> simp [h]

omit [Finite State] in
private theorem runAt_update_coin_step {input : List Bool} (coins : ℕ → Bool) (tPrev T : ℕ)
    (b : Bool) (hd : tPrev < T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state) :
    let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
    runAt M input coins1 (tPrev + 1) = M.next input b (runAt M input coins tPrev) ∧
    (∀ bs : List Bool, bs.length = T - (tPrev + 1) →
      M.IsHalted (M.stepCoins input bs (runAt M input coins1 (tPrev + 1))).state) := by
  intro coins1
  have hcongr : runAt M input coins1 tPrev = runAt M input coins tPrev :=
    runAt_congr M input fun s hs => by simp only [coins1, ne_of_lt hs, ↓reduceIte]
  have hnext1 : runAt M input coins1 (tPrev + 1) = M.next input b (runAt M input coins tPrev) := by
    simp only [runAt, hcongr, coins1, ↓reduceIte]
  refine ⟨hnext1, fun bs hbs => ?_⟩
  rw [hnext1]
  exact hhalt (b :: bs) (by simp only [List.length_cons, hbs]; omega)

omit [Finite State] in
private theorem exists_existential_exit {input : List Bool} {coins : ℕ → Bool}
    {tPrev T : ℕ} (h1 : tPrev ≤ T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state)
    (hacc : M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev)) :
    ∃ (tNext : ℕ) (coins' : ℕ → Bool),
      tPrev ≤ tNext ∧ tNext ≤ T ∧
      (∀ s < tPrev, coins' s = coins s) ∧
      (∀ s, tPrev ≤ s → s < tNext → M.kind (runAt M input coins' s).state = .existential) ∧
      M.kind (runAt M input coins' tNext).state ≠ .existential ∧
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext) := by
  obtain ⟨d, hd⟩ : ∃ d, T - tPrev = d := ⟨T - tPrev, rfl⟩
  induction d generalizing tPrev coins with
  | zero =>
    have hne := isHalted_ne_mode M (hhalt [] (by simp only [List.length_nil, hd])) false
    exact ⟨tPrev, coins, le_rfl, h1, fun _ _ => rfl, fun _ h1' h2' => by omega, hne, hacc⟩
  | succ d ih =>
    by_cases hk : M.kind (runAt M input coins tPrev).state = .existential
    · rw [hd, RandomAccessAltMachine.AcceptsWithin, hk] at hacc
      obtain ⟨b, hb⟩ := hacc
      let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
      obtain ⟨hnext1, hhalt1⟩ := runAt_update_coin_step M coins tPrev T b (by omega) hhalt
      have hacc1 : M.AcceptsWithin input (T - (tPrev + 1)) (runAt M input coins1 (tPrev + 1)) := by
        rw [hnext1, show T - (tPrev + 1) = d by omega]
        exact hb
      obtain ⟨tNext, coins', ht1, ht2, hca, hstay, hexit, hacc'⟩ :=
        ih (tPrev := tPrev + 1) (coins := coins1) (by omega) hhalt1 hacc1 (by omega)
      refine ⟨tNext, coins', by omega, ht2, fun s hs => ?_, fun s hs1 hs2 => ?_, hexit, hacc'⟩
      · rw [hca s (by omega)]
        simp only [coins1, ne_of_lt hs, ↓reduceIte]
      · by_cases hsp : s = tPrev
        · subst hsp
          have hc' : runAt M input coins' s = runAt M input coins s :=
            runAt_congr M input fun u hu => by
              rw [hca u (by omega)]
              simp only [coins1, ne_of_lt hu, ↓reduceIte]
          rw [hc']
          exact hk
        · exact hstay s (by omega) hs2
    · exact ⟨tPrev, coins, le_rfl, h1, fun _ _ => rfl, fun _ h1' h2' => by omega, hk, hacc⟩

omit [Finite State] in
private theorem acceptsWithin_of_forall_universal_exit {input : List Bool} {coins : ℕ → Bool}
    {tPrev T : ℕ} (h1 : tPrev ≤ T)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins input bs (runAt M input coins tPrev)).state)
    (hall : ∀ (tNext : ℕ) (coins' : ℕ → Bool),
      tPrev ≤ tNext → tNext ≤ T →
      (∀ s < tPrev, coins' s = coins s) →
      (∀ s, tPrev ≤ s → s < tNext → M.kind (runAt M input coins' s).state = .universal) →
      M.kind (runAt M input coins' tNext).state ≠ .universal →
      M.AcceptsWithin input (T - tNext) (runAt M input coins' tNext)) :
    M.AcceptsWithin input (T - tPrev) (runAt M input coins tPrev) := by
  obtain ⟨d, hd⟩ : ∃ d, T - tPrev = d := ⟨T - tPrev, rfl⟩
  induction d generalizing tPrev coins with
  | zero =>
    have hne := isHalted_ne_mode M (hhalt [] (by simp only [List.length_nil, hd])) true
    exact hall tPrev coins le_rfl h1 (fun _ _ => rfl) (fun _ h1' h2' => by omega) hne
  | succ d ih =>
    by_cases hk : M.kind (runAt M input coins tPrev).state = .universal
    · rw [hd, RandomAccessAltMachine.AcceptsWithin, hk]
      intro b
      let coins1 : ℕ → Bool := fun s => if s = tPrev then b else coins s
      obtain ⟨hnext1, hhalt1⟩ := runAt_update_coin_step M coins tPrev T b (by omega) hhalt
      have hacc1 := ih (tPrev := tPrev + 1) (coins := coins1) (by omega) hhalt1
        (fun tNext coins' ht1 ht2 hca hstay hexit =>
          hall tNext coins' (by omega) ht2
            (fun s hs => by
              rw [hca s (by omega)]
              simp only [coins1, ne_of_lt hs, ↓reduceIte])
            (fun s hs1 hs2 => by
              by_cases hsp : s = tPrev
              · subst hsp
                have hc' : runAt M input coins' s = runAt M input coins s :=
                  runAt_congr M input fun u hu => by
                    rw [hca u (by omega)]
                    simp only [coins1, ne_of_lt hu, ↓reduceIte]
                rw [hc']
                exact hk
              · exact hstay s (by omega) hs2)
            hexit)
        (by omega)
      rwa [hnext1, show T - (tPrev + 1) = d by omega] at hacc1
    · exact hall tPrev coins le_rfl h1 (fun _ _ => rfl) (fun _ h1' h2' => by omega) hk

/-- Shared outer quantifier lift for both `phaseFormula_iff_zero` and `phaseFormula_iff_succ`:
lifts a continuation equivalence `hbody` at the phase exit `(tNext, trNext)` through
`validPhaseFormula` and the mode's existential or universal quantifier. -/
private theorem phaseQuant_iff {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h) (mode : Bool) (tPrev : ℕ) (htPrev : tPrev ≤ T)
    (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin w.length)
    (hmatchPrev : TraceMatchesRun M eState w h coins tPrev trPrev)
    (hhalt : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state)
    (body : (language (wordLanguage Bool)).Formula
      ((Fin 3 ⊕ TraceVar k S B) ⊕ (Unit ⊕ TraceVar k S B)))
    (hbody : ∀ (tNext : Fin w.length) (trNext : TraceVar k S B → Fin w.length)
      (coins' : ℕ → Bool), tPrev ≤ tNext.val → tNext.val ≤ T →
      (∀ s < tPrev, coins' s = coins s) →
      M.kind (runAt M w coins' tNext.val).state ≠ (if mode then .universal else .existential) →
      TraceMatchesRun M eState w h coins' tNext.val trNext →
      ((letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
        letI : Fact (2 ≤ w.length) := ⟨hw⟩
        body.Realize (Sum.elim
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)
          (Sum.elim (fun _ => tNext) trNext))) ↔
        M.AcceptsWithin w (T - tNext.val) (runAt M w coins' tNext.val))) :
    letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
    letI : Fact (2 ≤ w.length) := ⟨hw⟩
    let valid := validPhaseFormula M eState (.var (.inl (.inl 0))) (.var (.inl (.inl 1))) mode
      (.var (.inl (.inl 2))) (fun p => .var (.inl (.inr p))) (.var (.inr (.inl ())))
      (fun p => .var (.inr (.inr p)))
    ((if mode then Formula.iAlls (Unit ⊕ TraceVar k S B) (valid.imp body)
      else Formula.iExs (Unit ⊕ TraceVar k S B) (valid ⊓ body)).Realize
        (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
          ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)) ↔
      M.AcceptsWithin w (T - tPrev) (runAt M w coins tPrev) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hu_split (u : Unit ⊕ TraceVar k S B → Fin w.length) :
      u = Sum.elim (fun _ => u (.inl ())) (fun p => u (.inr p)) := funext fun x => by
    rcases x with ⟨⟩ | p <;> rfl
  cases mode with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf]
    constructor
    · rintro ⟨u, hval, hb⟩
      rw [hu_split u] at hval hb
      obtain ⟨hpt, htT, hca, hstay, hexit, hmatchEnd⟩ :=
        validPhase_sound M eState hS hw hhpos hpow h2space hTB (mode := false) htPrev hmatchPrev
          (tNext := u (.inl ())) (trNext := fun p => u (.inr p)) hval
      rw [← runAt_congr M w hca]
      exact acceptsWithin_phase_stay M (mode := false) hpt htT hstay
        ((hbody (u (.inl ())) (fun p => u (.inr p)) _ hpt htT hca hexit hmatchEnd).mp hb)
    · intro hacc
      obtain ⟨tNext, coins', ht1, ht2, hca, hstay, hexit, haccEnd⟩ :=
        exists_existential_exit M htPrev hhalt hacc
      obtain ⟨hmatchNext, hval⟩ :=
        validPhase_complete M eState hS hw hhpos hpow h2space hTB (mode := false)
          ht1 ht2 hca hmatchPrev hstay hexit
      let tFin : Fin w.length := ⟨tNext, lt_trans (lt_of_le_of_lt ht2 hTB) (by omega)⟩
      exact ⟨Sum.elim (fun _ => tFin) (packExtTrace M eState w h hpow tPrev trPrev coins'), hval,
        (hbody tFin _ coins' ht1 ht2 hca hexit hmatchNext).mpr haccEnd⟩
  | true =>
    simp only [↓reduceIte, Formula.realize_iAlls, Formula.realize_imp]
    constructor
    · intro hall
      refine acceptsWithin_of_forall_universal_exit M htPrev hhalt
        fun tNext coins' ht1 ht2 hca hstay hexit => ?_
      obtain ⟨hmatchNext, hval⟩ :=
        validPhase_complete M eState hS hw hhpos hpow h2space hTB (mode := true)
          ht1 ht2 hca hmatchPrev hstay hexit
      let tFin : Fin w.length := ⟨tNext, lt_trans (lt_of_le_of_lt ht2 hTB) (by omega)⟩
      exact (hbody tFin _ coins' ht1 ht2 hca hexit hmatchNext).mp
        (hall (Sum.elim (fun _ => tFin) (packExtTrace M eState w h hpow tPrev trPrev coins')) hval)
    · intro hacc u hval
      rw [hu_split u] at hval ⊢
      obtain ⟨hpt, htT, hca, hstay, hexit, hmatchEnd⟩ :=
        validPhase_sound M eState hS hw hhpos hpow h2space hTB (mode := true) htPrev hmatchPrev
          (tNext := u (.inl ())) (trNext := fun p => u (.inr p)) hval
      have haccEnd := acceptsWithin_phase_stay M (mode := true) hpt htT hstay
        ((runAt_congr M w hca).symm ▸ hacc)
      exact (hbody (u (.inl ())) (fun p => u (.inr p)) _ hpt htT hca hexit hmatchEnd).mpr haccEnd

omit [Finite State] in
/-- Crossing from one alternating mode to the opposite mode consumes at least one alternation
from the remaining budget. -/
private theorem remRuns_of_mode_switch {w : List Bool} {T remAlt : ℕ} {mode : Bool}
    {tPrev tNext : ℕ} {coins coins' : ℕ → Bool}
    (ht1 : tPrev ≤ tNext) (ht2 : tNext ≤ T) (hca : ∀ s < tPrev, coins' s = coins s)
    (hkPrev : M.kind (runAt M w coins tPrev).state = (if mode then .universal else .existential))
    (hnextMode : M.kind (runAt M w coins' tNext).state =
      (if !mode then .universal else .existential))
    (hruns : ∀ bs : List Bool, bs.length = T - tPrev →
      M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state ∧
      M.altCount w bs (runAt M w coins tPrev) ≤ remAlt + 1) :
    ∀ bs : List Bool, bs.length = T - tNext →
      M.IsHalted (M.stepCoins w bs (runAt M w coins' tNext)).state ∧
      M.altCount w bs (runAt M w coins' tNext) ≤ remAlt := by
  intro bs hbs
  let seg := List.ofFn fun i : Fin (tNext - tPrev) => coins' (tPrev + i.val)
  have hlen : (seg ++ bs).length = T - tPrev := by
    simp only [List.length_append, seg, List.length_ofFn, hbs]
    omega
  have hstep : M.stepCoins w seg (runAt M w coins tPrev) = runAt M w coins' tNext := by
    rw [← runAt_congr M w hca, ← runAt_add, Nat.add_sub_of_le ht1]
  obtain ⟨hh, ha⟩ := hruns (seg ++ bs) hlen
  rw [stepCoins_append, hstep] at hh
  rw [altCount_append, hstep] at ha
  have hge1 : 1 ≤ M.altCount w seg (runAt M w coins tPrev) := by
    cases mode with
    | false =>
      exact altCount_ge_one_of_mode_switch M (Or.inl ⟨rfl, rfl⟩) hkPrev (hstep.symm ▸ hnextMode)
    | true =>
      exact altCount_ge_one_of_mode_switch M (Or.inr ⟨rfl, rfl⟩) hkPrev (hstep.symm ▸ hnextMode)
  exact ⟨hh, by omega⟩

/-- Main phase-induction equivalence: `phaseFormula M eState remAlt mode` holds on a valid prefix
`(tPrev, trPrev)` iff `M` accepts within the remaining `T - tPrev` steps. -/
private theorem phaseFormula_iff {Q S B : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S)
    {w : List Bool} (hw : 2 ≤ w.length)
    {h T : ℕ} (hhpos : 0 < h) (hpow : 2 ^ h < w.length) (h2space : 2 * (B * h) + 2 < w.length)
    (hTB : T < B * h) :
    ∀ (remAlt : ℕ) (mode : Bool) (tPrev : ℕ) (htPrev : tPrev ≤ T)
      (coins : ℕ → Bool) (trPrev : TraceVar k S B → Fin w.length),
      TraceMatchesRun M eState w h coins tPrev trPrev →
      M.kind (runAt M w coins tPrev).state = (if mode then .universal else .existential) →
      (∀ bs : List Bool, bs.length = T - tPrev →
        M.IsHalted (M.stepCoins w bs (runAt M w coins tPrev)).state ∧
        M.altCount w bs (runAt M w coins tPrev) ≤ remAlt) →
      ((letI : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
        letI : Fact (2 ≤ w.length) := ⟨hw⟩
        (phaseFormula M eState remAlt mode).Realize
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
            trPrev)) ↔
        M.AcceptsWithin w (T - tPrev) (runAt M w coins tPrev)) := by
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hquant := phaseQuant_iff M eState hS hw hhpos hpow h2space hTB
  intro remAlt
  induction remAlt with
  | zero =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine hquant mode tPrev htPrev coins trPrev hmatchPrev (fun bs hbs => (hruns bs hbs).1) _
      fun tNext trNext coins' ht1 ht2 hca hexit hmatchEnd => ?_
    rw [realize_kindAtFormula M eState hS (hmatchEnd.1 tNext.val le_rfl) rfl rfl (fun _ => rfl)]
    refine ⟨acceptsWithin_of_accept M w _, fun haccEnd => ?_⟩
    cases hkn : M.kind (runAt M w coins' tNext.val).state with
    | accept => rfl
    | reject => exact absurd haccEnd (not_acceptsWithin_of_reject M w _ hkn)
    | existential | universal =>
      have hsw : ((if mode then AltStateKind.universal else .existential) = .existential ∧
          M.kind (runAt M w coins' tNext.val).state = .universal) ∨
          ((if mode then AltStateKind.universal else .existential) = .universal ∧
          M.kind (runAt M w coins' tNext.val).state = .existential) := by
        cases mode <;> simp only [Bool.false_eq_true, ↓reduceIte] at hexit <;>
          first | exact absurd hkn hexit | exact Or.inl ⟨rfl, hkn⟩ | exact Or.inr ⟨rfl, hkn⟩
      let seg := List.ofFn fun i : Fin (tNext.val - tPrev) => coins' (tPrev + i.val)
      let pad := List.replicate (T - tNext.val) false
      have hlen : (seg ++ pad).length = T - tPrev := by
        simp only [List.length_append, seg, List.length_ofFn, pad, List.length_replicate]
        omega
      have halt0 := (hruns (seg ++ pad) hlen).2
      rw [altCount_append] at halt0
      have hstep : M.stepCoins w seg (runAt M w coins tPrev) = runAt M w coins' tNext.val := by
        rw [← runAt_congr M w hca, ← runAt_add, Nat.add_sub_of_le ht1]
      have hge1 := altCount_ge_one_of_mode_switch M hsw hkPrev (by rw [hstep])
      omega
  | succ remAlt ih =>
    intro mode tPrev htPrev coins trPrev hmatchPrev hkPrev hruns
    refine hquant mode tPrev htPrev coins trPrev hmatchPrev (fun bs hbs => (hruns bs hbs).1) _
      fun tNext trNext coins' hpt htT hca hexit hmatchEnd => ?_
    simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel]
    have hrelabel :
        (phaseFormula M eState remAlt (!mode)).Realize
          (Sum.elim (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
            ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩] trPrev)
            (Sum.elim (fun _ => tNext) trNext) ∘
            fun x => match x with
              | .inl 0 => .inl (.inl 0)
              | .inl 1 => .inl (.inl 1)
              | .inl 2 => .inr (.inl ())
              | .inr p => .inr (.inr p)) ↔
        (phaseFormula M eState remAlt (!mode)).Realize
          (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, lt_trans hTB (by omega)⟩,
            ⟨tNext.val, lt_trans (lt_of_le_of_lt htT hTB) (by omega)⟩] trNext) :=
      iff_of_eq (congrArg _ (funext fun x => by
        rcases x with i | p
        · fin_cases i <;> rfl
        · rfl))
    have hkd (kd : AltStateKind) :=
      realize_kindAtFormula M eState hS (hmatchEnd.1 tNext.val le_rfl)
        (h := .var (.inl (.inl 0))) (tr := fun p => .var (.inr (.inr p)))
        (s := .var (.inr (.inl ())))
        (v := Sum.elim (Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩,
          ⟨T, lt_trans hTB (by omega)⟩, ⟨tPrev, lt_trans (lt_of_le_of_lt htPrev hTB) (by omega)⟩]
          trPrev) (Sum.elim (fun _ => tNext) trNext)) (kd := kd) rfl rfl (fun _ => rfl)
    constructor
    · rintro (haccF | ⟨hnextK, hcont⟩)
      · exact acceptsWithin_of_accept M w _ ((hkd .accept).mp haccF)
      · have hnk := (hkd _).mp hnextK
        exact (ih (!mode) tNext.val htT coins' trNext hmatchEnd hnk
          (remRuns_of_mode_switch M hpt htT hca hkPrev hnk hruns)).mp (hrelabel.mp hcont)
    · intro haccEnd
      cases hkn : M.kind (runAt M w coins' tNext.val).state with
      | accept => exact Or.inl ((hkd .accept).mpr hkn)
      | reject => exact absurd haccEnd (not_acceptsWithin_of_reject M w _ hkn)
      | existential | universal =>
        have hnk : M.kind (runAt M w coins' tNext.val).state =
            (if !mode then .universal else .existential) := by
          cases mode <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true,
            ↓reduceIte] at hexit ⊢ <;> first | exact absurd hkn hexit | exact hkn
        exact Or.inr ⟨(hkd _).mpr hnk, hrelabel.mpr ((ih (!mode) tNext.val htT coins' trNext
          hmatchEnd hnk (remRuns_of_mode_switch M hpt htT hca hkPrev hnk hruns)).mpr haccEnd)⟩

/-- Realization of `largeMachineSentence` on any word `w` large enough to fit `B`-word packed
traces: holds iff `M` accepts `w` within `T = B * Nat.log2 (w.length - 1) - 1` steps. -/
private theorem largeMachineSentence_realize_iff {Q S B alt : ℕ} (eState : State ≃ Fin Q)
    (hS : ∀ q : State, (eState q).val < 2 ^ S) (hBpos : 1 ≤ B)
    {w : List Bool} (hw : 2 ≤ w.length)
    (hh2 : 2 ≤ Nat.log2 (w.length - 1)) (hpow : 2 ^ Nat.log2 (w.length - 1) < w.length)
    (h2space : 2 * (B * Nat.log2 (w.length - 1)) + 2 < w.length)
    (hrunsT : M.RunsInTimeAndAlt w (B * Nat.log2 (w.length - 1) - 1) alt) :
    M.AcceptsWithin w (B * Nat.log2 (w.length - 1) - 1) M.initCfg ↔
      (largeMachineSentence M (S := S) eState B alt).Realize (ofWord w hw) := by
  set h := Nat.log2 (w.length - 1)
  set T := B * h - 1
  have hBh_pos : 1 ≤ B * h := by nlinarith
  have hTB : T < B * h := by dsimp only [T]; omega
  let : (wordLanguage Bool).Structure (Fin w.length) := wordStructure w
  have : Fact (2 ≤ w.length) := ⟨hw⟩
  have hmode_branch (mode : Bool)
      (hkq : M.kind M.q₀ = (if mode then .universal else .existential)) :
      M.AcceptsWithin w T M.initCfg ↔
        (largeMachineModeSentence M (S := S) eState B alt mode).Realize (ofWord w hw) := by
    rw [largeMachineModeSentence, Sentence.Realize]
    fo_simp [and_assoc, ← Fin.val_inj]
    have hparams (u : Fin 3 ⊕ TraceVar k S B → Fin w.length) :
        (2 ^ (u (.inl 0)).val ≤ w.length - 1 ∧ w.length - 1 < 2 ^ ((u (.inl 0)).val + 1) ∧
         (∃ bhu : Unit → Fin w.length, B * (u (.inl 0)).val = (bhu ()).val ∧
           (u (.inl 1)).val + 1 = (bhu ()).val) ∧
         (u (.inl 2)).val = 0) ↔
        (u (.inl 0)).val = h ∧ (u (.inl 1)).val = T ∧ (u (.inl 2)).val = 0 := by
      have hn1 : w.length - 1 ≠ 0 := by omega
      constructor
      · rintro ⟨h1, h2, ⟨bhu, hb1, hb2⟩, h3⟩
        have hh_eq : (u (.inl 0)).val = h :=
          le_antisymm ((Nat.le_log2 hn1).mpr h1) (Nat.le_of_lt_succ ((Nat.log2_lt hn1).mpr h2))
        have hBh : (u (.inl 1)).val + 1 = B * h := by rw [hb2, ← hb1, hh_eq]
        exact ⟨hh_eq, by dsimp only [T]; omega, h3⟩
      · rintro ⟨h0, h1, h2⟩
        exact ⟨h0 ▸ Nat.log2_self_le hn1, h0 ▸ (Nat.log2_lt hn1).mp (Nat.lt_succ_self h),
          ⟨fun _ => ⟨B * h, by omega⟩, by dsimp only; rw [h0],
            by dsimp only [T] at h1 ⊢; omega⟩, h2⟩
    constructor
    · intro hacc
      let tr0 : TraceVar k S B → Fin w.length :=
        packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false)
      have hm0 : TraceMatchesRun M (S := S) (B := B) eState w h (fun _ => false) 0 tr0 :=
        traceMatchesRun_packRunTrace M (S := S) (B := B) eState w h hpow (fun _ => false) 0
          (by omega) (fun _ hs => by omega)
      let p0 : Fin 3 → Fin w.length :=
        ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, by dsimp only [T]; omega⟩, ⟨0, by omega⟩]
      refine ⟨Sum.elim p0 tr0, ?_⟩
      obtain ⟨hp1, hp2, hp3, hp4⟩ := (hparams (Sum.elim p0 tr0)).mpr ⟨rfl, rfl, rfl⟩
      refine ⟨hp1, hp2, hp3, hp4, (realize_stateAtFormula eState _ _ _ M.q₀ _).mpr (hm0.1 0 le_rfl),
        ?_⟩
      have hiff := phaseFormula_iff M eState hS hw (by omega) hpow h2space hTB alt mode 0
        (Nat.zero_le T) (fun _ => false) tr0 hm0 hkq
        (by simpa only [Nat.sub_zero, runAt, RandomAccessAltMachine.RunsInTimeAndAlt] using hrunsT)
      exact hiff.mpr (by simpa only [Nat.sub_zero, runAt] using hacc)
    · rintro ⟨u, hp1, hp2, hp3, hp4, hst0, hph⟩
      obtain ⟨hu0, hu1, hu2⟩ := (hparams u).mp ⟨hp1, hp2, hp3, hp4⟩
      rw [realize_stateAtFormula] at hst0
      fo_simp [hu0, hu2] at hst0
      have hu_eq : u = Sum.elim ![⟨h, lt_trans Nat.lt_two_pow_self hpow⟩, ⟨T, by omega⟩,
          ⟨0, by omega⟩] (fun p => u (.inr p)) := funext fun x => by
        rcases x with i | p
        · fin_cases i <;> exact Fin.ext (by assumption)
        · rfl
      have hm0 : TraceMatchesRun M (S := S) (B := B) eState w h (fun _ => false) 0
          (fun p => u (.inr p)) :=
        ⟨fun s hs b => (show s = 0 by omega) ▸ hst0 b, fun _ hs => by omega⟩
      rw [hu_eq] at hph
      have hiff := phaseFormula_iff M eState hS hw (by omega) hpow h2space hTB alt mode 0
        (Nat.zero_le T) (fun _ => false) (fun p => u (.inr p)) hm0 hkq
        (by simpa only [Nat.sub_zero, runAt, RandomAccessAltMachine.RunsInTimeAndAlt] using hrunsT)
      simpa only [Nat.sub_zero, runAt] using hiff.mp hph
  unfold largeMachineSentence
  cases hkq : M.kind M.q₀ with
  | accept =>
    simp only [Sentence.realize_top, iff_true]
    exact acceptsWithin_of_accept M w T hkq
  | reject =>
    change _ ↔ Formula.Realize (⊥ : (language (wordLanguage Bool)).Formula Empty) default
    simp only [Formula.realize_bot, iff_false]
    exact not_acceptsWithin_of_reject M w T (cfg := M.initCfg) hkq
  | existential => exact hmode_branch false hkq
  | universal => exact hmode_branch true hkq

/-- **`BoundedAltLogTime ⊆ LH`**: every language decided by a bounded-alternation logarithmic-time
random-access machine is definable in `FO(≤, BIT)`. -/
private theorem BoundedAltLogTime_subset_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc ⊆ LH enc := by
  rintro A ⟨k, State, hfin, M, c₁, c₂, alt, hdec⟩
  let Q := Nat.card State
  let eState : State ≃ Fin Q := Finite.equivFin State
  let S := Nat.size Q
  have hS (q : State) : (eState q).val < 2 ^ S :=
    lt_trans (eState q).isLt (Nat.lt_size_self Q)
  let B := 2 * c₁ + c₂ + 2
  obtain ⟨N₀, hN₀5, hN₀⟩ := exists_large_threshold B
  let imgA : Set (List Bool) := {w | ∃ a, enc a = w ∧ a ∈ A}
  refine ⟨smallWordFormula imgA N₀ ⊔
      (largeLengthSentence N₀ ⊓ largeMachineSentence M (S := S) eState B alt),
    fun a ha => ?_⟩
  have haux : ∀ (w : List Bool) (hw : 2 ≤ w.length), enc a = w →
      (a ∈ A ↔ (smallWordFormula imgA N₀ ⊔
        (largeLengthSentence N₀ ⊓ largeMachineSentence M (S := S) eState B alt)).Realize
        (ofWord w hw)) := by
    intro w hw hw_eq
    have hmem_img : w ∈ imgA ↔ a ∈ A :=
      ⟨fun ⟨a', heq, ha'⟩ => (enc.injective (heq.trans hw_eq.symm)) ▸ ha',
        fun ha' => ⟨a, hw_eq, ha'⟩⟩
    rw [Sentence.realize_sup, realize_smallWordFormula, Sentence.realize_inf,
      realize_largeLengthSentence (by omega : 1 ≤ N₀)]
    by_cases hlt : w.length < N₀
    · simp only [hlt, true_and, hmem_img, show ¬ N₀ ≤ w.length by omega, false_and, or_false]
    · have hge : N₀ ≤ w.length := by omega
      simp only [hlt, false_and, false_or, hge, true_and]
      obtain ⟨hh2, hpow, hlogn, h2space⟩ := hN₀ w.length hge
      set h := Nat.log2 (w.length - 1)
      set T := B * h - 1
      have htLeT : c₁ * (Nat.log2 w.length + 1) + c₂ ≤ T := by
        have h1 : c₁ * (Nat.log2 w.length + 1) ≤ c₁ * (2 * h) := Nat.mul_le_mul_left c₁ hlogn
        have h2 : c₁ * (2 * h) + c₂ + 1 ≤ B * h := by dsimp only [B]; nlinarith
        dsimp only [T]
        omega
      obtain ⟨hruns0, hacc0⟩ := hdec a
      dsimp only at hruns0 hacc0
      rw [hw_eq] at hruns0 hacc0
      have hrunsT : M.RunsInTimeAndAlt w T alt :=
        stepCoins_altCount_extend M w htLeT hruns0
      have haccT : a ∈ A ↔ M.AcceptsWithin w T M.initCfg := by
        rw [hacc0]
        exact ⟨acceptsWithin_mono M w htLeT,
          acceptsWithin_of_halted_stepCoins M w (fun bs hbs => (hruns0 bs hbs).1)⟩
      rw [haccT]
      exact largeMachineSentence_realize_iff M eState hS (by dsimp only [B]; omega) hw hh2 hpow
        h2space hrunsT
  exact haux (enc a) ha rfl

end MachineToFO

/-! ### Shared tape encoding, arithmetic accumulators, run combinators, and `FindMax` -/

section SharedAltInfra

/-- Canonical `L`-bit little-endian tape image of `v : ℕ` on cells `0 .. L - 1` (`none` elsewhere).
-/
@[expose] def tapeBits (L v : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < L then some (v.testBit z.toNat) else none

/-- Zero-width `tapeBits` is blank everywhere. -/
theorem tapeBits_zero (v : ℕ) : tapeBits 0 v = fun _ => none := by
  funext z
  simp only [tapeBits]
  rw [ite_eq_right_iff]
  intro h
  omega

/-- Reading `tapeBits L v` at `i < L` yields `v.testBit i`. -/
theorem tapeBits_at {L v i : ℕ} (hi : i < L) :
    tapeBits L v (i : ℤ) = some (v.testBit i) := by
  simp only [tapeBits, Nat.cast_nonneg, Nat.cast_lt.mpr hi, and_self, ↓reduceIte,
    Int.toNat_natCast]

/-- Reading `tapeBits L v` outside `[0, L)` yields `none`. -/
theorem tapeBits_none {L v : ℕ} {z : ℤ} (hz : ¬ (0 ≤ z ∧ z < L)) :
    tapeBits L v z = none :=
  ite_eq_right_iff.mpr fun h => absurd h hz

/-- Reading `tapeBits L v` with fuel `hf : L ≤ fuel` yields its `L` little-endian bits. -/
theorem readIndexBits_tapeBits (L v fuel : ℕ) (hf : L ≤ fuel) :
    readIndexBits (tapeBits L v) fuel 0 = List.ofFn (fun i : Fin L => v.testBit i.val) := by
  have aux (m : ℕ) : ∀ i k : ℕ, k ≤ m →
      readIndexBits (tapeBits (i + k) v) m i =
        List.ofFn (fun j : Fin k => v.testBit (i + j.val)) := by
    induction m with
    | zero =>
      intro i k hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      simp only [readIndexBits, List.ofFn_zero]
    | succ m ih =>
      intro i k hk
      cases k with
      | zero =>
        have hnone : tapeBits (i + 0) v (i : ℤ) = none := tapeBits_none (by omega)
        simp only [readIndexBits, hnone, List.ofFn_zero]
      | succ k =>
        have hat : tapeBits (i + (k + 1)) v (i : ℤ) = some (v.testBit i) :=
          tapeBits_at (by omega)
        simp only [readIndexBits, hat, List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
        rw [show i + (k + 1) = (i + 1) + k by omega, ih (i + 1) k (by omega)]
        exact congrArg (fun l => v.testBit i :: l)
          (congrArg List.ofFn (funext fun j => congrArg v.testBit (by omega)))
  simpa only [Nat.zero_add] using aux fuel 0 L hf

/-- `lsbValue` of `readIndexBits` over `tapeBits L v` recovers `v` when `v < 2 ^ L`. -/
theorem lsbValue_readIndexBits_tapeBits {L v fuel : ℕ} (hf : L ≤ fuel) (hv : v < 2 ^ L) :
    lsbValue (readIndexBits (tapeBits L v) fuel 0) = v := by
  rw [readIndexBits_tapeBits L v fuel hf, ← lowBits_eq_ofFn, lsbValue_lowBits hv]

/-- `tapeBits L` depends only on the residue modulo `2 ^ L`. -/
theorem tapeBits_eq_of_mod_eq {L u v : ℕ} (h : u % 2 ^ L = v % 2 ^ L) :
    tapeBits L u = tapeBits L v := by
  funext z
  simp only [tapeBits]
  split_ifs with hz
  · have hlt : z.toNat < L := by omega
    have hu : u.testBit z.toNat = (u % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    have hv : v.testBit z.toNat = (v % 2 ^ L).testBit z.toNat := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hlt, Bool.true_and]
    rw [hu, hv, h]
  · rfl

/-- Writing bit `i` of `v` at cell `i` extends `tapeBits i v` to `tapeBits (i + 1) v`. -/
theorem tapeBits_update_bit {i v : ℕ} :
    Function.update (tapeBits i v) (i : ℤ) (some (v.testBit i)) = tapeBits (i + 1) v := by
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz
    rw [Function.update_self, tapeBits_at (Nat.lt_succ_self i)]
  · rw [Function.update_of_ne hz]
    simp only [tapeBits, show (0 ≤ z ∧ z < (i : ℕ)) ↔ (0 ≤ z ∧ z < (i + 1 : ℕ)) by omega]

/-- Erasing cell `i` shrinks `tapeBits (i + 1) v` back to `tapeBits i v`. -/
theorem tapeBits_update_none {i v : ℕ} :
    Function.update (tapeBits (i + 1) v) (i : ℤ) none = tapeBits i v := by
  have hnone : tapeBits i v (i : ℤ) = none := tapeBits_none (by omega)
  funext z
  by_cases hz : z = (i : ℤ)
  · subst hz
    rw [Function.update_self, hnone]
  · rw [Function.update_of_ne hz]
    simp only [tapeBits, show (0 ≤ z ∧ z < (i + 1 : ℕ)) ↔ (0 ≤ z ∧ z < (i : ℕ)) by omega]

/-- Updating a single cell `j < L` transitions `tapeBits L u` to `tapeBits L v`. -/
theorem tapeBits_update_cell {L u v j : ℕ} {b : Bool} (hj : j < L)
    (hb : v.testBit j = b) (hrest : ∀ i < L, i ≠ j → v.testBit i = u.testBit i) :
    Function.update (tapeBits L u) (j : ℤ) (some b) = tapeBits L v := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz
    rw [Function.update_self, tapeBits_at hj, hb]
  · rw [Function.update_of_ne hz]
    by_cases hL : 0 ≤ z ∧ z < (L : ℕ)
    · have hi : z.toNat < L := by omega
      have hne : z.toNat ≠ j := by omega
      simp only [tapeBits, hL, hrest z.toNat hi hne]
    · simp only [tapeBits_none hL]

/-- LSB-first streaming comparison update (`b₁` vs `b₂`, higher bits override lower bits). -/
@[expose] def updateCmp (cmp : Ordering) (b₁ b₂ : Bool) : Ordering :=
  if b₁ = b₂ then cmp else if b₁ then .gt else .lt

/-- Little-endian `k`-bit fold producing `Ord.compare (u % 2 ^ k) (v % 2 ^ k)`. -/
@[expose] def foldCmp (u v : ℕ) : ℕ → Ordering
  | 0 => .eq
  | k + 1 => updateCmp (foldCmp u v k) (u.testBit k) (v.testBit k)

/-- `foldCmp u v k` equals `Ord.compare (u % 2 ^ k) (v % 2 ^ k)`. -/
theorem foldCmp_eq_compare (u v k : ℕ) :
    foldCmp u v k = Ord.compare (u % 2 ^ k) (v % 2 ^ k) := by
  induction k with
  | zero =>
    simp only [foldCmp, pow_zero, Nat.mod_one]
    rfl
  | succ k ih =>
    rw [foldCmp, ih]
    have hu := Nat.mod_two_pow_succ_testBit u k
    have hv := Nat.mod_two_pow_succ_testBit v k
    have hu_lt : u % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hv_lt : v % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [hu, hv]
    cases u.testBit k <;> cases v.testBit k <;>
      simp only [updateCmp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, add_zero, Ord.compare,
        compareOfLessAndEq] <;>
      split_ifs <;> first | rfl | omega

private theorem list_split_two {α : Type*} (l : List α) {n m : ℕ} (h : l.length = n + m) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ l₁.length = n ∧ l₂.length = m :=
  ⟨l.take n, l.drop n, (List.take_append_drop n l).symm, by
    rw [List.length_take]
    omega, by
    rw [List.length_drop]
    omega⟩

private theorem workPos_update_single {k : ℕ} (t : Fin k) (p q r : ℤ) (d : SignType)
    (h : p + (d : ℤ) = r) :
    (fun j : Fin k => (if j = t then p else q) + ((if j = t then d else 0 : SignType) : ℤ)) =
      fun j => if j = t then r else q := by
  funext j
  split_ifs <;> simp only [h, SignType.coe_zero, add_zero]

/-- A deterministic (coin-independent) `n`-step phase whose intermediate states share a fixed
non-halting mode (`isUniv = false` existential, `isUniv = true` universal). -/
@[expose] def DetRun {k : ℕ} {State : Type} (isUniv : Bool) (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  (∀ bs : List Bool, bs.length = n →
    M.stepCoins input bs c₁ = c₂ ∧
    M.altCount input bs c₁ ≤
      if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) ∧
  (∀ rem, M.AcceptsWithin input (n + rem) c₁ ↔ M.AcceptsWithin input rem c₂)

/-- Deterministic existential-mode `DetRun` (`isUniv = false`). -/
abbrev DetExRun {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (n : ℕ) (c₁ c₂ : RandomAccessAltCfg k State) : Prop :=
  DetRun false M input n c₁ c₂

/-- Zero-step reflexive deterministic run. -/
theorem DetRun.rfl {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (c : RandomAccessAltCfg k State) :
    DetRun isUniv M input 0 c c := by
  refine ⟨fun bs hbs => ?_, fun rem => by simp only [zero_add]⟩
  cases bs with
  | nil =>
    simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, Nat.zero_le,
      and_self]
  | cons _ _ =>
    simp only [List.length_cons] at hbs
    omega

/-- Single-step deterministic run from a non-halting state matching `isUniv`. -/
theorem DetRun.single {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool)
    {c₁ c₂ : RandomAccessAltCfg k State}
    (hk : M.kind c₁.state = if isUniv then .universal else .existential)
    (hnext : ∀ b, M.next input b c₁ = c₂) :
    DetRun isUniv M input 1 c₁ c₂ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · rcases bs with _ | ⟨b, _ | ⟨_, _⟩⟩
    · simp only [List.length_nil] at hbs
      omega
    · simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext b,
        Nat.add_zero, true_and]
      cases isUniv <;> cases hq₂ : M.kind c₂.state <;>
        simp only [RandomAccessAltMachine.altStep, hk, hq₂, Bool.false_eq_true, ↓reduceIte,
          eq_self, reduceCtorEq, le_rfl]
    · simp only [List.length_cons] at hbs
      omega
  · rw [Nat.add_comm 1 rem, RandomAccessAltMachine.AcceptsWithin, hk]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hnext, exists_const, forall_const]

/-- Sequential composition of two deterministic runs at an intermediate state of mode `isUniv`. -/
theorem DetRun.trans {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {input : List Bool} {n₁ n₂ : ℕ}
    {c₁ c₂ c₃ : RandomAccessAltCfg k State}
    (h₁ : DetRun isUniv M input n₁ c₁ c₂) (h₂ : DetRun isUniv M input n₂ c₂ c₃)
    (hk₂ : M.kind c₂.state = if isUniv then .universal else .existential) :
    DetRun isUniv M input (n₁ + n₂) c₁ c₃ := by
  refine ⟨fun bs hbs => ?_, fun rem => ?_⟩
  · obtain ⟨bs₁, bs₂, hsp, hlen₁, hlen₂⟩ := list_split_two bs hbs
    obtain ⟨hs₁, ha₁⟩ := h₁.1 bs₁ hlen₁
    obtain ⟨hs₂, ha₂⟩ := h₂.1 bs₂ hlen₂
    rw [hk₂] at ha₁
    have ha₁0 : M.altCount input bs₁ c₁ = 0 := by
      cases isUniv <;>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Nat.le_zero] at ha₁ <;>
        exact ha₁
    rw [hsp, stepCoins_append, hs₁, hs₂, altCount_append, hs₁, ha₁0, zero_add]
    exact ⟨_root_.rfl, ha₂⟩
  · rw [Nat.add_assoc, h₁.2, h₂.2]

/-- Variable-stride iteration of deterministic runs over `Finset.range r`. -/
theorem DetRun.iterate_sum {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (stride : ℕ → ℕ)
    (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input (stride i) (cfg i) (cfg (i + 1))) :
    DetRun isUniv M input (∑ i ∈ Finset.range r, stride i) (cfg 0) (cfg r) := by
  induction r with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using DetRun.rfl isUniv M input (cfg 0)
  | succ r ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
      (fun i hi => hstep i (Nat.lt_succ_of_lt hi))).trans
      (hstep r (Nat.lt_succ_self r)) (hk r (Nat.lt_succ_self r))

/-- Fixed-stride forward iteration of deterministic runs (`stride * r` steps). -/
theorem DetRun.iterate {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (stride : ℕ)
    (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg i).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg i) (cfg (i + 1))) :
    DetRun isUniv M input (stride * r) (cfg 0) (cfg r) := by
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.mul_comm] using
    DetRun.iterate_sum isUniv M input (fun _ => stride) cfg r hk hstep

/-- Fixed-stride backward iteration of deterministic runs from `cfg r` down to `cfg 0`. -/
theorem DetRun.iterate_down {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (input : List Bool) (stride : ℕ)
    (cfg : ℕ → RandomAccessAltCfg k State) (r : ℕ)
    (hk : ∀ i < r, M.kind (cfg (i + 1)).state = if isUniv then .universal else .existential)
    (hstep : ∀ i < r, DetRun isUniv M input stride (cfg (i + 1)) (cfg i)) :
    DetRun isUniv M input (stride * r) (cfg r) (cfg 0) := by
  have h := DetRun.iterate isUniv M input stride (fun i => cfg (r - i)) r
    (fun i hi => by
      rw [show r - i = (r - 1 - i) + 1 by omega]
      exact hk (r - 1 - i) (by omega))
    (fun i hi => by
      have h1 : r - i = (r - 1 - i) + 1 := by omega
      have h2 : r - (i + 1) = r - 1 - i := by omega
      rw [h1, h2]
      exact hstep (r - 1 - i) (by omega))
  simpa only [Nat.sub_zero, Nat.sub_self] using h

/-- Halted deterministic run deciding `P` within `T` steps. -/
theorem DetRun.finish_halt {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {S T : ℕ}
    {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hST : S ≤ T)
    (hhalt : M.IsHalted c₂.state) (hk : M.kind c₂.state = .accept ↔ P) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ 0) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨stepCoins_altCount_extend M w hST fun coins hlen => ?_, ?_⟩
  · obtain ⟨hs, ha⟩ := hdr.1 coins hlen
    rw [hs]
    refine ⟨hhalt, ?_⟩
    cases isUniv <;> rcases hhalt with h | h <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at ha <;>
      exact ha
  · rw [show T = S + (T - S) by omega, hdr.2]
    rcases hhalt with h | h
    · exact ⟨fun _ => hk.mp h, fun _ => acceptsWithin_of_accept M w _ h⟩
    · refine ⟨fun ha => absurd ha (not_acceptsWithin_of_reject M w _ h), fun hp => ?_⟩
      have ha := hk.mpr hp
      rw [h] at ha
      cases ha

/-- Compose a deterministic prefix run with a post-phase specification. -/
theorem DetRun.seq_spec {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {S rem T alt : ℕ}
    {c₁ c₂ : RandomAccessAltCfg k State} {P : Prop}
    (hdr : DetRun isUniv M w S c₁ c₂) (hrem : S + rem ≤ T)
    (hpost : (∀ coins : List Bool, coins.length = rem →
      M.IsHalted (M.stepCoins w coins c₂).state ∧ M.altCount w coins c₂ ≤ alt) ∧
      (M.AcceptsWithin w rem c₂ ↔ P)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧
      M.altCount w coins c₁ ≤
        (if M.kind c₂.state = (if isUniv then .existential else .universal) then 1 else 0) + alt) ∧
    (M.AcceptsWithin w T c₁ ↔ P) := by
  refine ⟨fun coins hlen => ?_, ?_⟩
  · have hsp : coins = coins.take S ++ coins.drop S := (List.take_append_drop S coins).symm
    have hb₁ : (coins.take S).length = S := by
      rw [List.length_take]
      omega
    have hb₂ : (coins.drop S).length = T - S := by
      rw [List.length_drop]
      omega
    obtain ⟨hs₁, ha₁⟩ := hdr.1 (coins.take S) hb₁
    obtain ⟨hs₂, ha₂⟩ :=
      stepCoins_altCount_extend M w (by omega : rem ≤ T - S) hpost.1 (coins.drop S) hb₂
    rw [hsp, stepCoins_append, hs₁, altCount_append, hs₁]
    exact ⟨hs₂, Nat.add_le_add ha₁ ha₂⟩
  · rw [show T = S + (T - S) by omega, hdr.2]
    exact ⟨fun h => hpost.2.mp
        (acceptsWithin_of_halted_stepCoins M w (fun bs hbs => (hpost.1 bs hbs).1) h),
      fun h => acceptsWithin_mono M w (by omega) (hpost.2.mpr h)⟩

/-- A `W`-bit coin-guessing block of total length `S` transitioning from `c₁` to `cEnd v`
(`v < 2 ^ W`) with zero alternations. -/
@[expose] def GuessRun {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W S : ℕ)
    (c₁ : RandomAccessAltCfg k State) (cEnd : ℕ → RandomAccessAltCfg k State) : Prop :=
  (∀ coins : List Bool, coins.length = S →
    ∃ v < 2 ^ W, M.stepCoins w coins c₁ = cEnd v ∧ M.altCount w coins c₁ = 0) ∧
  (∀ rem, M.AcceptsWithin w (S + rem) c₁ ↔
    if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v)
    else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cEnd v))

/-- Replay `r` coin-guessing steps along `cfgFwd` without incurring alternations. -/
private theorem guess_run_coins {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b])) :
    ∀ r bs0, bs0.length + r = W →
      ∀ s, s.length = r → M.stepCoins w s (cfgFwd bs0) = cfgFwd (bs0 ++ s) ∧
        M.altCount w s (cfgFwd bs0) = 0 := by
  intro r
  induction r with
  | zero =>
    intro bs0 _ s hs
    rw [List.length_eq_zero_iff.mp hs, RandomAccessAltMachine.stepCoins,
      RandomAccessAltMachine.altCount, List.append_nil]
    exact ⟨_root_.rfl, rfl⟩
  | succ r ih =>
    intro bs0 hlen s hs
    rcases s with _ | ⟨b, t⟩
    · simp only [List.length_nil] at hs
      omega
    · have hltW : bs0.length < W := by omega
      obtain ⟨hs', ha'⟩ := ih (bs0 ++ [b])
        (by
          rw [List.length_append, List.length_singleton]
          omega) t
        (by
          simp only [List.length_cons] at hs
          omega)
      have ha0 : M.altStep (cfgFwd bs0).state (cfgFwd (bs0 ++ [b])).state = 0 := by
        have hk0 := hk bs0 (Nat.le_of_lt hltW)
        have hk1 := hk (bs0 ++ [b]) (by
          rw [List.length_append, List.length_singleton]
          omega)
        cases isUniv <;>
          simp only [RandomAccessAltMachine.altStep, hk0, hk1, Bool.false_eq_true, ↓reduceIte]
      rw [RandomAccessAltMachine.stepCoins, hstep bs0 b hltW, hs', RandomAccessAltMachine.altCount,
        hstep bs0 b hltW, ha0, ha', List.append_assoc, List.singleton_append]
      exact ⟨_root_.rfl, rfl⟩

/-- Acceptance equivalence across `r` coin-guessing steps along `cfgFwd`. -/
private theorem guess_run_accepts {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b])) :
    ∀ r bs0, bs0.length + r = W → ∀ rem,
      M.AcceptsWithin w (r + rem) (cfgFwd bs0) ↔
        if isUniv then ∀ s : List Bool, s.length = r → M.AcceptsWithin w rem (cfgFwd (bs0 ++ s))
        else ∃ s : List Bool, s.length = r ∧ M.AcceptsWithin w rem (cfgFwd (bs0 ++ s)) := by
  intro r
  induction r with
  | zero =>
    intro bs0 _ rem
    rw [Nat.zero_add]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun h => ⟨[], rfl, by simpa only [List.append_nil] using h⟩, fun ⟨s, hs, hacc⟩ => by
        rw [List.length_eq_zero_iff.mp hs, List.append_nil] at hacc
        exact hacc⟩
    · exact ⟨fun h s hs => by
        rw [List.length_eq_zero_iff.mp hs, List.append_nil]
        exact h,
        fun h => by simpa only [List.append_nil] using h [] rfl⟩
  | succ r ih =>
    intro bs0 hlen rem
    have hltW : bs0.length < W := by omega
    have ihb (b : Bool) := ih (bs0 ++ [b])
      (by
        rw [List.length_append, List.length_singleton]
        omega) rem
    rw [Nat.add_right_comm, RandomAccessAltMachine.AcceptsWithin, hk bs0 (Nat.le_of_lt hltW)]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte, hstep bs0 _ hltW]
    · refine ⟨fun ⟨b, hb⟩ => ?_, fun ⟨s, hs, hacc⟩ => ?_⟩
      · obtain ⟨t, ht, hacc⟩ := (ihb b).mp hb
        exact ⟨b :: t, by simp only [List.length_cons, ht],
          by simpa only [List.append_assoc, List.singleton_append] using hacc⟩
      · rcases s with _ | ⟨b, t⟩
        · simp only [List.length_nil] at hs
          omega
        · exact ⟨b, (ihb b).mpr ⟨t, by
            simp only [List.length_cons] at hs
            omega,
            by simpa only [List.append_assoc, List.singleton_append] using hacc⟩⟩
    · refine ⟨fun h s hs => ?_, fun h b => ?_⟩
      · rcases s with _ | ⟨b, t⟩
        · simp only [List.length_nil] at hs
          omega
        · simpa only [List.append_assoc, List.singleton_append] using
            (ihb b).mp (h b) t (by
              simp only [List.length_cons] at hs
              omega)
      · exact (ihb b).mpr fun t ht => by
          simpa only [List.append_assoc, List.singleton_append] using h (b :: t)
            (by simp only [List.length_cons, ht])

/-- Combined coin-execution and acceptance specification for a `W`-bit coin-guessing block. -/
private theorem guess_run_spec {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W D : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State) (cfgEnd : ℕ → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b]))
    (hpost : ∀ bs, bs.length = W → DetRun isUniv M w D (cfgFwd bs) (cfgEnd (lsbValue bs))) :
    (∀ coins, coins.length = W + D → ∃ v < 2 ^ W,
      M.stepCoins w coins (cfgFwd []) = cfgEnd v ∧
      M.altCount w coins (cfgFwd []) ≤
        if M.kind (cfgEnd v).state = (if isUniv then .existential else .universal) then 1 else 0) ∧
    (∀ rem, M.AcceptsWithin w (W + D + rem) (cfgFwd []) ↔
      if isUniv then ∀ v < 2 ^ W, M.AcceptsWithin w rem (cfgEnd v)
      else ∃ v < 2 ^ W, M.AcceptsWithin w rem (cfgEnd v)) := by
  have hcoins_pre := guess_run_coins isUniv M w W cfgFwd hk hstep W []
    (by simp only [List.length_nil, zero_add])
  have hacc_pre := guess_run_accepts isUniv M w W cfgFwd hk hstep W []
    (by simp only [List.length_nil, zero_add])
  refine ⟨fun coins hcoins => ?_, fun rem => ?_⟩
  · have hsp : coins = coins.take W ++ coins.drop W := (List.take_append_drop W coins).symm
    have hc₁ : (coins.take W).length = W := by
      rw [List.length_take]
      omega
    have hc₂ : (coins.drop W).length = D := by
      rw [List.length_drop]
      omega
    obtain ⟨hs₁, ha₁⟩ := hcoins_pre (coins.take W) hc₁
    obtain ⟨hs₂, ha₂⟩ := (hpost (coins.take W) hc₁).1 (coins.drop W) hc₂
    refine ⟨lsbValue (coins.take W), lt_of_lt_of_eq (lsbValue_lt _) (by rw [hc₁]), ?_, ?_⟩
    · conv_lhs => rw [hsp, stepCoins_append, hs₁, List.nil_append, hs₂]
    · conv_lhs => rw [hsp, altCount_append, hs₁, List.nil_append, ha₁, zero_add]
      exact ha₂
  · rw [Nat.add_assoc, hacc_pre (D + rem)]
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨fun ⟨s, hs, hacc⟩ => ⟨lsbValue s, hs ▸ lsbValue_lt s,
          ((hpost s hs).2 rem).mp (by simpa only [List.nil_append] using hacc)⟩,
        fun ⟨v, hv, hacc⟩ => ⟨lowBits W v, length_lowBits W v, by
          simpa only [List.nil_append] using
            ((hpost _ (length_lowBits W v)).2 rem).mpr (by
              simpa only [lsbValue_lowBits hv] using hacc)⟩⟩
    · exact ⟨fun h v hv => by
          have hacc := ((hpost _ (length_lowBits W v)).2 rem).mp
            (by simpa only [List.nil_append] using h (lowBits W v) (length_lowBits W v))
          simpa only [lsbValue_lowBits hv] using hacc,
        fun h s hs => by
          simpa only [List.nil_append] using
            ((hpost s hs).2 rem).mpr (h (lsbValue s) (hs ▸ lsbValue_lt s))⟩

/-- Construct a `GuessRun` from `guess_run_spec` when `cfgEnd v` does not enter the opposite
alternation mode. -/
theorem GuessRun.of_spec {k : ℕ} {State : Type} (isUniv : Bool)
    (M : RandomAccessAltMachine k State) (w : List Bool) (W D : ℕ)
    (cfgFwd : List Bool → RandomAccessAltCfg k State) (cfgEnd : ℕ → RandomAccessAltCfg k State)
    (hk : ∀ bs, bs.length ≤ W →
      M.kind (cfgFwd bs).state = if isUniv then .universal else .existential)
    (hstep : ∀ bs b, bs.length < W → M.next w b (cfgFwd bs) = cfgFwd (bs ++ [b]))
    (hpost : ∀ bs, bs.length = W → DetRun isUniv M w D (cfgFwd bs) (cfgEnd (lsbValue bs)))
    (hk_end : ∀ v < 2 ^ W,
      M.kind (cfgEnd v).state ≠ if isUniv then .existential else .universal) :
    GuessRun isUniv M w W (W + D) (cfgFwd []) cfgEnd := by
  have hspec := guess_run_spec isUniv M w W D cfgFwd cfgEnd hk hstep hpost
  refine ⟨fun coins hc => ?_, hspec.2⟩
  obtain ⟨v, hv, hs, ha⟩ := hspec.1 coins hc
  rw [ite_eq_right (hk_end v hv), Nat.le_zero] at ha
  exact ⟨v, hv, hs, ha⟩

/-- Compose a `W`-bit `GuessRun` block with a family of post-phase specifications. -/
theorem GuessRun.seq_spec {k : ℕ} {State : Type} {isUniv : Bool}
    {M : RandomAccessAltMachine k State} {w : List Bool} {W S rem T alt : ℕ}
    {c₁ : RandomAccessAltCfg k State} {cEnd : ℕ → RandomAccessAltCfg k State} {P : ℕ → Prop}
    (hgr : GuessRun isUniv M w W S c₁ cEnd) (hrem : S + rem ≤ T)
    (hpost : ∀ v < 2 ^ W,
      (∀ coins : List Bool, coins.length = rem →
        M.IsHalted (M.stepCoins w coins (cEnd v)).state ∧ M.altCount w coins (cEnd v) ≤ alt) ∧
      (M.AcceptsWithin w rem (cEnd v) ↔ P v)) :
    (∀ coins : List Bool, coins.length = T →
      M.IsHalted (M.stepCoins w coins c₁).state ∧ M.altCount w coins c₁ ≤ alt) ∧
    (M.AcceptsWithin w T c₁ ↔
      if isUniv then ∀ v < 2 ^ W, P v else ∃ v < 2 ^ W, P v) := by
  refine ⟨fun coins hlen => ?_, ?_⟩
  · have hsp : coins = coins.take S ++ coins.drop S := (List.take_append_drop S coins).symm
    have hb₁ : (coins.take S).length = S := by
      rw [List.length_take]
      omega
    have hb₂ : (coins.drop S).length = T - S := by
      rw [List.length_drop]
      omega
    obtain ⟨v, hv, hs₁, ha₁⟩ := hgr.1 (coins.take S) hb₁
    obtain ⟨hs₂, ha₂⟩ :=
      stepCoins_altCount_extend M w (by omega : rem ≤ T - S) (hpost v hv).1 (coins.drop S) hb₂
    rw [hsp, stepCoins_append, hs₁, altCount_append, hs₁, ha₁, zero_add]
    exact ⟨hs₂, ha₂⟩
  · rw [show T = S + (T - S) by omega, hgr.2]
    have hiff : ∀ v < 2 ^ W, M.AcceptsWithin w (T - S) (cEnd v) ↔ P v := fun v hv =>
      ⟨fun h => (hpost v hv).2.mp
        (acceptsWithin_of_halted_stepCoins M w (fun bs hbs => ((hpost v hv).1 bs hbs).1) h),
        fun h => acceptsWithin_mono M w (by omega) ((hpost v hv).2.mpr h)⟩
    cases isUniv <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact exists_congr fun v => and_congr_right (hiff v)
    · exact forall_congr' fun v => imp_congr_right (hiff v)

/-! #### Shared `FindMax` length-discovery prefix (`O(log n)` binary search for `n - 1`) -/

/-- Control states for the `O(log n)` `FindMax` input-length discovery prefix. -/
inductive FindMaxSt where
  /-- Inspect index `0` to distinguish empty input from non-empty inputs. -/
  | checkZero
  /-- Inspect index `1` after recording `bFirst` to distinguish length `1` from `≥ 2`. -/
  | checkOne (bFirst : Bool)
  /-- Write `1` at bit `j` during exponential doubling. -/
  | dblWrite
  /-- Probe `input[2 ^ j]?` during exponential doubling. -/
  | dblCheck
  /-- Initialize the MSB `2 ^ (L - 1)` for binary search. -/
  | bsInit
  /-- Set bit `p` in candidate value during binary search (or exit to `copyOut`). -/
  | bsSet
  /-- Probe `input[cand]?` and record bit `p` of `n - 1`. -/
  | bsTest
  /-- Copy `n - 1` from `indexTape` to the target work tape. -/
  | copyOut
  /-- Rewind and erase `indexTape` before handing off to `qExit`. -/
  | eraseBack
  deriving DecidableEq

instance : Finite FindMaxSt :=
  Finite.of_equiv (Bool ⊕ Fin 8)
    { toFun
        | .inl b => .checkOne b
        | .inr 0 => .checkZero
        | .inr 1 => .dblWrite
        | .inr 2 => .dblCheck
        | .inr 3 => .bsInit
        | .inr 4 => .bsSet
        | .inr 5 => .bsTest
        | .inr 6 => .copyOut
        | .inr 7 => .eraseBack
      invFun
        | .checkOne b => .inl b
        | .checkZero => .inr 0
        | .dblWrite => .inr 1
        | .dblCheck => .inr 2
        | .bsInit => .inr 3
        | .bsSet => .inr 4
        | .bsTest => .inr 5
        | .copyOut => .inr 6
        | .eraseBack => .inr 7
      left_inv := by
        rintro (_ | x)
        · rfl
        · fin_cases x <;> rfl
      right_inv := by
        intro x
        cases x <;> rfl }

/-- Single-step action of the `FindMaxSt` input-length discovery prefix, parameterized by target
work tape `tTarget`, state embedding `embed`, halting states `qAcc`/`qRej`, and exit state
`qExit`. -/
@[expose] def findMaxAction {k : ℕ} {State : Type} (b0 b10 b11 : Bool)
    (tTarget : Fin k) (embed : FindMaxSt → State) (qAcc qRej qExit : State)
    (q : FindMaxSt) (ib is : Option Bool) (ws : Fin k → Option Bool) :
    RandomAccessAltAction k State :=
  match q with
  | .checkZero =>
    match ib with
    | none =>
      { nextState := if b0 then qAcc else qRej, indexWrite := is, indexDir := 0,
        workWrite := ws, workDir := fun _ => 0 }
    | some bFirst =>
      { nextState := embed (.checkOne bFirst), indexWrite := some true, indexDir := 0,
        workWrite := ws, workDir := fun _ => 0 }
  | .checkOne bFirst =>
    match ib with
    | none =>
      { nextState := if (if bFirst then b11 else b10) then qAcc else qRej,
        indexWrite := is, indexDir := 0, workWrite := ws, workDir := fun _ => 0 }
    | some _ =>
      { nextState := embed .dblWrite, indexWrite := some false, indexDir := 1,
        workWrite := ws, workDir := fun _ => 0 }
  | .dblWrite =>
    { nextState := embed .dblCheck, indexWrite := some true, indexDir := 0,
      workWrite := ws, workDir := fun _ => 0 }
  | .dblCheck =>
    match ib with
    | some _ =>
      { nextState := embed .dblWrite, indexWrite := some false, indexDir := 1,
        workWrite := ws, workDir := fun _ => 0 }
    | none =>
      { nextState := embed .bsInit, indexWrite := none, indexDir := -1,
        workWrite := ws, workDir := fun _ => 0 }
  | .bsInit =>
    { nextState := embed .bsSet, indexWrite := some true, indexDir := -1,
      workWrite := ws, workDir := fun _ => 0 }
  | .bsSet =>
    match is with
    | some _ =>
      { nextState := embed .bsTest, indexWrite := some true, indexDir := 0,
        workWrite := ws, workDir := fun _ => 0 }
    | none =>
      { nextState := embed .copyOut, indexWrite := is, indexDir := 1,
        workWrite := ws, workDir := fun _ => 0 }
  | .bsTest =>
    { nextState := embed .bsSet, indexWrite := some ib.isSome, indexDir := -1,
      workWrite := ws, workDir := fun _ => 0 }
  | .copyOut =>
    match is with
    | some bit =>
      { nextState := embed .copyOut, indexWrite := some bit, indexDir := 1,
        workWrite := Function.update ws tTarget (some bit),
        workDir := fun j => if j = tTarget then 1 else 0 }
    | none =>
      { nextState := embed .eraseBack, indexWrite := none, indexDir := -1,
        workWrite := ws, workDir := fun j => if j = tTarget then -1 else 0 }
  | .eraseBack =>
    match ws tTarget with
    | some _ =>
      { nextState := embed .eraseBack, indexWrite := none, indexDir := -1,
        workWrite := ws, workDir := fun j => if j = tTarget then -1 else 0 }
    | none =>
      { nextState := qExit, indexWrite := none, indexDir := 1,
        workWrite := ws, workDir := fun j => if j = tTarget then 1 else 0 }

/-- Contract witnessing that `M` implements the `FindMaxSt` input-length discovery prefix on
target work tape `tTarget`. -/
structure FindMaxSpec {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (b0 b10 b11 : Bool) (tTarget : Fin k) (embed : FindMaxSt → State)
    (qAcc qRej qExit : State) : Prop where
  /-- Initial state is `embed .checkZero`. -/
  q₀_eq : M.q₀ = embed .checkZero
  /-- Every `FindMaxSt` state runs in existential mode. -/
  kind_embed : ∀ q, M.kind (embed q) = .existential
  /-- `qAcc` is an accepting state. -/
  kind_acc : M.kind qAcc = .accept
  /-- `qRej` is a rejecting state. -/
  kind_rej : M.kind qRej = .reject
  /-- Transition function on `embed q` agrees with `findMaxAction`. -/
  tr_embed : ∀ q ib is ws b, M.tr (embed q) ib is ws b =
    findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit q ib is ws

/-- Intermediate configuration of a `FindMaxSt` prefix targeting work tape `tTarget`. -/
private def findMaxCfg {k : ℕ} {State : Type} (embed : FindMaxSt → State)
    (tTarget : Fin k) (q : FindMaxSt) (idxT : ℤ → Option Bool) (pI : ℤ)
    (tgtT : ℤ → Option Bool) (pT : ℤ) (st : ℕ) : RandomAccessAltCfg k State where
  state := embed q
  indexTape := idxT
  indexPos := pI
  workTapes j := if j = tTarget then tgtT else fun _ => none
  workTapePos j := if j = tTarget then pT else 0
  steps := st

/-- Post-`FindMax` configuration with `n - 1` copied onto `tTarget` and `indexTape` erased. -/
@[expose] def findMaxExitCfg {k : ℕ} {State : Type} (qExit : State) (tTarget : Fin k)
    (L n st : ℕ) : RandomAccessAltCfg k State where
  state := qExit
  indexTape := fun _ => none
  indexPos := 0
  workTapes j := if j = tTarget then tapeBits L (n - 1) else fun _ => none
  workTapePos _ := 0
  steps := st

/-- Binary-search prefix value `⌊(n - 1) / 2 ^ p⌋ * 2 ^ p` maintained during `FindMax`. -/
private def bsVal (n p : ℕ) : ℕ := ((n - 1) / 2 ^ p) * 2 ^ p

/-- Bit `j` of `bsVal n p` agrees with `(n - 1).testBit j` for `p ≤ j` and is `false` below. -/
private theorem bsVal_bit (n p j : ℕ) :
    (bsVal n p).testBit j = if p ≤ j then (n - 1).testBit j else false := by
  dsimp only [bsVal]
  rw [Nat.testBit_mul_two_pow]
  by_cases hpj : p ≤ j
  · simp only [hpj, ↓reduceIte, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel hpj]
  · simp only [hpj, ↓reduceIte, decide_false, Bool.false_and]

private theorem findMax_workTapes_id {k : ℕ} (tTarget : Fin k) (tgtT : ℤ → Option Bool) (pT : ℤ) :
    (fun j : Fin k => Function.update (if j = tTarget then tgtT else fun _ => none)
      (if j = tTarget then pT else 0) (if j = tTarget then tgtT pT else none)) =
      (fun j => if j = tTarget then tgtT else fun _ => none) := by
  funext j
  split_ifs
  · exact Function.update_eq_self pT tgtT
  · exact Function.update_eq_self 0 (fun _ => none)

private theorem findMax_workTapes_upd {k : ℕ} (tTarget : Fin k) (tgtT : ℤ → Option Bool)
    (pT : ℤ) (v : Option Bool) :
    (fun j : Fin k => Function.update (if j = tTarget then tgtT else fun _ => none)
      (if j = tTarget then pT else 0)
      (Function.update (fun i => if i = tTarget then tgtT pT else none) tTarget v j)) =
      (fun j => if j = tTarget then Function.update tgtT pT v else fun _ => none) := by
  funext j
  by_cases hj : j = tTarget
  · subst hj
    simp only [Function.update_self, ↓reduceIte]
  · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Function.update_eq_self]

private theorem findMax_workPos_zero {k : ℕ} (tTarget : Fin k) (pT : ℤ) :
    (fun j : Fin k => (if j = tTarget then pT else 0) + ((0 : SignType) : ℤ)) =
      fun j => if j = tTarget then pT else 0 := by
  funext j
  simp only [SignType.coe_zero, add_zero]

private theorem findMax_next_eq {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit) (w : List Bool) (b : Bool)
    (q : FindMaxSt) (idxT : ℤ → Option Bool) (pI : ℤ) (tgtT : ℤ → Option Bool) (pT : ℤ)
    (st : ℕ) :
    let c := findMaxCfg embed tTarget q idxT pI tgtT pT st
    let act := findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit q
      (w[c.indexAddr]?) (idxT pI) (fun j => if j = tTarget then tgtT pT else none)
    M.next w b c =
      { state := act.nextState
        indexTape := Function.update idxT pI act.indexWrite
        indexPos := pI + (act.indexDir : ℤ)
        workTapes := fun j => Function.update (c.workTapes j) (c.workTapePos j) (act.workWrite j)
        workTapePos := fun j => c.workTapePos j + (act.workDir j : ℤ)
        steps := st + 1 } := by
  intro c act
  unfold RandomAccessAltMachine.next
  rw [show c.state = embed q from rfl, hfm.kind_embed q]
  dsimp only
  rw [hfm.tr_embed]
  have hws : (fun i => c.workTapes i (c.workTapePos i)) =
      fun j => if j = tTarget then tgtT pT else none := by
    funext j
    dsimp only [c, findMaxCfg]
    split_ifs <;> rfl
  rw [hws]
  rfl

private theorem findMax_initCfg_eq {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit) :
    M.initCfg = findMaxCfg embed tTarget .checkZero (fun _ => none) 0 (fun _ => none) 0 0 := by
  dsimp only [RandomAccessAltMachine.initCfg, findMaxCfg]
  rw [hfm.q₀_eq]
  congr 1
  · funext j
    split_ifs <;> rfl
  · funext j
    split_ifs <;> rfl

private theorem findMax_index_one :
    Function.update (fun _ : ℤ => none) 0 (some true) = tapeBits 1 1 := by
  rw [← tapeBits_zero 1, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl]
  exact tapeBits_update_bit (i := 0) (v := 1)

/-- Short-input (`|w| < 2`) halting and acceptance specification for any `FindMaxSpec` machine.
-/
theorem findMax_short {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} {Ttot : ℕ} (hT : 2 ≤ Ttot) (hw : w.length < 2) :
    M.RunsInTimeAndAlt w Ttot 0 ∧
    (M.AcceptsWithin w Ttot M.initCfg ↔
      (match w with
        | [] => b0
        | [false] => b10
        | [true] => b11
        | _ => false) = true) := by
  rcases w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
  · have hstep1 (b : Bool) : M.next [] b M.initCfg =
        { M.initCfg with state := if b0 then qAcc else qRej, steps := 1 } := by
      rw [findMax_initCfg_eq hfm, findMax_next_eq hfm, List.getElem?_nil]
      dsimp only [findMaxAction, findMaxCfg]
      rw [findMax_workTapes_id, findMax_workPos_zero, Function.update_eq_self]
      simp only [SignType.coe_zero, add_zero]
    have hdr := DetRun.single false M [] (by
      rw [show M.initCfg.state = M.q₀ from rfl, hfm.q₀_eq, hfm.kind_embed]
      rfl) hstep1
    cases b0
    · exact hdr.finish_halt (by omega) (Or.inr hfm.kind_rej)
        ⟨fun h => absurd (hfm.kind_rej.symm.trans h) (by decide), fun h => by cases h⟩
    · exact hdr.finish_halt (by omega) (Or.inl hfm.kind_acc)
        ⟨fun _ => rfl, fun _ => hfm.kind_acc⟩
  · let c1 := findMaxCfg embed tTarget (.checkOne bFirst) (tapeBits 1 1) 0 (fun _ => none) 0 1
    have hstep1 (b : Bool) : M.next [bFirst] b M.initCfg = c1 := by
      rw [findMax_initCfg_eq hfm, findMax_next_eq hfm,
        show (findMaxCfg embed tTarget .checkZero (fun _ => none) 0
          (fun _ => none) 0 0).indexAddr = 0 from rfl,
        List.getElem?_cons_zero]
      dsimp only [findMaxAction, findMaxCfg, c1]
      simp only [SignType.coe_zero, add_zero, findMax_workTapes_id, findMax_index_one]
    have hstep2 (b : Bool) : M.next [bFirst] b c1 =
        { c1 with state := if (if bFirst then b11 else b10) then qAcc else qRej, steps := 2 } := by
      have ha : c1.indexAddr = 1 :=
        lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
      rw [findMax_next_eq hfm, ha]
      dsimp only [findMaxAction, findMaxCfg, c1]
      rw [List.getElem?_cons_succ, List.getElem?_nil, Function.update_eq_self,
        findMax_workTapes_id, findMax_workPos_zero]
      simp only [SignType.coe_zero, add_zero]
    have hdr := (DetRun.single false M [bFirst] (by
      rw [show M.initCfg.state = M.q₀ from rfl, hfm.q₀_eq, hfm.kind_embed]
      rfl) hstep1).trans
      (DetRun.single false M [bFirst] (hfm.kind_embed _) hstep2) (hfm.kind_embed _)
    cases bFirst <;> cases b10 <;> cases b11 <;>
      first
      | exact hdr.finish_halt hT (Or.inr hfm.kind_rej)
          ⟨fun h => absurd (hfm.kind_rej.symm.trans h) (by decide), fun h => by cases h⟩
      | exact hdr.finish_halt hT (Or.inl hfm.kind_acc)
          ⟨fun _ => rfl, fun _ => hfm.kind_acc⟩
  · simp only [List.length_cons] at hw
    omega

/-- One exponential-doubling step testing index `2 ^ (1 + r) < w.length`. -/
private theorem findMax_doubling_step {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} {r st : ℕ} (hlt : 2 ^ (1 + r) < w.length) (hr : 1 + r ≤ st) :
    DetExRun M w 2
      (findMaxCfg embed tTarget .dblWrite (tapeBits (1 + r) 0) (1 + r : ℕ) (fun _ => none) 0 st)
      (findMaxCfg embed tTarget .dblWrite (tapeBits (1 + r + 1) 0) (1 + r + 1 : ℕ)
        (fun _ => none) 0 (st + 2)) := by
  have hupd_pow2 : Function.update (tapeBits (1 + r) 0) (1 + r : ℕ) (some true) =
      tapeBits (1 + r + 1) (2 ^ (1 + r)) := by
    rw [tapeBits_eq_of_mod_eq (v := 2 ^ (1 + r)) (by simp only [Nat.zero_mod, Nat.mod_self]),
      ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ (1 + r)).testBit (1 + r) = true),
      tapeBits_update_bit]
  have hclear_pow2 : Function.update (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ)
      (some false) = tapeBits (1 + r + 1) 0 :=
    tapeBits_update_cell (Nat.lt_succ_self (1 + r)) (Nat.zero_testBit _) fun i _ hne => by
      simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm]
  have hs1 (b : Bool) : M.next w b
      (findMaxCfg embed tTarget .dblWrite (tapeBits (1 + r) 0) (1 + r : ℕ)
        (fun _ => none) 0 st) =
      findMaxCfg embed tTarget .dblCheck (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ)
        (fun _ => none) 0 (st + 1) := by
    rw [findMax_next_eq hfm]
    dsimp only [findMaxAction, findMaxCfg]
    rw [hupd_pow2, findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_zero, add_zero]
  have hs2 (b : Bool) : M.next w b
      (findMaxCfg embed tTarget .dblCheck (tapeBits (1 + r + 1) (2 ^ (1 + r))) (1 + r : ℕ)
        (fun _ => none) 0 (st + 1)) =
      findMaxCfg embed tTarget .dblWrite (tapeBits (1 + r + 1) 0) (1 + r + 1 : ℕ)
        (fun _ => none) 0 (st + 2) := by
    have haddr : (findMaxCfg embed tTarget .dblCheck (tapeBits (1 + r + 1) (2 ^ (1 + r)))
        (1 + r : ℕ) (fun _ => none) 0 (st + 1)).indexAddr = 2 ^ (1 + r) :=
      lsbValue_readIndexBits_tapeBits (by
        dsimp only [findMaxCfg]
        omega) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    rw [findMax_next_eq hfm, haddr, List.getElem?_eq_getElem hlt]
    dsimp only [findMaxAction, findMaxCfg]
    rw [hclear_pow2, findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one, add_assoc]
  exact (DetRun.single false M w (hfm.kind_embed _) hs1).trans
    (DetRun.single false M w (hfm.kind_embed _) hs2) (hfm.kind_embed _)

/-- Tail of the `FindMax` exponential-doubling loop transitioning into `bsSet`. -/
private theorem findMax_doubling_tail {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    DetExRun M w 3
      (findMaxCfg embed tTarget .dblWrite (tapeBits L 0) (L : ℕ) (fun _ => none) 0
        (2 + 2 * (L - 1)))
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (L - 1)))
        (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3)) := by
  intro L
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  let c0 := findMaxCfg embed tTarget .dblWrite (tapeBits L 0) (L : ℕ) (fun _ => none) 0
    (2 + 2 * (L - 1))
  let c1 := findMaxCfg embed tTarget .dblCheck (tapeBits (L + 1) (2 ^ L)) (L : ℕ) (fun _ => none) 0
    (2 + 2 * (L - 1) + 1)
  let c2 := findMaxCfg embed tTarget .bsInit (tapeBits L 0) (L - 1 : ℕ) (fun _ => none) 0
    (2 + 2 * (L - 1) + 2)
  let c3 := findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (L - 1)))
    (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3)
  have h3 : DetExRun M w 1 c0 c1 := DetRun.single false M w (hfm.kind_embed _) fun b => by
    have hupd : Function.update (tapeBits L 0) (L : ℤ) (some true) = tapeBits (L + 1) (2 ^ L) := by
      rw [tapeBits_eq_of_mod_eq (v := 2 ^ L) (by simp only [Nat.zero_mod, Nat.mod_self]),
        ← (by simp only [Nat.testBit_two_pow, decide_true] : (2 ^ L).testBit L = true),
        tapeBits_update_bit]
    rw [findMax_next_eq hfm]
    dsimp only [findMaxAction, findMaxCfg, c0, c1]
    rw [hupd, findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_zero, add_zero]
  have h4 : DetExRun M w 1 c1 c2 := DetRun.single false M w (hfm.kind_embed _) fun b => by
    have haddr : c1.indexAddr = 2 ^ L := lsbValue_readIndexBits_tapeBits (by
      dsimp only [c1, findMaxCfg]
      omega) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self L))
    rw [findMax_next_eq hfm, haddr, List.getElem?_eq_none (by omega)]
    dsimp only [findMaxAction, findMaxCfg, c1, c2]
    rw [tapeBits_update_none,
      tapeBits_eq_of_mod_eq (u := 2 ^ L) (v := 0) (by simp only [Nat.mod_self, Nat.zero_mod]),
      findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_neg_one]
    congr 1
    omega
  have h5 : DetExRun M w 1 c2 c3 := DetRun.single false M w (hfm.kind_embed _) fun b => by
    have hdiv : (w.length - 1) / 2 ^ (L - 1) = 1 := Nat.div_eq_of_lt_le
      (by simpa only [one_mul] using hpow_lo)
      (hpow_hi.trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hLpos]))
    have hbs : bsVal w.length (L - 1) = 2 ^ (L - 1) := by simp only [bsVal, hdiv, one_mul]
    rw [findMax_next_eq hfm]
    dsimp only [findMaxAction, findMaxCfg, c2, c3]
    rw [hbs, tapeBits_update_cell (v := 2 ^ (L - 1)) (by omega : L - 1 < L)
      (by simp only [Nat.testBit_two_pow, decide_true])
      fun i _ hne => by simp only [Nat.zero_testBit, Nat.testBit_two_pow, decide_eq_false hne.symm],
      findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_neg_one, sub_eq_add_neg]
  exact ((h3.trans h4 (hfm.kind_embed _)).trans h5 (hfm.kind_embed _) : DetExRun M w 3 c0 c3)

/-- Phase 1 of `FindMax`: on `w = bFirst :: bSecond :: w''`, checks indices `0` and `1`,
doubles `2 ^ j` up to `L = Nat.size (w.length - 1)`, and initializes binary search with
`2 ^ (L - 1)`. -/
private theorem findMax_doubling {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {bFirst bSecond : Bool} {w'' : List Bool} :
    let w := bFirst :: bSecond :: w''
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 + 2 * (L - 1) + 3) M.initCfg
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (L - 1)))
        (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3)) := by
  intro w L
  have hw : 2 ≤ w.length := Nat.le_add_left 2 w''.length
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hpow_lo : 2 ^ (L - 1) ≤ w.length - 1 :=
    Nat.not_lt.mp fun hlt => Nat.not_lt.mpr (Nat.size_le.mpr hlt) (Nat.sub_lt hLpos Nat.zero_lt_one)
  have h01 : DetExRun M w 1 M.initCfg
      (findMaxCfg embed tTarget (.checkOne bFirst) (tapeBits 1 1) 0 (fun _ => none) 0 1) :=
    DetRun.single false M w
      (by
        rw [show M.initCfg.state = M.q₀ from rfl, hfm.q₀_eq]
        exact hfm.kind_embed _) fun b => by
      rw [findMax_initCfg_eq hfm, findMax_next_eq hfm,
        show (findMaxCfg embed tTarget .checkZero (fun _ => none) 0
          (fun _ => none) 0 0).indexAddr = 0 from rfl,
        List.getElem?_cons_zero]
      dsimp only [findMaxAction, findMaxCfg]
      rw [findMax_workTapes_id, findMax_workPos_zero, findMax_index_one]
      simp only [SignType.coe_zero, add_zero]
  have h12 : DetExRun M w 1
      (findMaxCfg embed tTarget (.checkOne bFirst) (tapeBits 1 1) 0 (fun _ => none) 0 1)
      (findMaxCfg embed tTarget .dblWrite (tapeBits 1 0) 1 (fun _ => none) 0 2) :=
    DetRun.single false M w (hfm.kind_embed _) fun b => by
      have haddr : (findMaxCfg embed tTarget (.checkOne bFirst) (tapeBits 1 1) 0
          (fun _ => none) 0 1).indexAddr = 1 :=
        lsbValue_readIndexBits_tapeBits (L := 1) (v := 1) (fuel := 2) (by decide) (by decide)
      rw [findMax_next_eq hfm, haddr]
      dsimp only [findMaxAction, findMaxCfg]
      rw [List.getElem?_cons_succ, List.getElem?_cons_zero, findMax_workTapes_id,
        findMax_workPos_zero]
      simp only [SignType.coe_one, zero_add]
      congr 1
      exact tapeBits_update_cell (j := 0) (by decide) rfl
        fun i hi hne => absurd (Nat.le_zero.mp (Nat.lt_succ_iff.mp hi)) hne
  have hdbl := DetRun.iterate false M w 2
    (fun r => findMaxCfg embed tTarget .dblWrite (tapeBits (1 + r) 0) (1 + r : ℕ)
      (fun _ => none) 0 (2 + 2 * r)) (L - 1) (fun _ _ => hfm.kind_embed _) fun r hr => by
      have hlt : 2 ^ (1 + r) < w.length :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1 + r ≤ L - 1)) (by omega)
      have h := findMax_doubling_step hfm (st := 2 + 2 * r) hlt (by omega)
      rw [show 2 + 2 * r + 2 = 2 + 2 * (r + 1) by omega] at h
      exact h
  have hdbl' : DetExRun M w (2 * (L - 1))
      (findMaxCfg embed tTarget .dblWrite (tapeBits 1 0) 1 (fun _ => none) 0 2)
      (findMaxCfg embed tTarget .dblWrite (tapeBits L 0) (L : ℕ) (fun _ => none) 0
        (2 + 2 * (L - 1))) := by
    simpa only [Nat.add_zero, Nat.cast_one, mul_zero, show 1 + (L - 1) = L by omega] using hdbl
  exact (show 1 + 1 + 2 * (L - 1) + 3 = 2 + 2 * (L - 1) + 3 by omega) ▸
    (((h01.trans h12 (hfm.kind_embed _)).trans hdbl' (hfm.kind_embed _)).trans
      (findMax_doubling_tail hfm hw) (hfm.kind_embed _))

/-- Binary-search candidate arithmetic for bit position `p < Nat.size (w.length - 1)`. -/
private theorem findMax_binsearch_cand {w : List Bool} (hw : 2 ≤ w.length) {p : ℕ}
    (hp : p < Nat.size (w.length - 1)) :
    let L := Nat.size (w.length - 1)
    let candVal := bsVal w.length (p + 1) + 2 ^ p
    candVal < 2 ^ L ∧
    (∀ j, candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j) ∧
    ((w[candVal]?).isSome = (w.length - 1).testBit p) := by
  intro L candVal
  have hpow_hi : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hlow : (2 ^ p : ℕ) < 2 ^ (p + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self p)
  have hcand_lt : candVal < 2 ^ L := by
    have hdiv_lt : (w.length - 1) / 2 ^ (p + 1) < 2 ^ (L - (p + 1)) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        (by rwa [← pow_add, show L - (p + 1) + (p + 1) = L by omega])
    have h1' : candVal < ((w.length - 1) / 2 ^ (p + 1) + 1) * 2 ^ (p + 1) := by
      dsimp only [candVal, bsVal]
      rw [Nat.succ_mul]
      omega
    exact h1'.trans_le ((Nat.mul_le_mul_right _ hdiv_lt).trans_eq
      (by rw [← pow_add, show L - (p + 1) + (p + 1) = L by omega]))
  have hcand_bit (j : ℕ) :
      candVal.testBit j = if j = p then true else (bsVal w.length (p + 1)).testBit j := by
    dsimp only [candVal]
    conv_lhs =>
      rw [show bsVal w.length (p + 1) = 2 ^ (p + 1) * ((w.length - 1) / 2 ^ (p + 1)) from
        Nat.mul_comm _ _, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hjp : j = p
    · subst hjp
      simp only [Nat.lt_succ_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
    · simp only [hjp, ↓reduceIte, bsVal_bit]
      by_cases hj : j < p + 1
      · simp only [hj, ↓reduceIte, Nat.testBit_two_pow, decide_eq_false (Ne.symm hjp),
          show ¬ (p + 1 ≤ j) by omega]
      · simp only [hj, ↓reduceIte, show p + 1 ≤ j by omega, Nat.testBit_div_two_pow,
          Nat.sub_add_cancel (by omega : p + 1 ≤ j)]
  have hcand_iff : candVal < w.length ↔ (w.length - 1).testBit p = true := by
    have hrem : (w.length - 1) / 2 ^ (p + 1) * 2 ^ (p + 1) +
        (w.length - 1) % 2 ^ (p + 1) = w.length - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (w.length - 1) (2 ^ (p + 1))
    have hmod := Nat.mod_two_pow_succ_testBit (w.length - 1) p
    have hm_lt : (w.length - 1) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.two_pow_pos p)
    have hcv : candVal + (w.length - 1) % 2 ^ (p + 1) = (w.length - 1) + 2 ^ p := by
      dsimp only [candVal, bsVal]
      omega
    cases hbit : (w.length - 1).testBit p <;>
      simp only [hbit, Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul,
        add_zero] at hmod ⊢ <;>
      rw [hmod] at hcv
    · exact iff_false_intro (by omega)
    · exact iff_true_intro (by omega)
  refine ⟨hcand_lt, hcand_bit, ?_⟩
  by_cases hlt : candVal < w.length
  · rw [List.getElem?_eq_getElem hlt, Option.isSome_some, (hcand_iff.mp hlt).symm]
  · rw [List.getElem?_eq_none (by omega), Option.isSome_none,
      (Bool.eq_false_iff.mpr (mt hcand_iff.mpr hlt)).symm]

/-- One binary-search step resolving bit `p` of `w.length - 1` in 2 steps. -/
private theorem findMax_binsearch_step {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) {p st : ℕ}
    (hp : p < Nat.size (w.length - 1)) (hst : Nat.size (w.length - 1) ≤ st) :
    let L := Nat.size (w.length - 1)
    DetExRun M w 2
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (p + 1))) (p : ℤ)
        (fun _ => none) 0 st)
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length p)) ((p : ℤ) - 1)
        (fun _ => none) 0 (st + 2)) := by
  intro L
  obtain ⟨hcand_lt, hcand_bit, hisSome⟩ := findMax_binsearch_cand hw hp
  let candVal := bsVal w.length (p + 1) + 2 ^ p
  have hs1 (b : Bool) : M.next w b
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (p + 1))) (p : ℤ)
        (fun _ => none) 0 st) =
      findMaxCfg embed tTarget .bsTest (tapeBits L candVal) (p : ℤ) (fun _ => none) 0 (st + 1) := by
    rw [findMax_next_eq hfm]
    dsimp only [findMaxAction, findMaxCfg]
    rw [tapeBits_at hp]
    dsimp only
    rw [tapeBits_update_cell (v := candVal) hp
      (by simp only [candVal, hcand_bit, eq_self, ↓reduceIte])
      (fun i _ hne => by simp only [candVal, hcand_bit, hne, ↓reduceIte]),
      findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_zero, add_zero]
    rfl
  have hs2 (b : Bool) : M.next w b
      (findMaxCfg embed tTarget .bsTest (tapeBits L candVal) (p : ℤ) (fun _ => none) 0 (st + 1)) =
      findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length p)) ((p : ℤ) - 1)
        (fun _ => none) 0 (st + 2) := by
    have haddr : (findMaxCfg embed tTarget .bsTest (tapeBits L candVal) (p : ℤ)
        (fun _ => none) 0 (st + 1)).indexAddr = candVal :=
      lsbValue_readIndexBits_tapeBits (by
        dsimp only [findMaxCfg]
        omega) hcand_lt
    rw [findMax_next_eq hfm, haddr]
    dsimp only [findMaxAction, findMaxCfg]
    rw [hisSome, findMax_workTapes_id, findMax_workPos_zero]
    simp only [SignType.coe_neg_one, sub_eq_add_neg]
    congr 1
    exact tapeBits_update_cell hp (by simp only [bsVal_bit, le_rfl, ↓reduceIte]) fun i _ hne => by
      rw [hcand_bit, bsVal_bit, bsVal_bit]
      simp only [hne, ↓reduceIte]
      by_cases hi1 : p + 1 ≤ i <;> by_cases hi0 : p ≤ i <;>
        simp only [hi1, hi0, ↓reduceIte] <;> omega
  exact (DetRun.single false M w (hfm.kind_embed _) hs1).trans
    (DetRun.single false M w (hfm.kind_embed _) hs2) (hfm.kind_embed _)

/-- Phase 2 of `FindMax`: binary search determining the lower `L - 1` bits of `w.length - 1`
in `2 * (L - 1)` steps. -/
private theorem findMax_binsearch {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    DetExRun M w (2 * (L - 1))
      (findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length (L - 1)))
        (((L - 1 : ℕ) : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3))
      (findMaxCfg embed tTarget .bsSet (tapeBits L (w.length - 1)) (-1)
        (fun _ => none) 0 (2 + 2 * (L - 1) + 3 + 2 * (L - 1))) := by
  intro L
  have h := DetRun.iterate_down false M w 2
    (fun k' => findMaxCfg embed tTarget .bsSet (tapeBits L (bsVal w.length k'))
      ((k' : ℤ) - 1) (fun _ => none) 0 (2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k')))
    (L - 1) (fun _ _ => hfm.kind_embed _) fun k' hk' => by
      have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
        push_cast
        omega
      simpa only [hcast, show 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1)) + 2 =
          2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - k') by omega] using
        findMax_binsearch_step hfm hw (p := k')
          (st := 2 + 2 * (L - 1) + 3 + 2 * ((L - 1) - (k' + 1))) (by omega) (by
            dsimp only [L]
            omega)
  simpa only [Nat.sub_self, mul_zero, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero,
    bsVal, pow_zero, Nat.div_one, mul_one] using h

private theorem findMax_copyOut_loop {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (L st1 : ℕ) :
    DetExRun M w L
      (findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) 0
        (tapeBits 0 (w.length - 1)) 0 st1)
      (findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) (L : ℤ)
        (tapeBits L (w.length - 1)) (L : ℤ) (st1 + L)) := by
  have h := DetRun.iterate false M w 1
    (fun i => findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) (i : ℤ)
      (tapeBits i (w.length - 1)) (i : ℤ) (st1 + i))
    L (fun _ _ => hfm.kind_embed _) fun i hi =>
      DetRun.single false M w (hfm.kind_embed _) fun b => by
        have his : tapeBits L (w.length - 1) (i : ℤ) = some ((w.length - 1).testBit i) :=
          tapeBits_at hi
        have hupd : Function.update (tapeBits L (w.length - 1)) (i : ℤ)
            (some ((w.length - 1).testBit i)) = tapeBits L (w.length - 1) := by
          rw [← his, Function.update_eq_self]
        rw [findMax_next_eq hfm]
        dsimp only [findMaxAction, findMaxCfg]
        rw [his]
        dsimp only
        rw [hupd, findMax_workTapes_upd, tapeBits_update_bit,
          workPos_update_single tTarget (i : ℤ) 0 ((i : ℤ) + 1) 1 (by simp only [SignType.coe_one])]
        simp only [SignType.coe_one, Nat.cast_add, Nat.cast_one, Nat.add_assoc]
  simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h

private theorem findMax_next_eraseBack_some {k : ℕ} {State : Type}
    {M : RandomAccessAltMachine k State} {b0 b10 b11 : Bool} {tTarget : Fin k}
    {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    (w : List Bool) (b : Bool) (idxT : ℤ → Option Bool) (pI : ℤ)
    (tgtT : ℤ → Option Bool) (pT : ℤ) (st : ℕ) {bit : Bool} (hsome : tgtT pT = some bit) :
    M.next w b (findMaxCfg embed tTarget .eraseBack idxT pI tgtT pT st) =
      findMaxCfg embed tTarget .eraseBack (Function.update idxT pI none) (pI - 1)
        tgtT (pT - 1) (st + 1) := by
  rw [findMax_next_eq hfm]
  have hact : findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit .eraseBack
      (w[(findMaxCfg embed tTarget .eraseBack idxT pI tgtT pT st).indexAddr]?) (idxT pI)
      (fun j => if j = tTarget then tgtT pT else none) =
      { nextState := embed .eraseBack, indexWrite := none, indexDir := -1,
        workWrite := fun j => if j = tTarget then tgtT pT else none,
        workDir := fun j => if j = tTarget then -1 else 0 } := by
    simp only [findMaxAction, eq_self, ↓reduceIte, hsome]
  rw [hact]
  dsimp only [findMaxCfg]
  rw [findMax_workTapes_id,
    workPos_update_single tTarget pT 0 (pT - 1) (-1)
      (by simp only [SignType.coe_neg_one, sub_eq_add_neg])]
  simp only [SignType.coe_neg_one, sub_eq_add_neg]

private theorem findMax_next_eraseBack_none {k : ℕ} {State : Type}
    {M : RandomAccessAltMachine k State} {b0 b10 b11 : Bool} {tTarget : Fin k}
    {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    (w : List Bool) (b : Bool) (idxT : ℤ → Option Bool) (pI : ℤ)
    (tgtT : ℤ → Option Bool) (pT : ℤ) (st : ℕ) (hnone : tgtT pT = none) :
    M.next w b (findMaxCfg embed tTarget .eraseBack idxT pI tgtT pT st) =
      { state := qExit
        indexTape := Function.update idxT pI none
        indexPos := pI + 1
        workTapes := fun j => if j = tTarget then tgtT else fun _ => none
        workTapePos := fun j => if j = tTarget then pT + 1 else 0
        steps := st + 1 } := by
  rw [findMax_next_eq hfm]
  have hact : findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit .eraseBack
      (w[(findMaxCfg embed tTarget .eraseBack idxT pI tgtT pT st).indexAddr]?) (idxT pI)
      (fun j => if j = tTarget then tgtT pT else none) =
      { nextState := qExit, indexWrite := none, indexDir := 1,
        workWrite := fun j => if j = tTarget then tgtT pT else none,
        workDir := fun j => if j = tTarget then 1 else 0 } := by
    simp only [findMaxAction, eq_self, ↓reduceIte, hnone]
  rw [hact]
  dsimp only [findMaxCfg]
  rw [findMax_workTapes_id,
    workPos_update_single tTarget pT 0 (pT + 1) 1 (by simp only [SignType.coe_one])]
  simp only [SignType.coe_one]

private theorem findMax_eraseBack_loop {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (L st2 : ℕ) :
    DetExRun M w L
      (findMaxCfg embed tTarget .eraseBack (tapeBits L (w.length - 1)) ((L : ℤ) - 1)
        (tapeBits L (w.length - 1)) ((L : ℤ) - 1) st2)
      (findMaxCfg embed tTarget .eraseBack (tapeBits 0 (w.length - 1)) (-1)
        (tapeBits L (w.length - 1)) (-1) (st2 + L)) := by
  have h := DetRun.iterate_down false M w 1
    (fun k' => findMaxCfg embed tTarget .eraseBack (tapeBits k' (w.length - 1)) ((k' : ℤ) - 1)
      (tapeBits L (w.length - 1)) ((k' : ℤ) - 1) (st2 + (L - k'))) L
    (fun _ _ => hfm.kind_embed _) fun k' hk' =>
      DetRun.single false M w (hfm.kind_embed _) fun b => by
        have hcast : (((k' + 1 : ℕ) : ℤ) - 1) = (k' : ℤ) := by
          push_cast
          omega
        rw [hcast, findMax_next_eraseBack_some hfm _ _ _ _ _ _ _ (tapeBits_at hk'),
          tapeBits_update_none]
        congr 1
        omega
  simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h

/-- Phase 3 of `FindMax`: copies `w.length - 1` onto `tTarget`, erases `indexTape`, and exits
to `qExit`. -/
private theorem findMax_copy_and_erase {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    let st0 := 2 + 2 * (L - 1) + 3 + 2 * (L - 1)
    DetExRun M w (1 + L + 1 + L + 1)
      (findMaxCfg embed tTarget .bsSet (tapeBits L (w.length - 1)) (-1) (fun _ => none) 0 st0)
      (findMaxExitCfg qExit tTarget L w.length (6 * L + 4)) := by
  intro L st0
  have hL1 : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hs1 : DetExRun M w 1
      (findMaxCfg embed tTarget .bsSet (tapeBits L (w.length - 1)) (-1) (fun _ => none) 0 st0)
      (findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) 0
        (tapeBits 0 (w.length - 1)) 0 (st0 + 1)) :=
    DetRun.single false M w (hfm.kind_embed _) fun b => by
      have his : tapeBits L (w.length - 1) (-1 : ℤ) = none := tapeBits_none (by omega)
      have hupd : Function.update (tapeBits L (w.length - 1)) (-1 : ℤ) none =
          tapeBits L (w.length - 1) := by rw [← his, Function.update_eq_self]
      rw [findMax_next_eq hfm]
      dsimp only [findMaxAction, findMaxCfg]
      rw [his, hupd, findMax_workTapes_id, findMax_workPos_zero]
      simp only [SignType.coe_one, neg_add_cancel, tapeBits_zero]
  have hs2 : DetExRun M w 1
      (findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) (L : ℤ)
        (tapeBits L (w.length - 1)) (L : ℤ) (st0 + 1 + L))
      (findMaxCfg embed tTarget .eraseBack (tapeBits L (w.length - 1)) ((L : ℤ) - 1)
        (tapeBits L (w.length - 1)) ((L : ℤ) - 1) (st0 + 1 + L + 1)) :=
    DetRun.single false M w (hfm.kind_embed _) fun b => by
      have his : tapeBits L (w.length - 1) (L : ℤ) = none := tapeBits_none (by omega)
      have hupd : Function.update (tapeBits L (w.length - 1)) (L : ℤ) none =
          tapeBits L (w.length - 1) := by rw [← his, Function.update_eq_self]
      rw [findMax_next_eq hfm]
      have hact : findMaxAction b0 b10 b11 tTarget embed qAcc qRej qExit .copyOut
          (w[(findMaxCfg embed tTarget .copyOut (tapeBits L (w.length - 1)) (L : ℤ)
            (tapeBits L (w.length - 1)) (L : ℤ) (st0 + 1 + L)).indexAddr]?)
          (tapeBits L (w.length - 1) (L : ℤ))
          (fun j => if j = tTarget then tapeBits L (w.length - 1) (L : ℤ) else none) =
          { nextState := embed .eraseBack, indexWrite := none, indexDir := -1,
            workWrite := fun j => if j = tTarget then tapeBits L (w.length - 1) (L : ℤ) else none,
            workDir := fun j => if j = tTarget then -1 else 0 } := by
        simp only [findMaxAction, his]
      rw [hact]
      dsimp only [findMaxCfg]
      rw [hupd, findMax_workTapes_id,
        workPos_update_single tTarget (L : ℤ) 0 ((L : ℤ) - 1) (-1)
          (by simp only [SignType.coe_neg_one, sub_eq_add_neg])]
      simp only [SignType.coe_neg_one, sub_eq_add_neg]
  have hs3 : DetExRun M w 1
      (findMaxCfg embed tTarget .eraseBack (tapeBits 0 (w.length - 1)) (-1)
        (tapeBits L (w.length - 1)) (-1) (st0 + 1 + L + 1 + L))
      (findMaxExitCfg qExit tTarget L w.length (6 * L + 4)) :=
    DetRun.single false M w (hfm.kind_embed _) fun b => by
      rw [findMax_next_eraseBack_none hfm _ _ _ _ _ _ _ (tapeBits_none (by omega)),
        tapeBits_zero, Function.update_eq_self]
      dsimp only [findMaxExitCfg]
      simp only [neg_add_cancel, ite_self]
      congr 1
      dsimp only [st0]
      omega
  exact (((hs1.trans (findMax_copyOut_loop hfm L (st0 + 1)) (hfm.kind_embed _)).trans
    hs2 (hfm.kind_embed _)).trans (findMax_eraseBack_loop hfm L (st0 + 1 + L + 1))
    (hfm.kind_embed _)).trans hs3 (hfm.kind_embed _)

/-- Combined `FindMax` prefix on inputs of length `≥ 2`: runs doubling, binary search, and
copy-and-erase in `6 * L + 4` steps (`L = Nat.size (w.length - 1)`). -/
theorem findMax_prefix {k : ℕ} {State : Type} {M : RandomAccessAltMachine k State}
    {b0 b10 b11 : Bool} {tTarget : Fin k} {embed : FindMaxSt → State} {qAcc qRej qExit : State}
    (hfm : FindMaxSpec M b0 b10 b11 tTarget embed qAcc qRej qExit)
    {w : List Bool} (hw : 2 ≤ w.length) :
    let L := Nat.size (w.length - 1)
    DetExRun M w (6 * L + 4) M.initCfg (findMaxExitCfg qExit tTarget L w.length (6 * L + 4)) := by
  rcases w with _ | ⟨bFirst, _ | ⟨bSecond, w''⟩⟩
  · simp only [List.length_nil] at hw
    omega
  · simp only [List.length_cons, List.length_nil] at hw
    omega
  · set w := bFirst :: bSecond :: w''
    set L := Nat.size (w.length - 1)
    have hL1 : 1 ≤ L := Nat.size_pos.mpr (by
      simp only [w, List.length_cons]
      omega)
    have hc := ((findMax_doubling hfm (bFirst := bFirst) (bSecond := bSecond)
      (w'' := w'')).trans (findMax_binsearch hfm hw) (hfm.kind_embed _)).trans
      (findMax_copy_and_erase hfm hw) (hfm.kind_embed _)
    rw [show 2 + 2 * (L - 1) + 3 + 2 * (L - 1) + (1 + L + 1 + L + 1) = 6 * L + 4 by omega] at hc
    exact hc

end SharedAltInfra

/-! ### `LH ⊆ BoundedAltLogTime` via compositional `NNF` compilation -/

section FOToMachine

/-- Terms in `language (wordLanguage Bool)` with `m` bound variables and no free variables. -/
private inductive NNFTerm (m : ℕ) where
  | var (i : Fin m)
  | zero
  | one
  | max

private def NNFTerm.ofTerm {m : ℕ} :
    (language (wordLanguage Bool)).Term (Empty ⊕ Fin m) → NNFTerm m
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => .var i
  | .func (.inl f) _ => Empty.elim f
  | .func (.inr .zero) _ => .zero
  | .func (.inr .one) _ => .one
  | .func (.inr .max) _ => .max

private def NNFTerm.eval {n m : ℕ} (env : Fin m → Fin n) : NNFTerm m → ℕ
  | .var i => (env i).val
  | .zero => 0
  | .one => 1
  | .max => n - 1

private theorem NNFTerm.eval_lt {n m : ℕ} (hn : 2 ≤ n) (env : Fin m → Fin n) (t : NNFTerm m) :
    t.eval env < n := by
  cases t with
  | var i => exact (env i).isLt
  | zero => simp only [NNFTerm.eval]; omega
  | one => simp only [NNFTerm.eval]; omega
  | max => simp only [NNFTerm.eval]; omega

private theorem NNFTerm.eval_ofTerm {w : List Bool} (hw : 2 ≤ w.length) {m : ℕ}
    (t : (language (wordLanguage Bool)).Term (Empty ⊕ Fin m)) (v : Fin m → Fin w.length) :
    (NNFTerm.ofTerm t).eval v =
      (@Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t).val := by
  cases t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · rfl
  | func f ts =>
    rcases f with f | f
    · exact f.elim
    · cases f <;> rfl

/-- Atomic formulas over `language (wordLanguage Bool)` with `m` bound variables. -/
private inductive NNFAtom (m : ℕ) where
  | falsum
  | eq (t₁ t₂ : NNFTerm m)
  | lt (t₁ t₂ : NNFTerm m)
  | le (t₁ t₂ : NNFTerm m)
  | bit (t₁ t₂ : NNFTerm m)
  | letter (b : Bool) (t : NNFTerm m)

private def NNFAtom.eval (w : List Bool) (hw : 2 ≤ w.length) {m : ℕ}
    (env : Fin m → Fin w.length) : NNFAtom m → Bool
  | .falsum => false
  | .eq t₁ t₂ => decide (t₁.eval env = t₂.eval env)
  | .lt t₁ t₂ => decide (t₁.eval env < t₂.eval env)
  | .le t₁ t₂ => decide (t₁.eval env ≤ t₂.eval env)
  | .bit t₁ t₂ => (t₁.eval env).testBit (t₂.eval env)
  | .letter b t => decide (w[t.eval env]'(t.eval_lt hw env) = b)

/-- Negation-normal-form AST for `FO(≤, BIT)` formulas over binary words. -/
private inductive NNF : ℕ → Type where
  | lit {m : ℕ} (pos : Bool) (a : NNFAtom m) : NNF m
  | and {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | or {m : ℕ} (ψ₁ ψ₂ : NNF m) : NNF m
  | ex {m : ℕ} (ψ : NNF (m + 1)) : NNF m
  | all {m : ℕ} (ψ : NNF (m + 1)) : NNF m

private def NNF.maxVars : {m : ℕ} → NNF m → ℕ
  | m, .lit _ _ => m
  | _, .and ψ₁ ψ₂ => max ψ₁.maxVars ψ₂.maxVars
  | _, .or ψ₁ ψ₂ => max ψ₁.maxVars ψ₂.maxVars
  | _, .ex ψ => ψ.maxVars
  | _, .all ψ => ψ.maxVars

private theorem NNF.le_maxVars : {m : ℕ} → (ψ : NNF m) → m ≤ ψ.maxVars
  | _, .lit _ _ => le_rfl
  | _, .and ψ₁ _ => le_trans ψ₁.le_maxVars (le_max_left _ _)
  | _, .or ψ₁ _ => le_trans ψ₁.le_maxVars (le_max_left _ _)
  | _, .ex ψ => Nat.le_of_succ_le ψ.le_maxVars
  | _, .all ψ => Nat.le_of_succ_le ψ.le_maxVars

private def NNF.ofBoundedFormula :
    {m : ℕ} → Bool → (language (wordLanguage Bool)).BoundedFormula Empty m → NNF m
  | _, pos, .falsum => .lit pos .falsum
  | _, pos, .equal t₁ t₂ => .lit pos (.eq (.ofTerm t₁) (.ofTerm t₂))
  | _, pos, .rel (.inl .lt) ts => .lit pos (.lt (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inl (.letter b)) ts => .lit pos (.letter b (.ofTerm (ts 0)))
  | _, pos, .rel (.inr .le) ts => .lit pos (.le (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, pos, .rel (.inr .bit) ts => .lit pos (.bit (.ofTerm (ts 0)) (.ofTerm (ts 1)))
  | _, true, .imp φ₁ φ₂ => .or (ofBoundedFormula false φ₁) (ofBoundedFormula true φ₂)
  | _, false, .imp φ₁ φ₂ => .and (ofBoundedFormula true φ₁) (ofBoundedFormula false φ₂)
  | _, true, .all ψ => .all (ofBoundedFormula true ψ)
  | _, false, .all ψ => .ex (ofBoundedFormula false ψ)

private def NNF.eval (w : List Bool) (hw : 2 ≤ w.length) :
    {m : ℕ} → NNF m → (Fin m → Fin w.length) → Prop
  | _, .lit pos a, env => (a.eval w hw env == pos) = true
  | _, .and ψ₁ ψ₂, env => ψ₁.eval w hw env ∧ ψ₂.eval w hw env
  | _, .or ψ₁ ψ₂, env => ψ₁.eval w hw env ∨ ψ₂.eval w hw env
  | _, .ex ψ, env => ∃ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)
  | _, .all ψ, env => ∀ j : Fin w.length, ψ.eval w hw (Fin.snoc env j)

private theorem beq_bool_iff {b pos : Bool} {P : Prop} (h : b = true ↔ P) :
    (b == pos) = true ↔ if pos then P else ¬ P := by
  cases pos <;> cases b <;> simp_all

private theorem beq_decide_iff {P Q : Prop} [Decidable P] {pos : Bool} (h : P ↔ Q) :
    (decide P == pos) = true ↔ if pos then Q else ¬ Q :=
  beq_bool_iff (decide_eq_true_iff.trans h)

private theorem NNF.eval_ofBoundedFormula {w : List Bool} (hw : 2 ≤ w.length) :
    ∀ {m : ℕ} (pos : Bool)
      (φ : (language (wordLanguage Bool)).BoundedFormula Empty m)
      (v : Fin m → Fin w.length),
      (NNF.ofBoundedFormula pos φ).eval w hw v ↔
        if pos then @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v
        else ¬ @BoundedFormula.Realize _ (ofWord w hw) _ _ _ φ Empty.elim v
  | _, pos, .falsum, _ =>
    beq_bool_iff (by simp only [NNFAtom.eval, Bool.false_eq_true, BoundedFormula.Realize])
  | _, pos, .equal t₁ t₂, v =>
    beq_decide_iff (by
      change (NNFTerm.ofTerm t₁).eval v = (NNFTerm.ofTerm t₂).eval v ↔
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t₁ =
          @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) t₂
      rw [← Fin.val_inj, NNFTerm.eval_ofTerm hw t₁ v, NNFTerm.eval_ofTerm hw t₂ v])
  | _, pos, .rel (Sum.inl .lt) ts, v =>
    beq_decide_iff (by
      let xs : Fin 2 → Fin w.length := fun i =>
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
      have hlt : @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inl .lt) ts) Empty.elim v ↔
          xs 0 < xs 1 := wordStructure.relMap_ltSymb w xs
      rw [hlt, Fin.lt_def, NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v])
  | _, pos, .rel (Sum.inl (.letter b)) ts, v =>
    beq_decide_iff (by
      let xs : Fin 1 → Fin w.length := fun i =>
        @Term.realize _ (ofWord w hw) _ _ (Sum.elim Empty.elim v) (ts i)
      have hrel : @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inl (.letter b)) ts)
          Empty.elim v ↔ w[(xs 0).val]'(xs 0).isLt = b :=
        wordStructure.relMap_letterSymb w b xs
      have hget : w[(NNFTerm.ofTerm (ts 0)).eval v]'((NNFTerm.ofTerm (ts 0)).eval_lt hw v) =
          w[(xs 0).val]'(xs 0).isLt := by
        congr 1
        exact NNFTerm.eval_ofTerm hw (ts 0) v
      exact (hrel.trans (by rw [hget])).symm)
  | _, pos, .rel (Sum.inr .le) ts, v =>
    beq_decide_iff (show (NNFTerm.ofTerm (ts 0)).eval v ≤ (NNFTerm.ofTerm (ts 1)).eval v ↔
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inr .le) ts) Empty.elim v by
      rw [NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v]
      exact Fin.le_def.symm)
  | _, pos, .rel (Sum.inr .bit) ts, v =>
    beq_bool_iff (show ((NNFTerm.ofTerm (ts 0)).eval v).testBit
          ((NNFTerm.ofTerm (ts 1)).eval v) = true ↔
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _
          (BoundedFormula.rel (L := language (wordLanguage Bool)) (Sum.inr .bit) ts) Empty.elim v by
      rw [NNFTerm.eval_ofTerm hw (ts 0) v, NNFTerm.eval_ofTerm hw (ts 1) v]
      rfl)
  | _, true, .imp φ₁ φ₂, v => by
    have h1 := NNF.eval_ofBoundedFormula hw false φ₁ v
    have h2 := NNF.eval_ofBoundedFormula hw true φ₂ v
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [NNF.ofBoundedFormula, NNF.eval, ↓reduceIte, h1, h2]
    exact imp_iff_not_or.symm
  | _, false, .imp φ₁ φ₂, v => by
    have h1 := NNF.eval_ofBoundedFormula hw true φ₁ v
    have h2 := NNF.eval_ofBoundedFormula hw false φ₂ v
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    simp only [NNF.ofBoundedFormula, NNF.eval, Bool.false_eq_true, ↓reduceIte, h1, h2]
    exact not_imp.symm
  | _, true, .all ψ, v => by
    change (∀ j : Fin w.length, (NNF.ofBoundedFormula true ψ).eval w hw (Fin.snoc v j)) ↔
      ∀ j : Fin w.length, @BoundedFormula.Realize _ (ofWord w hw) _ _ _ ψ Empty.elim (Fin.snoc v j)
    refine forall_congr' fun j => ?_
    have ih := NNF.eval_ofBoundedFormula hw true ψ (Fin.snoc v j)
    simp only [↓reduceIte] at ih
    exact ih
  | _, false, .all ψ, v => by
    change (∃ j : Fin w.length, (NNF.ofBoundedFormula false ψ).eval w hw (Fin.snoc v j)) ↔
      ¬ ∀ j : Fin w.length,
        @BoundedFormula.Realize _ (ofWord w hw) _ _ _ ψ Empty.elim (Fin.snoc v j)
    rw [not_forall]
    refine exists_congr fun j => ?_
    have ih := NNF.eval_ofBoundedFormula hw false ψ (Fin.snoc v j)
    simp only [Bool.false_eq_true, ↓reduceIte] at ih
    exact ih

/-! #### Amortized binary decrement -/

/-- Trailing zero count of a positive natural number (0 for 0). -/
private def tz : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + tz ((n + 1) / 2) else 0

private theorem tz_testBit_lt {c j : ℕ} (hc : 0 < c) (hj : j < tz c) : c.testBit j = false := by
  induction c using Nat.strong_induction_on generalizing j with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      unfold tz at hj
      split_ifs at hj with heven
      · cases j with
        | zero =>
          simp only [Nat.testBit_zero, heven]; rfl
        | succ j =>
          rw [Nat.testBit_succ]
          exact ih ((c + 1) / 2) (by omega) (by omega) (by omega)
      · omega

private theorem tz_testBit_self {c : ℕ} (hc : 0 < c) : c.testBit (tz c) = true := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      unfold tz
      split_ifs with heven
      · rw [Nat.add_comm 1, Nat.testBit_succ]
        exact ih ((c + 1) / 2) (by omega) (by omega)
      · simp only [Nat.testBit_zero]
        have : (c + 1) % 2 = 1 := by omega
        simp only [this]; rfl

private theorem tz_lt_of_lt_two_pow {c L : ℕ} (hc : 0 < c) (hL : c < 2 ^ L) : tz c < L := by
  by_contra hge
  have hbit := tz_testBit_self hc
  have hge' : 2 ^ L ≤ 2 ^ tz c := Nat.pow_le_pow_right (by decide) (by omega)
  have hle := Nat.ge_two_pow_of_testBit hbit
  omega

private theorem two_pow_dvd_iff_le_tz {c r : ℕ} (hc : 0 < c) : 2 ^ r ∣ c ↔ r ≤ tz c := by
  induction c using Nat.strong_induction_on generalizing r with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      cases r with
      | zero => simp only [pow_zero, one_dvd, Nat.zero_le]
      | succ r =>
        unfold tz
        split_ifs with heven
        · have hdiv : 2 ^ (r + 1) ∣ c + 1 ↔ 2 ^ r ∣ (c + 1) / 2 := by
            rw [pow_succ', Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mod_eq_zero heven), Nat.mul_comm]
          rw [hdiv, ih ((c + 1) / 2) (by omega) (by omega)]
          omega
        · constructor
          · intro hdvd
            have h2 : 2 ∣ c + 1 := dvd_trans (by rw [pow_succ']; exact dvd_mul_right 2 _) hdvd
            omega
          · intro hle; omega

private theorem pred_testBit_eq {c j : ℕ} (hc : 0 < c) :
    (c - 1).testBit j =
      if j < tz c then true else if j = tz c then false else c.testBit j := by
  induction c using Nat.strong_induction_on generalizing j with
  | _ c ih =>
    cases c with
    | zero => omega
    | succ c =>
      have htz : tz (c + 1) = if (c + 1) % 2 = 0 then 1 + tz ((c + 1) / 2) else 0 := by rw [tz]
      by_cases heven : (c + 1) % 2 = 0
      · simp only [htz, heven, ↓reduceIte]
        cases j with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.testBit_zero]
          have h1 : c % 2 = 1 := by omega
          simp only [h1, show 0 < 1 + tz ((c + 1) / 2) by omega, ↓reduceIte]; rfl
        | succ j =>
          have hdiv : c / 2 = (c + 1) / 2 - 1 := by omega
          have h1 : j + 1 < 1 + tz ((c + 1) / 2) ↔ j < tz ((c + 1) / 2) := by omega
          have h2 : j + 1 = 1 + tz ((c + 1) / 2) ↔ j = tz ((c + 1) / 2) := by omega
          have hih := ih ((c + 1) / 2) (by omega) (j := j) (by omega)
          simp only [Nat.add_sub_cancel, Nat.testBit_succ, hdiv, h1, h2]
          exact hih
      · simp only [htz, heven, ↓reduceIte]
        cases j with
        | zero =>
          simp only [Nat.add_sub_cancel, Nat.testBit_zero, Nat.not_lt_zero, ↓reduceIte]
          have h0 : c % 2 = 0 := by omega
          simp only [h0]; rfl
        | succ j =>
          have hdiv : c / 2 = (c + 1) / 2 := by omega
          simp only [Nat.add_sub_cancel, Nat.testBit_succ, hdiv, Nat.not_lt_zero,
            Nat.succ_ne_zero, ↓reduceIte]

private theorem sum_div_two_pow_le (k L : ℕ) :
    ∑ r ∈ Finset.range L, k / 2 ^ (r + 1) ≤ k := by
  induction L generalizing k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_le]
  | succ L ih =>
    rw [Finset.sum_range_succ']
    simp only [zero_add, pow_one]
    have hshift (r : ℕ) : k / 2 ^ (r + 1 + 1) = (k / 2) / 2 ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    simp only [hshift]
    have := ih (k / 2)
    omega

/-- Amortized binary-decrement bound: decrementing any `v < 2 ^ L` up to `k ≤ v` times incurs
total trailing-zero scan length at most `k + L`. -/
private theorem sum_tz_le {v L k : ℕ} (hv : v < 2 ^ L) (hk : k ≤ v) :
    ∑ t ∈ Finset.range k, tz (v - t) ≤ k + L := by
  have htz_sum (t : ℕ) (ht : t < k) :
      tz (v - t) = ∑ r ∈ Finset.range L, if 2 ^ (r + 1) ∣ v - t then 1 else 0 := by
    have hpos : 0 < v - t := by omega
    have hltL : tz (v - t) < L := tz_lt_of_lt_two_pow hpos (lt_of_le_of_lt (Nat.sub_le _ _) hv)
    have heq : (Finset.range L).filter (fun r => 2 ^ (r + 1) ∣ v - t) =
        Finset.range (tz (v - t)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, two_pow_dvd_iff_le_tz hpos]
      omega
    rw [← Finset.sum_filter, heq, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  calc ∑ t ∈ Finset.range k, tz (v - t)
      = ∑ t ∈ Finset.range k, ∑ r ∈ Finset.range L, if 2 ^ (r + 1) ∣ v - t then 1 else 0 :=
        Finset.sum_congr rfl fun t ht => htz_sum t (Finset.mem_range.mp ht)
    _ = ∑ r ∈ Finset.range L, ∑ t ∈ Finset.range k, if 2 ^ (r + 1) ∣ v - t then 1 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range L, (k / 2 ^ (r + 1) + 1) := by
        refine Finset.sum_le_sum fun r _ => ?_
        set d := 2 ^ (r + 1)
        have hd : 0 < d := Nat.two_pow_pos _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        -- Map each `t ∈ range k` with `d ∣ v - t` injectively into `range (k / d + 1)` via `t / d`
        -- or bound via quotient image `(v - t) / d ∈ Icc ((v - k) / d + 1) (v / d)`.
        have hinj : Set.InjOn (fun t => (v - t) / d)
            ↑((Finset.range k).filter (fun t => d ∣ v - t)) := by
          intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at ht₁ ht₂
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' ht₁.2
          have h2 := Nat.mul_div_cancel' ht₂.2
          have : v - t₁ = v - t₂ := by rw [← h1, ← h2, heq]
          omega
        have hsub : ((Finset.range k).filter (fun t => d ∣ v - t)).image (fun t => (v - t) / d) ⊆
            Finset.Ioc ((v - k) / d) (v / d) := by
          intro q hq
          rw [Finset.mem_image] at hq
          obtain ⟨t, ht, rfl⟩ := hq
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_Ioc]
          refine ⟨?_, Nat.div_le_div_right (Nat.sub_le _ _)⟩
          have hmul : d * ((v - t) / d) = v - t := Nat.mul_div_cancel' ht.2
          have hlt : d * ((v - k) / d) < d * ((v - t) / d) := by
            have := Nat.mul_div_le (v - k) d
            omega
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hcard : ((Finset.range k).filter (fun t => d ∣ v - t)).card ≤
            (Finset.Ioc ((v - k) / d) (v / d)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub
        have hdiv_le : v / d - (v - k) / d ≤ k / d + 1 := by
          have h1 := Nat.div_add_mod (v - k) d
          have h2 := Nat.div_add_mod k d
          have h3 := Nat.div_add_mod v d
          have hm1 : (v - k) % d < d := Nat.mod_lt _ hd
          have hm2 : k % d < d := Nat.mod_lt _ hd
          have hm3 : v % d < d := Nat.mod_lt _ hd
          have hv_eq : (v - k) + k = v := Nat.sub_add_cancel hk
          have hmul : d * (v / d) < d * ((v - k) / d + k / d + 2) := by
            have heq : d * (v / d) + v % d =
                d * ((v - k) / d) + (v - k) % d + (d * (k / d) + k % d) := by
              rw [h1, h2, h3, hv_eq]
            rw [Nat.mul_add, Nat.mul_add]
            omega
          have hle : v / d < (v - k) / d + k / d + 2 := Nat.lt_of_mul_lt_mul_left hmul
          exact Nat.sub_le_of_le_add (by
            have hle' : v / d ≤ (v - k) / d + k / d + 1 := Nat.le_of_lt_succ hle
            linarith)
        rw [Nat.card_Ioc] at hcard
        omega
    _ = (∑ r ∈ Finset.range L, k / 2 ^ (r + 1)) + L := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ k + L := Nat.add_le_add_right (sum_div_two_pow_le k L) L

/-! #### Compositional `RandomAccessAltMachine` compiler for `NNF` -/

/-- Standard machine-state tape invariant before entering an `NNF m` sub-machine. -/
private def ValidEnvCfg {State : Type} (K m L n : ℕ) (env : Fin m → Fin n)
    (cfg : RandomAccessAltCfg (K + 2) State) : Prop :=
  cfg.indexPos = 0 ∧
  (∀ z, cfg.indexTape z = none) ∧
  cfg.workTapePos ⟨0, by omega⟩ = 0 ∧
  (∀ z, cfg.workTapes ⟨0, by omega⟩ z = tapeBits L (n - 1) z) ∧
  (∀ r : Fin m, ∃ hr : r.val + 1 < K + 2,
    cfg.workTapePos ⟨r.val + 1, hr⟩ = 0 ∧
    ∀ z, cfg.workTapes ⟨r.val + 1, hr⟩ z = tapeBits L (env r).val z) ∧
  (∀ j : Fin (K + 2), m + 1 ≤ j.val →
    cfg.workTapePos j = 0 ∧ ∀ z, cfg.workTapes j z = none)

private theorem validEnvCfg_workTapePos_zero {State : Type} {K m L n : ℕ}
    {env : Fin m → Fin n} {cfg : RandomAccessAltCfg (K + 2) State}
    (hvalid : ValidEnvCfg K m L n env cfg) (j : Fin (K + 2)) : cfg.workTapePos j = 0 := by
  obtain ⟨_, _, ht0p, _, hvr, hrest⟩ := hvalid
  by_cases hj0 : j.val = 0
  · exact (Fin.ext hj0 : j = ⟨0, by omega⟩) ▸ ht0p
  · by_cases hjm : j.val ≤ m
    · obtain ⟨hr, hp, _⟩ := hvr ⟨j.val - 1, by omega⟩
      exact (Fin.ext (by dsimp only; omega) : j = ⟨(j.val - 1) + 1, hr⟩) ▸ hp
    · exact (hrest j (by omega)).1

/-- Correctness, halting, and alternation specification for a compiled `NNF m` machine. -/
private def CompiledNNFSpec {K m : ℕ} {State : Type} (M : RandomAccessAltMachine (K + 2) State)
    (cL c0 alt : ℕ) (ψ : NNF m) : Prop :=
  ∀ (w : List Bool) (hw : 2 ≤ w.length) (env : Fin m → Fin w.length)
      (cfg : RandomAccessAltCfg (K + 2) State),
      let L := Nat.size (w.length - 1)
      cfg.state = M.q₀ →
      ValidEnvCfg K m L w.length env cfg →
      (∀ coins : List Bool, coins.length = cL * L + c0 →
        M.IsHalted (M.stepCoins w coins cfg).state ∧ M.altCount w coins cfg ≤ alt) ∧
      (M.AcceptsWithin w (cL * L + c0) cfg ↔ ψ.eval w hw env)

/-- Bundled compiled `RandomAccessAltMachine` for an `NNF m` formula with linear `O(L)` time and
constant alternation bounds. -/
private structure CompiledNNF (K m : ℕ) (ψ : NNF m) where
  State : Type
  fin : Finite State
  M : RandomAccessAltMachine (K + 2) State
  cL : ℕ
  c0 : ℕ
  alt : ℕ
  spec : CompiledNNFSpec M cL c0 alt ψ

/-- Lift a configuration's state along an injective map `f : S₁ → S₂`. -/
private def mapCfgState {k : ℕ} {S₁ S₂ : Type} (f : S₁ → S₂) (cfg : RandomAccessAltCfg k S₁) :
    RandomAccessAltCfg k S₂ where
  state := f cfg.state
  indexTape := cfg.indexTape
  indexPos := cfg.indexPos
  workTapes := cfg.workTapes
  workTapePos := cfg.workTapePos
  steps := cfg.steps

/-- Simulation helper: if `M₂` embeds `M₁` along `f` (preserving kind and transitions on the
image of `f`), then `stepCoins`, `altCount`, and `AcceptsWithin` transfer verbatim. -/
private theorem embed_machine_sim {k : ℕ} {S₁ S₂ : Type}
    (M₁ : RandomAccessAltMachine k S₁) (M₂ : RandomAccessAltMachine k S₂)
    (f : S₁ → S₂)
    (hkind : ∀ q, M₂.kind (f q) = M₁.kind q)
    (htr : ∀ q ib is ws b,
      M₂.tr (f q) ib is ws b =
        let a := M₁.tr q ib is ws b
        { nextState := f a.nextState
          indexWrite := a.indexWrite
          indexDir := a.indexDir
          workWrite := a.workWrite
          workDir := a.workDir })
    (input : List Bool) :
    (∀ b cfg, M₂.next input b (mapCfgState f cfg) = mapCfgState f (M₁.next input b cfg)) ∧
    (∀ coins cfg, M₂.stepCoins input coins (mapCfgState f cfg) =
        mapCfgState f (M₁.stepCoins input coins cfg)) ∧
    (∀ coins cfg, M₂.altCount input coins (mapCfgState f cfg) = M₁.altCount input coins cfg) ∧
    (∀ t cfg, M₂.AcceptsWithin input t (mapCfgState f cfg) ↔ M₁.AcceptsWithin input t cfg) := by
  have hnext (b : Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.next input b (mapCfgState f cfg) = mapCfgState f (M₁.next input b cfg) := by
    unfold RandomAccessAltMachine.next
    simp only [mapCfgState, hkind]
    cases M₁.kind cfg.state with
    | accept | reject => rfl
    | existential | universal =>
      have hi : (mapCfgState f cfg).indexAddr = cfg.indexAddr := rfl
      simp only [RandomAccessAltCfg.indexAddr] at hi ⊢
      rw [htr]
  have hstep (coins : List Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.stepCoins input coins (mapCfgState f cfg) =
        mapCfgState f (M₁.stepCoins input coins cfg) := by
    induction coins generalizing cfg with
    | nil => rfl
    | cons b bs ih =>
      simp only [RandomAccessAltMachine.stepCoins, hnext, ih]
  have halt (coins : List Bool) (cfg : RandomAccessAltCfg k S₁) :
      M₂.altCount input coins (mapCfgState f cfg) = M₁.altCount input coins cfg := by
    induction coins generalizing cfg with
    | nil => rfl
    | cons b bs ih =>
      simp only [RandomAccessAltMachine.altCount, hnext, ih, RandomAccessAltMachine.altStep]
      dsimp only [mapCfgState]
      rw [hkind, hkind]
  have hacc (t : ℕ) (cfg : RandomAccessAltCfg k S₁) :
      M₂.AcceptsWithin input t (mapCfgState f cfg) ↔ M₁.AcceptsWithin input t cfg := by
    induction t generalizing cfg with
    | zero => simp only [RandomAccessAltMachine.AcceptsWithin, mapCfgState, hkind]
    | succ t ih =>
      simp only [RandomAccessAltMachine.AcceptsWithin, mapCfgState, hkind]
      cases M₁.kind cfg.state with
      | accept | reject => exact Iff.rfl
      | existential => exact exists_congr fun b => by rw [← mapCfgState, hnext, ih]
      | universal => exact forall_congr' fun b => by rw [← mapCfgState, hnext, ih]
  exact ⟨hnext, hstep, halt, hacc⟩

/-- Read bit `i` of term `t : NNFTerm m` from `atZero : Bool` and the current work tape symbols. -/
private def readTermBit {K m : ℕ} (atZero : Bool) (ws : Fin (K + 2) → Option Bool) :
    NNFTerm m → Bool
  | .zero => false
  | .one => atZero
  | .max => (ws ⟨0, by omega⟩).getD false
  | .var r => if h : r.val + 1 < K + 2 then (ws ⟨r.val + 1, h⟩).getD false else false

private theorem readTermBit_eq {K m L n : ℕ} (_hn : 2 ≤ n) (env : Fin m → Fin n)
    (ws : Fin (K + 2) → Option Bool) {i : ℕ} (hi : i < L)
    (hw0 : ws ⟨0, by omega⟩ = tapeBits L (n - 1) i)
    (hwr : ∀ r : Fin m, ∃ hr : r.val + 1 < K + 2, ws ⟨r.val + 1, hr⟩ = tapeBits L (env r).val i)
    (t : NNFTerm m) :
    readTermBit (decide (i = 0)) ws t = (t.eval env).testBit i := by
  cases t with
  | zero => simp only [readTermBit, NNFTerm.eval, Nat.zero_testBit]
  | one =>
    cases i with
    | zero => simp only [readTermBit, NNFTerm.eval, decide_true]; rfl
    | succ i =>
      simp only [readTermBit, NNFTerm.eval, Nat.succ_ne_zero, decide_false, Nat.testBit_succ,
        Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
  | max =>
    simp only [readTermBit, NNFTerm.eval, hw0, tapeBits_at hi, Option.getD_some]
  | var r =>
    obtain ⟨hr, hws⟩ := hwr r
    simp only [readTermBit, hr, ↓reduceDIte, hws, tapeBits_at hi, Option.getD_some, NNFTerm.eval]

/-- No-op action transitioning to `q'`, keeping all tape heads stationary and preserving symbols. -/
private def stayAction {k : ℕ} {State : Type} (q' : State)
    (is : Option Bool) (ws : Fin k → Option Bool) : RandomAccessAltAction k State where
  nextState := q'
  indexWrite := is
  indexDir := 0
  workWrite := ws
  workDir := fun _ => 0

private theorem stayAction_next {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (input : List Bool) (b : Bool) (cfg : RandomAccessAltCfg k State) (q' : State)
    (hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal)
    (htr : M.tr cfg.state (input[cfg.indexAddr]?) (cfg.indexTape cfg.indexPos)
      (fun i => cfg.workTapes i (cfg.workTapePos i)) b =
      stayAction q' (cfg.indexTape cfg.indexPos) (fun i => cfg.workTapes i (cfg.workTapePos i))) :
    M.next input b cfg =
      { cfg with state := q', steps := cfg.steps + 1 } := by
  unfold RandomAccessAltMachine.next
  rcases hlive with h | h <;> simp only [h, htr, stayAction, SignType.coe_zero, add_zero,
    Function.update_eq_self]

private theorem altStep_le_one {k : ℕ} {State : Type} (M : RandomAccessAltMachine k State)
    (q₁ q₂ : State) : M.altStep q₁ q₂ ≤ 1 := by
  unfold RandomAccessAltMachine.altStep
  cases M.kind q₁ <;> cases M.kind q₂ <;> decide

private theorem workPos_update_const {k : ℕ} (t : Fin k) (q r : ℤ) (d : SignType)
    (h : q + (d : ℤ) = r) :
    (fun j : Fin k => q + ((if j = t then d else 0 : SignType) : ℤ)) =
      fun j => if j = t then r else q := by
  funext j
  split_ifs <;> simp only [h, SignType.coe_zero, add_zero]

private theorem halted_detPrefix_spec {k : ℕ} {State : Type}
    (M : RandomAccessAltMachine k State) (input : List Bool) {n Ttot alt : ℕ}
    {cfg cfgEnd : RandomAccessAltCfg k State} (res : Bool) (hT : n ≤ Ttot)
    (hrun : DetExRun M input n cfg cfgEnd)
    (hkind : M.kind cfgEnd.state = if res then .accept else .reject) :
    (∀ coins : List Bool, coins.length = Ttot →
      M.IsHalted (M.stepCoins input coins cfg).state ∧ M.altCount input coins cfg ≤ alt) ∧
    (M.AcceptsWithin input Ttot cfg ↔ res = true) := by
  have hhalt : M.IsHalted cfgEnd.state := by
    cases res <;> simp only [RandomAccessAltMachine.IsHalted, hkind, Bool.false_eq_true, ↓reduceIte,
      true_or, or_true]
  have hk : M.kind cfgEnd.state = .accept ↔ res = true := by
    cases res <;> simp only [hkind, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
  have hf := hrun.finish_halt hT hhalt hk
  exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, (hf.1 coins hc).2.trans (Nat.zero_le _)⟩, hf.2⟩

/-- Compile binary connective (`isUniv = true` for `and`, `false` for `or`). -/
private abbrev binMachine {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    RandomAccessAltMachine (K + 2) (Unit ⊕ (C₁.State ⊕ C₂.State)) :=
  { q₀ := .inl ()
    kind := fun
      | .inl () => if isUniv then .universal else .existential
      | .inr (.inl q) => C₁.M.kind q
      | .inr (.inr q) => C₂.M.kind q
    tr := fun q ib is ws b => match q with
      | .inl () => stayAction (if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀)) is ws
      | .inr (.inl q₁) =>
        let a := C₁.M.tr q₁ ib is ws b
        { nextState := .inr (.inl a.nextState), indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir }
      | .inr (.inr q₂) =>
        let a := C₂.M.tr q₂ ib is ws b
        { nextState := .inr (.inr a.nextState), indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

private theorem binMachine_branch_spec {K m : ℕ} {ψ' : NNF m} {S : Type}
    (M : RandomAccessAltMachine (K + 2) S) (C' : CompiledNNF K m ψ') (f : C'.State → S)
    (hkind : ∀ q, M.kind (f q) = C'.M.kind q)
    (htr : ∀ q ib is ws b, M.tr (f q) ib is ws b =
      let a := C'.M.tr q ib is ws b
      { nextState := f a.nextState, indexWrite := a.indexWrite, indexDir := a.indexDir,
        workWrite := a.workWrite, workDir := a.workDir })
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) S} {c' : RandomAccessAltCfg (K + 2) C'.State}
    (hst' : c'.state = C'.M.q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env c')
    {Ttot altMax : ℕ} (ht : C'.cL * Nat.size (w.length - 1) + C'.c0 ≤ Ttot)
    (halt_le : C'.alt ≤ altMax) :
    (∀ bs : List Bool, bs.length = Ttot →
      M.IsHalted (M.stepCoins w bs (mapCfgState f c')).state ∧
      M.altStep cfg.state (mapCfgState f c').state + M.altCount w bs (mapCfgState f c') ≤
        altMax + 1) ∧
    (M.AcceptsWithin w Ttot (mapCfgState f c') ↔ ψ'.eval w hw env) := by
  have hem := embed_machine_sim C'.M M f hkind htr w
  obtain ⟨hruns, hacc⟩ := C'.spec w hw env c' hst' hvalid
  refine ⟨fun bs hbs => ?_, ?_⟩
  · rw [hem.2.1 bs c', hem.2.2.1 bs c']
    obtain ⟨hh, ha⟩ := stepCoins_altCount_extend C'.M w ht hruns bs hbs
    have h1 := altStep_le_one M cfg.state (mapCfgState f c').state
    exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState, hkind] using hh, by omega⟩
  · rw [hem.2.2.2, ← hacc]
    exact ⟨acceptsWithin_of_halted_stepCoins C'.M w (fun bs hbs => (hruns bs hbs).1),
      acceptsWithin_mono C'.M w ht⟩

private theorem compileBin_spec {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNFSpec (binMachine isUniv C₁ C₂) (max C₁.cL C₂.cL) (max C₁.c0 C₂.c0 + 1)
      (max C₁.alt C₂.alt + 1) (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) := by
  intro w hw env cfg L hst hvalid
  set M := binMachine isUniv C₁ C₂
  have hlive : M.kind cfg.state = .existential ∨ M.kind cfg.state = .universal := by
    rw [hst]
    cases isUniv with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  set cfg1 : RandomAccessAltCfg (K + 2) C₁.State :=
    { state := C₁.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
      workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps + 1 }
  set cfg2 : RandomAccessAltCfg (K + 2) C₂.State :=
    { state := C₂.M.q₀, indexTape := cfg.indexTape, indexPos := cfg.indexPos,
      workTapes := cfg.workTapes, workTapePos := cfg.workTapePos, steps := cfg.steps + 1 }
  have hnext_b (b : Bool) : M.next w b cfg =
      if b then mapCfgState (fun q => .inr (.inr q)) cfg2
      else mapCfgState (fun q => .inr (.inl q)) cfg1 := by
    have hn := stayAction_next M w b cfg
      (if b then .inr (.inr C₂.M.q₀) else .inr (.inl C₁.M.q₀)) hlive (by rw [hst])
    rw [hn]
    cases b <;> rfl
  have ht1 : C₁.cL * L + C₁.c0 ≤ max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 :=
    Nat.add_le_add (Nat.mul_le_mul_right L (le_max_left _ _)) (le_max_left _ _)
  have ht2 : C₂.cL * L + C₂.c0 ≤ max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 :=
    Nat.add_le_add (Nat.mul_le_mul_right L (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨hbr1, hacc1'⟩ := binMachine_branch_spec M C₁ (fun q => .inr (.inl q))
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) hw (cfg := cfg) (c' := cfg1) rfl hvalid ht1
    (le_max_left _ _)
  obtain ⟨hbr2, hacc2'⟩ := binMachine_branch_spec M C₂ (fun q => .inr (.inr q))
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) hw (cfg := cfg) (c' := cfg2) rfl hvalid ht2
    (le_max_right _ _)
  constructor
  · intro coins hlen
    cases coins with
    | nil =>
      simp only [List.length_nil] at hlen
      omega
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hbs : bs.length = max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0 := by omega
      simp only [RandomAccessAltMachine.stepCoins, RandomAccessAltMachine.altCount, hnext_b]
      cases b with
      | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hbr1 bs hbs
      | true => simpa only [↓reduceIte] using hbr2 bs hbs
  · have hsum : max C₁.cL C₂.cL * L + (max C₁.c0 C₂.c0 + 1) =
        (max C₁.cL C₂.cL * L + max C₁.c0 C₂.c0) + 1 := by omega
    change M.AcceptsWithin w (max C₁.cL C₂.cL * L + (max C₁.c0 C₂.c0 + 1)) cfg ↔ _
    rw [hsum, RandomAccessAltMachine.AcceptsWithin, hst]
    have hkind0 : M.kind (.inl ()) = (if isUniv then .universal else .existential) := rfl
    rw [hkind0]
    cases isUniv with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
      exact ⟨fun ⟨b, hb⟩ => by
          rw [hnext_b b] at hb
          cases b with
          | false => exact Or.inl (hacc1'.mp hb)
          | true => exact Or.inr (hacc2'.mp hb),
        fun h => h.elim (fun h1 => ⟨false, by rw [hnext_b false]; exact hacc1'.mpr h1⟩)
          (fun h2 => ⟨true, by rw [hnext_b true]; exact hacc2'.mpr h2⟩)⟩
    | true =>
      simp only [↓reduceIte, NNF.eval]
      refine ⟨fun hall => ⟨hacc1'.mp ?_, hacc2'.mp ?_⟩, fun h b => ?_⟩
      · simpa only [hnext_b false, Bool.false_eq_true, ↓reduceIte] using hall false
      · simpa only [hnext_b true, ↓reduceIte] using hall true
      · rw [hnext_b b]
        cases b with
        | false => exact hacc1'.mpr h.1
        | true => exact hacc2'.mpr h.2

private def compileBin {K m : ℕ} {ψ₁ ψ₂ : NNF m} (isUniv : Bool)
    (C₁ : CompiledNNF K m ψ₁) (C₂ : CompiledNNF K m ψ₂) :
    CompiledNNF K m (if isUniv then .and ψ₁ ψ₂ else .or ψ₁ ψ₂) where
  State := Unit ⊕ (C₁.State ⊕ C₂.State)
  fin := letI := C₁.fin; letI := C₂.fin; inferInstance
  M := binMachine isUniv C₁ C₂
  cL := max C₁.cL C₂.cL
  c0 := max C₁.c0 C₂.c0 + 1
  alt := max C₁.alt C₂.alt + 1
  spec := compileBin_spec isUniv C₁ C₂

/-- States for the quantifier-guessing wrapper (`∃` or `∀`). -/
private inductive QuantState where
  | guess (cmp : Ordering)
  | rewind
  | acc
  | rej
  deriving DecidableEq

private instance : Finite QuantState :=
  Finite.of_equiv (Option Ordering ⊕ Bool)
    { toFun
        | .inl (some c) => .guess c
        | .inl none => .rewind
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .guess c => .inl (some c)
        | .rewind => .inl none
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro ((c | _) | (_ | _)) <;> rfl
      right_inv := by rintro (c | _ | _ | _) <;> rfl }

/-- Compile a quantifier (`isUniv = true` for `all`, `false` for `ex`) by guessing an `L`-bit value
on work tape `m + 1`, checking `≤ n - 1` against work tape `0`, rewinding, and entering `C`. -/
private abbrev quantMachine {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) (t0 tm : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) (QuantState ⊕ C.State) :=
  { q₀ := .inl (.guess .eq)
    kind
      | .inl (.guess _) | .inl .rewind => if isUniv then .universal else .existential
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inr q => C.M.kind q
    tr q ib is ws b := match q with
      | .inl (.guess cmp) =>
        match ws t0 with
        | some mb =>
          { nextState := .inl (.guess (updateCmp cmp b mb))
            indexWrite := is
            indexDir := 0
            workWrite := Function.update ws tm (some b)
            workDir := fun j => if j = t0 ∨ j = tm then 1 else 0 }
        | none =>
          if cmp = .gt then
            stayAction (if isUniv then .inl .acc else .inl .rej) is ws
          else
            { nextState := .inl .rewind
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = t0 ∨ j = tm then -1 else 0 }
      | .inl .rewind =>
        match ws t0 with
        | some _ =>
          { nextState := .inl .rewind
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun j => if j = t0 ∨ j = tm then -1 else 0 }
        | none =>
          { nextState := .inr C.M.q₀
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun j => if j = t0 ∨ j = tm then 1 else 0 }
      | .inl .acc => stayAction (.inl .acc) is ws
      | .inl .rej => stayAction (.inl .rej) is ws
      | .inr q' =>
        let a := C.M.tr q' ib is ws b
        { nextState := .inr a.nextState, indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

private def quantGuessCfg {K : ℕ} {S : Type} (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ S))
    (t0 tm : Fin (K + 2)) (i val : ℕ) (cmp : Ordering) (st : ℕ) :
    RandomAccessAltCfg (K + 2) (QuantState ⊕ S) :=
  { state := .inl (.guess cmp), indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits i val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then (i : ℤ) else cfg.workTapePos j, steps := st }

private def quantRewindCfg {K : ℕ} {S : Type} (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ S))
    (t0 tm : Fin (K + 2)) (L val : ℕ) (p : ℤ) (st : ℕ) :
    RandomAccessAltCfg (K + 2) (QuantState ⊕ S) :=
  { state := .inl .rewind, indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits L val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then p else cfg.workTapePos j, steps := st }

private def quantExitCfg {K m : ℕ} {ψ : NNF (m + 1)} (C : CompiledNNF K (m + 1) ψ)
    (cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State))
    (t0 tm : Fin (K + 2)) (L val st : ℕ) : RandomAccessAltCfg (K + 2) C.State :=
  { state := C.M.q₀, indexTape := cfg.indexTape, indexPos := 0
    workTapes := fun j => if j = tm then tapeBits L val else cfg.workTapes j
    workTapePos := fun j => if j = t0 ∨ j = tm then 0 else cfg.workTapePos j, steps := st }

private theorem compileQuant_guess_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (i : ℕ) (hi : i < Nat.size (w.length - 1)) (val : ℕ) (hval_lt : val < 2 ^ i) (b : Bool)
    (st : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm i val (foldCmp val (w.length - 1) i) st) =
      quantGuessCfg cfg ⟨0, by omega⟩ tm (i + 1) (val + b.toNat * 2 ^ i)
        (foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1)) (st + 1) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := quantMachine isUniv C t0 tm
  have hval_bit_self : (val + b.toNat * 2 ^ i).testBit i = b := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i),
      Nat.div_eq_of_lt hval_lt, zero_add]
    cases b <;> decide
  have hmod : (val + b.toNat * 2 ^ i) % 2 ^ i = val % 2 ^ i := by
    rw [Nat.mul_comm, Nat.add_mul_mod_self_left]
  have hnext_fold : foldCmp (val + b.toNat * 2 ^ i) (w.length - 1) (i + 1) =
      updateCmp (foldCmp val (w.length - 1) i) b ((w.length - 1).testBit i) := by
    rw [foldCmp, foldCmp_eq_compare, foldCmp_eq_compare, hmod, ← foldCmp_eq_compare, hval_bit_self]
  rw [hnext_fold]; unfold RandomAccessAltMachine.next
  have hwt0 : (quantGuessCfg cfg t0 tm i val (foldCmp val (w.length - 1) i) st).workTapes t0
      ((quantGuessCfg cfg t0 tm i val (foldCmp val (w.length - 1) i) st).workTapePos t0) =
      some ((w.length - 1).testBit i) := by
    have ht0z : cfg.workTapes t0 (i : ℤ) = tapeBits (Nat.size (w.length - 1)) (w.length - 1) i :=
      hvalid.2.2.2.1 i
    simp only [quantGuessCfg, ht0_ne_tm, ↓reduceIte, true_or, ht0z, tapeBits_at hi]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantGuessCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
    congr 1
    · funext j
      by_cases hjm : j = tm
      · subst hjm; simp only [Function.update_self, or_true, ↓reduceIte]
        have hb' : some b = some ((val + b.toNat * 2 ^ i).testBit i) :=
          congrArg some hval_bit_self.symm
        rw [hb', tapeBits_eq_of_mod_eq hmod.symm, tapeBits_update_bit]
      · simp only [Function.update_of_ne hjm, hjm, ↓reduceIte, Function.update_eq_self]
    · funext j; split_ifs <;>
        simp only [SignType.coe_zero, SignType.coe_one, add_zero, Nat.cast_add, Nat.cast_one])

private theorem compileQuant_rewind_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val i : ℕ) (hi : i < Nat.size (w.length - 1)) (b : Bool) (st : ℕ) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (i : ℤ) st) =
      quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val ((i : ℤ) - 1) (st + 1) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  unfold RandomAccessAltMachine.next
  have hwt0 : (quantRewindCfg cfg t0 tm L val (i : ℤ) st).workTapes t0
      ((quantRewindCfg cfg t0 tm L val (i : ℤ) st).workTapePos t0) =
      some ((w.length - 1).testBit i) := by
    have ht0z : cfg.workTapes t0 (i : ℤ) = tapeBits L (w.length - 1) i := hvalid.2.2.2.1 i
    simp only [quantRewindCfg, ht0_ne_tm, ↓reduceIte, true_or, ht0z, tapeBits_at hi]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantRewindCfg, SignType.coe_zero, add_zero,
      Function.update_eq_self]
    congr 1; funext j; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg])

private theorem compileQuant_rewind_done {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val st : ℕ) (b : Bool) :
    (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (-1) st) =
      mapCfgState Sum.inr
        (quantExitCfg C cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val (st + 1)) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  unfold RandomAccessAltMachine.next
  have hwt0 : (quantRewindCfg cfg t0 tm L val (-1) st).workTapes t0
      ((quantRewindCfg cfg t0 tm L val (-1) st).workTapePos t0) = none := by
    have ht0z : cfg.workTapes t0 (-1 : ℤ) = tapeBits L (w.length - 1) (-1) := hvalid.2.2.2.1 (-1)
    simp only [quantRewindCfg, ht0_ne_tm, ↓reduceIte, true_or]
    rw [ht0z, tapeBits_none (by omega)]
  cases isUniv <;> (
    dsimp only [M]; rw [hwt0]
    simp only [Bool.false_eq_true, ↓reduceIte, quantRewindCfg, quantExitCfg, mapCfgState,
      SignType.coe_zero, add_zero, Function.update_eq_self]
    congr 1; funext j; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_one, add_zero, neg_add_cancel])

private theorem compileQuant_rewind_det {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    (val st : ℕ) :
    DetRun isUniv (quantMachine isUniv C ⟨0, by omega⟩ tm) w (Nat.size (w.length - 1) + 1)
      (quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val
        ((Nat.size (w.length - 1) : ℤ) - 1) st)
      (mapCfgState Sum.inr
        (quantExitCfg C cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) val
          (st + Nat.size (w.length - 1) + 1))) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  have hloop : DetRun isUniv M w L
      (quantRewindCfg cfg t0 tm L val ((L : ℤ) - 1) st)
      (quantRewindCfg cfg t0 tm L val (-1) (st + L)) := by
    have h := DetRun.iterate_down isUniv M w 1
      (fun k' => quantRewindCfg cfg t0 tm L val ((k' : ℤ) - 1) (st + (L - k'))) L
      (fun _ _ => _root_.rfl) fun k' hk' => DetRun.single isUniv M w _root_.rfl fun b => by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; omega,
          compileQuant_rewind_step isUniv C ht0_ne_tm hvalid val k' hk' b _,
          show st + (L - (k' + 1)) + 1 = st + (L - k') by omega]
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  exact hloop.trans
    (DetRun.single isUniv M w _root_.rfl
      (fun b => compileQuant_rewind_done isUniv C ht0_ne_tm hvalid val (st + L) b))
    _root_.rfl

private theorem compileQuant_check_step {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)} {tm : Fin (K + 2)}
    (ht0_ne_tm : (⟨0, by omega⟩ : Fin (K + 2)) ≠ tm)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    {v : ℕ} (hv_lt2 : v < 2 ^ Nat.size (w.length - 1)) (b : Bool) (st : ℕ) :
    if v < w.length then
      (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          (foldCmp v (w.length - 1) (Nat.size (w.length - 1))) st) =
        quantRewindCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          ((Nat.size (w.length - 1) : ℤ) - 1) (st + 1)
    else
      (quantMachine isUniv C ⟨0, by omega⟩ tm).next w b
        (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v
          (foldCmp v (w.length - 1) (Nat.size (w.length - 1))) st) =
        { (quantGuessCfg cfg ⟨0, by omega⟩ tm (Nat.size (w.length - 1)) v .gt st) with
          state := if isUniv then .inl .acc else .inl .rej, steps := st + 1 } := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := quantMachine isUniv C t0 tm
  have hcmp : foldCmp v (w.length - 1) L = Ord.compare v (w.length - 1) := by
    rw [foldCmp_eq_compare, Nat.mod_eq_of_lt hv_lt2,
      Nat.mod_eq_of_lt (Nat.lt_size_self (w.length - 1))]
  have hwt0L : (quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) st).workTapes t0
      ((quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) st).workTapePos t0) = none := by
    have ht0z : cfg.workTapes t0 (L : ℤ) = tapeBits L (w.length - 1) L := hvalid.2.2.2.1 L
    simp only [quantGuessCfg, ht0_ne_tm, ↓reduceIte, true_or]
    rw [ht0z, tapeBits_none (by omega)]
  by_cases hv : v < w.length
  · simp only [hv, ↓reduceIte]
    have hne_gt : foldCmp v (w.length - 1) L ≠ .gt := by
      rw [hcmp]; simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | decide | omega
    unfold RandomAccessAltMachine.next
    cases isUniv <;> (
      dsimp only [M]; rw [hwt0L]
      simp only [Bool.false_eq_true, ↓reduceIte, hne_gt, quantGuessCfg, quantRewindCfg,
        SignType.coe_zero, add_zero, Function.update_eq_self]
      congr 1; funext j; split_ifs <;>
        simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg])
  · simp only [hv, ↓reduceIte]
    have heq_gt : foldCmp v (w.length - 1) L = .gt := by
      rw [hcmp]; simp only [Ord.compare, compareOfLessAndEq]
      split_ifs <;> first | rfl | omega
    have hwt0L' : (quantGuessCfg cfg t0 tm L v .gt st).workTapes t0
        ((quantGuessCfg cfg t0 tm L v .gt st).workTapePos t0) = none := hwt0L
    rw [heq_gt]
    exact stayAction_next M w b (quantGuessCfg cfg t0 tm L v .gt st)
      (if isUniv then .inl .acc else .inl .rej)
      (by cases isUniv with | false => exact Or.inl rfl | true => exact Or.inr rfl)
      (by
        dsimp only [M]
        rw [show (quantGuessCfg cfg t0 tm L v .gt st).state = .inl (.guess .gt) from rfl, hwt0L']
        simp only [↓reduceIte])

private theorem compileQuant_valid_exit {K m : ℕ} {ψ : NNF (m + 1)} (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) {L n : ℕ} {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hvalid : ValidEnvCfg K m L n env cfg) {v : ℕ} (hv : v < n) (st : ℕ) :
    ValidEnvCfg K (m + 1) L n (Fin.snoc env ⟨v, hv⟩)
      (quantExitCfg C cfg ⟨0, by omega⟩ ⟨m + 1, by omega⟩ L v st) := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have ht0_eq : (⟨0, by omega⟩ : Fin (K + 2)) = t0 := rfl
  obtain ⟨_, hi2, _, ht0t, hvr, hrest⟩ := hvalid
  refine ⟨rfl, hi2, by simp only [quantExitCfg, ht0_eq, true_or, ↓reduceIte],
    fun z => by
      simp only [quantExitCfg, ht0_eq, ht0_ne_tm, ↓reduceIte]
      exact ht0t z,
    fun r => ?_, fun j hj => ?_⟩
  · by_cases hrm : r.val < m
    · obtain ⟨hr, hp, ht⟩ := hvr ⟨r.val, hrm⟩
      have hne0 : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ t0 :=
        Fin.ne_of_val_ne (Nat.succ_ne_zero r.val)
      have hnem : (⟨r.val + 1, hr⟩ : Fin (K + 2)) ≠ tm :=
        Fin.ne_of_val_ne (by dsimp only [tm]; omega)
      have hr_cast : r = (⟨r.val, hrm⟩ : Fin m).castSucc := Fin.ext rfl
      refine ⟨hr, ?_, fun z => ?_⟩
      · simp only [quantExitCfg, hne0, hnem, or_self, ↓reduceIte]
        exact hp
      · simp only [quantExitCfg, hnem, ↓reduceIte, ht z]
        conv_rhs => rw [hr_cast, Fin.snoc_castSucc]
    · have hreq : r = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hreq
      have htm_eq : (⟨(Fin.last m).val + 1, by simp only [Fin.val_last]; omega⟩ : Fin (K + 2)) =
          tm := rfl
      refine ⟨by simp only [Fin.val_last]; omega,
        by simp only [quantExitCfg, htm_eq, or_true, ↓reduceIte],
        fun z => by simp only [quantExitCfg, htm_eq, ↓reduceIte, Fin.snoc_last]⟩
  · have hne0 : j ≠ t0 := Fin.ne_of_val_ne (by dsimp only [t0]; omega)
    have hnem : j ≠ tm := Fin.ne_of_val_ne (by dsimp only [tm]; omega)
    have hjm : m + 1 ≤ j.val := by omega
    refine ⟨?_, fun z => ?_⟩
    · simp only [quantExitCfg, hne0, hnem, or_self, ↓reduceIte]
      exact (hrest j hjm).1
    · simp only [quantExitCfg, hnem, ↓reduceIte]
      exact (hrest j hjm).2 z

private theorem quantGuessCfg_init_eq {K m L n : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool)
    (hm : m < K) (C : CompiledNNF K (m + 1) ψ) {env : Fin m → Fin n}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hst : cfg.state = (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m L n env cfg) :
    cfg = quantGuessCfg cfg ⟨0, by omega⟩ ⟨m + 1, by omega⟩ 0 0 .eq cfg.steps := by
  set t0 : Fin (K + 2) := ⟨0, by omega⟩
  set tm : Fin (K + 2) := ⟨m + 1, by omega⟩
  cases cfg
  obtain ⟨hi1, _, ht0p, _, _, hrest⟩ := hvalid
  dsimp only at hst hi1 ht0p hrest
  simp only [quantGuessCfg, Nat.cast_zero]
  congr 1
  · funext j z
    by_cases hjm : j = tm
    · subst hjm
      simp only [tapeBits_zero, ↓reduceIte]
      exact (hrest tm le_rfl).2 z
    · simp only [hjm, ↓reduceIte]
  · funext j
    by_cases hj : j = t0 ∨ j = tm
    · simp only [hj, ↓reduceIte]
      rcases hj with rfl | rfl
      · exact ht0p
      · exact (hrest tm le_rfl).1
    · simp only [hj, ↓reduceIte]

private theorem compileQuant_guess {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hst : cfg.state = (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg) :
    let t0 : Fin (K + 2) := ⟨0, by omega⟩
    let tm : Fin (K + 2) := ⟨m + 1, by omega⟩
    let L := Nat.size (w.length - 1)
    GuessRun isUniv (quantMachine isUniv C t0 tm) w L L cfg
      (fun v => quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) (cfg.steps + L)) := by
  intro t0 tm L
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  let M := quantMachine isUniv C t0 tm
  let cfgFwd (bs : List Bool) := quantGuessCfg cfg t0 tm bs.length (lsbValue bs)
    (foldCmp (lsbValue bs) (w.length - 1) bs.length) (cfg.steps + bs.length)
  have hinit : cfg = cfgFwd [] := quantGuessCfg_init_eq isUniv hm C hst hvalid
  have hgr := GuessRun.of_spec isUniv M w L 0 cfgFwd
    (fun v => quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) (cfg.steps + L))
    (fun _ _ => rfl)
    (fun bs b hlen => by
      have hstep := compileQuant_guess_step isUniv C ht0_ne_tm hvalid bs.length hlen
        (lsbValue bs) (lsbValue_lt bs) b (cfg.steps + bs.length)
      have hlen1 : (bs ++ [b]).length = bs.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hval1 : lsbValue (bs ++ [b]) = lsbValue bs + b.toNat * 2 ^ bs.length := by
        rw [lsbValue_append, lsbValue_singleton, Nat.mul_comm]
      dsimp only [cfgFwd]
      rw [hlen1, hval1, ← Nat.add_assoc]
      exact hstep)
    (fun bs hbs => by
      have hcfg : cfgFwd bs = quantGuessCfg cfg t0 tm L (lsbValue bs)
          (foldCmp (lsbValue bs) (w.length - 1) L) (cfg.steps + L) := by
        dsimp only [cfgFwd]
        rw [hbs]
      rw [hcfg]
      exact DetRun.rfl isUniv M w _)
    (fun _ _ => by cases isUniv <;> dsimp only [M, quantMachine, quantGuessCfg] <;> decide)
  refine ⟨fun coins hc => ?_, fun rem => ?_⟩
  · have h := hgr.1 coins (by simpa only [Nat.add_zero] using hc)
    rwa [show M.stepCoins w coins (cfgFwd []) = M.stepCoins w coins cfg from
        congrArg (M.stepCoins w coins) hinit.symm,
      show M.altCount w coins (cfgFwd []) = M.altCount w coins cfg from
        congrArg (M.altCount w coins) hinit.symm] at h
  · have h := hgr.2 rem
    rw [show L + 0 = L from Nat.add_zero L,
      show M.AcceptsWithin w (L + rem) (cfgFwd []) = M.AcceptsWithin w (L + rem) cfg from
        congrArg (M.AcceptsWithin w (L + rem)) hinit.symm] at h
    exact h

private theorem compileQuant_post {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) (QuantState ⊕ C.State)}
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg)
    {v : ℕ} (hv2 : v < 2 ^ Nat.size (w.length - 1)) :
    let t0 : Fin (K + 2) := ⟨0, by omega⟩
    let tm : Fin (K + 2) := ⟨m + 1, by omega⟩
    let L := Nat.size (w.length - 1)
    let M := quantMachine isUniv C t0 tm
    let rem := 1 + (L + 1) + (C.cL * L + C.c0)
    (∀ coins : List Bool, coins.length = rem →
      M.IsHalted (M.stepCoins w coins
        (quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) (cfg.steps + L))).state ∧
      M.altCount w coins
        (quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) (cfg.steps + L)) ≤ C.alt + 1) ∧
    (M.AcceptsWithin w rem
        (quantGuessCfg cfg t0 tm L v (foldCmp v (w.length - 1) L) (cfg.steps + L)) ↔
      if hv : v < w.length then ψ.eval w hw (Fin.snoc env ⟨v, hv⟩) else isUniv = true) := by
  intro t0 tm L M rem
  have ht0_ne_tm : t0 ≠ tm := Fin.ne_of_val_ne (Nat.zero_ne_add_one m)
  have hem := embed_machine_sim C.M M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) w
  have hchk (b : Bool) := compileQuant_check_step isUniv C hw ht0_ne_tm hvalid hv2 b (cfg.steps + L)
  by_cases hv : v < w.length
  · simp only [hv, ↓reduceDIte, ↓reduceIte] at hchk ⊢
    let cExit := quantExitCfg C cfg t0 tm L v (cfg.steps + L + 1 + L + 1)
    have hdet := (DetRun.single isUniv M w _root_.rfl hchk).trans
      (compileQuant_rewind_det isUniv C ht0_ne_tm hvalid v (cfg.steps + L + 1)) _root_.rfl
    obtain ⟨hrunsC, haccC⟩ := C.spec w hw (Fin.snoc env ⟨v, hv⟩) cExit rfl
      (compileQuant_valid_exit hm C hvalid hv _)
    have hpost : (∀ coins : List Bool, coins.length = C.cL * L + C.c0 →
        M.IsHalted (M.stepCoins w coins (mapCfgState Sum.inr cExit)).state ∧
        M.altCount w coins (mapCfgState Sum.inr cExit) ≤ C.alt) ∧
        (M.AcceptsWithin w (C.cL * L + C.c0) (mapCfgState Sum.inr cExit) ↔
          ψ.eval w hw (Fin.snoc env ⟨v, hv⟩)) :=
      ⟨fun coins hc => by
        obtain ⟨hh, ha⟩ := hrunsC coins hc
        rw [hem.2.1, hem.2.2.1]
        exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState, M,
          quantMachine] using hh, ha⟩, (hem.2.2.2 _ _).trans haccC⟩
    have hseq := hdet.seq_spec le_rfl hpost
    exact ⟨fun coins hc => ⟨(hseq.1 coins hc).1,
      (hseq.1 coins hc).2.trans (by split_ifs <;> omega)⟩, hseq.2⟩
  · simp only [hv, ↓reduceDIte, ↓reduceIte] at hchk ⊢
    have hdet := DetRun.single isUniv M w _root_.rfl hchk
    have hhalt : M.IsHalted (if isUniv then Sum.inl .acc else .inl .rej) := by
      cases isUniv <;> simp only [RandomAccessAltMachine.IsHalted, M,
        Bool.false_eq_true, ↓reduceIte, true_or, or_true]
    have hk : M.kind (if isUniv then Sum.inl .acc else .inl .rej) = .accept ↔ isUniv = true := by
      cases isUniv <;> simp only [M, Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    have hf := hdet.finish_halt (by omega : 1 ≤ rem) hhalt hk
    exact ⟨fun coins hc => ⟨(hf.1 coins hc).1, (hf.1 coins hc).2.trans (Nat.zero_le _)⟩, hf.2⟩

private theorem compileQuant_spec {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNFSpec (quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩)
      (C.cL + 2) (C.c0 + 2) (C.alt + 1) (if isUniv then .all ψ else .ex ψ) := by
  intro w hw env cfg L hst hvalid
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hgs := (compileQuant_guess isUniv hm C hst hvalid).seq_spec
    (show L + (1 + (L + 1) + (C.cL * L + C.c0)) = (C.cL + 2) * L + (C.c0 + 2) by ring).le
    fun v hv2 => compileQuant_post isUniv hm C hw hvalid hv2
  refine ⟨hgs.1, hgs.2.trans ?_⟩
  cases isUniv with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, NNF.eval]
    refine ⟨fun ⟨v, hv2, ha⟩ => ?_, fun ⟨j, hj⟩ =>
      ⟨j.val, lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt, by
        simp only [j.isLt, ↓reduceDIte, Fin.eta]
        exact hj⟩⟩
    by_cases hv : v < w.length
    · simp only [hv, ↓reduceDIte] at ha
      exact ⟨⟨v, hv⟩, ha⟩
    · simp only [hv, ↓reduceDIte] at ha
  | true =>
    simp only [↓reduceIte, NNF.eval]
    refine ⟨fun hall j => ?_, fun hall v hv2 => ?_⟩
    · have h1 := hall j.val (lt_of_le_of_lt (Nat.le_sub_one_of_lt j.isLt) hn_lt)
      simpa only [j.isLt, ↓reduceDIte, Fin.eta] using h1
    · split_ifs with hv
      exact hall ⟨v, hv⟩

private def compileQuant {K m : ℕ} {ψ : NNF (m + 1)} (isUniv : Bool) (hm : m < K)
    (C : CompiledNNF K (m + 1) ψ) :
    CompiledNNF K m (if isUniv then .all ψ else .ex ψ) where
  State := QuantState ⊕ C.State
  fin := letI := C.fin; inferInstance
  M := quantMachine isUniv C ⟨0, by omega⟩ ⟨m + 1, by omega⟩
  cL := C.cL + 2
  c0 := C.c0 + 2
  alt := C.alt + 1
  spec := compileQuant_spec isUniv hm C

/-- Leaf 0: compile `lit pos falsum`. -/
private def compileFalsum {K m : ℕ} (pos : Bool) : CompiledNNF K m (.lit pos .falsum) where
  State := Bool
  fin := inferInstance
  M :=
    { q₀ := !pos
      kind b := if b then .accept else .reject
      tr q _ is ws _ := stayAction q is ws }
  cL := 0
  c0 := 0
  alt := 0
  spec := by
    intro w hw env cfg L hst _
    constructor
    · intro coins hlen
      cases coins with
      | nil =>
        refine ⟨?_, Nat.zero_le _⟩
        rw [RandomAccessAltMachine.stepCoins, hst]
        cases pos <;> simp only [RandomAccessAltMachine.IsHalted, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, true_or, or_true]
      | cons _ _ => simp only [List.length_cons] at hlen; omega
    · simp only [zero_mul, add_zero, RandomAccessAltMachine.AcceptsWithin, hst, NNF.eval,
        NNFAtom.eval]
      cases pos <;> decide

/-- Comparison mode for `compileCmp`. -/
private inductive CmpMode where
  | eq | lt | le
  deriving DecidableEq

private def CmpMode.check (mode : CmpMode) (cmp : Ordering) : Bool :=
  match mode, cmp with
  | .eq, .eq => true
  | .lt, .lt => true
  | .le, .lt => true
  | .le, .eq => true
  | _, _ => false

private def CmpMode.atom {m : ℕ} (t₁ t₂ : NNFTerm m) : CmpMode → NNFAtom m
  | .eq => .eq t₁ t₂
  | .lt => .lt t₁ t₂
  | .le => .le t₁ t₂

private theorem CmpMode.check_compare (mode : CmpMode) (u v : ℕ) :
    mode.check (Ord.compare u v) =
      match mode with
      | .eq => decide (u = v)
      | .lt => decide (u < v)
      | .le => decide (u ≤ v) := by
  cases mode <;> simp only [Ord.compare, compareOfLessAndEq] <;>
    split_ifs <;> simp only [CmpMode.check] <;>
    first | (symm; exact decide_eq_true (by omega)) | (symm; exact decide_eq_false (by omega))

private inductive CmpState where
  | scan (atZero : Bool) (cmp : Ordering)
  | acc
  | rej
  deriving DecidableEq

private instance : Finite CmpState :=
  Finite.of_equiv ((Bool × Ordering) ⊕ Bool)
    { toFun
        | .inl (b, c) => .scan b c
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .scan b c => .inl (b, c)
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro (⟨b, c⟩ | (_ | _)) <;> rfl
      right_inv := by rintro (⟨b, c⟩ | _ | _) <;> rfl }

/-- Leaf 1: compile `=`, `<`, or `≤` in `L + 1` deterministic steps and `0` alternations. -/
private abbrev cmpMachine {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m)
    (t0 : Fin (K + 2)) : RandomAccessAltMachine (K + 2) CmpState :=
  { q₀ := .scan true .eq
    kind
      | .scan _ _ => .existential
      | .acc => .accept
      | .rej => .reject
    tr q _ is ws _ := match q with
      | .scan atZero cmp =>
        match ws t0 with
        | some _ =>
          let b₁ := readTermBit atZero ws t₁
          let b₂ := readTermBit atZero ws t₂
          { nextState := .scan false (updateCmp cmp b₁ b₂)
            indexWrite := is
            indexDir := 0
            workWrite := ws
            workDir := fun _ => 1 }
        | none =>
          stayAction (if (mode.check cmp == pos) then .acc else .rej) is ws
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private theorem readTermBit_of_validEnvCfg_on {K m L : ℕ} {State : Type}
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) State}
    (hvalid : ValidEnvCfg K m L w.length env cfg)
    {i : ℕ} (hi : i < L) {ws : Fin (K + 2) → Option Bool}
    (hagree : ∀ j : Fin (K + 2), j.val ≤ m → ws j = cfg.workTapes j (i : ℤ))
    (t : NNFTerm m) :
    readTermBit (decide (i = 0)) ws t = (t.eval env).testBit i := by
  refine readTermBit_eq hw env ws hi ?_ ?_ t
  · rw [hagree ⟨0, by omega⟩ (Nat.zero_le m)]
    exact hvalid.2.2.2.1 i
  · intro r
    obtain ⟨hr, _, ht⟩ := hvalid.2.2.2.2.1 r
    exact ⟨hr, by rw [hagree ⟨r.val + 1, hr⟩ (Nat.succ_le_of_lt r.isLt)]; exact ht i⟩

private theorem compileCmp_spec {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (cmpMachine (K := K) pos mode t₁ t₂ ⟨0, by omega⟩) 1 1 0
      (.lit pos (mode.atom t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := cmpMachine (K := K) pos mode t₁ t₂ t0
  set u := t₁.eval env
  set v := t₂.eval env
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hu_lt : u < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₁.eval_lt hw env)) hn_lt
  have hv_lt : v < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₂.eval_lt hw env)) hn_lt
  let scanCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) CmpState :=
    { state := .scan (decide (i = 0)) (foldCmp u v i), indexTape := cfg.indexTape, indexPos := 0
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = scanCfg 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    have hi1 := hvalid.1
    cases cfg
    dsimp only at hst hi1 hp
    simp only [scanCfg, decide_true, foldCmp, Nat.cast_zero]
    congr 1
    exact funext hp
  have hscan_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (scanCfg i st) = scanCfg (i + 1) (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, scanCfg]
    have ht0_some : cfg.workTapes t0 (i : ℤ) = some ((w.length - 1).testBit i) := by
      rw [hvalid.2.2.2.1 i, tapeBits_at hi]
    have hb1 := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t₁
    have hb2 := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t₂
    simp only [ht0_some, hb1, hb2, foldCmp, u, v, Nat.succ_ne_zero, decide_false,
      SignType.coe_zero, SignType.coe_one, add_zero, Function.update_eq_self,
      Nat.cast_add, Nat.cast_one]
  have hfinish (b : Bool) (st : ℕ) :
      M.next w b (scanCfg L st) =
        { (scanCfg L st) with
          state := if (mode.check (foldCmp u v L) == pos) then .acc else .rej
          steps := st + 1 } := by
    have hw0 : cfg.workTapes t0 (L : ℤ) = none := by
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    exact stayAction_next M w b (scanCfg L st) _ (Or.inl _root_.rfl)
      (by simp only [M, scanCfg, hw0])
  have hscan : DetExRun M w L (scanCfg 0 cfg.steps) (scanCfg L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetRun.iterate false M w 1 (fun i => scanCfg i (cfg.steps + i)) L (fun _ _ => _root_.rfl)
        (fun i hi => DetRun.single false M w _root_.rfl
          (fun b => hscan_step i hi b (cfg.steps + i)))
  have hrun : DetExRun M w (L + 1) cfg
      { (scanCfg L (cfg.steps + L)) with
        state := if (mode.check (foldCmp u v L) == pos) then .acc else .rej,
        steps := cfg.steps + L + 1 } := by
    rw [hcfg_eq]
    exact hscan.trans (DetRun.single false M w _root_.rfl (fun b => hfinish b (cfg.steps + L)))
      _root_.rfl
  have hspec := halted_detPrefix_spec M w (mode.check (foldCmp u v L) == pos)
    (Ttot := 1 * L + 1) (alt := 0) (by omega) hrun
    (by cases (mode.check (foldCmp u v L) == pos) <;> rfl)
  refine ⟨by simpa only [one_mul] using hspec.1, ?_⟩
  rw [hspec.2, foldCmp_eq_compare, Nat.mod_eq_of_lt hu_lt, Nat.mod_eq_of_lt hv_lt,
    CmpMode.check_compare]
  simp only [NNF.eval]
  have hatom : (mode.atom t₁ t₂).eval w hw env =
      match mode with | .eq => decide (u = v) | .lt => decide (u < v) | .le => decide (u ≤ v) := by
    cases mode <;> rfl
  rw [hatom]
  cases mode <;> cases (_ == pos) <;> decide

private def compileCmp {K m : ℕ} (pos : Bool) (mode : CmpMode) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (mode.atom t₁ t₂)) where
  State := CmpState
  fin := inferInstance
  M := cmpMachine pos mode t₁ t₂ ⟨0, by omega⟩
  cL := 1
  c0 := 1
  alt := 0
  spec := compileCmp_spec pos mode t₁ t₂

private inductive LetterState where
  | copy (atZero : Bool)
  | query
  | acc
  | rej
  deriving DecidableEq

private instance : Finite LetterState :=
  Finite.of_equiv (Option Bool ⊕ Bool)
    { toFun
        | .inl (some b) => .copy b
        | .inl none => .query
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .copy b => .inl (some b)
        | .query => .inl none
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro ((b | _) | (_ | _)) <;> rfl
      right_inv := by rintro (b | _ | _ | _) <;> rfl }

/-- Leaf 2: compile `letter b t` by copying `t` onto the index tape and querying `w[addr]?`. -/
private abbrev letterMachine {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) (t0 : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) LetterState :=
  { q₀ := .copy true
    kind
      | .copy _ | .query => .existential
      | .acc => .accept
      | .rej => .reject
    tr q ib is ws _ := match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false
            indexWrite := some (readTermBit atZero ws t)
            indexDir := 1
            workWrite := ws
            workDir := fun _ => 1 }
        | none => stayAction .query is ws
      | .query => stayAction (if ((ib == some b0) == pos) then .acc else .rej) is ws
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private theorem compileLetter_spec {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNFSpec (letterMachine (K := K) pos b0 t ⟨0, by omega⟩) 1 2 0
      (.lit pos (.letter b0 t)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  set M := letterMachine (K := K) pos b0 t t0
  set u := t.eval env
  have hu_lt_n : u < w.length := t.eval_lt hw env
  have hu_lt : u < 2 ^ L :=
    lt_of_le_of_lt (Nat.le_sub_one_of_lt hu_lt_n) (Nat.lt_size_self (w.length - 1))
  let copyCfg (i st : ℕ) : RandomAccessAltCfg (K + 2) LetterState :=
    { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ)
      workTapes := cfg.workTapes, workTapePos := fun _ => (i : ℤ), steps := st }
  have hcfg_eq : cfg = copyCfg 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    have hi1 := hvalid.1
    have hi2 := hvalid.2.1
    cases cfg
    dsimp only at hst hi1 hi2 hp
    simp only [copyCfg, decide_true, Nat.cast_zero]
    congr 1
    · funext z
      rw [tapeBits_zero]
      exact hi2 z
    · exact funext hp
  have hcopy_step (i : ℕ) (hi : i < L) (b : Bool) (st : ℕ) :
      M.next w b (copyCfg i st) = copyCfg (i + 1) (st + 1) := by
    unfold RandomAccessAltMachine.next
    simp only [M, copyCfg]
    have ht0_some : cfg.workTapes t0 (i : ℤ) = some ((w.length - 1).testBit i) := by
      rw [hvalid.2.2.2.1 i, tapeBits_at hi]
    have hbt := readTermBit_of_validEnvCfg_on hw hvalid hi (fun _ _ => rfl) t
    simp only [ht0_some, hbt, Nat.succ_ne_zero, decide_false, SignType.coe_one,
      Function.update_eq_self, Nat.cast_add, Nat.cast_one]
    congr 1
    exact tapeBits_update_bit
  have hto_query (b : Bool) (st : ℕ) :
      M.next w b (copyCfg L st) = { (copyCfg L st) with state := .query, steps := st + 1 } := by
    have hw0 : cfg.workTapes t0 (L : ℤ) = none := by
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    exact stayAction_next M w b (copyCfg L st) .query (Or.inl _root_.rfl)
      (by simp only [M, copyCfg, hw0])
  have hquery_step (b : Bool) (st : ℕ) (hstL : L ≤ st) :
      M.next w b { (copyCfg L st) with state := .query, steps := st + 1 } =
        { (copyCfg L st) with
          state := if ((decide (w[u]'hu_lt_n = b0)) == pos) then .acc else .rej,
          steps := st + 2 } := by
    have haddr : ({ (copyCfg L st) with state := .query, steps := st + 1 } :
        RandomAccessAltCfg (K + 2) LetterState).indexAddr = u := by
      simp only [RandomAccessAltCfg.indexAddr, copyCfg]
      exact lsbValue_readIndexBits_tapeBits (by omega) hu_lt
    have hib : w[({ (copyCfg L st) with state := .query, steps := st + 1 } :
        RandomAccessAltCfg (K + 2) LetterState).indexAddr]? = some (w[u]'hu_lt_n) := by
      rw [haddr, List.getElem?_eq_getElem hu_lt_n]
    have hbeq : (some (w[u]'hu_lt_n) == some b0) = decide (w[u]'hu_lt_n = b0) := by
      cases w[u]'hu_lt_n <;> cases b0 <;> decide
    exact stayAction_next M w b { (copyCfg L st) with state := .query, steps := st + 1 } _
      (Or.inl _root_.rfl) (by simp only [M, hib, hbeq])
  have hcopy : DetExRun M w L (copyCfg 0 cfg.steps) (copyCfg L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetRun.iterate false M w 1 (fun i => copyCfg i (cfg.steps + i)) L (fun _ _ => _root_.rfl)
        (fun i hi => DetRun.single false M w _root_.rfl
          (fun b => hcopy_step i hi b (cfg.steps + i)))
  have hrun : DetExRun M w (L + 2) cfg
      { (copyCfg L (cfg.steps + L)) with
        state := if ((decide (w[u]'hu_lt_n = b0)) == pos) then .acc else .rej,
        steps := cfg.steps + L + 2 } := by
    rw [hcfg_eq, show L + 2 = L + 1 + 1 by omega]
    exact (hcopy.trans (DetRun.single false M w _root_.rfl (fun b => hto_query b (cfg.steps + L)))
      _root_.rfl).trans
      (DetRun.single false M w _root_.rfl (fun b => hquery_step b (cfg.steps + L) (by omega)))
        _root_.rfl
  have hspec := halted_detPrefix_spec M w (decide (w[u]'hu_lt_n = b0) == pos)
    (Ttot := 1 * L + 2) (alt := 0) (by omega) hrun
    (by cases (decide (w[u]'hu_lt_n = b0) == pos) <;> rfl)
  refine ⟨by simpa only [one_mul] using hspec.1, ?_⟩
  rw [hspec.2]
  simp only [NNF.eval, NNFAtom.eval]
  cases (decide (w[u]'hu_lt_n = b0) == pos) <;> decide

private def compileLetter {K m : ℕ} (pos b0 : Bool) (t : NNFTerm m) :
    CompiledNNF K m (.lit pos (.letter b0 t)) where
  State := LetterState
  fin := inferInstance
  M := letterMachine pos b0 t ⟨0, by omega⟩
  cL := 1
  c0 := 2
  alt := 0
  spec := compileLetter_spec pos b0 t

private inductive BitState where
  | copy (atZero : Bool)
  | rewind
  | decScan
  | decBack
  | acc
  | rej
  deriving DecidableEq

private instance : Finite BitState :=
  Finite.of_equiv (Option Bool ⊕ Fin 4)
    { toFun
        | .inl (some b) => .copy b
        | .inl none => .rewind
        | .inr 0 => .decScan
        | .inr 1 => .decBack
        | .inr 2 => .acc
        | .inr 3 => .rej
      invFun
        | .copy b => .inl (some b)
        | .rewind => .inl none
        | .decScan => .inr 0
        | .decBack => .inr 1
        | .acc => .inr 2
        | .rej => .inr 3
      left_inv := by
        rintro ((b | _) | i)
        · rfl
        · rfl
        · fin_cases i <;> rfl
      right_inv := by rintro (b | _ | _ | _ | _ | _) <;> rfl }

/-- Leaf 3: compile `BIT(t₁, t₂)` via amortized binary decrement on scratch tape `K + 1` in
`≤ 9 * L + 6` deterministic steps and `0` alternations. -/
private abbrev bitMachine {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m) (t0 tS : Fin (K + 2)) :
    RandomAccessAltMachine (K + 2) BitState :=
  { q₀ := .copy true
    kind
      | .acc => .accept
      | .rej => .reject
      | _ => .existential
    tr q _ is ws _ := match q with
      | .copy atZero =>
        match ws t0 with
        | some _ =>
          { nextState := .copy false
            indexWrite := some (readTermBit atZero ws t₁)
            indexDir := 1
            workWrite := Function.update ws tS (some (readTermBit atZero ws t₂))
            workDir := fun _ => 1 }
        | none =>
          { nextState := .rewind
            indexWrite := is
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = tS then -1 else 0 }
      | .rewind =>
        match is with
        | some _ =>
          { nextState := .rewind
            indexWrite := is
            indexDir := -1
            workWrite := ws
            workDir := fun j => if j = tS then -1 else 0 }
        | none =>
          { nextState := .decScan
            indexWrite := is
            indexDir := 1
            workWrite := ws
            workDir := fun j => if j = tS then 1 else 0 }
      | .decScan =>
        match ws tS with
        | some false =>
          { nextState := .decScan
            indexWrite := is
            indexDir := 0
            workWrite := Function.update ws tS (some true)
            workDir := fun j => if j = tS then 1 else 0 }
        | some true =>
          { nextState := .decBack
            indexWrite := is
            indexDir := 1
            workWrite := Function.update ws tS (some false)
            workDir := fun j => if j = tS then -1 else 0 }
        | none =>
          stayAction (if ((is == some true) == pos) then .acc else .rej) is ws
      | .decBack =>
        match is with
        | none => stayAction (if !pos then .acc else .rej) is ws
        | some _ =>
          match ws tS with
          | some _ =>
            { nextState := .decBack
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = tS then -1 else 0 }
          | none =>
            { nextState := .decScan
              indexWrite := is
              indexDir := 0
              workWrite := ws
              workDir := fun j => if j = tS then 1 else 0 }
      | .acc => stayAction .acc is ws
      | .rej => stayAction .rej is ws }

private def bitCopyCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (u v i st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := .copy (decide (i = 0)), indexTape := tapeBits i u, indexPos := (i : ℤ)
    workTapes := fun j => if j = tS then tapeBits i v else cfg.workTapes j
    workTapePos := fun _ => (i : ℤ), steps := st }

private def bitRewCfg {K : ℕ} (cfg : RandomAccessAltCfg (K + 2) BitState)
    (tS : Fin (K + 2)) (L u : ℕ) (q : BitState) (pU pS : ℤ) (cTape : ℤ → Option Bool)
    (st : ℕ) : RandomAccessAltCfg (K + 2) BitState :=
  { state := q, indexTape := tapeBits L u, indexPos := pU
    workTapes := fun j => if j = tS then cTape else cfg.workTapes j
    workTapePos := fun j => if j = tS then pS else (L : ℤ), steps := st }

private def bitFlippedTape (L c j : ℕ) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < j then some true else tapeBits L c z

private theorem compileBit_copy_run {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m)
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) BitState}
    (hst : cfg.state = (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg) :
    DetExRun (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) w
      (Nat.size (w.length - 1) + 1) cfg
      (bitRewCfg cfg ⟨K + 1, by omega⟩ (Nat.size (w.length - 1)) (t₁.eval env) .rewind
        ((Nat.size (w.length - 1) : ℤ) - 1) ((Nat.size (w.length - 1) : ℤ) - 1)
        (tapeBits (Nat.size (w.length - 1)) (t₂.eval env))
        (cfg.steps + Nat.size (w.length - 1) + 1)) := by
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
  set L := Nat.size (w.length - 1)
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  set u := t₁.eval env
  set v := t₂.eval env
  have ht0_ne_tS : t0 ≠ tS := Fin.ne_of_val_ne (Nat.zero_ne_add_one K)
  have hcfg_eq : cfg = bitCopyCfg cfg tS u v 0 cfg.steps := by
    have hp := validEnvCfg_workTapePos_zero hvalid
    obtain ⟨hi1, hi2, _, _, _, hrest⟩ := hvalid
    cases cfg
    dsimp only at hst hi1 hi2 hp hrest
    simp only [bitCopyCfg, decide_true, Nat.cast_zero]
    congr 1
    · funext z
      rw [tapeBits_zero]
      exact hi2 z
    · funext j z
      split_ifs with hj
      · subst hj
        rw [tapeBits_zero]
        exact (hrest tS (show m + 1 ≤ K + 1 by omega)).2 z
      · rfl
    · exact funext hp
  have hcopy : DetExRun M w L (bitCopyCfg cfg tS u v 0 cfg.steps)
      (bitCopyCfg cfg tS u v L (cfg.steps + L)) := by
    simpa only [Nat.one_mul, add_zero] using
      DetRun.iterate false M w 1 (fun i => bitCopyCfg cfg tS u v i (cfg.steps + i)) L
        (fun _ _ => _root_.rfl) fun i hi => DetRun.single false M w _root_.rfl fun b => by
          unfold RandomAccessAltMachine.next
          simp only [M, bitCopyCfg]
          have hagree : ∀ j : Fin (K + 2), j.val ≤ m →
              (if j = tS then tapeBits i v else cfg.workTapes j) (i : ℤ) =
                cfg.workTapes j (i : ℤ) := fun j hj => by
            simp only [Fin.ne_of_val_ne (by dsimp only [tS]; omega : j.val ≠ tS.val), ↓reduceIte]
          have ht0_some : (if t0 = tS then tapeBits i v else cfg.workTapes t0) (i : ℤ) =
              some ((w.length - 1).testBit i) := by
            rw [hagree t0 (Nat.zero_le m), hvalid.2.2.2.1 i, tapeBits_at hi]
          have hb1 := readTermBit_of_validEnvCfg_on hw hvalid hi hagree t₁
          have hb2 := readTermBit_of_validEnvCfg_on hw hvalid hi hagree t₂
          simp only [ht0_some, hb1, hb2, Nat.succ_ne_zero, decide_false, SignType.coe_one,
            Nat.cast_add, Nat.cast_one]
          congr 1
          · exact tapeBits_update_bit
          · funext j
            by_cases hj : j = tS
            · subst hj
              simpa only [Function.update_self, ↓reduceIte] using tapeBits_update_bit
            · simp only [Function.update_of_ne hj, hj, ↓reduceIte, Function.update_eq_self]
  have hcopy_to_rew (b : Bool) :
      M.next w b (bitCopyCfg cfg tS u v L (cfg.steps + L)) =
        bitRewCfg cfg tS L u .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L v)
          (cfg.steps + L + 1) := by
    unfold RandomAccessAltMachine.next
    have hw0 : (if t0 = tS then tapeBits L v else cfg.workTapes t0) (L : ℤ) = none := by
      simp only [ht0_ne_tS, ↓reduceIte]
      rw [hvalid.2.2.2.1 L, tapeBits_none (by omega)]
    simp only [M, bitCopyCfg, hw0, bitRewCfg, SignType.coe_neg_one, Function.update_eq_self]
    congr 1
    exact workPos_update_const tS (L : ℤ) ((L : ℤ) - 1) (-1)
      (by simp only [SignType.coe_neg_one, sub_eq_add_neg])
  have hchain := hcopy.trans (DetRun.single false M w _root_.rfl hcopy_to_rew) _root_.rfl
  rwa [← hcfg_eq] at hchain

private theorem compileBit_rewind_run {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u v st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w (L + 1)
      (bitRewCfg cfg tS L u .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L v) st)
      (bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) (st + L + 1)) := by
  set M := bitMachine pos t₁ t₂ t0 tS
  have hrew : DetExRun M w L
      (bitRewCfg cfg tS L u .rewind ((L : ℤ) - 1) ((L : ℤ) - 1) (tapeBits L v) st)
      (bitRewCfg cfg tS L u .rewind (-1) (-1) (tapeBits L v) (st + L)) := by
    have h := DetRun.iterate_down false M w 1
      (fun k => bitRewCfg cfg tS L u .rewind ((k : ℤ) - 1) ((k : ℤ) - 1) (tapeBits L v)
        (st + (L - k))) L
      (fun _ _ => _root_.rfl) fun k hk => DetRun.single false M w _root_.rfl fun b => by
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; omega]
        unfold RandomAccessAltMachine.next
        have his : tapeBits L u (k : ℤ) = some (u.testBit k) := tapeBits_at hk
        simp only [M, bitRewCfg]; rw [his]
        simp only [← his, Function.update_eq_self]
        congr 1
        · exact workPos_update_single tS (k : ℤ) (L : ℤ) ((k : ℤ) - 1) (-1)
            (by simp only [SignType.coe_neg_one, sub_eq_add_neg])
        · omega
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  have hrew_done (b : Bool) :
      M.next w b (bitRewCfg cfg tS L u .rewind (-1) (-1) (tapeBits L v) (st + L)) =
        bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) (st + L + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L u (-1 : ℤ) = none := tapeBits_none (by omega)
    simp only [M, bitRewCfg]; rw [his]
    simp only [← his, SignType.coe_one, Function.update_eq_self]
    congr 1
    exact workPos_update_single tS (-1) (L : ℤ) 0 1 (by decide)
  exact hrew.trans (DetRun.single false M w _root_.rfl hrew_done) _root_.rfl

private theorem compileBit_prefix_run {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m)
    {w : List Bool} (hw : 2 ≤ w.length) {env : Fin m → Fin w.length}
    {cfg : RandomAccessAltCfg (K + 2) BitState}
    (hst : cfg.state = (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩).q₀)
    (hvalid : ValidEnvCfg K m (Nat.size (w.length - 1)) w.length env cfg) :
    DetExRun (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) w
      (2 * Nat.size (w.length - 1) + 2) cfg
      (bitRewCfg cfg ⟨K + 1, by omega⟩ (Nat.size (w.length - 1)) (t₁.eval env) .decScan 0 0
        (tapeBits (Nat.size (w.length - 1)) (t₂.eval env))
        (cfg.steps + 2 * Nat.size (w.length - 1) + 2)) := by
  have hchain := (compileBit_copy_run hm pos t₁ t₂ hw hst hvalid).trans
    (compileBit_rewind_run pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩ w cfg
      (Nat.size (w.length - 1)) (t₁.eval env) (t₂.eval env)
      (cfg.steps + Nat.size (w.length - 1) + 1)) _root_.rfl
  simpa only [show Nat.size (w.length - 1) + 1 + (Nat.size (w.length - 1) + 1) =
      2 * Nat.size (w.length - 1) + 2 by omega,
    show cfg.steps + Nat.size (w.length - 1) + 1 + Nat.size (w.length - 1) + 1 =
      cfg.steps + 2 * Nat.size (w.length - 1) + 2 by omega] using hchain

private theorem compileBit_scan_false {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u pU c target : ℕ) (htarget : target ≤ L) (hfalse : ∀ i < target, c.testBit i = false)
    (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w target
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) 0 (tapeBits L c) st)
      (bitRewCfg cfg tS L u .decScan (pU : ℤ) (target : ℤ) (bitFlippedTape L c target)
        (st + target)) := by
  have hfl0 : bitFlippedTape L c 0 = tapeBits L c := by
    funext z; simp only [bitFlippedTape, show ¬ (0 ≤ z ∧ z < (0 : ℕ)) by omega, ↓reduceIte]
  rw [← hfl0]
  have h := DetRun.iterate false (bitMachine pos t₁ t₂ t0 tS) w 1
    (fun j => bitRewCfg cfg tS L u .decScan (pU : ℤ) (j : ℤ) (bitFlippedTape L c j) (st + j)) target
    (fun _ _ => _root_.rfl)
    (fun j hj => DetRun.single false _ w _root_.rfl (fun b => by
      have hjL : j < L := lt_of_lt_of_le hj htarget
      unfold RandomAccessAltMachine.next
      have hcur : bitFlippedTape L c j (j : ℤ) = some false := by
        simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte, tapeBits_at hjL, hfalse j hj]
      simp only [bitRewCfg, ↓reduceIte, hcur, SignType.coe_zero, add_zero, Function.update_eq_self]
      congr 1
      · funext t z; by_cases ht : t = tS
        · subst ht; simp only [Function.update_self, ↓reduceIte]
          by_cases hzj : z = (j : ℤ)
          · subst hzj; rw [Function.update_self]; dsimp only [bitFlippedTape]
            simp only [show 0 ≤ (j : ℤ) ∧ (j : ℤ) < (j + 1 : ℕ) by omega, and_self, ↓reduceIte]
          · rw [Function.update_of_ne hzj]; dsimp only [bitFlippedTape]
            simp only [show (0 ≤ z ∧ z < (j : ℕ)) ↔ (0 ≤ z ∧ z < (j + 1 : ℕ)) by omega]
        · simp only [Function.update_of_ne ht, ht, ↓reduceIte, Function.update_eq_self]
      · funext t; split_ifs <;>
          simp only [SignType.coe_zero, SignType.coe_one, add_zero, Nat.cast_add, Nat.cast_one]))
  simpa only [Nat.one_mul, Nat.cast_zero, add_zero] using h

private theorem compileBit_flip_one {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u pU c : ℕ) (hc : 0 < c) (hcL : c < 2 ^ L) (b : Bool) (st : ℕ) :
    (bitMachine pos t₁ t₂ t0 tS).next w b
        (bitRewCfg cfg tS L u .decScan (pU : ℤ) (tz c : ℤ) (bitFlippedTape L c (tz c)) st) =
      bitRewCfg cfg tS L u .decBack ((pU + 1 : ℕ) : ℤ) ((tz c : ℤ) - 1) (tapeBits L (c - 1))
        (st + 1) := by
  have htzL : tz c < L := tz_lt_of_lt_two_pow hc hcL
  unfold RandomAccessAltMachine.next
  have hcur : bitFlippedTape L c (tz c) (tz c : ℤ) = some true := by
    simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte, tapeBits_at htzL,
      tz_testBit_self hc]
  simp only [bitRewCfg, ↓reduceIte, hcur, SignType.coe_one,
    Function.update_eq_self, Nat.cast_add, Nat.cast_one]
  congr 1
  · funext t z; by_cases ht : t = tS
    · subst ht; simp only [Function.update_self, ↓reduceIte]
      by_cases hzt : z = (tz c : ℤ)
      · subst hzt; rw [Function.update_self, tapeBits_at htzL, pred_testBit_eq hc]
        simp only [lt_irrefl, ↓reduceIte]
      · rw [Function.update_of_ne hzt]
        by_cases hz : 0 ≤ z ∧ z < (L : ℕ)
        · simp only [bitFlippedTape, tapeBits, hz, and_self, ↓reduceIte, pred_testBit_eq hc]
          have hne : z.toNat ≠ tz c := by omega
          have hlt_iff : z < (tz c : ℤ) ↔ z.toNat < tz c := by omega
          simp only [true_and, hlt_iff, hne, ↓reduceIte]; split_ifs <;> rfl
        · simp only [bitFlippedTape, tapeBits_none hz,
            show ¬ (0 ≤ z ∧ z < (tz c : ℕ)) by omega, ↓reduceIte]
    · simp only [Function.update_of_ne ht, ht, ↓reduceIte, Function.update_eq_self]
  · funext t; split_ifs <;>
      simp only [SignType.coe_zero, SignType.coe_neg_one, add_zero, sub_eq_add_neg]

private theorem compileBit_decLoop {K m : ℕ} (pos : Bool) (t₁ t₂ : NNFTerm m)
    (t0 tS : Fin (K + 2)) (w : List Bool) (cfg : RandomAccessAltCfg (K + 2) BitState)
    (L u v : ℕ) (hv_lt : v < 2 ^ L) (k : ℕ) (hkL : k < L) (hkv : k ≤ v) (st : ℕ) :
    DetExRun (bitMachine pos t₁ t₂ t0 tS) w (∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))
      (bitRewCfg cfg tS L u .decScan 0 0 (tapeBits L v) st)
      (bitRewCfg cfg tS L u .decScan (k : ℤ) 0 (tapeBits L (v - k))
        (st + ∑ t ∈ Finset.range k, (2 * tz (v - t) + 2))) := by
  let M := bitMachine pos t₁ t₂ t0 tS
  have hback_run (pU : ℕ) (hpU : pU < L) (c' r : ℕ) (hrL : r ≤ L) (st' : ℕ) :
      DetExRun M w r (bitRewCfg cfg tS L u .decBack (pU : ℤ) ((r : ℤ) - 1) (tapeBits L c') st')
        (bitRewCfg cfg tS L u .decBack (pU : ℤ) (-1) (tapeBits L c') (st' + r)) := by
    have h := DetRun.iterate_down false M w 1
      (fun k' => bitRewCfg cfg tS L u .decBack (pU : ℤ) ((k' : ℤ) - 1) (tapeBits L c')
        (st' + (r - k'))) r (fun _ _ => _root_.rfl)
      (fun k' hk' => DetRun.single false M w _root_.rfl (fun b => by
        rw [show ((k' + 1 : ℕ) : ℤ) - 1 = (k' : ℤ) by push_cast; omega]
        unfold RandomAccessAltMachine.next
        have his : tapeBits L u (pU : ℤ) = some (u.testBit pU) := tapeBits_at hpU
        have hws : tapeBits L c' (k' : ℤ) = some (c'.testBit k') := tapeBits_at (by omega)
        simp only [M, bitRewCfg, ↓reduceIte]; rw [his, hws]
        simp only [← his, SignType.coe_zero, add_zero, Function.update_eq_self]
        congr 1
        · exact workPos_update_single tS (k' : ℤ) (L : ℤ) ((k' : ℤ) - 1) (-1)
            (by simp only [SignType.coe_neg_one, sub_eq_add_neg])
        · omega))
    simpa only [Nat.one_mul, Nat.sub_self, add_zero, Nat.cast_zero, zero_sub, Nat.sub_zero] using h
  have hback_done (pU : ℕ) (hpU : pU < L) (c' : ℕ) (b : Bool) (st' : ℕ) :
      M.next w b (bitRewCfg cfg tS L u .decBack (pU : ℤ) (-1) (tapeBits L c') st') =
        bitRewCfg cfg tS L u .decScan (pU : ℤ) 0 (tapeBits L c') (st' + 1) := by
    unfold RandomAccessAltMachine.next
    have his : tapeBits L u (pU : ℤ) = some (u.testBit pU) := tapeBits_at hpU
    have hws : tapeBits L c' (-1 : ℤ) = none := tapeBits_none (by omega)
    simp only [M, bitRewCfg, ↓reduceIte]; rw [his, hws]
    simp only [← his, Function.update_eq_self]
    congr 1
    exact workPos_update_single tS (-1) (L : ℤ) 0 1 (by decide)
  have h := DetRun.iterate_sum false M w (fun t => 2 * tz (v - t) + 2)
    (fun t => bitRewCfg cfg tS L u .decScan (t : ℤ) 0 (tapeBits L (v - t))
      (st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2))) k (fun _ _ => _root_.rfl)
    (fun t ht => by
      set c := v - t
      have hc : 0 < c := by omega
      have hcL : c < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
      have htzL : tz c < L := tz_lt_of_lt_two_pow hc hcL
      set st' := st + ∑ s ∈ Finset.range t, (2 * tz (v - s) + 2)
      have hchain := ((compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u t c (tz c) htzL.le
        (fun _ hi => tz_testBit_lt hc hi) st').trans
        (DetRun.single false M w _root_.rfl
          (fun b => compileBit_flip_one pos t₁ t₂ t0 tS w cfg L u t c hc hcL b (st' + tz c)))
        _root_.rfl).trans
        (hback_run (t + 1) (by omega) (c - 1) (tz c) htzL.le (st' + tz c + 1)) _root_.rfl |>.trans
        (DetRun.single false M w _root_.rfl (fun b => hback_done (t + 1) (by omega) (c - 1) b
          (st' + tz c + 1 + tz c))) _root_.rfl
      simpa only [show tz c + 1 + tz c + 1 = 2 * tz (v - t) + 2 by dsimp only [c]; omega,
        show c - 1 = v - (t + 1) by dsimp only [c]; omega, Nat.cast_add, Nat.cast_one,
        Finset.sum_range_succ,
        show st' + tz c + 1 + tz c + 1 =
          st + (∑ s ∈ Finset.range t, (2 * tz (v - s) + 2) + (2 * tz (v - t) + 2)) by
          dsimp only [st', c]; omega] using hchain)
  simpa only [Nat.cast_zero, Nat.sub_zero, Finset.range_zero, Finset.sum_empty, add_zero] using h

private theorem compileBit_spec {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNFSpec (bitMachine (K := K) pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩) 9 6 0
      (.lit pos (.bit t₁ t₂)) := by
  intro w hw env cfg L hst hvalid
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  let tS : Fin (K + 2) := ⟨K + 1, by omega⟩
  set M := bitMachine (K := K) pos t₁ t₂ t0 tS
  set u := t₁.eval env; set v := t₂.eval env
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (by omega)
  have hn_lt : w.length - 1 < 2 ^ L := Nat.lt_size_self (w.length - 1)
  have hu_lt : u < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₁.eval_lt hw env)) hn_lt
  have hv_lt : v < 2 ^ L := lt_of_le_of_lt (Nat.le_sub_one_of_lt (t₂.eval_lt hw env)) hn_lt
  have hpre := compileBit_prefix_run hm pos t₁ t₂ hw hst hvalid
  by_cases hvL : v < L
  · set decSteps := ∑ t ∈ Finset.range v, (2 * tz (v - t) + 2)
    have hdec_le : decSteps ≤ 4 * L + 2 * v := by
      have hsum : decSteps = 2 * (∑ t ∈ Finset.range v, tz (v - t)) + 2 * v := by
        simp only [decSteps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul, Nat.mul_comm v 2]
      have htz := sum_tz_le hv_lt le_rfl; omega
    have hTle : (2 * L + 2) + decSteps + L + 1 ≤ 9 * L + 6 := by omega
    let stEnd := cfg.steps + 2 * L + 2 + decSteps + L
    let endCfg : RandomAccessAltCfg (K + 2) BitState :=
      { (bitRewCfg cfg tS L u .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd) with
        state := if (u.testBit v == pos) then .acc else .rej, steps := stEnd + 1 }
    have hfinal (b : Bool) : M.next w b
        (bitRewCfg cfg tS L u .decScan (v : ℤ) (L : ℤ) (bitFlippedTape L 0 L) stEnd) = endCfg := by
      have hfinal_none : bitFlippedTape L 0 L (L : ℤ) = none := by
        simp only [bitFlippedTape, lt_irrefl, and_false, ↓reduceIte]
        exact tapeBits_none (by omega)
      have hfinal_u : tapeBits L u (v : ℤ) = some (u.testBit v) := tapeBits_at hvL
      have hbeq : (some (u.testBit v) == some true) = u.testBit v := by
        cases u.testBit v <;> decide
      exact stayAction_next M w b _ _ (Or.inl _root_.rfl)
        (by simp only [M, bitRewCfg, ↓reduceIte, hfinal_none, hfinal_u, hbeq])
    have hrun : DetExRun M w ((2 * L + 2) + decSteps + L + 1) cfg endCfg := by
      have hdec := compileBit_decLoop pos t₁ t₂ t0 tS w cfg L u v hv_lt v hvL le_rfl
        (cfg.steps + 2 * L + 2)
      rw [Nat.sub_self] at hdec
      have hscan := compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u v 0 L le_rfl
        (fun _ _ => Nat.zero_testBit _) (cfg.steps + 2 * L + 2 + decSteps)
      exact ((hpre.trans hdec _root_.rfl).trans hscan _root_.rfl).trans
        (DetRun.single false M w _root_.rfl hfinal) _root_.rfl
    exact halted_detPrefix_spec M w (u.testBit v == pos) hTle hrun
      (by dsimp only [endCfg]; cases (u.testBit v == pos) <;> rfl)
  · have hbit_false : u.testBit v = false :=
      Nat.testBit_lt_two_pow (hu_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hres_eq : (u.testBit v == pos) = !pos := by rw [hbit_false]; cases pos <;> decide
    set decSteps := ∑ t ∈ Finset.range (L - 1), (2 * tz (v - t) + 2)
    set lastC := v - (L - 1)
    have hlastC_pos : 0 < lastC := by omega
    have hlastC_lt : lastC < 2 ^ L := lt_of_le_of_lt (Nat.sub_le _ _) hv_lt
    have htz_last : tz lastC < L := tz_lt_of_lt_two_pow hlastC_pos hlastC_lt
    have hdec_le : decSteps + tz lastC ≤ 7 * L := by
      have hsum : decSteps = 2 * (∑ t ∈ Finset.range (L - 1), tz (v - t)) + 2 * (L - 1) := by
        simp only [decSteps, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul, Nat.mul_comm (L - 1) 2]
      have htz := sum_tz_le hv_lt (by omega : L - 1 ≤ v); omega
    have hTle : (2 * L + 2) + decSteps + tz lastC + 2 ≤ 9 * L + 6 := by omega
    let stBack := cfg.steps + 2 * L + 2 + decSteps + tz lastC + 1
    let backCfg := bitRewCfg cfg tS L u .decBack (L : ℤ) ((tz lastC : ℤ) - 1)
      (tapeBits L (lastC - 1)) stBack
    let endCfg : RandomAccessAltCfg (K + 2) BitState :=
      { backCfg with state := if !pos then .acc else .rej, steps := stBack + 1 }
    have hflip_last (b : Bool) : M.next w b (bitRewCfg cfg tS L u .decScan ((L - 1 : ℕ) : ℤ)
        (tz lastC : ℤ) (bitFlippedTape L lastC (tz lastC))
        (cfg.steps + 2 * L + 2 + decSteps + tz lastC)) = backCfg := by
      simpa only [backCfg, stBack, show L - 1 + 1 = L by omega] using
        compileBit_flip_one pos t₁ t₂ t0 tS w cfg L u (L - 1) lastC hlastC_pos hlastC_lt b _
    have hfinal (b : Bool) : M.next w b backCfg = endCfg :=
      stayAction_next M w b backCfg _ (Or.inl _root_.rfl)
        (by simp only [M, backCfg, bitRewCfg,
          tapeBits_none (by omega : ¬ (0 ≤ (L : ℤ) ∧ (L : ℤ) < L))])
    have hrun : DetExRun M w ((2 * L + 2) + decSteps + tz lastC + 2) cfg endCfg := by
      have hdec := compileBit_decLoop pos t₁ t₂ t0 tS w cfg L u v hv_lt (L - 1) (by omega)
        (by omega) (cfg.steps + 2 * L + 2)
      have hscan := compileBit_scan_false pos t₁ t₂ t0 tS w cfg L u (L - 1) lastC (tz lastC)
        htz_last.le (fun _ hi => tz_testBit_lt hlastC_pos hi) (cfg.steps + 2 * L + 2 + decSteps)
      rw [show (2 * L + 2) + decSteps + tz lastC + 2 =
        (2 * L + 2) + decSteps + tz lastC + 1 + 1 by omega]
      exact (((hpre.trans hdec _root_.rfl).trans hscan _root_.rfl).trans
        (DetRun.single false M w _root_.rfl hflip_last) _root_.rfl).trans
        (DetRun.single false M w _root_.rfl hfinal) _root_.rfl
    exact halted_detPrefix_spec M w (u.testBit v == pos) hTle hrun
      (by dsimp only [endCfg]; rw [hres_eq]; cases !pos <;> rfl)

private def compileBit {K m : ℕ} (hm : m ≤ K) (pos : Bool) (t₁ t₂ : NNFTerm m) :
    CompiledNNF K m (.lit pos (.bit t₁ t₂)) where
  State := BitState
  fin := inferInstance
  M := bitMachine pos t₁ t₂ ⟨0, by omega⟩ ⟨K + 1, by omega⟩
  cL := 9
  c0 := 6
  alt := 0
  spec := compileBit_spec hm pos t₁ t₂

/-- Compositional compiler from any `NNF m` formula with `ψ.maxVars ≤ K` into a
`RandomAccessAltMachine (K + 2)`. -/
private def compileNNF {K : ℕ} : {m : ℕ} → (ψ : NNF m) → ψ.maxVars ≤ K → CompiledNNF K m ψ
  | _, .lit pos .falsum, _ => compileFalsum pos
  | _, .lit pos (.eq t₁ t₂), _ => compileCmp pos .eq t₁ t₂
  | _, .lit pos (.lt t₁ t₂), _ => compileCmp pos .lt t₁ t₂
  | _, .lit pos (.le t₁ t₂), _ => compileCmp pos .le t₁ t₂
  | _, .lit pos (.letter b t), _ => compileLetter pos b t
  | _, .lit pos (.bit t₁ t₂), h => compileBit h pos t₁ t₂
  | _, .and ψ₁ ψ₂, h =>
    compileBin true (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .or ψ₁ ψ₂, h =>
    compileBin false (compileNNF ψ₁ (le_trans (le_max_left _ _) h))
      (compileNNF ψ₂ (le_trans (le_max_right _ _) h))
  | _, .ex ψ, h =>
    compileQuant false (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)
  | _, .all ψ, h =>
    compileQuant true (lt_of_lt_of_le (Nat.lt_of_succ_le ψ.le_maxVars) h) (compileNNF ψ h)

/-! #### `findMax` prefix machine (`n < 2` finite dispatch + `O(log n)` binary search for `n - 1`)
-/

private inductive FindMaxState where
  | fm (q : FindMaxSt)
  | acc
  | rej
  deriving DecidableEq

private instance : Finite FindMaxState :=
  Finite.of_equiv (FindMaxSt ⊕ Bool)
    { toFun
        | .inl q => .fm q
        | .inr true => .acc
        | .inr false => .rej
      invFun
        | .fm q => .inl q
        | .acc => .inr true
        | .rej => .inr false
      left_inv := by rintro (q | (_ | _)) <;> rfl
      right_inv := by rintro (q | _ | _) <;> rfl }

/-- Top-level `RandomAccessAltMachine` deciding `A` for any `FO(≤, BIT)` sentence `φ` and
finite-length bits `(b0, b10, b11)` for lengths `0` and `1`. -/
private def foSentenceMachine {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool) (C : CompiledNNF K 0 ψ) :
    RandomAccessAltMachine (K + 2) (FindMaxState ⊕ C.State) :=
  let t0 : Fin (K + 2) := ⟨0, by omega⟩
  { q₀ := .inl (.fm .checkZero)
    kind
      | .inl .acc => .accept
      | .inl .rej => .reject
      | .inl (.fm _) => .existential
      | .inr q => C.M.kind q
    tr q ib is ws b := match q with
      | .inl (.fm q') =>
        findMaxAction b0 b10 b11 t0 (fun s => .inl (.fm s)) (.inl .acc) (.inl .rej)
          (.inr C.M.q₀) q' ib is ws
      | .inl .acc => stayAction (.inl .acc) is ws
      | .inl .rej => stayAction (.inl .rej) is ws
      | .inr q' =>
        let a := C.M.tr q' ib is ws b
        { nextState := .inr a.nextState, indexWrite := a.indexWrite,
          indexDir := a.indexDir, workWrite := a.workWrite, workDir := a.workDir } }

private theorem foSentenceMachine_findMaxSpec {K : ℕ} {ψ : NNF 0} (b0 b10 b11 : Bool)
    (C : CompiledNNF K 0 ψ) :
    FindMaxSpec (foSentenceMachine b0 b10 b11 C) b0 b10 b11 ⟨0, by omega⟩
      (fun s => .inl (.fm s)) (.inl .acc) (.inl .rej) (.inr C.M.q₀) where
  q₀_eq := rfl
  kind_embed _ := rfl
  kind_acc := rfl
  kind_rej := rfl
  tr_embed _ _ _ _ _ := rfl

/-- **`LH ⊆ BoundedAltLogTime`**: every ordered `FO(≤, BIT)` language is decided in constant
alternations and `O(log n)` time by a finite-state `RandomAccessAltMachine`. -/
private theorem LH_subset_BoundedAltLogTime {α : Type} (enc : α ↪ List Bool) :
    LH enc ⊆ BoundedAltLogTime enc := by
  classical
  rintro A ⟨φ, hφ⟩
  let ψ : NNF 0 := NNF.ofBoundedFormula true φ
  let K := ψ.maxVars
  let C : CompiledNNF K 0 ψ := compileNNF ψ le_rfl
  let b0 : Bool := decide (∃ a, enc a = [] ∧ a ∈ A)
  let b10 : Bool := decide (∃ a, enc a = [false] ∧ a ∈ A)
  let b11 : Bool := decide (∃ a, enc a = [true] ∧ a ∈ A)
  let M := foSentenceMachine b0 b10 b11 C
  have hfm := foSentenceMachine_findMaxSpec b0 b10 b11 C
  have : Finite (FindMaxState ⊕ C.State) := letI := C.fin; inferInstance
  refine ⟨K + 2, FindMaxState ⊕ C.State, inferInstance, M,
    C.cL + 6, C.c0 + 6, C.alt + 1, fun a => ?_⟩
  set w := enc a with hw_def
  set Ttot := (C.cL + 6) * (Nat.log2 w.length + 1) + (C.c0 + 6)
  change M.RunsInTimeAndAlt w Ttot (C.alt + 1) ∧ (a ∈ A ↔ M.AcceptsWithin w Ttot M.initCfg)
  have hmem_dec {w₀ : List Bool} (hw₀ : enc a = w₀) :
      a ∈ A ↔ decide (∃ a', enc a' = w₀ ∧ a' ∈ A) = true := by
    simp only [decide_eq_true_eq]
    exact ⟨fun ha => ⟨a, hw₀, ha⟩, fun ⟨a', ha', h⟩ => enc.injective (ha'.trans hw₀.symm) ▸ h⟩
  by_cases hshort : w.length < 2
  · rcases hw_eq : w with _ | ⟨bFirst, _ | ⟨_, _⟩⟩
    · obtain ⟨hrunsS, haccS⟩ := findMax_short hfm (w := []) (Ttot := Ttot) (by
          dsimp only [Ttot]
          omega) (by decide)
      exact ⟨fun coins hc => ⟨(hrunsS coins hc).1, (hrunsS coins hc).2.trans (Nat.zero_le _)⟩,
        (hmem_dec (hw_def.symm.trans hw_eq)).trans haccS.symm⟩
    · obtain ⟨hrunsS, haccS⟩ := findMax_short hfm (w := [bFirst]) (Ttot := Ttot) (by
          dsimp only [Ttot]
          omega) (by
          simp only [List.length_singleton]
          decide)
      refine ⟨fun coins hc => ⟨(hrunsS coins hc).1, (hrunsS coins hc).2.trans (Nat.zero_le _)⟩, ?_⟩
      cases bFirst <;> exact (hmem_dec (hw_def.symm.trans hw_eq)).trans haccS.symm
    · rw [hw_eq] at hshort
      simp only [List.length_cons] at hshort
      omega
  · have hw : 2 ≤ w.length := by omega
    set L := Nat.size (w.length - 1)
    have hem := embed_machine_sim C.M M Sum.inr (fun _ => rfl) (fun _ _ _ _ _ => rfl) w
    let rootCfg : RandomAccessAltCfg (K + 2) C.State :=
      { state := C.M.q₀, indexTape := fun _ => none, indexPos := 0,
        workTapes := fun j =>
          if j = ⟨0, by omega⟩ then tapeBits L (w.length - 1) else fun _ => none,
        workTapePos := fun _ => 0, steps := 6 * L + 4 }
    have hroot_valid : ValidEnvCfg K 0 L w.length Fin.elim0 rootCfg :=
      ⟨rfl, fun _ => rfl, rfl, fun _ => by simp only [rootCfg, ↓reduceIte], fun r => r.elim0,
        fun j hj => ⟨rfl, fun _ => by
          simp only [rootCfg, show j ≠ ⟨0, by omega⟩ from fun h => by
            have := congrArg Fin.val h
            dsimp only at this
            omega, ↓reduceIte]⟩⟩
    have hTge : (6 * L + 4) + (C.cL * L + C.c0) ≤ Ttot := by
      have hL_le : L ≤ Nat.log2 w.length + 1 :=
        Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le _ _) Nat.lt_log2_self)
      dsimp only [Ttot]
      nlinarith [Nat.mul_le_mul_left (C.cL + 6) hL_le]
    obtain ⟨hrunsC, haccC⟩ := C.spec w hw Fin.elim0 rootCfg rfl hroot_valid
    have hprefix : DetExRun M w (6 * L + 4) M.initCfg (mapCfgState Sum.inr rootCfg) :=
      findMax_prefix hfm hw
    have hseq := hprefix.seq_spec hTge
      ⟨fun coins hc => by
        obtain ⟨hhC, haC⟩ := hrunsC coins hc
        rw [hem.2.1, hem.2.2.1]
        exact ⟨by simpa only [RandomAccessAltMachine.IsHalted, mapCfgState, M,
          foSentenceMachine] using hhC, haC⟩,
       (hem.2.2.2 _ _).trans haccC⟩
    refine ⟨fun coins hc => ⟨(hseq.1 coins hc).1,
      (hseq.1 coins hc).2.trans (by split_ifs <;> omega)⟩, ?_⟩
    rw [hseq.2, hφ a (hw_def ▸ hw),
      (by simpa only [↓reduceIte] using NNF.eval_ofBoundedFormula hw true φ Fin.elim0 :
        ψ.eval w hw Fin.elim0 ↔ _)]
    simp only [Sentence.Realize, Formula.Realize]
    rw [Subsingleton.elim (default : Empty → _) Empty.elim,
      Subsingleton.elim (default : Fin 0 → _) Fin.elim0]
    exact Iff.rfl

end FOToMachine

/-- **Barrington–Immerman–Straubing (1990) Machine Characterization of `LH`**
[BarringtonImmermanStraubing1990], [Immerman1999, Theorem 5.30]:
for every binary encoding `enc : α ↪ List Bool`, constant-alternation logarithmic random-access
time (`BoundedAltLogTime enc`) equals ordered first-order logic with `BIT` (`LH enc`).

Scope: formalizes the binary-word (`wordLanguage Bool`) case matching `Cslib.Complexity.LH` and
[BarringtonImmermanStraubing1990]; [Immerman1999, Theorem 5.30] is stated more generally over
arbitrary finite relational vocabularies `τ` via `bin(A)`. -/
theorem BoundedAltLogTime_eq_LH {α : Type} (enc : α ↪ List Bool) :
    BoundedAltLogTime enc = LH enc :=
  Set.Subset.antisymm (BoundedAltLogTime_subset_LH enc) (LH_subset_BoundedAltLogTime enc)

end Cslib.Complexity
