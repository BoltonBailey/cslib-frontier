/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsModules
import Mathlib.Tactic.IntervalCases

/-!
# Nested capped moves as counter programs with calls

A test hierarchy for `Turing.CounterProgram.WithCalls.Tour`, independent of any application. A
*move* is a partial bijection between ports at a cursor and tokens at a cursor. Level `0` is given
by primitives. Level `j + 1` replaces a port by a word of ports of level `j`: the run of a start
follows the moves of level `j` along the word, and forgets their tokens, so the composition is no
longer injective. Its token is the position of the start among the at most `K` starts of the
tree of the last state: the capped move `Turing.CounterProgram.WithCalls.Tour.capMove`
(`CslibFrontierTests.WithCallsTour.Lift.lift`).

One program (`CslibFrontierTests.WithCallsTour.prog`, or any program with its
`CslibFrontierTests.WithCallsTour.Bodies`) runs the moves of every level in both directions.
The cursor, the level and a *trail* of the nodes of all running tours are global registers.
The tour of level `j` (procedure `1`) calls the edge procedure (`0`), which calls the
move of level `j - 1` (procedure `2`), which is a primitive at level `0` and the tour otherwise.
`CslibFrontierTests.WithCallsTour.holds` proves the specifications by induction on
`3 * level + procedure`, the tour by the module theorem
`Turing.CounterProgram.WithCalls.Tour.move_holdsAt` from the specification of the edge procedure,
and `CslibFrontierTests.WithCallsTour.move_holds` states that the move of
level `j` restores the cursor within the budget `(3 * j + 2) * c₀`, where
`c₀ = 16 * (2 * s + 1) + 1` and `4 * K + 9 ≤ 2 ^ s`: no waiting local register depends on the
cursor, the level, the trail or the length of the words. Only the widths `W` and `G` of the running
frame and of the global registers grow with them. The primitives are given by their values
(`CslibFrontierTests.WithCallsTour.Laws`), not built, so the hypotheses of the edge procedure
(`Turing.CounterProgram.WithCalls.Tour.EdgeHyp`) are met only under `Laws`, a valid move of level
`0` and the bounds on `s`, `sV`, `X` and `J`.

This is a temporary usability client of the tour module until the instance data of W7 (#9624)
runs the tours with real primitives. It is public because the nested capped digit of #17506 is
tested on top of it.
-/

@[expose] public section

namespace CslibFrontierTests.WithCallsTour

open Turing CounterProgram WithCalls Tour Move

attribute [-simp] List.getD_eq_getElem?_getD

/-! ### Lifting a move along words

The tour of one level of a nested construction: from a start with port `p`, read the word
`word p` letter by letter, moving the cursor up by the move of the level below at each
letter. Its capped move `lift` is the move of the next level, and `lev` iterates this. -/

namespace Lift

variable {σ : Type*}

/-- A start with a port, a node with the letters that remain, and a node after a move of the
level below, with its token. -/
inductive Node
  | start (p : ℕ)
  | rdy (w : List ℕ)
  | got (q : ℕ) (w : List ℕ)

/-- The tour of a level, with words of length at most `m` and the move `M` of the level below.
Candidates below `K` name starts, the next `K` name a move with a token. -/
def tour (K m : ℕ) (word : ℕ → List ℕ) (M : Move σ) : Tour σ Node where
  step
    | (x, .start p) => some (x, .rdy (word p))
    | (_, .rdy []) => none
    | (x, .rdy (c :: w)) => (M.up c x).map fun r => (r.2, .got r.1 w)
    | (x, .got _ w) => some (x, .rdy w)
  pre
    | (_, .start _), _ => none
    | (y, .rdy w), i => if i < K then (if word i = w then some (y, .start i) else none)
        else some (y, .got (i - K) w)
    | (y, .got q w), _ => (M.down q y).map fun r => (r.2, .rdy (r.1 :: w))
  nc
    | .start _ => 0
    | .rdy w => if w.length < m then 2 * K else K
    | .got _ _ => 1
  idx
    | .start p => p
    | .rdy _ => 0
    | .got q _ => K + q
  mark
    | .start _ => true
    | _ => false
  final
    | .rdy [] => true
    | _ => false

/-- The port of a start. -/
def port : Node → ℕ
  | .start p => p
  | .rdy w => w.headD 0
  | .got q _ => q

/-- The nodes that occur, also in no run from a start. -/
def NodeOK (K m : ℕ) : Node → Prop
  | .start p => p < K
  | .rdy w => w.length ≤ m ∧ ∀ c ∈ w, c < K
  | .got q w => q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K

/-- Legal states: a cursor satisfying `Q` and a node that occurs. -/
def Legal (K m : ℕ) (Q : σ → Prop) (z : σ × Node) : Prop := Q z.1 ∧ NodeOK K m z.2

/-- The words of ports. -/
def WordOK (K m : ℕ) (word : ℕ → List ℕ) : Prop :=
  ∀ p < K, (word p).length ≤ m ∧ ∀ c ∈ word p, c < K

variable {K m : ℕ} {word : ℕ → List ℕ} {M : Move σ} {Q : σ → Prop}

theorem sound (hM : M.Valid K Q) (hw : WordOK K m word) : (tour K m word M).Sound (Legal K m
    Q) where
  step_eq := by
    rintro ⟨y, p | w | ⟨q, w⟩⟩ ⟨x, k⟩ i ⟨hQ, hP⟩ hi hx
    · simp [tour] at hi
    · simp only [tour] at hx
      split at hx
      · split at hx
        · next h₁ h₂ => cases hx; simp [tour, h₂]
        · simp at hx
      · next h => cases hx; simp [tour]; omega
    · obtain rfl : i = 0 := by simpa [tour] using hi
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      simp [tour, (hM.down_eq hP.1 hQ hd).2.2]
  pre_eq := by
    rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ ⟨y, k⟩ ⟨hQ, hP⟩ hs
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      have hp : p < K := hP
      simp only [tour, hp, ↓reduceIte, and_true]
      split <;> omega
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      simp [tour, (hM.up_eq (hP.2 c (by simp)) hQ hu).2.2]
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨hq, hw', -⟩ := hP
      simp [tour, hw']
      omega
  pre_legal := by
    rintro ⟨y, p | w | ⟨q, w⟩⟩ ⟨x, k⟩ i ⟨hQ, hP⟩ hi hx
    · simp [tour] at hi
    · simp only [tour] at hx hi
      split at hx
      · split at hx
        · cases hx; exact ⟨hQ, by simpa [NodeOK]⟩
        · simp at hx
      · next hK =>
        cases hx
        split at hi
        · next h => exact ⟨hQ, show i - K < K by omega, h, hP.2⟩
        · omega
    · simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hP.1 hQ hd
      refine ⟨hQ', hP.2.1, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hp
      · exact hP.2.2 c hc
  step_legal := by
    rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ ⟨y, k⟩ ⟨hQ, hP⟩ hs
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hQ, hw p hP⟩
    · simp [tour] at hs
    · simp only [tour, Option.map_eq_some_iff] at hs
      obtain ⟨⟨q, y'⟩, hu, hs⟩ := hs
      cases hs
      obtain ⟨hq, hQ', -⟩ := hM.up_eq (hP.2 c (by simp)) hQ hu
      exact ⟨hQ', hq,
        by have := hP.1; simp only [List.length_cons] at this; omega,
        fun e he => hP.2 e (by simp [he])⟩
    · simp only [tour, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact ⟨hQ, hP.2.1.le, hP.2.2⟩
  mark_nc := by
    rintro (p | w | ⟨q, w⟩) h <;> simp [tour] at h ⊢

/-- The height of the tree of a node. -/
def height (m : ℕ) : Node → ℕ
  | .start _ => 1
  | .rdy w => 2 * (m - w.length) + 2
  | .got _ w => 2 * (m - w.length) + 1

theorem below (hM : M.Valid K Q) {h : ℕ} {y : σ × Node} (hy : Legal K m Q y)
    (hh : height m y.2 ≤ h) : (tour K m word M).Below h y := by
  induction h generalizing y with
  | zero => obtain ⟨y, p | w | ⟨q, w⟩⟩ := y <;> simp [height] at hh
  | succ h ih =>
    obtain ⟨y, p | w | ⟨q, w⟩⟩ := y
    · exact .inl rfl
    · refine .inr fun i hi x hx => ?_
      simp only [tour] at hx hi
      split at hx
      · split at hx
        · cases hx; exact ih ⟨hy.1, by simpa [NodeOK]⟩ (by simp only [height] at hh ⊢; omega)
        · simp at hx
      · next hK =>
        cases hx
        split at hi
        · next hw =>
          exact ih ⟨hy.1, show NodeOK K m (.got _ w) from ⟨by omega, hw, hy.2.2⟩⟩
            (by simp only [height] at hh ⊢; omega)
        · omega
    · refine .inr fun i hi x hx => ?_
      simp only [tour, Option.map_eq_some_iff] at hx
      obtain ⟨⟨p, x'⟩, hd, hx⟩ := hx
      cases hx
      obtain ⟨hp, hQ', -⟩ := hM.down_eq hy.2.1 hy.1 hd
      refine ih ⟨hQ', hy.2.2.1, fun c hc => ?_⟩ ?_
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact hp
        · exact hy.2.2.2 c hc
      · have := hy.2.2.1
        simp only [height, List.length_cons] at hh ⊢
        omega

theorem ends (hM : M.Valid K Q) (hw : WordOK K m word) {z : σ × Node} (hz : Legal K m Q z) :
    ∃ n y, (tour K m word M).stepN n z = some y ∧ (tour K m word M).step y = none := by
  have key : ∀ (w : List ℕ) (x : σ), Q x → (∀ c ∈ w, c < K) →
      ∃ n y, (tour K m word M).stepN n (x, .rdy w) = some y ∧
        (tour K m word M).step y = none := by
    intro w
    induction w with
    | nil => exact fun x _ _ => ⟨0, _, rfl, rfl⟩
    | cons c w ih =>
      intro x hQ hw
      rcases hu : M.up c x with _ | ⟨q, y⟩
      · exact ⟨0, _, rfl, by simp [tour, hu]⟩
      · obtain ⟨n, z, hz, hz'⟩ := ih y (hM.up_eq (hw c (by simp)) hQ hu).2.1
          fun e he => hw e (by simp [he])
        refine ⟨n + 2, z, ?_, hz'⟩
        rw [Tour.stepN_succ', show (tour K m word M).step (x, .rdy (c :: w)) = some (y, .got q w) by
          simp [tour, hu], Option.bind_some, Tour.stepN_succ']
        exact hz
  obtain ⟨x, p | w | ⟨q, w⟩⟩ := z
  · obtain ⟨n, y, h, h'⟩ := key _ x hz.1 (hw p hz.2).2
    exact ⟨n + 1, y, by rw [Tour.stepN_succ']; exact h, h'⟩
  · exact key w x hz.1 hz.2.2
  · obtain ⟨n, y, h, h'⟩ := key w x hz.1 hz.2.2.2
    exact ⟨n + 1, y, by rw [Tour.stepN_succ']; exact h, h'⟩

theorem hyp (hM : M.Valid K Q) (hw : WordOK K m word) :
    (tour K m word M).Hyp (Legal K m Q) Q .start (.rdy []) port K (2 * K + 1) (2 * m + 2) where
  sound := sound hM hw
  nc_le := by rintro ⟨x, p | w | ⟨q, w⟩⟩ _ <;> simp only [tour] <;> (try split) <;> omega
  idx_le := by
    rintro ⟨x, p | w | ⟨q, w⟩⟩ ⟨-, h⟩ <;> simp only [tour, NodeOK] at h ⊢ <;> omega
  base h := h.1
  start_legal hx hp := ⟨hx, hp⟩
  start_mark _ := rfl
  port_start := by
    rintro ⟨x, p | w | ⟨q, w⟩⟩ ⟨-, h⟩ hm <;> simp [tour] at hm
    exact ⟨rfl, h⟩
  sink_legal hx := ⟨hx, by simp [NodeOK]⟩
  sink_step _ := rfl
  sink_final := rfl
  final_sink := by rintro ⟨x, p | (_ | ⟨c, w⟩) | ⟨q, w⟩⟩ - h <;> simp [tour] at h ⊢
  port_eq _ := rfl
  below {y} hy _ := below hM hy (by obtain ⟨x, p | w | ⟨q, w⟩⟩ := y <;> simp [height]; omega)
  ends hz := ends hM hw hz

/-- The move of the next level: the capped move of the tour. -/
noncomputable def lift (K m : ℕ) (word : ℕ → List ℕ) (M : Move σ) : Move σ :=
  (tour K m word M).capMove (2 * m + 2) K .start (.rdy [])

theorem lift_valid (hM : M.Valid K Q) (hw : WordOK K m word) : (lift K m word M).Valid K Q :=
  Tour.capMove_valid (hyp hM hw)

/-- The moves of the levels: level `0` is `M₀`, level `j + 1` lifts level `j` with the words
`word (j + 1)`. -/
noncomputable def lev (K m : ℕ) (word : ℕ → ℕ → List ℕ) (M₀ : Move σ) : ℕ → Move σ
  | 0 => M₀
  | j + 1 => lift K m (word (j + 1)) (lev K m word M₀ j)

theorem lev_valid {word : ℕ → ℕ → List ℕ} {M₀ : Move σ} (hM : M₀.Valid K Q)
    (hw : ∀ j, WordOK K m (word j)) (j : ℕ) : (lev K m word M₀ j).Valid K Q := by
  induction j with
  | zero => exact hM
  | succ j ih => exact lift_valid ih (hw _)

end Lift

open Lift

variable {K m : ℕ} {wd : ℕ → List ℕ} {M : Move ℕ} {Q : ℕ → Prop}

/-! ### The trail -/

/-- The digits of a node, ending with the only `0`. -/
def dig : Node → List ℕ
  | .start p => [1, p + 1, 0]
  | .rdy w => 2 :: w.map (· + 1) ++ [0]
  | .got q w => 3 :: (q + 1) :: w.map (· + 1) ++ [0]

/-- The number with the digits `l` in base `b` below the number `e`. -/
def push (b : ℕ) (l : List ℕ) (e : ℕ) : ℕ := l.foldr (fun d e => d + b * e) e

/-- Read letters until the digit `0`, at most `f` of them. -/
def readW (b : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, T => ([], T)
  | f + 1, T => if T % b = 0 then ([], T / b) else
      ((T % b - 1) :: (readW b f (T / b)).1, (readW b f (T / b)).2)

/-- The node at the bottom of a trail, and the rest. -/
def parse (b m T : ℕ) : Option (Node × ℕ) :=
  if T % b = 1 then some (.start (T / b % b - 1), T / b / b / b)
  else if T % b = 2 then some (.rdy (readW b (m + 1) (T / b)).1, (readW b (m + 1) (T / b)).2)
  else if T % b = 3 then
    some (.got (T / b % b - 1) (readW b (m + 1) (T / b / b)).1, (readW b (m + 1) (T / b / b)).2)
  else none

theorem push_nil (b e : ℕ) : push b [] e = e := rfl

theorem push_cons (b d : ℕ) (l : List ℕ) (e : ℕ) : push b (d :: l) e = d + b * push b l e := rfl

theorem digit {b d y : ℕ} (h : d < b) : (d + b * y) % b = d ∧ (d + b * y) / b = y := by
  have hb : 0 < b := by omega
  refine ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h], ?_⟩
  rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt h, Nat.zero_add]

theorem readW_push {b : ℕ} (hb : 0 < b) {w : List ℕ} (hw : ∀ c ∈ w, c + 1 < b) {f e : ℕ}
    (hf : w.length ≤ f) : readW b (f + 1) (push b (w.map (· + 1) ++ [0]) e) = (w, e) := by
  induction w generalizing f with
  | nil =>
    rw [List.map_nil, List.nil_append, push_cons, push_nil, readW, (digit hb).1, ite_eq_left rfl,
      (digit hb).2]
  | cons c w ih =>
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have hc := hw c (by simp)
    rw [List.map_cons, List.cons_append, push_cons, readW, (digit hc).1, (digit hc).2,
      ite_eq_right (by omega), ih (fun c hc => hw c (by simp [hc])) (by simp at hf; omega)]
    simp

theorem parse_push {n : Node} (hn : NodeOK K m n) (e : ℕ) :
    parse (K + 4) m (push (K + 4) (dig n) e) = some (n, e) := by
  have hb : 0 < K + 4 := by omega
  cases n with
  | start p =>
    have hp : p < K := hn
    rw [dig, push_cons, push_cons, push_cons, push_nil, parse, (digit (by omega)).1,
      ite_eq_left rfl, (digit (by omega)).2, (digit (by omega)).1, (digit (by omega)).2,
      (digit hb).2]
    simp
  | rdy w =>
    rw [dig, List.cons_append, push_cons, parse, (digit (by omega)).1, ite_eq_right (by omega),
      ite_eq_left rfl, (digit (by omega)).2,
      readW_push hb (fun c hc => by have := hn.2 c hc; omega) hn.1]
  | got q w =>
    have hn' : q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K := hn
    rw [dig, List.cons_append, List.cons_append, push_cons, push_cons, parse,
      (digit (by omega)).1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
      (digit (by omega)).2,
      (digit (by omega)).1, (digit (by omega)).2,
      readW_push hb (fun c hc => by have := hn'.2.2 c hc; omega) hn'.2.1.le]
    simp

theorem push_lt {b : ℕ} {l : List ℕ} (hl : ∀ d ∈ l, d < b) {e a : ℕ} (he : e < b ^ a) :
    push b l e < b ^ (l.length + a) := by
  induction l with
  | nil => simpa [push] using he
  | cons d l ih =>
    have hd := hl d (by simp)
    have := ih fun d hd => hl d (by simp [hd])
    simp only [push, List.foldr_cons, List.length_cons] at this ⊢
    rw [show l.length + 1 + a = (l.length + a) + 1 by omega, Nat.pow_succ]
    have : (l.foldr (fun d e => d + b * e) e) + 1 ≤ b ^ (l.length + a) := this
    nlinarith

theorem dig_lt {n : Node} (hn : NodeOK K m n) : ∀ d ∈ dig n, d < K + 4 := by
  cases n with
  | start p => have hp : p < K := hn; simp [dig]; omega
  | rdy w =>
    simp only [dig, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rintro d (rfl | ⟨c, hc, rfl⟩ | rfl | h)
    · omega
    · have := hn.2 c hc; omega
    · omega
    · simp at h
  | got q w =>
    have hn' : q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K := hn
    simp only [dig, List.cons_append, List.mem_cons, List.mem_append, List.mem_map]
    rintro d (rfl | rfl | ⟨c, hc, rfl⟩ | rfl | h)
    · omega
    · omega
    · have := hn'.2.2 c hc; omega
    · omega
    · simp at h

theorem dig_length {n : Node} (hn : NodeOK K m n) : (dig n).length ≤ m + 3 := by
  cases n with
  | start p => simp [dig]
  | rdy w => simpa [dig] using hn.1.trans (by omega)
  | got q w => have hn' : q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K := hn; simp [dig]; omega

/-! ### What the edge procedure computes -/

/-- No moves. -/
def noMove : Move ℕ := ⟨fun _ _ => none, fun _ _ => none⟩

/-- The new trail and the value of an edge query that needs no move of the level below. -/
def pure (K m : ℕ) (wd : ℕ → List ℕ) (k i T : ℕ) : ℕ × ℕ :=
  if k = 6 then (push (K + 4) (dig (.start i)) T, 0)
  else if k = 7 then (push (K + 4) (dig (.rdy [])) T, 0)
  else match parse (K + 4) m T with
    | none => (T, 0)
    | some (n, e) =>
      if k = 0 then
        match n with
        | .start p => (push (K + 4) (dig (.rdy (wd p))) e, 1)
        | .got _ w => (push (K + 4) (dig (.rdy w)) e, 1)
        | .rdy _ => (T, 0)
      else if k = 1 then
        match n with
        | .rdy w => if i < K then (if wd i = w then (push (K + 4) (dig (.start i)) e, 1) else (T,
            0))
            else (push (K + 4) (dig (.got (i - K) w)) e, 1)
        | _ => (T, 0)
      else if k = 2 then
        (T, if (tour K m wd noMove).mark n then 0 else (tour K m wd noMove).nc n + 1)
      else if k = 3 then (T, (tour K m wd noMove).idx n)
      else if k = 4 then (T, ((tour K m wd noMove).final n).toNat)
      else if k = 5 then (T, port n)
      else (e, 0)

/-- The move of the level below that an edge query needs: `0` for none, `1` the move with the
port, `2` the inverse move with the token, and its argument. -/
def act (K m k T : ℕ) : ℕ × ℕ :=
  match parse (K + 4) m T with
  | some (.rdy (c :: _), _) => if k = 0 then (1, c) else (0, 0)
  | some (.got q _, _) => if k = 1 then (2, q) else (0, 0)
  | _ => (0, 0)

/-- The new trail after a move of the level below with result `a`. -/
def after (K m a T : ℕ) : ℕ :=
  match parse (K + 4) m T with
  | some (.rdy (_ :: w), e) => push (K + 4) (dig (.got a w)) e
  | some (.got _ w, e) => push (K + 4) (dig (.rdy (a :: w))) e
  | _ => T

/-- The cursor, the trail and the value after an edge query. -/
def outcome (K m : ℕ) (wd : ℕ → List ℕ) (M : Move ℕ) (k i x T : ℕ) : ℕ × ℕ × ℕ :=
  if (act K m k T).1 = 0 then (x, pure K m wd k i T)
  else
    let o := if (act K m k T).1 = 1 then M.up (act K m k T).2 x else M.down (act K m k T).2 x
    if tok o = 0 then (x, T, 0) else (cur x o, after K m (tok o - 1) T, 1)

/-- The global registers hold the cursor, the trail with the node on top of `e`, and the level. -/
def R (K m j e : ℕ) (g : List ℕ) (z : ℕ × Node) : Prop :=
  g = [z.1, push (K + 4) (dig z.2) e, j] ∧ NodeOK K m z.2

/-- The global registers hold the cursor, the trail `e`, and the level. -/
def Rb (j e : ℕ) (g : List ℕ) (x : ℕ) : Prop := g = [x, e, j]

theorem act_eq {k T : ℕ} (h : (act K m k T).1 ≠ 0) :
    (k = 0 ∧ ∃ c w e, parse (K + 4) m T = some (.rdy (c :: w), e) ∧ act K m k T = (1, c)) ∨
      (k = 1 ∧ ∃ q w e, parse (K + 4) m T = some (.got q w, e) ∧ act K m k T = (2, q)) := by
  unfold act at h ⊢
  split at h
  · next c w e hp => split at h <;> simp_all
  · next q w e hp => split at h <;> simp_all
  · simp at h

theorem edge_ok (hM : M.Valid K Q) (hw : WordOK K m wd) {k i x T j e : ℕ} (hx : Q x)
    (hk : k ≤ 8) (h6 : k = 6 → i < K)
    (h1 : k = 1 → ∀ n e, parse (K + 4) m T = some (n, e) → i < (tour K m wd M).nc n) :
    EdgeOK (tour K m wd M) (R K m j e) (Rb j e) .start (.rdy []) port k i [x, T, j]
      [(outcome K m wd M k i x T).1, (outcome K m wd M k i x T).2.1, j]
      (outcome K m wd M k i x T).2.2 := by
  have hpure : (act K m k T).1 = 0 → outcome K m wd M k i x T = (x, pure K m wd k i T) :=
    fun h => by simp [outcome, h]
  by_cases hb : k = 6 ∨ k = 7
  · have ha : (act K m k T).1 = 0 := by
      by_contra h; rcases act_eq h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp at hb
    rw [hpure ha]
    rcases hb with rfl | rfl
    · rintro x' ⟨rfl, rfl, -⟩
      exact ⟨⟨by simp [pure], by have := h6 rfl; simpa [NodeOK] using this⟩, by simp [pure]⟩
    · rintro x' ⟨rfl, rfl, -⟩
      exact ⟨⟨by simp [pure], by simp [NodeOK]⟩, by simp [pure]⟩
  have hR : ∀ z, R K m j e [x, T, j] z → z.1 = x ∧ T = push (K + 4) (dig z.2) e ∧
      NodeOK K m z.2 ∧ parse (K + 4) m T = some (z.2, e) := by
    rintro z ⟨hg, hn⟩
    simp only [List.cons.injEq, and_true] at hg
    exact ⟨hg.1.symm, hg.2, hn, by rw [hg.2]; exact parse_push hn e⟩
  have hl : ∀ {w : List ℕ}, NodeOK K m (.rdy w) → w.length ≤ m ∧ ∀ c ∈ w, c < K := fun h => h
  have hg : ∀ {q : ℕ} {w : List ℕ}, NodeOK K m (.got q w) → q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K :=
    fun h => h
  interval_cases k
  all_goals try (exfalso; simp at hb; done)
  all_goals rintro ⟨x', n⟩ hz; obtain ⟨rfl, rfl, hn, hp⟩ := hR _ hz
  · cases n with
    | start p =>
      simp only [tour, outcome, act, hp, ↓reduceIte, pure, OfNat.zero_ne_ofNat, List.cons.injEq,
        and_true, true_and, one_ne_zero, and_false, R, Option.elim_some, and_self]
      exact hw p hn
    | rdy w =>
      cases w with
      | nil => simp [outcome, act, pure, hp, tour, R]
      | cons c w =>
        cases ho : M.up c x' with
        | none => simp [outcome, act, hp, tour, R, ho, tok]
        | some r =>
          obtain ⟨q, y⟩ := r
          simp [outcome, act, after, hp, tour, R, ho, tok, cur]
          have hn := hl hn
          exact ⟨(hM.up_eq (hn.2 c (by simp)) hx ho).1, by simp at hn; omega,
            fun c' hc' => hn.2 c' (by simp [hc'])⟩
    | got q w =>
      simp only [tour, outcome, act, hp, zero_ne_one, ↓reduceIte, pure, OfNat.zero_ne_ofNat,
        List.cons.injEq, and_true, true_and, one_ne_zero, and_false, R, Option.elim_some, and_self]
      exact ⟨(hg hn).2.1.le, (hg hn).2.2⟩
  · have hi := h1 rfl _ _ hp
    cases n with
    | start p => simp [outcome, act, pure, hp, tour, R]
    | rdy w =>
      rw [hpure (by cases w <;> simp [act, hp])]
      rw [show pure K m wd 1 i (push (K + 4) (dig (Node.rdy w)) e) = if i < K then
          (if wd i = w then (push (K + 4) (dig (.start i)) e, 1)
            else (push (K + 4) (dig (Node.rdy w)) e, 0))
          else (push (K + 4) (dig (.got (i - K) w)) e, 1) by simp [pure, hp]]
      simp only [tour] at hi ⊢
      split_ifs with h₁ h₂
      · simp [R, NodeOK] at h₂ ⊢; omega
      · simp [R]
      · simp only [R, Option.elim_some, and_true, true_and]
        have hn := hl hn
        change i - K < K ∧ w.length < m ∧ ∀ c ∈ w, c < K
        split_ifs at hi with h₃
        · exact ⟨by omega, h₃, hn.2⟩
        · omega
    | got q w =>
      cases ho : M.down q x' with
      | none => simp [outcome, act, hp, tour, R, ho, tok]
      | some r =>
        obtain ⟨p, y⟩ := r
        simp only [tour, ho, Option.map_some, outcome, act, hp, ↓reduceIte, OfNat.ofNat_ne_zero,
          tok, OfNat.ofNat_ne_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, cur, after,
          add_tsub_cancel_right, List.cons.injEq, and_true, R, Option.elim_some, and_self, true_and]
        have hn := hg hn
        change (p :: w).length ≤ m ∧ ∀ c ∈ p :: w, c < K
        refine ⟨by simp; omega, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨(hM.down_eq hn.1 hx ho).1, hn.2.2⟩
  all_goals rw [hpure (by unfold act; split <;> simp)]
  all_goals simp [pure, hp, Rb]
  all_goals rfl

/-! ### The program -/

/-- The edge procedure (number `0`), on the kind and the argument of a query, with the cursor,
the trail and the level in the global registers. A query that needs a move of the level below
zeroes its large local registers, lowers the level and calls procedure `2`. -/
def edgeBody : Stmt :=
  .seq (.load 2 1) <| .seq (.load 3 2) <| .seq (.prim 4 2 [.reg 0, .reg 2]) <|
  .ite (.reg 4) (.const 1)
    (.seq (.prim 5 4 [.reg 0, .reg 1, .reg 3, .reg 2]) <| .seq (.store 1 (.reg 5)) <|
      .seq (.prim 6 5 [.reg 0, .reg 1, .reg 3, .reg 2]) <| .assign 0 (.reg 6))
    (.seq (.prim 5 3 [.reg 0, .reg 2]) <| .seq (.store 2 (.sub (.reg 3) (.const 1))) <|
      .seq (.assign 1 (.const 0)) <| .seq (.assign 2 (.const 0)) <| .seq (.assign 3 (.const 0)) <|
      .seq (.call 6 2 [.sub (.reg 4) (.const 1), .reg 5]) <|
      .seq (.load 3 2) <| .seq (.store 2 (.add (.reg 3) (.const 1))) <|
      .ite (.reg 6) (.const 1) (.assign 0 (.const 0))
        (.seq (.load 2 1) <| .seq (.prim 7 6 [.sub (.reg 6) (.const 1), .reg 2]) <|
          .seq (.store 1 (.reg 7)) <| .assign 0 (.const 1)))

/-- The move of the current level (procedure `2`): by primitives at level `0`, else by the tour
(procedure `1`). -/
def lowBody : Stmt :=
  .seq (.load 2 2) <|
  .ite (.reg 2) (.const 1)
    (.seq (.load 3 0) <| .seq (.prim 4 0 [.reg 0, .reg 1, .reg 3]) <|
      .seq (.prim 5 1 [.reg 0, .reg 1, .reg 3]) <| .seq (.store 0 (.reg 5)) <| .assign 0 (.reg 4))
    (.seq (.assign 2 (.const 0)) (.call 0 1 [.reg 0, .reg 1]))

/-- The program: the edge procedure, the tour, and the move of a level. -/
def prog (prims : List Prim) (K : ℕ) : WithCalls := ⟨[edgeBody, moveBody 0 K, lowBody], prims⟩

/-- The program `P` has the edge procedure, the tour and the move of a level at `0`, `1` and `2`;
other procedures may use them. -/
structure Bodies (P : WithCalls) (K : ℕ) : Prop where
  edge : P.body 0 = edgeBody
  tour : P.body 1 = moveBody 0 K
  low : P.body 2 = lowBody

theorem prog_bodies (prims : List Prim) (K : ℕ) : Bodies (prog prims K) K := ⟨rfl, rfl, rfl⟩

/-- What the primitives compute. -/
structure Laws (P : WithCalls) (K m : ℕ) (word : ℕ → ℕ → List ℕ) (M₀ : Move ℕ) : Prop where
  tok {d a x : ℕ} {w : List Bool} : (P.prim 0).f ([d, a, x], w) = tok (M₀.go d a x)
  cur {d a x : ℕ} {w : List Bool} : (P.prim 1).f ([d, a, x], w) = cur x (M₀.go d a x)
  code {k T : ℕ} {w : List Bool} : (P.prim 2).f ([k, T], w) = (act K m k T).1
  arg {k T : ℕ} {w : List Bool} : (P.prim 3).f ([k, T], w) = (act K m k T).2
  newT {k i j T : ℕ} {w : List Bool} :
    (P.prim 4).f ([k, i, j, T], w) = (pure K m (word j) k i T).1
  val {k i j T : ℕ} {w : List Bool} : (P.prim 5).f ([k, i, j, T], w) = (pure K m (word j) k i T).2
  after {a T : ℕ} {w : List Bool} : (P.prim 6).f ([a, T], w) = after K m a T

/-- The tour of level `j`. -/
noncomputable def tr (K m : ℕ) (word : ℕ → ℕ → List ℕ) (M₀ : Move ℕ) (j : ℕ) : Tour ℕ Node :=
  tour K m (word j) (lev K m word M₀ (j - 1))

/-- The specification: procedure `0` answers the queries of the tour of the level, procedure `1`
runs that tour, procedure `2` is the move of the level. The cursor is below `X`, the trail of
level `j` below `(K + 4) ^ ((m + 3) * (J - j))`. The budget is `(3 * j + p) * c₀`. -/
noncomputable def spec (K m J X s : ℕ) (word : ℕ → ℕ → List ℕ) (M₀ : Move ℕ) : Spec where
  pre p g args := ∃ x T j k i, g = [x, T, j] ∧ args = [k, i] ∧ j ≤ J ∧ x < X ∧
    match p with
    | 0 => 1 ≤ j ∧ ((∃ e n, T = push (K + 4) (dig n) e ∧ NodeOK K m n ∧
        e < (K + 4) ^ ((m + 3) * (J - j)) ∧ (k ≤ 5 ∨ k = 8) ∧
        (k = 1 → i < (tr K m word M₀ j).nc n) ∧ i ≤ (tr K m word M₀ j).nc n) ∨
        (T < (K + 4) ^ ((m + 3) * (J - j)) ∧ (k = 6 ∧ i < K ∨ k = 7 ∧ i = 0)))
    | 1 => 1 ≤ j ∧ T < (K + 4) ^ ((m + 3) * (J - j)) ∧ k ≤ 1 ∧ i < K
    | 2 => T < (K + 4) ^ ((m + 3) * (J - j)) ∧ k ≤ 1 ∧ i < K
    | _ => False
  post p g args g' v :=
    match p with
    | 0 => ∀ e, EdgeOK (tr K m word M₀ (g.getD 2 0)) (R K m (g.getD 2 0) e) (Rb (g.getD 2 0) e)
        .start (.rdy []) port (args.getD 0 0) (args.getD 1 0) g g' v
    | 1 => (moveSpec (tr K m word M₀ (g.getD 2 0)) (2 * m + 2) K (· < X)
        (Rb (g.getD 2 0) (g.getD 1 0)) .start (.rdy []) 0).post 1 g args g' v
    | _ => g' = [cur (g.getD 0 0) ((lev K m word M₀ (g.getD 2 0)).go (args.getD 0 0)
          (args.getD 1 0) (g.getD 0 0)), g.getD 1 0, g.getD 2 0] ∧
        v = tok ((lev K m word M₀ (g.getD 2 0)).go (args.getD 0 0) (args.getD 1 0) (g.getD 0 0))
  need p g _ := (16 * (2 * s + 1) + 1) * (3 * g.getD 2 0 + p)

/-- The measure of the recursion. -/
def μ (p : ℕ) (g _ : List ℕ) : ℕ := 3 * g.getD 2 0 + p

/-! ### Steps with explicit registers -/

section Steps

variable {P : WithCalls} {w : List Bool} {W G n : ℕ} {g r g' r' : List ℕ}
  {Q : List ℕ × List ℕ → Prop} {st : Stmt}

theorem fitsV {sV : ℕ} (hW : 16 * (2 * sV + 1) ≤ W) (hG : 16 * (2 * sV + 1) ≤ G)
    (hg : Small 16 sV g) (hr : Small 16 sV r) : Fits W G (g, r) :=
  ⟨hg.width_le.trans hG, hr.width_le.trans hW⟩

theorem sLoad {i j : ℕ} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (g.getD j 0) = r') (k : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.load i j) st) Q :=
  Triple.seq (Triple.load fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

theorem sAssign {i : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (e.eval r) = r') (k : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.assign i e) st) Q :=
  Triple.seq (Triple.assign fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

theorem sAssignEnd {i : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i (e.eval r) = r') (k : Q (g, r')) :
    P.Triple w W G n (· = (g, r)) (.assign i e) Q :=
  Triple.assign fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, k⟩

theorem sPrim {i k : ℕ} {args : List Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g, r'))
    (he : write r i ((P.prim k).f (args.map (·.eval r), w)) = r')
    (c : P.Triple w W G n (· = (g, r')) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.prim i k args) st) Q :=
  Triple.seq (Triple.prim fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) c

theorem sStore {j : ℕ} {e : Expr} (h₁ : Fits W G (g, r)) (h₂ : Fits W G (g', r))
    (he : write g j (e.eval r) = g') (k : P.Triple w W G n (· = (g', r)) st Q) :
    P.Triple w W G n (· = (g, r)) (.seq (.store j e) st) Q :=
  Triple.seq (Triple.store fun _ _ h => by cases h; rw [he]; exact ⟨h₁, h₂, rfl⟩) k

end Steps

/-! ### Bounds -/

theorem act_le (k T : ℕ) : (act K m k T).1 ≤ 2 := by
  unfold act; split <;> (try split) <;> simp

theorem port_le {n : Node} (hn : NodeOK K m n) : port n ≤ K := by
  cases n with
  | start p => exact (show p < K from hn).le
  | rdy w => cases w with
    | nil => simp [port]
    | cons c w => exact (hn.2 c (by simp)).le
  | got q w => exact (show q < K ∧ w.length < m ∧ ∀ c ∈ w, c < K from hn).1.le

theorem trail_lt {J j e : ℕ} {n : Node} (hn : NodeOK K m n)
    (he : e < (K + 4) ^ ((m + 3) * (J - j))) :
    push (K + 4) (dig n) e < (K + 4) ^ ((m + 3) * (J - j + 1)) :=
  (push_lt (dig_lt hn) he).trans_le
    (Nat.pow_le_pow_right (by omega) (by have := dig_length hn; rw [Nat.mul_add]; omega))

section Proofs

variable {K m J X : ℕ} {word : ℕ → ℕ → List ℕ} {M₀ : Move ℕ}

/-- The outcome of a legal query: a legal cursor, a short trail and a small value. -/
theorem out_bound (hM₀ : M₀.Valid K (· < X)) (hw : ∀ j, WordOK K m (word j)) {x T j k i : ℕ}
    (hx : x < X)
    (hc : (∃ e n, T = push (K + 4) (dig n) e ∧ NodeOK K m n ∧
        e < (K + 4) ^ ((m + 3) * (J - j)) ∧ (k ≤ 5 ∨ k = 8) ∧
        (k = 1 → i < (tr K m word M₀ j).nc n) ∧ i ≤ (tr K m word M₀ j).nc n) ∨
        (T < (K + 4) ^ ((m + 3) * (J - j)) ∧ (k = 6 ∧ i < K ∨ k = 7 ∧ i = 0))) :
    (outcome K m (word j) (lev K m word M₀ (j - 1)) k i x T).1 < X ∧
      (outcome K m (word j) (lev K m word M₀ (j - 1)) k i x T).2.1 <
        (K + 4) ^ ((m + 3) * (J - j + 1)) ∧
      (outcome K m (word j) (lev K m word M₀ (j - 1)) k i x T).2.2 ≤ 2 * K + 2 := by
  have hM := lev_valid hM₀ hw (j - 1)
  have hT := hyp hM (hw j)
  set o := outcome K m (word j) (lev K m word M₀ (j - 1)) k i x T with ho
  have hres : ∀ e y, e < (K + 4) ^ ((m + 3) * (J - j)) → R K m j e [o.1, o.2.1, j] y →
      Legal K m (· < X) y → o.1 < X ∧ o.2.1 < (K + 4) ^ ((m + 3) * (J - j + 1)) := by
    rintro e y he ⟨hg, -⟩ hy
    simp only [List.cons.injEq, and_true] at hg
    rw [hg.1, hg.2]
    exact ⟨hy.1, trail_lt hy.2 he⟩
  rcases hc with ⟨e, n, rfl, hn, he, hk, h1, hi⟩ | ⟨he, hk⟩
  · have hT' : push (K + 4) (dig n) e < (K + 4) ^ ((m + 3) * (J - j + 1)) := trail_lt hn he
    have hok := edge_ok hM (hw j) (k := k) (i := i) (T := push (K + 4) (dig n) e) (x := x) (e :=
        e) (j := j) hx (by omega) (fun h => by omega)
      (fun h n' e' hp => by rw [parse_push hn] at hp; cases hp; exact h1 h)
    rw [← ho] at hok
    have hR : R K m j e [x, push (K + 4) (dig n) e, j] (x, n) := ⟨rfl, hn⟩
    have hz : Legal K m (· < X) (x, n) := ⟨hx, hn⟩
    have hgg : ∀ v, [o.1, o.2.1, j] = [x, push (K + 4) (dig n) e, j] → v = o.2.2 → v ≤ 2 * K + 2 →
        o.1 < X ∧ o.2.1 < (K + 4) ^ ((m + 3) * (J - j + 1)) ∧ o.2.2 ≤ 2 * K + 2 := by
      intro v hg hv hv'
      simp only [List.cons.injEq, and_true] at hg
      exact ⟨hg.1 ▸ hx, hg.2 ▸ hT', hv ▸ hv'⟩
    rcases hk with hk | rfl
    · interval_cases k
      · have := hok (x, n) hR
        cases hs : (tour K m (word j) (lev K m word M₀ (j - 1))).step (x, n) with
        | none => rw [hs] at this; exact hgg 0 this.1 this.2.symm (by omega)
        | some y =>
          rw [hs, Option.elim_some] at this
          have h' := hres e y he this.1 (hT.sound.step_legal hz hs)
          exact ⟨h'.1, h'.2, by omega⟩
      · have := hok (x, n) hR
        cases hs : (tour K m (word j) (lev K m word M₀ (j - 1))).pre (x, n) i with
        | none => rw [hs] at this; exact hgg 0 this.1 this.2.symm (by omega)
        | some y =>
          rw [hs, Option.elim_some] at this
          have h' := hres e y he this.1 (hT.sound.pre_legal hz (h1 rfl) hs)
          exact ⟨h'.1, h'.2, by omega⟩
      · obtain ⟨hg, hv⟩ := hok (x, n) hR
        refine hgg _ hg hv.symm ?_
        have := hT.nc_le hz
        split <;> simp at this ⊢; omega
      · obtain ⟨hg, hv⟩ := hok (x, n) hR
        exact hgg _ hg hv.symm ((hT.idx_le hz).trans (by omega))
      · obtain ⟨hg, hv⟩ := hok (x, n) hR
        exact hgg _ hg hv.symm (by
          have := Bool.toNat_le ((tour K m (word j) (lev K m word M₀ (j - 1))).final (x, n).2)
          omega)
      · obtain ⟨hg, hv⟩ := hok (x, n) hR
        exact hgg _ hg hv.symm (by have := port_le hn; simp; omega)
    · obtain ⟨hg, hv⟩ := hok (x, n) hR
      simp only [Rb, List.cons.injEq, and_true] at hg
      exact ⟨hg.1 ▸ hx, hg.2 ▸ he.trans_le (Nat.pow_le_pow_right (by omega) (by
        rw [Nat.mul_add]; omega)), by omega⟩
  · have hok := edge_ok hM (hw j) (k := k) (i := i) (T := T) (x := x) (e := T) (j :=
      j) hx (by omega) (fun h => by omega)
      (fun h => by omega)
    rw [← ho] at hok
    rcases hk with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hR, hv⟩ := hok x rfl
      have := hres T _ he hR ⟨hx, hi⟩
      exact ⟨this.1, this.2, by omega⟩
    · obtain ⟨hR, hv⟩ := hok x rfl
      have := hres T _ he hR ⟨hx, by simp [NodeOK]⟩
      exact ⟨this.1, this.2, by omega⟩

end Proofs

section Procs

variable {K m J X s sV W G : ℕ} {word : ℕ → ℕ → List ℕ} {M₀ : Move ℕ} {P : WithCalls}
  {w : List Bool}
  (hM₀ : M₀.Valid K (· < X)) (hw : ∀ j, WordOK K m (word j))
  (hP : Bodies P K) (hL : Laws P K m word M₀) (hW : 16 * (2 * sV + 1) ≤ W)
  (hG : 16 * (2 * sV + 1) ≤ G) (hs : 4 * K + 9 ≤ 2 ^ s) (hss : s ≤ sV) (hX : X ≤ 2 ^ sV)
  (hB : (K + 4) ^ ((m + 3) * (J + 1)) ≤ 2 ^ sV) (hJ : J < 2 ^ sV)
include hM₀ hw hP hL hW hG hs hss hX hB hJ

/-- Registers whose values are below `2 ^ sV` fit, from the bounds `hW` and `hG` in context. -/
local macro "vfits" : tactic => `(tactic| exact fitsV (by assumption) (by assumption)
  ⟨by simp only [List.length_cons, List.length_nil]; omega, by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; omega⟩
  ⟨by simp only [List.length_cons, List.length_nil]; omega, by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; omega⟩)

/-- Global registers whose values are below `2 ^ sV` fit, from the bounds `hW` and `hG` in
context. -/
local macro "wvfits" : tactic => `(tactic| exact (fitsV (r := []) (by assumption) (by assumption)
  ⟨by simp only [List.length_cons, List.length_nil]; omega, by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true]; omega⟩ ⟨by simp, by simp⟩).1)

local macro "ev" : tactic => `(tactic| simp [write, Expr.eval, List.getD_cons_succ,
  List.getD_cons_zero])

omit hM₀ hw hP hL hW hG hs hX hJ in
theorem pow_facts : 2 ^ s ≤ 2 ^ sV ∧ ∀ a, a ≤ (m + 3) * (J + 1) → (K + 4) ^ a ≤ 2 ^ sV :=
  ⟨Nat.pow_le_pow_right (by omega) hss,
    fun _ ha => (Nat.pow_le_pow_right (by omega) ha).trans hB⟩

omit hP in
/-- The move of a level meets its specification. -/
theorem low_triple {g args : List ℕ} (hpre : (spec K m J X s word M₀).pre 2 g args)
    (hS : (spec K m J X s word M₀).Below P w W G (· < ·) μ (μ 2 g args)) :
    P.Triple w W G ((spec K m J X s word M₀).need 2 g args) (· = (g, args))
      lowBody fun y => (spec K m J X s word M₀).post 2 g args y.1 (y.2.getD 0 0) := by
  obtain ⟨x, T, j, k, i, rfl, rfl, hjJ, hx, hT, hk, hi⟩ := hpre
  obtain ⟨h2s, hpow⟩ := pow_facts hss hB
  have hTs : T < 2 ^ sV := hT.trans_le (hpow _ (Nat.mul_le_mul_left _ (by omega)))
  refine sLoad (r' := [k, i, j]) (by vfits) (by vfits) (by ev) ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine Triple.ite_of_lt (by ev) ?_
    have hgo := hM₀.go hi hx (d := k)
    refine sLoad (r' := [k, i, 0, x]) (by vfits) (by vfits) (by ev) ?_
    refine sPrim (r' := [k, i, 0, x, tok (M₀.go k i
        x)]) (by vfits) (by vfits) (by ev; exact hL.tok) ?_
    refine sPrim (r' := [k, i, 0, x, tok (M₀.go k i x), cur x (M₀.go k i x)]) (by vfits) (by vfits)
      (by ev; exact hL.cur) ?_
    refine sStore (g' := [cur x (M₀.go k i x), T, 0]) (by vfits) (by vfits) (by ev) ?_
    exact sAssignEnd (r' := [tok (M₀.go k i x), i, 0, x, tok (M₀.go k i x), cur x (M₀.go k i x)])
      (by vfits) (by vfits) (by ev) ⟨by simp [lev, List.getD_cons_succ, List.getD_cons_zero],
        by simp [lev, List.getD_cons_succ, List.getD_cons_zero]⟩
  · refine Triple.ite_of_ge (by ev; omega) ?_
    refine sAssign (r' := [k, i, 0]) (by vfits) (by vfits) (by ev) ?_
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hM := lev_valid hM₀ hw j
    have hgo := (lev_valid hM₀ hw (j + 1)).go hi hx (d := k)
    refine Triple.call_of_small (c := 16) (s := s) (by omega)
      (hS 1 _ _ (by simp [μ, List.getD_cons_succ, List.getD_cons_zero])) ?_ (by wvfits) ⟨by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]; omega⟩ ?_ (by omega) fun g' v hp => ?_
    · simp only [List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨x, T, j + 1, k, i, rfl, rfl, hjJ, hx, by omega, hT, hk, hi⟩
    · simp only [spec, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero]
      ring_nf; omega
    · simp only [spec, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at hp
      have e : (tr K m word M₀ (j + 1)).capMove (2 * m + 2) K .start (.rdy []) =
          lev K m word M₀ (j + 1) := rfl
      simp only [moveSpec, e, List.getD_cons_succ, List.getD_cons_zero] at hp
      obtain ⟨rfl, rfl⟩ := hp x rfl
      refine ⟨by wvfits, by omega, fun _ => ?_⟩
      simp [spec, List.getD_cons_succ, List.getD_cons_zero, getD_write]

omit hP in
/-- The edge procedure meets its specification. -/
theorem edge_triple {g args : List ℕ} (hpre : (spec K m J X s word M₀).pre 0 g args)
    (hS : (spec K m J X s word M₀).Below P w W G (· < ·) μ (μ 0 g args)) :
    P.Triple w W G ((spec K m J X s word M₀).need 0 g args) (· = (g, args))
      edgeBody fun y => (spec K m J X s word M₀).post 0 g args y.1 (y.2.getD 0 0) := by
  obtain ⟨x, T, j, k, i, rfl, rfl, hjJ, hx, hj1, hc⟩ := hpre
  obtain ⟨h2s, hpow⟩ := pow_facts hss hB
  have hM := lev_valid hM₀ hw (j - 1)
  have hTy := hyp hM (hw j)
  have hb1 : (K + 4) ^ ((m + 3) * (J - j + 1)) ≤ 2 ^ sV :=
    hpow _ (Nat.mul_le_mul_left _ (by omega))
  have hb0 : (K + 4) ^ ((m + 3) * (J - j)) ≤ (K + 4) ^ ((m + 3) * (J - j + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hfacts : T < (K + 4) ^ ((m + 3) * (J - j + 1)) ∧ k ≤ 8 ∧ i ≤ 2 * K + 1 := by
    rcases hc with ⟨e, n, rfl, hn, he, hk, -, hi⟩ | ⟨he, hk⟩
    · have : (tr K m word M₀ j).nc n ≤ 2 * K + 1 := hTy.nc_le (z := (x, n)) ⟨hx, hn⟩
      exact ⟨trail_lt hn he, by omega, by omega⟩
    · exact ⟨he.trans_le hb0, by omega, by omega⟩
  obtain ⟨hT, hk8, hi⟩ := hfacts
  have hob := out_bound hM₀ hw hx hc
  set o := outcome K m (word j) (lev K m word M₀ (j - 1)) k i x T with ho
  have hok : ∀ e, EdgeOK (tour K m (word j) (lev K m word M₀ (j - 1))) (R K m j e) (Rb j e)
      .start (.rdy []) port k i [x, T, j] [o.1, o.2.1, j] o.2.2 := fun e =>
    edge_ok hM (hw j) hx hk8 (by rcases hc with ⟨-, -, -, -, -, hk, -⟩ | ⟨-, hk⟩ <;> omega)
      (by
        rintro rfl n' e' hp
        rcases hc with ⟨e, n, rfl, hn, -, -, h1, -⟩ | ⟨-, hk⟩
        · rw [parse_push hn] at hp; cases hp; exact h1 rfl
        · omega)
  refine Triple.conseq (pre := (· = ([x, T, j], [k, i])))
    (post := fun y => y.1 = [o.1, o.2.1, j] ∧ y.2.getD 0 0 = o.2.2) ?_ (fun _ h => h)
    fun y ⟨h₁, h₂⟩ => by
      simp only [spec, List.getD_cons_succ, List.getD_cons_zero]
      rw [h₁, h₂]; exact hok
  have hcl := act_le (K := K) (m := m) k T
  obtain ⟨c, hcd⟩ : ∃ c, (act K m k T).1 = c := ⟨_, rfl⟩
  obtain ⟨a, had⟩ : ∃ a, (act K m k T).2 = a := ⟨_, rfl⟩
  have hTs : T < 2 ^ sV := hT.trans_le hb1
  have ho1 := hob.1
  have ho2 : o.2.1 < 2 ^ sV := hob.2.1.trans_le hb1
  have ho3 := hob.2.2
  refine sLoad (r' := [k, i, T]) (by vfits) (by vfits) (by ev) ?_
  refine sLoad (r' := [k, i, T, j]) (by vfits) (by vfits) (by ev) ?_
  refine sPrim (r' := [k, i, T, j, c]) (by vfits) (by vfits) (by ev; rw [hL.code, hcd]) ?_
  by_cases hc0 : c = 0
  · have hoo : o = (x, pure K m (word j) k i T) := by rw [ho]; simp [outcome, hcd, hc0]
    subst hc0
    refine Triple.ite_of_lt (by ev) ?_
    refine sPrim (r' := [k, i, T, j, 0, o.2.1]) (by vfits) (by vfits)
      (by ev; rw [hL.newT, hoo]) ?_
    refine sStore (g' := [o.1, o.2.1, j]) (by vfits) (by vfits) (by ev; rw [hoo]) ?_
    refine sPrim (r' := [k, i, T, j, 0, o.2.1, o.2.2]) (by vfits) (by vfits)
      (by ev; rw [hL.val, hoo]) ?_
    exact sAssignEnd (r' := [o.2.2, i, T, j, 0, o.2.1, o.2.2]) (by vfits) (by vfits) (by ev)
      ⟨rfl, by simp [List.getD_cons_zero]⟩
  · -- a query that needs the move of the level below
    have hcall : (c = 1 ∨ c = 2) ∧ a < K ∧ T < (K + 4) ^ ((m + 3) * (J - (j - 1))) := by
      rw [show J - (j - 1) = J - j + 1 by omega]
      rcases act_eq (K := K) (m := m) (k := k) (T := T) (by omega) with
        ⟨rfl, c', w', e', hp, hact⟩ | ⟨rfl, q, w', e', hp, hact⟩
      · rw [hact] at hcd had; cases hcd; cases had
        rcases hc with ⟨e, n, rfl, hn, -, -, -, -⟩ | ⟨-, hk⟩
        · rw [parse_push hn] at hp; cases hp
          exact ⟨.inl rfl, hn.2 _ (by simp), hT⟩
        · omega
      · rw [hact] at hcd had; cases hcd; cases had
        rcases hc with ⟨e, n, rfl, hn, -, -, -, -⟩ | ⟨-, hk⟩
        · rw [parse_push hn] at hp; cases hp
          exact ⟨.inr rfl, (show q < K ∧ w'.length < m ∧ ∀ c ∈ w', c < K from hn).1, hT⟩
        · omega
    obtain ⟨hc12, ha, hTl⟩ := hcall
    have hgo := hM.go ha hx (d := c - 1)
    have hoo : o = if tok ((lev K m word M₀ (j - 1)).go (c - 1) a x) = 0 then (x, T, 0)
        else (cur x ((lev K m word M₀ (j - 1)).go (c - 1) a x),
          after K m (tok ((lev K m word M₀ (j - 1)).go (c - 1) a x) - 1) T, 1) := by
      rw [ho]; unfold outcome Move.go
      rw [ite_eq_right (by omega), hcd, had]
      rcases hc12 with rfl | rfl <;> simp
    refine Triple.ite_of_ge (by ev; omega) ?_
    refine sPrim (r' := [k, i, T, j, c, a]) (by vfits) (by vfits) (by ev; rw [hL.arg, had]) ?_
    refine sStore (g' := [x, T, j - 1]) (by vfits) (by vfits) (by ev) ?_
    refine sAssign (r' := [k, 0, T, j, c, a]) (by vfits) (by vfits) (by ev) ?_
    refine sAssign (r' := [k, 0, 0, j, c, a]) (by vfits) (by vfits) (by ev) ?_
    refine sAssign (r' := [k, 0, 0, 0, c, a]) (by vfits) (by vfits) (by ev) ?_
    have hμ : 3 * (j - 1) + 2 < 3 * j + 0 := by omega
    refine Triple.call_seq_of_small (c := 16) (s := s) (by omega)
      (hS 2 _ _ (by simpa [μ, Expr.eval, List.getD_cons_succ,
      List.getD_cons_zero] using hμ)) ?_ (by wvfits) ⟨by simp, by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true]; omega⟩ ?_ (by omega) fun g₆ v₆ hp => ?_
    · simp only [List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero]
      exact ⟨x, T, j - 1, c - 1, a, rfl, rfl, by omega, hx, hTl, by omega, ha⟩
    · simp only [spec, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero]
      obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring_nf; omega
    simp only [spec, List.map, Expr.eval, List.getD_cons_succ, List.getD_cons_zero] at hp
    obtain ⟨rfl, rfl⟩ := hp
    generalize (lev K m word M₀ (j - 1)).go (c - 1) a x = o' at hgo hoo
    refine ⟨by wvfits, by omega, fun _ => ?_⟩
    rw [show CounterProgram.write [k, 0, 0, 0, c, a] 6 (tok o') = [k, 0, 0, 0, c, a, tok o'] by ev]
    refine sLoad (r' := [k, 0, 0, j - 1, c, a, tok o']) (by vfits) (by vfits) (by ev) ?_
    refine sStore (g' := [cur x o', T, j]) (by vfits) (by vfits) (by ev; omega) ?_
    by_cases hv : tok o' = 0
    · have hn : o' = none := by cases o' with | none => rfl | some r => simp [tok] at hv
      subst hn
      rw [ite_eq_left hv] at hoo
      refine Triple.ite_of_lt (by ev; rfl)
        (sAssignEnd (r' := [0, 0, 0, j - 1, c, a, 0]) (by vfits) (by vfits)
        (by ev; rfl) ⟨by simp [hoo, cur], by simp [hoo, List.getD_cons_zero]⟩)
    · rw [ite_eq_right hv] at hoo
      refine Triple.ite_of_ge (by ev; omega) ?_
      refine sLoad (r' := [k, 0, T, j - 1, c, a, tok o']) (by vfits) (by vfits) (by ev) ?_
      refine sPrim (r' := [k, 0, T, j - 1, c, a, tok o', o.2.1]) (by vfits) (by vfits)
        (by ev; rw [hL.after, hoo]) ?_
      refine sStore (g' := [o.1, o.2.1, j]) (by vfits) (by vfits) (by ev; rw [hoo]) ?_
      exact sAssignEnd (r' := [1, 0, T, j - 1, c, a, tok o', o.2.1]) (by vfits) (by vfits) (by ev)
        ⟨rfl, by simp [hoo, List.getD_cons_zero]⟩

omit hL in
/-- The tour of a level meets its specification, by the module theorem
`Turing.CounterProgram.WithCalls.Tour.move_holdsAt`. -/
theorem move_triple {g args : List ℕ} (hpre : (spec K m J X s word M₀).pre 1 g args)
    (hS : (spec K m J X s word M₀).Below P w W G (· < ·) μ (μ 1 g args)) :
    P.Triple w W G ((spec K m J X s word M₀).need 1 g args) (· = (g, args))
      (P.body 1) fun y => (spec K m J X s word M₀).post 1 g args y.1 (y.2.getD 0 0) := by
  obtain ⟨x, T, j, k, i, rfl, rfl, hjJ, hx, hj1, hT, hk, hi⟩ := hpre
  obtain ⟨h2s, hpow⟩ := pow_facts hss hB
  have hTy := hyp (lev_valid hM₀ hw (j - 1)) (hw j)
  have hb : (K + 4) ^ ((m + 3) * (J - j + 1)) ≤ 2 ^ sV :=
    hpow _ (Nat.mul_le_mul_left _ (by omega))
  have hb0 : (K + 4) ^ ((m + 3) * (J - j)) ≤ (K + 4) ^ ((m + 3) * (J - j + 1)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have hE : EdgeHyp (spec K m J X s word M₀) P w W G (tr K m word M₀ j)
      (Legal K m (· < X)) (· < X) (R K m j T) (Rb j T) .start (.rdy []) port
      K 0 ((16 * (2 * s + 1) + 1) * (3 * j + 0)) := {
    holds := by
      rintro g args (⟨z, rfl, -⟩ | ⟨y, rfl⟩) <;>
        exact hS 0 _ args (by simp [μ, List.getD_cons_succ])
    pre := fun {g z k' i'} hR hz hk' h1 hi0 => by
      obtain ⟨rfl, hn⟩ := hR
      exact ⟨z.1, _, j, k', i', rfl, rfl, hjJ, hz.1, hj1, .inl ⟨T, z.2, rfl, hn, hT, hk', h1, hi0⟩⟩
    pre_base := fun {g y k' i'} hRb hy hk' => by
      cases hRb
      exact ⟨y, T, j, k', i', rfl, rfl, hjJ, hy, hj1, .inr ⟨hT, hk'⟩⟩
    need := by
      rintro g args (⟨z, rfl, -⟩ | ⟨y, rfl⟩) <;> simp [spec, List.getD_cons_succ,
          List.getD_cons_zero]
    post := fun {g k' i' g' v} hp => by
      by_cases hj : g.getD 2 0 = j
      · simp only [spec, List.getD_cons_succ, List.getD_cons_zero, hj] at hp
        exact hp T
      · have hR : ∀ z, ¬ R K m j T g z := fun z h => hj (by rw [h.1]; rfl)
        have hRb : ∀ y, ¬ Rb j T g y := fun y h => hj (by rw [h]; rfl)
        unfold EdgeOK
        split <;> intro z hz <;> first | exact absurd hz (hR _) | exact absurd hz (hRb _)
    fits := fun {g z} hR hz => by
      obtain ⟨rfl, hn⟩ := hR
      have := trail_lt hz.2 hT
      have := hz.1
      wvfits
    fits_base := fun {g y} hRb hy => by
      cases hRb
      wvfits }
  refine ((move_holdsAt (s := s) (M := 1) hTy hE (by omega) (by omega)
    (fun (h : _ = _) (h' : _ = _) => (List.cons.inj (h.symm.trans h')).1) hP.tour _ _
    ⟨⟨x, rfl, hx⟩, k, i, rfl, hk, hi⟩).mono ?_).conseq (fun _ h => h) fun y h => ?_
  · simp only [spec, moveSpec, List.getD_cons_succ, List.getD_cons_zero]; ring_nf; omega
  · simp only [spec, moveSpec, List.getD_cons_succ, List.getD_cons_zero] at h ⊢
    exact h

/-- **All procedures meet their specifications.** -/
theorem holds (p : ℕ) (g args : List ℕ) :
    (spec K m J X s word M₀).HoldsAt P w W G p g args := by
  refine Spec.holdsAt (rel := (· < ·)) wellFounded_lt μ (fun p g args hpre hS => ?_) p g args
  match p, hpre with
  | 0, hpre => rw [hP.edge]; exact edge_triple hM₀ hw hL hW hG hs hss hX hB hJ hpre hS
  | 1, hpre => exact move_triple hM₀ hw hP hW hG hs hss hX hB hJ hpre hS
  | 2, hpre => rw [hP.low]; exact low_triple hM₀ hw hL hW hG hs hss hX hB hJ hpre hS
  | p + 3, hpre => obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := hpre; exact h.elim

/-- **The move of level `j` restores the cursor within the budget `(3 * j + 2) * c₀`**, where
`c₀ = 16 * (2 * s + 1) + 1` depends only on `K`: the run of procedure `2` from the cursor `x`, the
trail `T` and the port or token `i` ends with the result of the move of level `j`, and the trail
and the level unchanged. The widths `W` and `G` bound the cursor, the trail and the level; the
budget does not depend on them. -/
theorem move_holds {x T j d i : ℕ} (hjJ : j ≤ J) (hx : x < X)
    (hT : T < (K + 4) ^ ((m + 3) * (J - j))) (hd : d ≤ 1) (hi : i < K) :
    P.Triple w W G ((16 * (2 * s + 1) + 1) * (3 * j + 2)) (· = ([x, T, j], [d, i]))
      (P.body 2) fun y =>
        y.1 = [cur x ((lev K m word M₀ j).go d i x), T, j] ∧
          y.2.getD 0 0 = tok ((lev K m word M₀ j).go d i x) := by
  have := holds hM₀ hw hP hL hW hG hs hss hX hB hJ (w := w) 2 [x, T, j] [d, i]
    ⟨x, T, j, d, i, rfl, rfl, hjJ, hx, hT, hd, hi⟩
  simpa [spec, List.getD_cons_succ, List.getD_cons_zero] using this

end Procs

end CslibFrontierTests.WithCallsTour
