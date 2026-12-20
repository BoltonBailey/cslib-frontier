/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.ToSingleTape.Passes
import CslibFrontier.Computability.Machines.Turing.SingleTape.Sweep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Simulating multi-tape machines on one tape in quadratic time

The single-tape machine `Turing.MultiTapeTM.toSingleTape tm` simulates the multi-tape machine
`tm`. If `tm` halts on `x` within `t` steps with output `y`, then `toSingleTape tm` outputs `y`
(in plain symbols) on `x` within `c (t + 1) (|x| + t + 1)` steps, for a constant `c` depending
only on the number `k` of work tapes (`outputsWithinTime_toSingleTape`). This is the classical
quadratic simulation of multi-tape machines on one tape; by
`Turing.MultiTapeTM.palindrome_tape_separation` the quadratic overhead cannot be improved in
general.

The proof runs the single-tape machine in absolute coordinates (`AbsCfg`). Between sweeps the
occupied cells `L, …, R` hold the encoding `cellOf` of the tracks of a configuration and every
other cell is blank. An invariant structure tracks that the occupied cells contain cells `-1` and
`|x|` and every head, and that the tracks are blank outside them. Each simulated step sweeps a
bounded number of times over the occupied cells and lets them grow by at most one cell per pass.

## Main results

* `Turing.MultiTapeTM.outputsWithinTime_toSingleTape`: the time bound of the simulation.
* `Turing.MultiTapeTM.outputsWithinTime_toSingleTape_of_computesInTimeAndSpace`: the same for a
  computation within upstream's time and space bounds.
-/

open Cslib.Turing Cslib.Turing.SingleTapeTM

namespace Turing.MultiTapeTM.ToSingleTape

variable {k : ℕ} {Symbol State : Type}

/-- The single tape between sweeps: the encoded cells `L, …, R`, blank elsewhere. -/
private def tapeOf (n : ℕ) (td : Track k → TrackTape Symbol) (L R : ℤ) :
    ℤ → Option (Symbol ⊕ Cell k Symbol) :=
  fun z => if L ≤ z ∧ z ≤ R then some (.inr (cellOf n td z)) else none

/-- The invariants of the occupied cells `L, …, R` of the encoding of `td` for an input of
length `n`. -/
private structure Good (n : ℕ) (td : Track k → TrackTape Symbol) (L R : ℤ) : Prop where
  /-- Cell `-1` is occupied. -/
  left : L ≤ -1
  /-- Cell `n` is occupied. -/
  right : (n : ℤ) ≤ R
  /-- Every head is on an occupied cell. -/
  head : ∀ j, L ≤ (td j).head ∧ (td j).head ≤ R
  /-- The tracks are blank outside the occupied cells. -/
  blank : ∀ j z, (z < L ∨ R < z) → (td j).cells z = none
  /-- The input head is on the input or one of the two cells beside it. -/
  input : -1 ≤ (td .input).head ∧ (td .input).head ≤ n

private lemma tapeOf_of_mem {n : ℕ} {td : Track k → TrackTape Symbol} {L R z : ℤ} (h₁ : L ≤ z)
    (h₂ : z ≤ R) : tapeOf n td L R z = some (.inr (cellOf n td z)) := by
  simp [tapeOf, h₁, h₂]

private lemma tapeOf_of_lt {n : ℕ} {td : Track k → TrackTape Symbol} {L R z : ℤ}
    (h : z < L ∨ R < z) : tapeOf n td L R z = none := by
  simp only [tapeOf, ite_eq_right_iff]; omega

private lemma update_tapeOf_none {n : ℕ} {td : Track k → TrackTape Symbol} {L R z : ℤ}
    (h : z < L ∨ R < z) : Function.update (tapeOf n td L R) z none = tapeOf n td L R :=
  Function.update_eq_self_iff.mpr (tapeOf_of_lt h).symm

private lemma update_tapeOf_extend {n : ℕ} {td : Track k → TrackTape Symbol} {L R L' R' z : ℤ}
    (hLR : L ≤ R)
    (hbound : (L' = L - 1 ∧ R' = R ∧ z = L - 1) ∨ (L' = L ∧ R' = R + 1 ∧ z = R + 1)) :
    Function.update (tapeOf n td L R) z (some (.inr (cellOf n td z))) = tapeOf n td L' R' := by
  funext w
  rcases eq_or_ne w z with rfl | hw
  · rw [Function.update_self, tapeOf_of_mem (by omega) (by omega)]
  · rw [Function.update_of_ne hw]
    simp only [tapeOf]
    exact if_congr (by omega) rfl rfl

/-- The starting end of a sweep in direction `dir` over `[L, R]`. -/
private abbrev startPos (dir : _root_.Turing.Dir) (L R : ℤ) : ℤ :=
  match dir with
  | .right => L
  | .left => R

/-- The far end of `[L, R]` reached by a sweep in direction `dir`. -/
private abbrev farPos (dir : _root_.Turing.Dir) (L R : ℤ) : ℤ :=
  match dir with
  | .right => R
  | .left => L

/-- The blank cell just past `[L, R]` in direction `dir`. -/
private abbrev exitPos (dir : _root_.Turing.Dir) (L R : ℤ) : ℤ :=
  match dir with
  | .right => R + 1
  | .left => L - 1

private lemma exitPos_lt_or_gt (dir : _root_.Turing.Dir) (L R : ℤ) :
    exitPos dir L R < L ∨ R < exitPos dir L R := by
  cases dir <;> simp only [exitPos] <;> omega

/-- The occupied cells, read in direction `dir`. -/
private lemma tapeOf_eq_region {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ}
    (dir : _root_.Turing.Dir) (hLR : L ≤ R + 1) (j : ℕ)
    (hj : j < (region n td (startPos dir L R) (moveShift (some dir)) (R - L + 1).toNat).length) :
    tapeOf n td L R (startPos dir L R + moveShift (some dir) * j) =
      (region n td (startPos dir L R) (moveShift (some dir)) (R - L + 1).toNat)[j] := by
  rw [getElem_region]
  simp only [length_region] at hj
  cases dir <;> exact tapeOf_of_mem (by simp only [startPos, moveShift]; omega)
    (by simp only [startPos, moveShift]; omega)

/-- The state to stand in on a side (`true` for the right end) of the occupied cells to start a
phase. -/
private def fromSide (right : Bool) : Phase k Symbol State → SimState k Symbol State :=
  if right then fromRight else fromLeft

variable [Fintype Symbol] [Fintype State]
  (tm : MultiTapeTM k Symbol State)

@[simp] private lemma toSingleTape_tr : tm.toSingleTape.tr = simTr tm := rfl

private lemma next_some_eq {q q' : SimState k Symbol State} {p p' : ℤ}
    {cells cells' : ℤ → Option (Symbol ⊕ Cell k Symbol)}
    (h : (simTr tm q (cells p)).2 = some q' ∧
      p + moveShift (simTr tm q (cells p)).1.movement = p' ∧
      Function.update cells p (simTr tm q (cells p)).1.symbol = cells') :
    (⟨some q, p, cells⟩ : tm.toSingleTape.AbsCfg).next = ⟨some q', p', cells'⟩ := by
  rcases h with ⟨h1, rfl, rfl⟩
  simp only [AbsCfg.next, toSingleTape_tr, h1]
  rfl

/-- The machine standing on a side of the occupied cells, in state `st`. -/
private def standing (right : Bool) (st : SimState k Symbol State) (n : ℕ)
    (td : Track k → TrackTape Symbol) (L R : ℤ) : tm.toSingleTape.AbsCfg :=
  ⟨some st, if right then R else L, tapeOf n td L R⟩

/-- Whether `z` lies outside the `W` cells swept from `p₀` in direction `dir`. -/
private abbrev outsideDir (dir : _root_.Turing.Dir) (p₀ : ℤ) (W : ℕ) (z : ℤ) : Prop :=
  match dir with
  | .right => z < p₀ ∨ p₀ + W ≤ z
  | .left => z ≤ p₀ - W ∨ p₀ < z

/-- Package `AbsCfg.run_sweep` directly as an `AbsCfg` equality given the resulting tape `cells'`.
-/
private lemma run_sweep_mk {D : Type} (S : D → SimState k Symbol State)
    (f : D → Option (Symbol ⊕ Cell k Symbol) → D × Option (Symbol ⊕ Cell k Symbol))
    (dir : _root_.Turing.Dir) (cs : List (Option (Symbol ⊕ Cell k Symbol)))
    (hS : ∀ d, ∀ a ∈ cs, simTr tm (S d) a = (⟨(f d a).2, some dir⟩, some (S (f d a).1)))
    (d : D) (p₀ : ℤ) (cells₀ cells' : ℤ → Option (Symbol ⊕ Cell k Symbol))
    (hinit : ∀ j (hj : j < cs.length), cells₀ (p₀ + moveShift (some dir) * j) = cs[j])
    (hwrite : ∀ j (hj : j < cs.length),
      cells' (p₀ + moveShift (some dir) * j) = (sweepOut f d cs).2[j]'(by simpa using hj))
    (hframe : ∀ z, outsideDir dir p₀ cs.length z → cells' z = cells₀ z) :
    (⟨some (S d), p₀, cells₀⟩ : tm.toSingleTape.AbsCfg).run cs.length =
      ⟨some (S (sweepOut f d cs).1), p₀ + moveShift (some dir) * cs.length, cells'⟩ := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := AbsCfg.run_sweep (tm := tm.toSingleTape) S f dir cs hS d
    ⟨some (S d), p₀, cells₀⟩ rfl hinit
  generalize (⟨some (S d), p₀, cells₀⟩ : tm.toSingleTape.AbsCfg).run cs.length = res
    at h₁ h₂ h₃ h₄ ⊢
  rcases res with ⟨st, p, cells⟩
  subst h₁ h₂
  congr 1
  funext z
  by_cases hz : ∃ j < cs.length, z = p₀ + moveShift (some dir) * j
  · obtain ⟨j, hj, rfl⟩ := hz
    exact (h₃ j hj).trans (hwrite j hj).symm
  · push Not at hz
    refine (h₄ z hz).trans (hframe z ?_).symm
    by_contra hout
    cases dir <;> simp only [outsideDir] at hout
    · exact hz (p₀ - z).toNat (by omega) (by simp only [moveShift]; omega)
    · exact hz (z - p₀).toNat (by omega) (by simp only [moveShift]; omega)

/-- **Sweeping over the occupied cells** in direction `dir`, from `startPos dir L R` to the blank
at `exitPos dir L R`, rewriting the encoding of `td` into that of `td'`. -/
private lemma run_sweep_occupied {n : ℕ} {td td' : Track k → TrackTape Symbol} {L R : ℤ}
    (dir : _root_.Turing.Dir) (hLR : L ≤ R + 1) {D : Type} (S : D → SimState k Symbol State)
    (f : D → Option (Symbol ⊕ Cell k Symbol) → D × Option (Symbol ⊕ Cell k Symbol))
    (hS : ∀ d, ∀ a ∈ region n td (startPos dir L R) (moveShift (some dir)) (R - L + 1).toNat,
      simTr tm (S d) a = (⟨(f d a).2, some dir⟩, some (S (f d a).1)))
    (d : D)
    (hout : (sweepOut f d (region n td (startPos dir L R) (moveShift (some dir))
      (R - L + 1).toNat)).2 =
        region n td' (startPos dir L R) (moveShift (some dir)) (R - L + 1).toNat) :
    (⟨some (S d), startPos dir L R, tapeOf n td L R⟩ : tm.toSingleTape.AbsCfg).run
        (R - L + 1).toNat =
      ⟨some (S (sweepOut f d (region n td (startPos dir L R) (moveShift (some dir))
          (R - L + 1).toNat)).1),
        exitPos dir L R, tapeOf n td' L R⟩ := by
  rw [← length_region n td (startPos dir L R) (moveShift (some dir)) (R - L + 1).toNat]
  refine (run_sweep_mk tm S f dir _ hS d _ _ (tapeOf n td' L R) (tapeOf_eq_region dir hLR)
    (fun j hj => by
      rw [List.getElem_of_eq hout]
      exact tapeOf_eq_region dir hLR j (by simpa using hj))
    (fun z hz => by
      have hlt : z < L ∨ R < z := by
        cases dir <;> simp only [outsideDir, startPos, length_region] at hz <;> omega
      rw [tapeOf_of_lt hlt, tapeOf_of_lt hlt])).trans ?_
  simp only [length_region]
  congr 1
  cases dir <;> simp only [startPos, exitPos, moveShift] <;> omega

/-- The walking state for sweeping in direction `dir`. -/
private abbrev walkState : _root_.Turing.Dir → Phase k Symbol State → SimState k Symbol State
  | .right => .toR
  | .left => .toL

/-- **Walking across the occupied cells** in direction `dir`, hitting the blank just past them and
stepping back onto `farPos dir L R`, ready for `next`. -/
private lemma run_walk {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ}
    (dir : _root_.Turing.Dir) (hLR : L ≤ R + 1) (next : Phase k Symbol State) :
    (⟨some (walkState dir next), startPos dir L R, tapeOf n td L R⟩ :
        tm.toSingleTape.AbsCfg).run ((R - L + 1).toNat + 1) =
      standing tm (dir == .right) (fromSide (dir == .right) next) n td L R := by
  rw [AbsCfg.run_add, run_sweep_occupied tm dir hLR (D := Unit) (fun _ => walkState dir next)
    (fun d a => (d, a))
    (fun d a ha => by obtain ⟨z, rfl⟩ := exists_of_mem_region ha; cases dir <;> rfl)
    () (sweepOut_walk _ _ _), AbsCfg.run_succ, AbsCfg.run_zero]
  cases dir <;> exact next_some_eq tm (by
    simp [tapeOf_of_lt (exitPos_lt_or_gt _ L R), simTr, moveShift, fromSide,
      update_tapeOf_none (exitPos_lt_or_gt _ L R), add_neg_cancel_right])

/-- The side (`true` for right) from which `ph` begins without walking across the tape first. -/
private def Phase.startsRight : Phase k Symbol State → Bool
  | .collect _ => false
  | .pass a j => passesLeft a j
  | .clean => true

/-- Standing on either side ready for `ph`, walk to `ph.startsRight` if not already there. -/
private lemma run_toStart {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ} (hLR : L ≤ R + 1)
    (right : Bool) (ph : Phase k Symbol State) :
    ∃ m ≤ (R - L + 1).toNat + 1,
      (standing tm right (fromSide right ph) n td L R).run m =
        standing tm ph.startsRight (fromSide ph.startsRight ph) n td L R := by
  by_cases h : right = ph.startsRight
  · exact ⟨0, Nat.zero_le _, by rw [h]; rfl⟩
  · refine ⟨(R - L + 1).toNat + 1, le_rfl, ?_⟩
    have hst : fromSide right ph = walkState (if right then .left else .right) ph := by
      cases ph <;> cases right <;> simp_all [Phase.startsRight, fromSide, fromLeft, fromRight]
    cases right
    · simpa [standing, hst, show ph.startsRight = true by cases hp : ph.startsRight <;> simp_all]
        using run_walk tm .right hLR ph
    · simpa [standing, hst, show (_root_.Turing.Dir.left == .right) = false from rfl,
        show ph.startsRight = false by cases hp : ph.startsRight <;> simp_all]
        using run_walk tm .left hLR ph

/-- **Collecting.** From the left end, the machine sweeps right recording the symbol under each
head, and at the blank beyond the occupied cells it looks up the action and steps back, ready for
the pass of the input track. -/
private lemma run_collect {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ} (G : Good n td L R)
    (q : State) :
    (⟨some (.collect q fun _ => none), L, tapeOf n td L R⟩ : tm.toSingleTape.AbsCfg).run
        ((R - L + 1).toNat + 1) =
      ⟨some (fromRight (.pass (tm.tr q ((td .input).cells (td .input).head)
          fun i => (td (.work i)).cells (td (.work i)).head) .input)), R, tapeOf n td L R⟩ := by
  have hLR : L ≤ R + 1 := by have := G.left; have := G.right; omega
  rw [AbsCfg.run_add, run_sweep_occupied tm .right hLR (D := Track k → Option (Option Symbol))
    (fun reads => .collect q reads) (fun d a => (collectF d a, a))
    (fun d a ha => by obtain ⟨z, rfl⟩ := exists_of_mem_region ha; rfl) _ (sweepOut_walk _ _ _),
    AbsCfg.run_succ, AbsCfg.run_zero]
  have hreads : ∀ j, (sweepOut (fun d a => (collectF d a, a)) (fun _ => none)
      (region n td L 1 (R - L + 1).toNat)).1 j = some ((td j).cells (td j).head) := fun j =>
    sweepOut_collect n td j _ L _ ⟨((td j).head - L).toNat, by
      have := G.head j; omega, by have := G.head j; omega⟩
  exact next_some_eq tm (by
    simp [moveShift, tapeOf_of_lt (exitPos_lt_or_gt .right L R), simTr, hreads,
      update_tapeOf_none (exitPos_lt_or_gt .right L R), add_neg_cancel_right])

omit [Fintype Symbol] [Fintype State] in
private lemma step_cells_of_ne {n : ℕ} {t : TrackTape Symbol} {j : Track k}
    {act : Option (Option Symbol) × SignType} {z : ℤ} (hz : z ≠ t.head) :
    (TrackTape.step n j act t).cells z = t.cells z := by
  cases h : act.1 <;> simp [TrackTape.step, h, Function.update_of_ne hz]

omit [Fintype Symbol] [Fintype State] in
/-- The input head stays on the input or beside it. -/
private lemma step_input_head {n : ℕ} {t : TrackTape Symbol} (h : -1 ≤ t.head ∧ t.head ≤ n)
    (act : Option (Option Symbol) × SignType) :
    -1 ≤ (TrackTape.step n (.input : Track k) act t).head ∧
      (TrackTape.step n (.input : Track k) act t).head ≤ n := by
  simp only [TrackTape.step, true_and]
  split_ifs with hc
  · exact h
  · rcases hm : act.2 with _ | _ | _ <;>
      simp_all [SignType.neg_eq_neg_one, SignType.pos_eq_one] <;> omega

omit [Fintype Symbol] [Fintype State] in
/-- A track's step keeps the invariants, in any occupied cells containing the old ones and the
track's new head. -/
private lemma Good.step {n : ℕ} {td : Track k → TrackTape Symbol} {L R L' R' : ℤ}
    (G : Good n td L R) (j : Track k) (act : Option (Option Symbol) × SignType) (hL : L' ≤ L)
    (hR : R ≤ R')
    (hhead : L' ≤ (TrackTape.step n j act (td j)).head ∧
      (TrackTape.step n j act (td j)).head ≤ R') :
    Good n (Function.update td j (TrackTape.step n j act (td j))) L' R' where
  left := G.left.trans' hL
  right := G.right.trans hR
  head j' := by
    rcases eq_or_ne j' j with rfl | hj
    · simpa using hhead
    · have := G.head j'
      rw [Function.update_of_ne hj]
      omega
  blank j' z hz := by
    rcases eq_or_ne j' j with rfl | hj
    · have := G.head j'
      rw [Function.update_self, step_cells_of_ne (by omega)]
      exact G.blank j' z (by omega)
    · simpa [hj] using G.blank j' z (by omega)
  input := by
    rcases eq_or_ne (.input : Track k) j with rfl | hj
    · simpa using step_input_head G.input act
    · simpa [hj] using G.input

omit [Fintype Symbol] [Fintype State] in
/-- A cell added beyond the occupied ones by a pass is the encoding of the new tracks there. -/
private lemma newCell_eq {n : ℕ} {td : Track k → TrackTape Symbol} {L R z : ℤ} (G : Good n td L R)
    (j : Track k) (act : Option (Option Symbol) × SignType) (hz : z < L ∨ R < z)
    (hh : (TrackTape.step n j act (td j)).head = z) :
    newCell j = cellOf n (Function.update td j (TrackTape.step n j act (td j))) z := by
  have := G.left; have := G.right
  refine Cell.ext (funext fun j' => ?_) (funext fun j' => ?_) ?_ ?_ ?_
  · rcases eq_or_ne j' j with rfl | hj
    · have hne : z ≠ (td j').head := by have := G.head j'; omega
      simp only [newCell, cellOf, Function.update_self, step_cells_of_ne hne]
      exact (G.blank j' z hz).symm
    · simp [newCell, cellOf, hj, G.blank j' z hz]
  · have := G.head j'
    rcases eq_or_ne j' j with rfl | hj
    · simp [newCell, cellOf, hh]
    · simp [newCell, cellOf, hj]
      omega
  all_goals simp [newCell, cellOf]; omega

/-- The tracks after the step of track `j` for the action `a`. -/
private abbrev stepTrack (n : ℕ) (td : Track k → TrackTape Symbol) (a : Action k Symbol State)
    (j : Track k) : Track k → TrackTape Symbol :=
  Function.update td j (TrackTape.step n j (j.act a) (td j))

/-- The pass state for sweeping track `j` in direction `dir`. -/
private abbrev passState (dir : _root_.Turing.Dir) (a : Action k Symbol State) (j : Track k)
    (p : Bool) : SimState k Symbol State :=
  match dir with
  | .right => .passR a j p
  | .left => .passL a j p

/-- **The pass of a track in direction `dir`.** From `startPos dir L R`, the pass of `j` rewrites
the occupied cells into the encoding of `j`'s step, adding a cell at `exitPos dir L R` if the head
mark is carried there, and stops on the far end, ready for the next phase. -/
private lemma run_pass {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ} (G : Good n td L R)
    (a : Action k Symbol State) (j : Track k) (dir : _root_.Turing.Dir)
    (hact : (j.act a).2 = 0 ∨ (j.act a).2 = dirSign dir) :
    ∃ L' R', L - 1 ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + 1 ∧
      (⟨some (passState dir a j false), startPos dir L R, tapeOf n td L R⟩ :
          tm.toSingleTape.AbsCfg).run ((R - L + 1).toNat + 1) =
        standing tm (dir == .right) (fromSide (dir == .right) (afterPass a j)) n
          (stepTrack n td a j) L' R' ∧
      Good n (stepTrack n td a j) L' R' := by
  have hLR : L ≤ R := by have := G.left; have := G.right; omega
  have hh := G.head j
  have hd0 : decide (Moves n td j (j.act a) dir ∧
      (td j).head + moveShift (some dir) = startPos dir L R) = false :=
    decide_eq_false fun h => by cases dir <;> simp only [moveShift, startPos] at h <;> omega
  have key := sweepOut_pass n td j (j.act a) dir hact (R - L + 1).toNat (startPos dir L R)
  rw [hd0] at key
  rw [AbsCfg.run_add, run_sweep_occupied tm dir (by omega) (fun p => passState dir a j p)
    (passF j (j.act a))
    (fun d a' ha => by obtain ⟨z, rfl⟩ := exists_of_mem_region ha; cases dir <;> rfl)
    false (by rw [key]), key, AbsCfg.run_succ, AbsCfg.run_zero]
  have hhead := step_head n td j (j.act a) dir hact
  have hpend : (td j).head + moveShift (some dir) =
      startPos dir L R + moveShift (some dir) * (R - L + 1).toNat ↔
      (td j).head = farPos dir L R := by
    cases dir <;> simp only [startPos, farPos, moveShift] <;> omega
  simp only [hpend]
  by_cases hmv : Moves n td j (j.act a) dir ∧ (td j).head = farPos dir L R
  · have hnew : (TrackTape.step n j (j.act a) (td j)).head = exitPos dir L R := by
      rw [hhead, ite_eq_left_iff.2 (fun h => absurd hmv.1 h), hmv.2]
      cases dir <;> simp [moveShift, sub_eq_add_neg]
    have hcell := newCell_eq G j (j.act a) (exitPos_lt_or_gt dir L R) hnew
    set L' : ℤ := match dir with | .right => L | .left => L - 1
    set R' : ℤ := match dir with | .right => R + 1 | .left => R
    have hb : (L - 1 ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧ R' ≤ R + 1) ∧
        (L' ≤ exitPos dir L R ∧ exitPos dir L R ≤ R') := by
      cases dir <;> dsimp only [L', R', exitPos] <;> omega
    rw [decide_eq_true hmv]
    refine ⟨L', R', hb.1.1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2, ?_,
      G.step j _ hb.1.2.1 hb.1.2.2.1 (hnew ▸ hb.2)⟩
    have hext : (L' = L - 1 ∧ R' = R ∧ exitPos dir L R = L - 1) ∨
        (L' = L ∧ R' = R + 1 ∧ exitPos dir L R = R + 1) := by
      cases dir <;> simp [L', R']
    cases dir <;> exact next_some_eq tm (by
      simp [tapeOf_of_lt (exitPos_lt_or_gt _ L R), simTr, moveShift, fromSide, hcell, L', R',
        update_tapeOf_extend hLR hext])
  · rw [decide_eq_false hmv]
    refine ⟨L, R, by omega, le_rfl, le_rfl, by omega, ?_, G.step j _ le_rfl le_rfl ?_⟩
    · cases dir <;> exact next_some_eq tm (by
        simp [tapeOf_of_lt (exitPos_lt_or_gt _ L R), simTr, moveShift, fromSide,
          update_tapeOf_none (exitPos_lt_or_gt _ L R), add_neg_cancel_right])
    · rw [hhead]
      split_ifs with h
      · have : (td j).head ≠ farPos dir L R := fun h' => hmv ⟨h, h'⟩
        cases dir <;> simp only [farPos, moveShift] at this ⊢ <;> omega
      · omega

/-- The number of passes after the pass of `j` in a step. -/
private def Track.rank : Track k → ℕ
  | .input => k + 1
  | .work i => k - i
  | .output => 0

private lemma Track.rank_next {j j' : Track k} (h : j.next = some j') : j'.rank + 1 = j.rank := by
  cases j with
  | output => simp [Track.next] at h
  | _ =>
    simp only [Track.next] at h
    split_ifs at h <;> cases h <;> simp only [Track.rank] <;> omega

private lemma Track.rank_injective : Function.Injective (Track.rank (k := k)) := by
  intro j j' h
  rcases j with _ | i | _ <;> rcases j' with _ | i' | _ <;> simp only [Track.rank] at h <;>
    first | rfl | exact congrArg _ (Fin.ext (by omega)) | omega

private lemma Track.rank_le (j : Track k) : j.rank ≤ k + 1 := by
  cases j <;> simp only [Track.rank] <;> omega

private lemma Track.rank_output_of_next {j : Track k} (h : j.next = none) : j = .output := by
  cases j <;> simp only [Track.next] at h <;> first | rfl | split_ifs at h

/-- **One pass.** Standing on either end, ready for the pass of `j`, the machine walks to the end
the pass starts from if needed, and runs the pass. -/
private lemma run_passPhase {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ} (G : Good n td L R)
    (a : Action k Symbol State) (j : Track k) (right : Bool) :
    ∃ m right' L' R', m ≤ 2 * (R - L + 1).toNat + 2 ∧ L - 1 ≤ L' ∧ L' ≤ L ∧ R ≤ R' ∧
      R' ≤ R + 1 ∧ Good n (stepTrack n td a j) L' R' ∧
      (standing tm right (fromSide right (.pass a j)) n td L R).run m =
        standing tm right' (fromSide right' (afterPass a j)) n (stepTrack n td a j) L' R' := by
  have hLR : L ≤ R + 1 := by have := G.left; have := G.right; omega
  obtain ⟨m₁, hm₁, hwalk⟩ := run_toStart tm hLR right (.pass a j)
  let dir : _root_.Turing.Dir := if passesLeft a j then .left else .right
  have hact : (j.act a).2 = 0 ∨ (j.act a).2 = dirSign dir := by
    rcases hdir : passesLeft a j <;> rcases hm : (j.act a).2 with _ | _ | _ <;>
      simp_all [dir, passesLeft, dirSign]
  obtain ⟨L', R', hL₁, hL₂, hR₁, hR₂, hpass, G'⟩ := run_pass tm G a j dir hact
  refine ⟨m₁ + ((R - L + 1).toNat + 1), dir == .right, L', R', by omega,
    hL₁, hL₂, hR₁, hR₂, G', ?_⟩
  rw [AbsCfg.run_add, hwalk]
  rcases hdir : passesLeft a j <;>
    simpa only [dir, hdir, Phase.startsRight, standing, fromSide, fromLeft, fromRight,
      Bool.false_eq_true, ↓reduceIte] using hpass

/-- The tracks after the passes of `j` and the tracks after it: those tracks have taken their
step. -/
private def tracksAfter (n : ℕ) (td : Track k → TrackTape Symbol) (a : Action k Symbol State)
    (j : Track k) : Track k → TrackTape Symbol :=
  fun j' => if j'.rank ≤ j.rank then TrackTape.step n j' (j'.act a) (td j') else td j'

/-- What comes after all the passes of a step: the next step, or the cleanup. -/
private def afterStep (a : Action k Symbol State) : Phase k Symbol State :=
  match a.state with
  | some q => .collect q
  | none => .clean

omit [Fintype Symbol] [Fintype State] in
private lemma tracksAfter_output (n : ℕ) (td : Track k → TrackTape Symbol)
    (a : Action k Symbol State) :
    tracksAfter n td a .output = stepTrack n td a .output := by
  funext j'
  rcases eq_or_ne j' .output with rfl | hj
  · simp [tracksAfter]
  · have hne : j'.rank ≠ (Track.output : Track k).rank := Track.rank_injective.ne hj
    simp only [tracksAfter, Function.update_of_ne hj, show ¬ j'.rank ≤ (Track.output : Track k).rank
      by simp only [Track.rank] at hne ⊢; omega, ↓reduceIte]

omit [Fintype Symbol] [Fintype State] in
private lemma tracksAfter_stepTrack (n : ℕ) (td : Track k → TrackTape Symbol)
    (a : Action k Symbol State) {j j' : Track k} (hnext : j.next = some j') :
    tracksAfter n (stepTrack n td a j) a j' = tracksAfter n td a j := by
  have hrank := Track.rank_next hnext
  funext j''
  rcases eq_or_ne j'' j with rfl | hj
  · simp [tracksAfter, show ¬ j''.rank ≤ j'.rank by omega]
  · have hne : j''.rank ≠ j.rank := Track.rank_injective.ne hj
    simp only [tracksAfter, stepTrack, Function.update_of_ne hj]
    exact if_congr (by omega) rfl rfl

/-- **The passes of a step.** From the pass of `j` on, the machine runs the passes of `j` and of
the tracks after it. -/
private lemma run_passes {n : ℕ} (a : Action k Symbol State) :
    ∀ (r : ℕ) (j : Track k), j.rank = r → ∀ (td : Track k → TrackTape Symbol) (L R : ℤ),
      Good n td L R → ∀ right : Bool,
      ∃ m right' L' R', m ≤ (r + 1) * (2 * (R - L + 1).toNat + 4 * r + 4) ∧
        L - (r + 1) ≤ L' ∧ R' ≤ R + (r + 1) ∧ Good n (tracksAfter n td a j) L' R' ∧
        (standing tm right (fromSide right (.pass a j)) n td L R).run m =
          standing tm right' (fromSide right' (afterStep a)) n (tracksAfter n td a j) L' R'
  | r, j, hr, td, L, R, G, right => by
    obtain ⟨m₁, right₁, L₁, R₁, hm₁, hL₁, hL₁', hR₁, hR₁', G₁, hrun₁⟩ :=
      run_passPhase tm G a j right
    rcases hnext : j.next with _ | j'
    · obtain rfl := Track.rank_output_of_next hnext
      subst hr
      refine ⟨m₁, right₁, L₁, R₁, by simp only [Track.rank]; omega, by omega, by omega,
        tracksAfter_output n td a ▸ G₁, ?_⟩
      rw [tracksAfter_output, show afterStep a = afterPass a .output by rfl]
      exact hrun₁
    · have hrank := Track.rank_next hnext
      obtain ⟨m₂, right₂, L₂, R₂, hm₂, hL₂, hR₂, G₂, hrun₂⟩ :=
        run_passes a j'.rank j' rfl (stepTrack n td a j) L₁ R₁ G₁ right₁
      have htd := tracksAfter_stepTrack n td a hnext
      refine ⟨m₁ + m₂, right₂, L₂, R₂, ?_, by omega, by omega, htd ▸ G₂, ?_⟩
      · subst hr
        rw [← hrank]
        have : (R₁ - L₁ + 1).toNat ≤ (R - L + 1).toNat + 2 := by omega
        nlinarith
      · rw [AbsCfg.run_add, hrun₁, show afterPass a j = .pass a j' by simp [afterPass, hnext],
          hrun₂, htd]

omit [Fintype Symbol] [Fintype State] in
/-- After all the passes, the tracks have taken the step of the configuration. -/
private lemma tracksAfter_input {x : List Symbol} {c : Cfg k Symbol State x} {q : State}
    (hq : c.state = some q) :
    tracksAfter x.length (tracks c) (tm.tr q c.inputSymbol c.workTapeSymbols) .input =
      tracks (tm.step c) := by
  funext j
  have hj : j.rank ≤ (Track.input : Track k).rank := j.rank_le
  simp only [tracksAfter, hj, ↓reduceIte, tracks_step tm hq]

/-- **A simulated step.** From the left end, ready to collect in the state of a running
configuration `c`, the machine reaches the encoding of the next configuration: ready to collect
again on its left end if it still runs, and ready to clean up on its right end if it has halted.
-/
private lemma run_step {x : List Symbol} {c : Cfg k Symbol State x} {q : State}
    (hq : c.state = some q) {L R : ℤ} (G : Good x.length (tracks c) L R) :
    ∃ m L' R', m ≤ (2 * k + 8) * ((R - L + 1).toNat + 2 * k + 8) ∧ L - (k + 2) ≤ L' ∧
      R' ≤ R + (k + 2) ∧ Good x.length (tracks (tm.step c)) L' R' ∧
      (⟨some (.collect q fun _ => none), L, tapeOf x.length (tracks c) L R⟩ :
          tm.toSingleTape.AbsCfg).run m =
        match (tm.step c).state with
        | some q' =>
          ⟨some (.collect q' fun _ => none), L', tapeOf x.length (tracks (tm.step c)) L' R'⟩
        | none => ⟨some (.clean₁ false), R', tapeOf x.length (tracks (tm.step c)) L' R'⟩ := by
  set a := tm.tr q c.inputSymbol c.workTapeSymbols with ha
  have hcollect := run_collect tm G q
  rw [← inputSymbol_eq_tracks,
    show (fun i => (tracks c (.work i)).cells (tracks c (.work i)).head) = c.workTapeSymbols
      from rfl, ← ha] at hcollect
  obtain ⟨m₂, right₂, L₂, R₂, hm₂, hL₂, hR₂, G₂, hrun₂⟩ :=
    run_passes tm a (k + 1) .input rfl (tracks c) L R G true
  rw [tracksAfter_input tm hq] at G₂ hrun₂
  have hLR : L₂ ≤ R₂ + 1 := by have := G₂.left; have := G₂.right; omega
  obtain ⟨m₃, hm₃, hwalk⟩ := run_toStart tm hLR right₂ (afterStep a)
  refine ⟨((R - L + 1).toNat + 1) + m₂ + m₃, L₂, R₂, ?_, by omega, by omega, G₂, ?_⟩
  · have : (R₂ - L₂ + 1).toNat ≤ (R - L + 1).toNat + 2 * (k + 2) := by omega
    nlinarith
  · have hst : (tm.step c).state = a.state := by rw [tm.step_of_state hq, Action.apply_state]
    rw [hst, AbsCfg.run_add, AbsCfg.run_add, hcollect]
    change ((standing tm true (fromSide true (.pass a .input)) _ _ _ _).run m₂).run m₃ = _
    rw [hrun₂, hwalk]
    rcases hs : a.state with _ | q' <;>
      simp [hs, afterStep, Phase.startsRight, standing, fromSide, fromLeft, fromRight]

/-- The initialization sweep, as a function of the flag for the first cell and a cell. -/
private def initF (first : Bool) :
    Option (Symbol ⊕ Cell k Symbol) → Bool × Option (Symbol ⊕ Cell k Symbol)
  | some (.inl b) => (false, some (.inr (initCell false first (some b))))
  | a => (first, a)

omit [Fintype Symbol] [Fintype State] in
private lemma sweepOut_initF (first : Bool) (x : List Symbol) :
    sweepOut (initF (k := k)) first (x.map fun b => some (.inl b)) =
      (first && x.isEmpty, (x.zipIdx.map fun (b, i) =>
        some (.inr (initCell false (first && i == 0) (some b))))) := by
  induction x generalizing first with
  | nil => simp [sweepOut]
  | cons b x ih =>
    simp only [List.map_cons, sweepOut, initF, ih, Bool.false_and, List.isEmpty_cons,
      Bool.and_false, List.zipIdx_cons, Prod.mk.injEq, List.cons.injEq, true_and, List.zipIdx_succ,
      List.map_map]
    exact ⟨by simp, by simp [Function.comp_def]⟩

omit [Fintype Symbol] [Fintype State] in
/-- The tracks of the initial configuration. -/
private lemma cellOf_init (x : List Symbol) (z : ℤ) (hz₁ : -1 ≤ z) (hz₂ : z ≤ x.length) :
    cellOf x.length (tracks (tm.initCfg x)) z =
      initCell (decide (z = -1)) (decide (z = 0))
        (if 0 ≤ z then x[z.toNat]? else none) := by
  refine Cell.ext
    (funext fun j => by cases j <;> simp [cellOf, tracks, initCell, MultiTapeNTM.initCfg, Cfg.init])
    (funext fun j => by cases j <;> simp [cellOf, tracks, initCell, MultiTapeNTM.initCfg, Cfg.init])
    (by simp [cellOf, initCell]) ?_ (by simp [cellOf, initCell])
  simp only [cellOf, initCell]
  by_cases h1 : z = -1
  · simp [h1]
  · by_cases h2 : z = x.length
    · simp [h2]
    · simp [h1, h2, show 0 ≤ z by omega, List.getElem?_eq_getElem (by omega : z.toNat < x.length)]

omit [Fintype Symbol] [Fintype State] in
private lemma good_init (x : List Symbol) :
    Good x.length (tracks (tm.initCfg x)) (-1) x.length where
  left := le_rfl
  right := le_rfl
  head j := by cases j <;> simp [tracks, MultiTapeNTM.initCfg, Cfg.init]
  blank j z hz := by
    cases j <;> simp [tracks, MultiTapeNTM.initCfg, Cfg.init]
    omega
  input := by simp [tracks, MultiTapeNTM.initCfg, Cfg.init]

/-- **Initialization.** On the plain input `x`, the machine encodes the initial configuration on
cells `-1, …, |x|` and stands on cell `-1`, ready to collect, after `2 |x| + 6` steps. -/
private lemma run_init (x : List Symbol) :
    (tm.toSingleTape.absInit (x.map .inl)).run (2 * x.length + 6) =
      ⟨some (.collect tm.q₀ fun _ => none), -1,
        tapeOf x.length (tracks (tm.initCfg x)) (-1) x.length⟩ := by
  set cells₀ := (BiTape.mk₁ (x.map Sum.inl : List (Symbol ⊕ Cell k Symbol))).read
  have hread (z : ℤ) : cells₀ z = if 0 ≤ z then (x[z.toNat]?).map Sum.inl else none := by
    simp [cells₀, BiTape.read_mk₁]
  set cells₁ := Function.update cells₀ (-1) (some (.inr (initCell true false none)))
  set tape := tapeOf x.length (tracks (tm.initCfg x)) (-1) x.length
  set cells₂ := Function.update tape x.length none
  have h₂ : (tm.toSingleTape.absInit (x.map .inl)).run 2 = ⟨some (.init₂ true), 0, cells₁⟩ := by
    change (⟨some (SimState.init₀ : SimState k Symbol State), 0, cells₀⟩ :
      tm.toSingleTape.AbsCfg).run 2 = _
    rw [AbsCfg.run_succ, AbsCfg.run_succ, AbsCfg.run_zero]
    exact next_some_eq tm (by simp [simTr, moveShift, cells₁])
  have hsweep : (⟨some (.init₂ true), 0, cells₁⟩ : tm.toSingleTape.AbsCfg).run x.length =
      ⟨some (.init₂ (true && x.isEmpty)), x.length, cells₂⟩ := by
    rw [← List.length_map (f := fun b : Symbol => some (Sum.inl b)) (as := x)]
    refine (run_sweep_mk tm .init₂ initF .right _
      (fun d a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha; rfl) true 0 cells₁ cells₂
      (fun j hj => by
        simp only [List.length_map] at hj
        simp [cells₁, moveShift, hread, List.getElem?_eq_getElem hj])
      (fun j hj => by
        simp only [List.length_map] at hj
        simp only [cells₂, tape, moveShift, zero_add, one_mul]
        rw [Function.update_of_ne (by omega), tapeOf_of_mem (by omega) (by omega),
          cellOf_init tm x j (by omega) (by omega),
          List.getElem_of_eq (congrArg Prod.snd (sweepOut_initF true x))]
        simp [List.getElem?_eq_getElem hj, Bool.beq_eq_decide_eq, show ¬ (j : ℤ) = -1 by omega])
      (fun z hz => by
        simp only [outsideDir, List.length_map, zero_add] at hz
        dsimp only [cells₂, cells₁, tape]
        rcases eq_or_ne z x.length with rfl | hzn
        · simp [hread]
        · rcases eq_or_ne z (-1) with rfl | hzm
          · rw [Function.update_of_ne hzn, Function.update_self, tapeOf_of_mem le_rfl (by omega),
              cellOf_init tm x (-1) le_rfl (by omega)]
            simp
          · rw [Function.update_of_ne hzn, Function.update_of_ne hzm,
              tapeOf_of_lt (by omega), hread]
            by_cases h0 : 0 ≤ z
            · simp [h0, List.getElem?_eq_none (by omega : x.length ≤ z.toNat)]
            · simp [h0])).trans ?_
    simp [sweepOut_initF, moveShift]
  have hlast : some (.inr (initCell false (true && x.isEmpty) none)) = tape x.length := by
    dsimp only [tape]
    rw [tapeOf_of_mem (by omega) le_rfl, cellOf_init tm x x.length (by omega) le_rfl]
    cases x <;>
      simp [show ∀ n : ℕ, (n : ℤ) + 1 ≠ -1 by omega, show ∀ n : ℕ, (n : ℤ) + 1 ≠ 0 by omega]
  rw [show 2 * x.length + 6 =
      2 + (x.length + ((((x.length : ℤ) - (-1) + 1).toNat + 1) + 1)) by omega,
    AbsCfg.run_add, h₂, AbsCfg.run_add, hsweep, AbsCfg.run_succ]
  simp only [AbsCfg.next, toSingleTape_tr, cells₂, Function.update_self, simTr, moveShift,
    add_zero, hlast, Function.update_idem, Function.update_eq_self]
  exact run_walk tm .left (L := -1) (R := x.length) (by omega) (.collect tm.q₀)

/-- The cleanup sweep, as a function of whether the origin is behind and a cell. -/
private def cleanF (passed : Bool) :
    Option (Symbol ⊕ Cell k Symbol) → Bool × Option (Symbol ⊕ Cell k Symbol)
  | some (.inr c) => if passed then (true, none) else if c.origin then (true, some (.inr c))
    else (false, convert c)
  | a => (passed, a)

/-- Cell `z` after the cleanup sweep: blank left of the origin, the origin as it was, and the
output symbol right of it. -/
private def cleanCell (n : ℕ) (td : Track k → TrackTape Symbol) (z : ℤ) :
    Option (Symbol ⊕ Cell k Symbol) :=
  if z < 0 then none else if z = 0 then some (.inr (cellOf n td z)) else convert (cellOf n td z)

/-- The cells `start, start - 1, …` after the cleanup sweep. -/
private def cleanList (n : ℕ) (td : Track k → TrackTape Symbol) (start : ℤ) :
    ℕ → List (Option (Symbol ⊕ Cell k Symbol))
  | 0 => []
  | W + 1 => cleanCell n td start :: cleanList n td (start - 1) W

omit [Fintype Symbol] [Fintype State] in
private lemma getElem_cleanList (n : ℕ) (td : Track k → TrackTape Symbol) (start : ℤ) (W i : ℕ)
    (hi : i < (cleanList n td start W).length) :
    (cleanList n td start W)[i] = cleanCell n td (start - i) := by
  induction W generalizing start i with
  | zero => simp [cleanList] at hi
  | succ W ih =>
    rcases i with _ | i
    · simp [cleanList]
    · simp only [cleanList, List.getElem_cons_succ]
      rw [ih]; congr 1; push_cast; ring

omit [Fintype Symbol] [Fintype State] in
@[simp] private lemma length_cleanList (n : ℕ) (td : Track k → TrackTape Symbol) (start : ℤ)
    (W : ℕ) : (cleanList n td start W).length = W := by
  induction W generalizing start <;> simp [cleanList, *]

omit [Fintype Symbol] [Fintype State] in
private lemma sweepOut_clean (n : ℕ) (td : Track k → TrackTape Symbol) :
    ∀ (W : ℕ) (start : ℤ), sweepOut cleanF (decide (start < 0)) (region n td start (-1) W) =
      (decide (start - W < 0), cleanList n td start W)
  | 0, start => by simp [region, cleanList, sweepOut]
  | W + 1, start => by
    have hcell : cleanF (decide (start < 0)) (some (.inr (cellOf n td start))) =
        (decide (start + -1 < 0), cleanCell n td start) := by
      simp only [cleanF, cleanCell, cellOf]
      split_ifs <;> simp_all <;> omega
    simp only [region, sweepOut, hcell, sweepOut_clean n td W (start + -1), cleanList,
      Prod.mk.injEq, decide_eq_decide]
    exact ⟨by omega, by rw [show start + -1 = start - 1 by ring]⟩

/-- First half of cleanup: sweep left converting cells to `cleanCell`, then turn around onto `L`. -/
private lemma run_clean_sweep {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ}
    (G : Good n td L R) :
    (⟨some (.clean₁ false), R, tapeOf n td L R⟩ : tm.toSingleTape.AbsCfg).run
        ((R - L + 1).toNat + 1) =
      ⟨some .clean₂, L, fun z => if L ≤ z ∧ z ≤ R then cleanCell n td z else none⟩ := by
  have hL := G.left; have hR := G.right
  set cells₁ : ℤ → Option (Symbol ⊕ Cell k Symbol) :=
    fun z => if L ≤ z ∧ z ≤ R then cleanCell n td z else none
  have hsweep := sweepOut_clean n td (R - L + 1).toNat R
  rw [decide_eq_false (by omega : ¬ R < 0)] at hsweep
  rw [AbsCfg.run_add,
    ← length_region n td (startPos .left L R) (moveShift (some .left)) (R - L + 1).toNat,
    run_sweep_mk tm SimState.clean₁ cleanF .left _
      (fun d a ha => by
        obtain ⟨z, rfl⟩ := exists_of_mem_region ha
        cases d <;> by_cases ho : (cellOf n td z).origin <;> simp [simTr, cleanF, ho])
      false R (tapeOf n td L R) cells₁ (tapeOf_eq_region .left (by omega))
      (fun j hj => by
        simp only [length_region] at hj
        simp only [startPos, moveShift]
        rw [List.getElem_of_eq (congrArg Prod.snd hsweep), getElem_cleanList]
        simp [cells₁, show L + j ≤ R by omega, sub_eq_add_neg])
      (fun z hz => by
        simp only [outsideDir, length_region] at hz
        simp [cells₁, tapeOf_of_lt (by omega : z < L ∨ R < z), show ¬ (L ≤ z ∧ z ≤ R) by omega]),
    AbsCfg.run_succ, AbsCfg.run_zero]
  simp only [length_region, moveShift]
  have hpos : R + -1 * ((R - L + 1).toNat : ℤ) = L - 1 := by omega
  have hnone : cells₁ (L - 1) = none := by simp [cells₁, show ¬ L ≤ L - 1 by omega]
  rw [hpos]
  exact next_some_eq tm (by simp [hnone, simTr, moveShift, Function.update_eq_self_iff])

/-- **Cleanup.** From the right end, the machine converts the occupied cells to the output and
erases the rest, walks back to the origin and halts there, leaving exactly the output `out` on
the tape. -/
private lemma run_clean {n : ℕ} {td : Track k → TrackTape Symbol} {L R : ℤ} (G : Good n td L R)
    (out : List Symbol) (hout : ∀ z, (td .output).cells z = if 0 ≤ z then out[z.toNat]? else none) :
    (⟨some (.clean₁ false), R, tapeOf n td L R⟩ : tm.toSingleTape.AbsCfg).run
        ((R - L + 1).toNat + 1 + ((-L).toNat + 1)) =
      ⟨none, 0, (BiTape.mk₁ (out.map .inl)).read⟩ := by
  have hL := G.left; have hR := G.right
  set cells₁ : ℤ → Option (Symbol ⊕ Cell k Symbol) :=
    fun z => if L ≤ z ∧ z ≤ R then cleanCell n td z else none
  have hblank (j : ℕ)
      (hj : j < (List.replicate (-L).toNat (none : Option (Symbol ⊕ Cell k Symbol))).length) :
      cells₁ (L + moveShift (some .right) * j) =
        (List.replicate (-L).toNat (none : Option (Symbol ⊕ Cell k Symbol)))[j] := by
    simp only [List.length_replicate] at hj
    simp only [cells₁, moveShift, one_mul, List.getElem_replicate,
      ite_eq_left (by omega : L ≤ L + j ∧ L + j ≤ R), cleanCell, ite_eq_left (by omega : L + j < 0)]
  rw [AbsCfg.run_add, run_clean_sweep tm G, AbsCfg.run_add _ ((-L).toNat) 1,
    ← List.length_replicate (n := (-L).toNat) (a := (none : Option (Symbol ⊕ Cell k Symbol))),
    run_sweep_mk tm (D := Unit) (fun _ => .clean₂) (fun d a => (d, a)) .right _
      (fun _ _ ha => by rw [List.eq_of_mem_replicate ha]; rfl) () L cells₁ cells₁ hblank
      (fun j hj => (hblank j hj).trans
        (List.getElem_of_eq (sweepOut_walk (fun d _ => d) () _) _).symm)
      (fun _ _ => rfl),
    AbsCfg.run_succ, AbsCfg.run_zero]
  simp only [List.length_replicate, moveShift, one_mul]
  have hpos : L + ((-L).toNat : ℤ) = 0 := by omega
  have h0 : cells₁ 0 = some (.inr (cellOf n td 0)) := by
    simp [cells₁, cleanCell, show L ≤ 0 ∧ 0 ≤ R by omega]
  simp only [hpos, AbsCfg.next, h0, toSingleTape_tr, simTr, moveShift, add_zero]
  congr 1
  funext z
  rw [BiTape.read_mk₁]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [convert, cellOf, hout]
  · rw [Function.update_of_ne hz0]
    by_cases h : L ≤ z ∧ z ≤ R
    · by_cases h0 : 0 ≤ z <;>
        simp [cells₁, h, h0, cleanCell, hz0, convert, cellOf, hout, show z < 0 ↔ ¬ 0 ≤ z by omega]
    · have hb := G.blank .output z (by omega)
      simp only [cells₁, h, ↓reduceIte, List.getElem?_map]
      split_ifs with h0 <;> simp_all

/-- **The run so far.** After the first `u` simulated steps the single-tape machine encodes the
configuration reached by `tm`, within `2 |x| + 6 + K² u (|x| + u + 1)` steps for
`K = 2 k + 10`, on at most `|x| + 2 + 2 (k + 2) u` occupied cells. -/
private lemma reach (x : List Symbol) : ∀ u : ℕ, ∃ m L R,
    m ≤ 2 * x.length + 6 + (2 * k + 10) ^ 2 * u * (x.length + u + 1) ∧
    (R - L + 1).toNat ≤ x.length + 2 + 2 * (k + 2) * u ∧
    Good x.length (tracks (tm.runFrom (tm.initCfg x) u)) L R ∧
    (tm.toSingleTape.absInit (x.map .inl)).run m =
      match (tm.runFrom (tm.initCfg x) u).state with
      | some q => ⟨some (.collect q fun _ => none), L,
          tapeOf x.length (tracks (tm.runFrom (tm.initCfg x) u)) L R⟩
      | none => ⟨some (.clean₁ false), R,
          tapeOf x.length (tracks (tm.runFrom (tm.initCfg x) u)) L R⟩
  | 0 => ⟨2 * x.length + 6, -1, x.length, by omega, by omega, good_init tm x, by rw [run_init]; rfl⟩
  | u + 1 => by
    obtain ⟨m, L, R, hm, hW, G, hrun⟩ := reach x u
    rw [runFrom_succ]
    rcases hq : (tm.runFrom (tm.initCfg x) u).state with _ | q
    · rw [step_of_halt hq]
      refine ⟨m, L, R, hm.trans (Nat.add_le_add_left
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ u)) (by omega)) _),
        hW.trans (by nlinarith), G, by rw [hrun, hq]⟩
    · rw [hq] at hrun
      obtain ⟨m', L', R', hm', hL', hR', G', hrun'⟩ := run_step tm hq G
      refine ⟨m + m', L', R', ?_, by have := Nat.mul_add (2 * (k + 2)) u 1; omega, G',
        by rw [AbsCfg.run_add, hrun, hrun']⟩
      have h₁ : (R - L + 1).toNat + 2 * k + 8 ≤ (2 * k + 10) * (x.length + u + 1) := by nlinarith
      have h₂ : m' ≤ (2 * k + 10) ^ 2 * (x.length + u + 1) := by
        simpa [sq, Nat.mul_assoc] using hm'.trans (Nat.mul_le_mul (by omega) h₁)
      nlinarith

end Turing.MultiTapeTM.ToSingleTape

public section

namespace Turing.MultiTapeTM

open ToSingleTape Cslib.Turing Cslib.Turing.SingleTapeTM

variable {k : ℕ} {Symbol State : Type} [Fintype Symbol] [Fintype State]
  (tm : MultiTapeTM k Symbol State)

/-- **Multi-tape machines in quadratic time on one tape.** If the `k`-work-tape machine `tm`
halts on `x` within `t` steps, then the single-tape machine `toSingleTape tm` outputs the same
output, in plain symbols, within `4 (2k + 10)² (t + 1) (|x| + t + 1)` steps. -/
theorem outputsWithinTime_toSingleTape {x : List Symbol} {t : ℕ}
    (hhalt : (tm.runFrom (tm.initCfg x) t).Halted) :
    tm.toSingleTape.OutputsWithinTime (x.map .inl)
      ((tm.runFrom (tm.initCfg x) t).output.map .inl)
      (4 * (2 * k + 10) ^ 2 * (t + 1) * (x.length + t + 1)) := by
  obtain ⟨m, L, R, hm, hW, G, hrun⟩ := reach tm x t
  rw [show (tm.runFrom (tm.initCfg x) t).state = none from hhalt] at hrun
  apply outputsWithinTime_of_absRun
  have hle : m + ((R - L + 1).toNat + 1 + ((-L).toNat + 1)) ≤
      4 * (2 * k + 10) ^ 2 * (t + 1) * (x.length + t + 1) := by
    set K2 := (2 * k + 10) ^ 2
    have h₁ : (-L).toNat ≤ (R - L + 1).toNat := by have := G.left; have := G.right; omega
    have e₁ : 3 ≤ K2 := by dsimp only [K2]; nlinarith
    have e₂ : k + 2 ≤ K2 := by dsimp only [K2]; nlinarith
    have hpart : 4 * K2 * (t + 1) * (x.length + t + 1) =
        4 * (K2 * t * (x.length + t + 1)) + 4 * K2 * (x.length + t + 1) := by ring
    rw [hpart]
    nlinarith [Nat.mul_le_mul_right x.length e₁, Nat.mul_le_mul_right t e₂]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, AbsCfg.run_add, AbsCfg.run_add, hrun,
    run_clean tm G (tm.runFrom (tm.initCfg x) t).output fun _ => rfl, AbsCfg.run_of_none rfl]

/-- The same bound for a computation with the shared time and space bounds. -/
theorem outputsWithinTime_toSingleTape_of_computesInTimeAndSpace {x y : List Symbol} {t s : ℕ}
    (h : tm.ComputesInTimeAndSpace x y t s) :
    tm.toSingleTape.OutputsWithinTime (x.map .inl) (y.map .inl)
      (4 * (2 * k + 10) ^ 2 * (t + 1) * (x.length + t + 1)) := by
  obtain ⟨⟨u, hu, hout⟩, htime, -⟩ := h
  have hhalt := runsInTime_iff_halted.1 htime
  have heq : tm.runFrom (tm.initCfg x) t = tm.runFrom (tm.initCfg x) u :=
    (le_total t u).elim (fun h => (runFrom_eq_of_halt tm _ h hhalt).symm)
      (fun h => runFrom_eq_of_halt tm _ h hu)
  rw [← hout, ← heq]
  exact tm.outputsWithinTime_toSingleTape hhalt

end Turing.MultiTapeTM
