/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BiTape
public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.SingleTape.Decision
import CslibFrontier.Computability.Machines.Turing.SingleTape.PostTuringMachine

/-!
# Crossing sequences of single-tape Turing machines

Hennie's crossing-sequence method for cslib's deterministic single-tape machines
`Cslib.Turing.SingleTapeTM`. A run is replayed in absolute coordinates: an `AbsCfg` records the
state, an integer head position and an integer-indexed tape, with input cell `i` at position
`i`. The boundary `k : ℤ` separates cells `k - 1` and `k`. The crossing sequence at `k` lists
the states entered by the steps whose head move crosses that boundary.

## Main definitions

* `Cslib.Turing.SingleTapeTM.AbsCfg`, `AbsCfg.next`, `AbsCfg.run`, `absInit`: the run in
  absolute coordinates. `Agrees` links it to the `BiTape` configurations of `tm.step`.
* `Cslib.Turing.SingleTapeTM.AbsCfg.scanned`: the symbol under the head.
* `Cslib.Turing.SingleTapeTM.AbsCfg.shift d`: translation by `d` cells.
* `Cslib.Turing.SingleTapeTM.AbsCfg.crossings k a t`: the crossing sequence at boundary `k`
  during the first `t` steps from `a`.

## Main results

* `Cslib.Turing.SingleTapeTM.absRun_of_relatesWithinSteps`: if `tm.step` leads from the initial
  configuration on `l` to a halted configuration within `t` steps, the absolute run from
  `absInit l` has halted at step `t` and scans the same symbol. `absRun_of_outputsWithinTime`
  and `DecidesByHeadInTime.absRun` specialize it.
* `Cslib.Turing.SingleTapeTM.AbsCfg.run_shift`, `AbsCfg.crossings_shift`: translation
  invariance of runs and crossing sequences.
* `Cslib.Turing.SingleTapeTM.AbsCfg.sum_length_crossings_le`: for any finite set of boundaries,
  the crossing sequences during `t` steps have total length at most `t`.
  `AbsCfg.length_crossings_le` is the single-boundary case, and `AbsCfg.crossings_eq_of_halted`
  says that steps after the halt add no crossings.
* `Cslib.Turing.SingleTapeTM.cut_and_paste_run`: let the prefixes `u₁, u₂` be both empty or both
  nonempty. If the runs on `u₁ ++ v₁` and `u₂ ++ v₂` have halted by steps `t₁` and `t₂` with
  equal crossing sequences after the prefixes, then the run on `u₁ ++ v₂` has halted by step
  `t₁ + t₂`. On the left of `|u₁|` its crossing sequences are those of the first run, on the
  right those of the second run, shifted by `|u₂| - |u₁|`. It scans the final symbol of one of
  the two runs.
* `Cslib.Turing.SingleTapeTM.cut_and_paste`: the same for canonical outputs: any output of `tm`
  on `u₁ ++ v₂` begins with the first symbol of one of the two original outputs.

## References

* [F. C. Hennie, *One-tape, off-line Turing machine computations*][Hennie1965]
-/

public section

open Cslib Cslib.Turing Relation

namespace Cslib.Turing.SingleTapeTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] (tm : SingleTapeTM Symbol)

/-- Integer displacement of an optional head movement. -/
@[expose] def moveShift : Option _root_.Turing.Dir → ℤ
  | none => 0
  | some .left => -1
  | some .right => 1

/-- Configuration with an absolute head position and integer-indexed tape. -/
structure AbsCfg where
  /-- The current state; `none` once the machine has halted. -/
  state : Option tm.State
  /-- The absolute head position; input cell `i` sits at position `i`. -/
  pos : ℤ
  /-- The tape contents, indexed by absolute position. -/
  cells : ℤ → Option Symbol

variable {tm}

/-- One step in absolute coordinates; halted configurations are fixed. -/
@[expose] def AbsCfg.next (c : tm.AbsCfg) : tm.AbsCfg :=
  match c.state with
  | none => c
  | some q =>
    let r := tm.tr q (c.cells c.pos)
    ⟨r.2, c.pos + moveShift r.1.movement,
      Function.update c.cells c.pos r.1.symbol⟩

/-- The absolute configuration after `t` steps. -/
@[expose] def AbsCfg.run (c : tm.AbsCfg) (t : ℕ) : tm.AbsCfg := AbsCfg.next^[t] c

variable (tm) in
/-- Initial absolute configuration on input `l`: head at cell `0`. -/
@[expose] def absInit (l : List Symbol) : tm.AbsCfg :=
  ⟨some tm.q₀, 0, (BiTape.mk₁ l).read⟩

/-- A finite configuration agrees with an absolute one. -/
@[expose] def Agrees (c : tm.Cfg) (a : tm.AbsCfg) : Prop :=
  c.state = a.state ∧ c.BiTape.Represents a.cells a.pos

theorem agrees_init (l : List Symbol) : Agrees (tm.initCfg l) (tm.absInit l) :=
  ⟨rfl, fun _ => by simp [absInit, initCfg]⟩

theorem Agrees.step {c c' : tm.Cfg} {a : tm.AbsCfg} (h : Agrees c a)
    (hs : tm.step c = some c') : Agrees c' a.next := by
  rcases c with ⟨_ | q, t⟩
  · simp [SingleTapeTM.step] at hs
  · rcases a with ⟨_, p, f⟩
    obtain ⟨rfl, hrep⟩ := h
    have hhead : t.head = f p := hrep.head
    rw [step_some, Option.some.injEq] at hs
    subst hs
    have hdir (d : Option _root_.Turing.Dir) : ((dirToSign d : SignType) : ℤ) = moveShift d := by
      rcases d with _ | _ | _ <;> rfl
    refine ⟨by simp [AbsCfg.next, hhead], ?_⟩
    simp only [AbsCfg.next, hhead, ← biTape_step_dirToSign, ← hdir]
    exact hrep.step _

lemma AbsCfg.next_of_none {a : tm.AbsCfg} (h : a.state = none) : a.next = a := by
  simp [next, h]

lemma AbsCfg.run_succ (a : tm.AbsCfg) (t : ℕ) : a.run (t + 1) = a.next.run t :=
  Function.iterate_succ_apply _ _ _

lemma AbsCfg.run_zero (a : tm.AbsCfg) : a.run 0 = a := rfl

lemma AbsCfg.run_of_none {a : tm.AbsCfg} (h : a.state = none) (t : ℕ) : a.run t = a :=
  Function.iterate_fixed (next_of_none h) t

lemma AbsCfg.run_add (a : tm.AbsCfg) (s t : ℕ) : a.run (s + t) = (a.run s).run t := by
  rw [run, run, run, Nat.add_comm, Function.iterate_add_apply]

/-- The symbol under the head. -/
@[expose] def AbsCfg.scanned (c : tm.AbsCfg) : Option Symbol := c.cells c.pos

/-- Translate a configuration `d` cells to the right: the head and every cell move by `d`. -/
@[expose] def AbsCfg.shift (d : ℤ) (c : tm.AbsCfg) : tm.AbsCfg :=
  ⟨c.state, c.pos + d, fun p => c.cells (p - d)⟩

@[simp] lemma AbsCfg.shift_state (d : ℤ) (c : tm.AbsCfg) : (c.shift d).state = c.state := rfl

@[simp] lemma AbsCfg.shift_pos (d : ℤ) (c : tm.AbsCfg) : (c.shift d).pos = c.pos + d := rfl

@[simp] lemma AbsCfg.shift_cells (d : ℤ) (c : tm.AbsCfg) (p : ℤ) :
    (c.shift d).cells p = c.cells (p - d) := rfl

@[simp] lemma AbsCfg.scanned_shift (d : ℤ) (c : tm.AbsCfg) : (c.shift d).scanned = c.scanned := by
  simp [scanned]

/-- **Translation invariance.** Shifting commutes with a step. -/
lemma AbsCfg.next_shift (d : ℤ) (c : tm.AbsCfg) : (c.shift d).next = c.next.shift d := by
  rcases c with ⟨_ | q, p, f⟩
  · rfl
  · simp only [shift, next, add_sub_cancel_right, add_right_comm]
    congr 1
    funext x
    grind [Function.update]

/-- **Translation invariance.** Shifting commutes with running. -/
lemma AbsCfg.run_shift (d : ℤ) (c : tm.AbsCfg) (t : ℕ) :
    (c.shift d).run t = (c.run t).shift d := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [run_succ, run_succ, next_shift, ih]

/-- Cell `p` lies to the left of the boundary between cells `k - 1` and `k`. -/
@[expose] def IsLeftOf (k p : ℤ) : Prop := p < k

instance (k p : ℤ) : Decidable (IsLeftOf k p) := Int.decLt _ _

/-- The crossing sequence at the boundary between cells `k - 1` and `k` during the first `t`
steps: the states entered by the steps that move the head across that boundary. -/
@[expose] def AbsCfg.crossings (k : ℤ) : tm.AbsCfg → ℕ → List (Option tm.State)
  | _, 0 => []
  | a, t + 1 =>
    if IsLeftOf k a.pos ↔ IsLeftOf k a.next.pos then a.next.crossings k t
    else a.next.state :: a.next.crossings k t

private lemma AbsCfg.next_pos_bounds (a : tm.AbsCfg) :
    -1 ≤ a.next.pos - a.pos ∧ a.next.pos - a.pos ≤ 1 := by
  rcases a with ⟨_ | q, p, f⟩
  · simp [next]
  · simp only [next, add_sub_cancel_left]
    rcases (tm.tr q (f p)).1.movement with _ | _ | _ <;> decide

lemma AbsCfg.length_crossings_succ (a : tm.AbsCfg) (k : ℤ) (t : ℕ) :
    (a.crossings k (t + 1)).length =
      (if IsLeftOf k a.pos ↔ IsLeftOf k a.next.pos then 0 else 1) +
        (a.next.crossings k t).length := by
  grind [crossings]

/-- **Sum lemma.** The crossing sequences at any finite set of boundaries have total length at
most the number of steps. -/
theorem AbsCfg.sum_length_crossings_le (K : Finset ℤ) (a : tm.AbsCfg) (t : ℕ) :
    ∑ k ∈ K, (a.crossings k t).length ≤ t := by
  induction t generalizing a with
  | zero => simp [crossings]
  | succ t ih =>
    simp only [length_crossings_succ, Finset.sum_add_distrib]
    have h1 : (K.filter fun k => ¬(IsLeftOf k a.pos ↔ IsLeftOf k a.next.pos)).card ≤ 1 := by
      have := a.next_pos_bounds
      rw [Finset.card_le_one]
      grind [IsLeftOf]
    simp only [Finset.card_filter, ite_not] at h1
    have h2 := ih a.next
    omega

lemma AbsCfg.crossings_of_none {a : tm.AbsCfg} (h : a.state = none) (k : ℤ) (t : ℕ) :
    a.crossings k t = [] := by
  induction t with
  | zero => rfl
  | succ t ih => simp [crossings, next_of_none h, ih]

/-- A crossing sequence is no longer than the number of steps. -/
lemma AbsCfg.length_crossings_le (a : tm.AbsCfg) (k : ℤ) (t : ℕ) :
    (a.crossings k t).length ≤ t := by
  simpa using a.sum_length_crossings_le {k} t

/-- **Translation invariance.** The shifted run crosses the shifted boundary in the same
states. -/
lemma AbsCfg.crossings_shift (d k : ℤ) (c : tm.AbsCfg) (t : ℕ) :
    (c.shift d).crossings (k + d) t = c.crossings k t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have hl (p : ℤ) : IsLeftOf (k + d) (p + d) ↔ IsLeftOf k p := add_lt_add_iff_right d
    simp only [crossings, next_shift, shift_pos, shift_state, hl, ih]

/-- One step from `a` to `a.next` that stays strictly left of `k` crosses no boundary
`k' ≥ k`. -/
private lemma AbsCfg.crossings_succ_of_left {k k' : ℤ} (hk : k ≤ k') {a : tm.AbsCfg} {t : ℕ}
    (h1 : IsLeftOf k a.pos) (h2 : IsLeftOf k a.next.pos) :
    a.crossings k' (t + 1) = a.next.crossings k' t := by
  grind [crossings, IsLeftOf]

/-- A run that starts left of `k` and never crosses `k` crosses no boundary `k' ≥ k`. -/
private lemma AbsCfg.crossings_eq_nil_of_left {k k' : ℤ} (hk : k ≤ k') {t : ℕ} {a : tm.AbsCfg}
    (ha : IsLeftOf k a.pos) (h : a.crossings k t = []) : a.crossings k' t = [] := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => grind [crossings, IsLeftOf]

/-- Two runs whose first steps have the same endpoints and target state, and whose remaining
crossing sequences at `k` agree, have equal crossing sequences at `k`. -/
private lemma AbsCfg.crossings_succ_congr {k : ℤ} {C A : tm.AbsCfg} {t s : ℕ}
    (hp : C.pos = A.pos) (hp' : C.next.pos = A.next.pos) (hs : C.next.state = A.next.state)
    (h : C.next.crossings k t = A.next.crossings k s) :
    C.crossings k (t + 1) = A.crossings k (s + 1) := by
  simp only [crossings, hp, hp', hs, h]

private lemma AbsCfg.next_cells_of_ne (a : tm.AbsCfg) {p : ℤ} (hp : p ≠ a.pos) :
    a.next.cells p = a.cells p := by
  rcases a with ⟨_ | q, i, f⟩ <;> simp [next, Function.update_of_ne hp]

lemma AbsCfg.run_of_crossings_nil {k : ℤ} {t : ℕ} :
    ∀ {a : tm.AbsCfg}, a.crossings k t = [] →
      (IsLeftOf k (a.run t).pos ↔ IsLeftOf k a.pos) ∧
        ∀ p, (IsLeftOf k p ↔ ¬ IsLeftOf k a.pos) → (a.run t).cells p = a.cells p := by
  induction t with
  | zero => exact fun _ => ⟨Iff.rfl, fun _ _ => rfl⟩
  | succ t ih =>
    intro a h
    simp only [crossings] at h
    split_ifs at h with hc
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨run_succ a t ▸ h1.trans hc.symm, fun p hp => ?_⟩
    rw [run_succ, h2 p (by grind), next_cells_of_ne _ (by grind)]

/-- Crossing sequences of consecutive time intervals concatenate. -/
lemma AbsCfg.crossings_add (k : ℤ) (j : ℕ) :
    ∀ (a : tm.AbsCfg) (t : ℕ),
      a.crossings k (j + t) = a.crossings k j ++ (a.run j).crossings k t := by
  induction j with
  | zero => simp [crossings, run_zero]
  | succ j ih =>
    intro a t
    rw [Nat.add_right_comm, run_succ]
    grind [crossings]

/-- The first crossing of a nonempty crossing sequence. -/
private lemma AbsCfg.exists_first_crossing {k : ℤ} {s : Option tm.State}
    {σ : List (Option tm.State)} {T : ℕ} {a : tm.AbsCfg} (h : a.crossings k T = s :: σ) :
    ∃ j d, T = j + (d + 1) ∧ a.crossings k j = [] ∧
      ¬(IsLeftOf k (a.run j).pos ↔ IsLeftOf k (a.run j).next.pos) ∧
      (a.run j).next.state = s ∧ (a.run j).next.crossings k d = σ := by
  induction T generalizing a with
  | zero => simp [crossings] at h
  | succ T ih =>
    simp only [crossings] at h
    split_ifs at h with hc
    · obtain ⟨j, d, rfl, h0, h1, h2, h3⟩ := ih h
      exact ⟨j + 1, d, by omega, by simp [crossings, hc, h0], by rwa [run_succ],
        by rwa [run_succ], by rwa [run_succ]⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact ⟨0, T, by omega, rfl, hc, rfl, rfl⟩

omit [Inhabited Symbol] [Fintype Symbol] in
/-- Reverse an optional tape-head movement. -/
private def dirOpp : Option _root_.Turing.Dir → Option _root_.Turing.Dir
  | none => none
  | some .left => some .right
  | some .right => some .left

omit [Inhabited Symbol] [Fintype Symbol] in
private lemma moveShift_dirOpp (d : Option _root_.Turing.Dir) :
    moveShift (dirOpp d) = -moveShift d := by
  rcases d with _ | _ | _ <;> rfl

/-- Reflect a single-tape machine's head movements left-for-right, keeping its state type,
initial state, written symbols, and target states unchanged. -/
private def rev (tm : SingleTapeTM Symbol) : SingleTapeTM Symbol where
  State := tm.State
  stateFintype := tm.stateFintype
  q₀ := tm.q₀
  tr q s :=
    let r := tm.tr q s
    (⟨r.1.symbol, dirOpp r.1.movement⟩, r.2)

/-- Reflect an absolute configuration across boundary `k`: cell `p` maps to `2 * k - 1 - p`,
and the machine reverses its head movements. -/
private def AbsCfg.reflect (k : ℤ) (c : tm.AbsCfg) : tm.rev.AbsCfg :=
  ⟨c.state, 2 * k - 1 - c.pos, fun p => c.cells (2 * k - 1 - p)⟩

private lemma AbsCfg.next_reflect (k : ℤ) (c : tm.AbsCfg) :
    (c.reflect k).next = c.next.reflect k := by
  rcases c with ⟨_ | q, p, f⟩
  · rfl
  · simp only [reflect, next, rev, show 2 * k - 1 - (2 * k - 1 - p) = p by omega, moveShift_dirOpp]
    congr 1
    · omega
    · funext x
      grind [Function.update]

private lemma AbsCfg.run_reflect (k : ℤ) (c : tm.AbsCfg) (t : ℕ) :
    (c.reflect k).run t = (c.run t).reflect k := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih => rw [run_succ, run_succ, next_reflect, ih]

private lemma AbsCfg.crossings_reflect (k k' : ℤ) (c : tm.AbsCfg) (t : ℕ) :
    (c.reflect k).crossings (2 * k - k') t = c.crossings k' t := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    have hc : (IsLeftOf (2 * k - k') (c.reflect k).pos ↔
        IsLeftOf (2 * k - k') (c.next.reflect k).pos) ↔
        (IsLeftOf k' c.pos ↔ IsLeftOf k' c.next.pos) := by grind [reflect, IsLeftOf]
    simp only [crossings, next_reflect, ih, hc]
    rfl

private lemma AbsCfg.crossings_reflect_self (k : ℤ) (c : tm.AbsCfg) (t : ℕ) :
    (c.reflect k).crossings k t = c.crossings k t := by
  simpa [two_mul] using c.crossings_reflect k k t

/-- `C` is the splice at boundary `k` of the left part of `L` and the right part of `R`: its
cells come from `L` left of the boundary and from `R` right of it, all three heads are on the
same side, and `C` follows whichever of `L`, `R` owns that side. -/
private structure Splice (k : ℤ) (L R C : tm.AbsCfg) : Prop where
  cells : ∀ p, C.cells p = if IsLeftOf k p then L.cells p else R.cells p
  left_side : IsLeftOf k L.pos ↔ IsLeftOf k C.pos
  right_side : IsLeftOf k R.pos ↔ IsLeftOf k C.pos
  follow_left : IsLeftOf k C.pos → C.state = L.state ∧ C.pos = L.pos
  follow_right : ¬ IsLeftOf k C.pos → C.state = R.state ∧ C.pos = R.pos

private lemma splice_reflect_iff {k : ℤ} {L R C : tm.AbsCfg} :
    Splice k (R.reflect k) (L.reflect k) (C.reflect k) ↔ Splice k L R C := by
  constructor <;>
  · rintro ⟨hc, hl, hr, hfl, hfr⟩
    refine ⟨fun p => ?_, by grind [AbsCfg.reflect, IsLeftOf], by grind [AbsCfg.reflect, IsLeftOf],
      fun hC => ?_, fun hC => ?_⟩
    · have := hc (2 * k - 1 - p)
      dsimp only [AbsCfg.reflect] at this ⊢
      grind [IsLeftOf]
    · have := hfr (by grind [AbsCfg.reflect, IsLeftOf])
      grind [AbsCfg.reflect]
    · have := hfl (by grind [AbsCfg.reflect, IsLeftOf])
      grind [AbsCfg.reflect]

/-- Two configurations with the same state, head and scanned symbol take the same step. -/
private lemma AbsCfg.next_agree {A C : tm.AbsCfg} (hs : C.state = A.state) (hp : C.pos = A.pos)
    (hc : C.cells C.pos = A.cells A.pos) :
    C.next.state = A.next.state ∧ C.next.pos = A.next.pos ∧
      C.next.cells C.pos = A.next.cells A.pos := by
  rcases A with ⟨_ | q, pa, fa⟩ <;> rcases C with ⟨_ | q', pc, fc⟩ <;> simp_all [next]

/-- A step with the head on the left copies the left run's state, head move and tape update,
leaving the right half of the tape alone. -/
private lemma Splice.next_agree_left {k : ℤ} {L R C : tm.AbsCfg} (h : Splice k L R C)
    (hC : IsLeftOf k C.pos) : C.next.state = L.next.state ∧ C.next.pos = L.next.pos ∧
      ∀ p, C.next.cells p = if IsLeftOf k p then L.next.cells p else R.cells p := by
  obtain ⟨hs, hp⟩ := h.follow_left hC
  obtain ⟨hs', hp', hc'⟩ := AbsCfg.next_agree hs hp (by rw [h.cells, ite_eq_left hC, hp])
  refine ⟨hs', hp', fun p => ?_⟩
  by_cases hpc : p = C.pos
  · grind
  · rw [AbsCfg.next_cells_of_ne _ hpc, h.cells, AbsCfg.next_cells_of_ne _ (hp ▸ hpc)]

/-- A step of the left run that stays left is mirrored by the splice. -/
private lemma Splice.next_left {k : ℤ} {L R C : tm.AbsCfg} (h : Splice k L R C)
    (hC : IsLeftOf k C.pos) (hn : IsLeftOf k L.next.pos) : Splice k L.next R C.next := by
  obtain ⟨hs', hp', hcells⟩ := h.next_agree_left hC
  exact ⟨hcells, by grind, by grind [h.right_side], by grind, by grind⟩

/-- Hand-off to the right: the splice takes the same crossing as the right run and follows it
afterwards. -/
private lemma Splice.next_cross_right {k : ℤ} {L R C : tm.AbsCfg} (h : Splice k L R C)
    (hC : IsLeftOf k C.pos) (hL' : ¬ IsLeftOf k L.next.pos) (hR' : ¬ IsLeftOf k R.next.pos)
    (hst : R.next.state = L.next.state) : Splice k L.next R.next C.next ∧
      C.pos = R.pos ∧ C.next.pos = R.next.pos ∧ C.next.state = R.next.state := by
  obtain ⟨hs', hp', hcells⟩ := h.next_agree_left hC
  have hR := h.right_side.mpr hC
  have := C.next_pos_bounds
  have := R.next_pos_bounds
  refine ⟨⟨fun p => ?_, by grind, by grind [IsLeftOf], by grind, by grind [IsLeftOf]⟩,
    by grind [IsLeftOf], by grind [IsLeftOf], by grind⟩
  rw [hcells]
  split_ifs with hp
  · rfl
  · rw [AbsCfg.next_cells_of_ne _ (by grind)]

/-- Advancing the parked right run through steps without crossings preserves the splice. -/
private lemma Splice.run_right_of_nil {k : ℤ} {L R C : tm.AbsCfg} (h : Splice k L R C)
    (hC : IsLeftOf k C.pos) {t : ℕ} (h0 : R.crossings k t = []) : Splice k L (R.run t) C := by
  obtain ⟨hside, hcells⟩ := AbsCfg.run_of_crossings_nil h0
  refine ⟨fun p => ?_, h.left_side, by grind [h.right_side], h.follow_left, fun h' => (h' hC).elim⟩
  rw [h.cells]
  split_ifs with hp
  · rfl
  · exact (hcells p (by grind [h.right_side])).symm

/-- **Cut-and-paste, absolute form.** If the left and right runs halt within `T₁` and `T₂`
steps with equal crossing sequences at `k`, the splice halts within `T₁ + T₂` steps and its
final configuration is the splice of the two final ones. At every boundary `k' ≤ k` the splice
has the crossing sequence of the left run, and at every boundary `k' ≥ k` that of the right
run. -/
private theorem Splice.run_halts {k : ℤ} {tm : SingleTapeTM Symbol} {L R C : tm.AbsCfg} {T₁ T₂ : ℕ}
    (h : Splice k L R C) (hL : (L.run T₁).state = none) (hR : (R.run T₂).state = none)
    (hx : L.crossings k T₁ = R.crossings k T₂) :
    ∃ T ≤ T₁ + T₂, (C.run T).state = none ∧
      (∀ k' ≤ k, C.crossings k' T = L.crossings k' T₁) ∧
      (∀ k', k ≤ k' → C.crossings k' T = R.crossings k' T₂) ∧
      Splice k (L.run T₁) (R.run T₂) (C.run T) := by
  generalize hn : T₁ + T₂ = n
  induction n using Nat.strong_induction_on generalizing tm L R C T₁ T₂ with
  | ind n ih =>
    wlog hC : IsLeftOf k C.pos generalizing tm L R C T₁ T₂
    · obtain ⟨T, hT', hhalt, hcR, hcL, hsp⟩ :=
        this (L := R.reflect k) (R := L.reflect k) (C := C.reflect k)
          (splice_reflect_iff.mpr h) (congrArg AbsCfg.state (AbsCfg.run_reflect k R T₂) |>.trans hR)
          (congrArg AbsCfg.state (AbsCfg.run_reflect k L T₁) |>.trans hL)
          (((AbsCfg.crossings_reflect_self k R T₂).trans hx.symm).trans
            (AbsCfg.crossings_reflect_self k L T₁).symm)
          (by omega) (by grind [AbsCfg.reflect, IsLeftOf])
      refine ⟨T, by omega, by rwa [AbsCfg.run_reflect] at hhalt, fun k' hk' => ?_,
        fun k' hk' => ?_, by simpa [AbsCfg.run_reflect, splice_reflect_iff] using hsp⟩
      · have hk'' := hcL (2 * k - k') (by omega)
        rwa [AbsCfg.crossings_reflect, AbsCfg.crossings_reflect] at hk''
      · have hk'' := hcR (2 * k - k') (by omega)
        rwa [AbsCfg.crossings_reflect, AbsCfg.crossings_reflect] at hk''
    subst n
    obtain ⟨hsL, hpL⟩ := h.follow_left hC
    have hRside : IsLeftOf k R.pos := h.right_side.mpr hC
    by_cases hL0 : L.state = none
    · have hR0 : R.crossings k T₂ = [] := hx ▸ AbsCfg.crossings_of_none hL0 k T₁
      refine ⟨0, Nat.zero_le _, by simpa [AbsCfg.run_zero, hsL] using hL0,
        fun k' _ => (AbsCfg.crossings_of_none hL0 k' T₁).symm,
        fun k' hk' => (AbsCfg.crossings_eq_nil_of_left hk' hRside hR0).symm, ?_⟩
      rw [AbsCfg.run_of_none hL0, AbsCfg.run_zero]
      exact h.run_right_of_nil hC hR0
    · rcases T₁ with _ | T₁
      · exact (hL0 hL).elim
      rw [AbsCfg.run_succ] at hL
      have hLside : IsLeftOf k L.pos := h.left_side.mpr hC
      obtain ⟨hsn, hpn, -⟩ := h.next_agree_left hC
      by_cases hs : IsLeftOf k L.pos ↔ IsLeftOf k L.next.pos
      · simp only [AbsCfg.crossings, hs, ite_true] at hx
        have hsp0 := h.next_left hC (hs.mp hLside)
        obtain ⟨T, hT', hhalt, hcL, hcR, hsp⟩ := ih _ (by omega) hsp0 hL hR hx rfl
        refine ⟨T + 1, by omega, by rwa [AbsCfg.run_succ],
          fun k' hk' => AbsCfg.crossings_succ_congr hpL hpn hsn (hcL k' hk'),
          fun k' hk' => (AbsCfg.crossings_succ_of_left hk' hC
            (hsp0.left_side.mp (hs.mp hLside))).trans (hcR k' hk'),
          by simpa [AbsCfg.run_succ] using hsp⟩
      · simp only [AbsCfg.crossings, hs, ite_false] at hx
        obtain ⟨j, d, rfl, h0, hxj, hstj, hrest⟩ := AbsCfg.exists_first_crossing hx.symm
        have hparked := h.run_right_of_nil hC h0
        obtain ⟨hsp1, hpR, hpR', hsR'⟩ := hparked.next_cross_right hC (by grind)
          (by grind [hparked.right_side]) hstj
        rw [AbsCfg.run_add R, AbsCfg.run_succ] at hR ⊢
        obtain ⟨T, hT', hhalt, hcL, hcR, hsp⟩ := ih _ (by omega) hsp1 hL hR hrest.symm rfl
        refine ⟨T + 1, by omega, by rwa [AbsCfg.run_succ],
          fun k' hk' => AbsCfg.crossings_succ_congr hpL hpn hsn (hcL k' hk'),
          fun k' hk' => ?_, by simpa [AbsCfg.run_succ] using hsp⟩
        rw [AbsCfg.crossings_add k' j R, AbsCfg.crossings_eq_nil_of_left hk' hRside h0,
          List.nil_append]
        exact AbsCfg.crossings_succ_congr hpR hpR' hsR' (hcR k' hk')

/-- Agreement is preserved along a run of the finite machine. -/
lemma Agrees.relatesInSteps {c c' : tm.Cfg} {a : tm.AbsCfg} {m : ℕ} (h : Agrees c a)
    (hr : RelatesInSteps tm.TransitionRelation c c' m) : Agrees c' (a.run m) := by
  induction hr generalizing a with
  | refl => exact h
  | tail t' t'' n _ hstep ih =>
    rw [AbsCfg.run, Function.iterate_succ_apply']
    exact (ih h).step hstep

/-- A deterministic run has at most one halted configuration. -/
lemma AbsCfg.run_eq_of_halted (a : tm.AbsCfg) {s t : ℕ} (hs : (a.run s).state = none)
    (ht : (a.run t).state = none) : a.run s = a.run t := by
  wlog h : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge h)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add, run_of_none hs]

/-- Once a run has halted, later steps add no crossings: crossing sequences up to any two halted
times agree. -/
lemma AbsCfg.crossings_eq_of_halted (a : tm.AbsCfg) (k : ℤ) {s t : ℕ}
    (hs : (a.run s).state = none) (ht : (a.run t).state = none) :
    a.crossings k s = a.crossings k t := by
  wlog h : s ≤ t generalizing s t
  · exact (this ht hs (le_of_not_ge h)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [crossings_add, crossings_of_none hs, List.append_nil]

/-- If `tm` reaches a halted configuration `c` from the initial configuration on `l` within `t`
steps, then the absolute run has halted by time `t` and scans the symbol under the head of
`c`. -/
theorem absRun_of_relatesWithinSteps {l : List Symbol} {c : tm.Cfg} {t : ℕ}
    (h : RelatesWithinSteps tm.TransitionRelation (tm.initCfg l) c t) (hc : c.state = none) :
    ((tm.absInit l).run t).state = none ∧ ((tm.absInit l).run t).scanned = c.BiTape.head := by
  obtain ⟨m, hm, hr⟩ := h
  obtain ⟨hs, hrep⟩ := (agrees_init (tm := tm) l).relatesInSteps hr
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [AbsCfg.run_add, AbsCfg.run_of_none (hs.symm.trans hc)]
  exact ⟨hs.symm.trans hc, hrep.head.symm⟩

/-- If `tm` outputs `l'` on `l` within `t` steps, then the absolute run has halted by time `t`,
and the cell under its head holds the first symbol of `l'`. -/
theorem absRun_of_outputsWithinTime {l l' : List Symbol} {t : ℕ}
    (h : tm.OutputsWithinTime l l' t) :
    ((tm.absInit l).run t).state = none ∧ ((tm.absInit l).run t).scanned = l'.head? := by
  simpa [haltCfg] using absRun_of_relatesWithinSteps (c := tm.haltCfg l') h rfl

/-- A decider that answers under the head has halted in the absolute run by the time bound, and
the scanned cell then holds `yes` exactly on members of the language. -/
theorem DecidesByHeadInTime.absRun {α : Type*} {ι : α → Symbol} {L : Language α} {yes : Symbol}
    {T : ℕ → ℕ} (h : tm.DecidesByHeadInTime ι L yes T) (w : List α) :
    ((tm.absInit (w.map ι)).run (T w.length)).state = none ∧
      (((tm.absInit (w.map ι)).run (T w.length)).scanned = some yes ↔ w ∈ L) := by
  obtain ⟨c, hr, hc, hyes⟩ := h w
  obtain ⟨h1, h2⟩ := absRun_of_relatesWithinSteps hr hc
  exact ⟨h1, h2.symm ▸ hyes⟩

/-- The initial configuration on `u₁ ++ v₂` is the splice at `|u₁|` of the initial configuration
on `u₁ ++ v₁` and that on `u₂ ++ v₂` translated by `|u₁| - |u₂|`. The prefixes must be both
empty or both nonempty, so that all three heads start on the same side of the boundary. -/
private lemma splice_absInit {u₁ v₁ u₂ v₂ : List Symbol} (hu : u₁ = [] ↔ u₂ = []) :
    Splice (u₁.length : ℤ) (tm.absInit (u₁ ++ v₁))
      ((tm.absInit (u₂ ++ v₂)).shift ((u₁.length : ℤ) - u₂.length))
      (tm.absInit (u₁ ++ v₂)) where
  cells p := by
    simp only [absInit, AbsCfg.shift_cells, BiTape.read_mk₁, IsLeftOf]
    split_ifs <;> try rfl
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      congr 1
      omega
    all_goals omega
  left_side := Iff.rfl
  right_side := by
    simp only [absInit, AbsCfg.shift_pos, IsLeftOf, zero_add, ← List.length_eq_zero_iff] at hu ⊢
    omega
  follow_left _ := ⟨rfl, rfl⟩
  follow_right hp := by
    simp only [absInit, AbsCfg.shift_pos, IsLeftOf, zero_add, ← List.length_eq_zero_iff] at hp hu ⊢
    exact ⟨rfl, by omega⟩

/-- **Cut-and-paste lemma, run form** (Hennie). Let the prefixes `u₁, u₂` be both empty or both
nonempty. Suppose the runs on `u₁ ++ v₁` and `u₂ ++ v₂` have halted by steps `t₁` and `t₂`,
with the same crossing sequence at the boundary after the prefix. Then the run on `u₁ ++ v₂`
has halted by step `t₁ + t₂`. At every boundary `k ≤ |u₁|` its crossing sequence is that of the
run on `u₁ ++ v₁`, and at every boundary `k ≥ |u₁|` it is that of the run on `u₂ ++ v₂` at the
corresponding boundary `k - |u₁| + |u₂|`. The symbol under its head at the halt is the one under
the head of one of the two original runs at its halt. -/
theorem cut_and_paste_run {u₁ v₁ u₂ v₂ : List Symbol} {t₁ t₂ : ℕ} (hu : u₁ = [] ↔ u₂ = [])
    (h₁ : ((tm.absInit (u₁ ++ v₁)).run t₁).state = none)
    (h₂ : ((tm.absInit (u₂ ++ v₂)).run t₂).state = none)
    (hx : (tm.absInit (u₁ ++ v₁)).crossings u₁.length t₁ =
      (tm.absInit (u₂ ++ v₂)).crossings u₂.length t₂) :
    ((tm.absInit (u₁ ++ v₂)).run (t₁ + t₂)).state = none ∧
      (∀ k : ℤ, k ≤ u₁.length → (tm.absInit (u₁ ++ v₂)).crossings k (t₁ + t₂) =
        (tm.absInit (u₁ ++ v₁)).crossings k t₁) ∧
      (∀ k : ℤ, (u₁.length : ℤ) ≤ k → (tm.absInit (u₁ ++ v₂)).crossings k (t₁ + t₂) =
        (tm.absInit (u₂ ++ v₂)).crossings (k - u₁.length + u₂.length) t₂) ∧
      (((tm.absInit (u₁ ++ v₂)).run (t₁ + t₂)).scanned =
          ((tm.absInit (u₁ ++ v₁)).run t₁).scanned ∨
        ((tm.absInit (u₁ ++ v₂)).run (t₁ + t₂)).scanned =
          ((tm.absInit (u₂ ++ v₂)).run t₂).scanned) := by
  obtain ⟨T, hT, hC, hcL, hcR, hsp'⟩ :=
    (splice_absInit (tm := tm) (v₁ := v₁) (v₂ := v₂) hu).run_halts h₁
      (by simpa [AbsCfg.run_shift] using h₂)
      (by simpa [add_sub_cancel] using hx.trans ((tm.absInit (u₂ ++ v₂)).crossings_shift
        ((u₁.length : ℤ) - u₂.length) u₂.length t₂).symm)
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hT
  have hrun : (tm.absInit (u₁ ++ v₂)).run (t₁ + t₂) = (tm.absInit (u₁ ++ v₂)).run T := by
    rw [he, AbsCfg.run_add, AbsCfg.run_of_none hC]
  have hcr (k : ℤ) : (tm.absInit (u₁ ++ v₂)).crossings k (t₁ + t₂) =
      (tm.absInit (u₁ ++ v₂)).crossings k T := by
    rw [he, AbsCfg.crossings_add, AbsCfg.crossings_of_none hC, List.append_nil]
  refine ⟨hrun ▸ hC, fun k hk => (hcr k).trans (hcL k hk), fun k hk => ?_, ?_⟩
  · rw [hcr, hcR k hk]
    simpa [show k - u₁.length + u₂.length + (u₁.length - u₂.length) = k by omega] using
      (tm.absInit (u₂ ++ v₂)).crossings_shift
        ((u₁.length : ℤ) - u₂.length) (k - u₁.length + u₂.length) t₂
  · rw [hrun]
    by_cases hpos : IsLeftOf (u₁.length : ℤ) ((tm.absInit (u₁ ++ v₂)).run T).pos
    · exact Or.inl (by
        rw [AbsCfg.scanned, hsp'.cells, ite_eq_left hpos, (hsp'.follow_left hpos).2]
        rfl)
    · exact Or.inr (by
        rw [AbsCfg.scanned, hsp'.cells, ite_eq_right hpos, (hsp'.follow_right hpos).2,
          AbsCfg.run_shift]
        exact AbsCfg.scanned_shift _ _)

/-- **Cut-and-paste lemma** (Hennie). Let the prefixes `u₁, u₂` be both empty or both
nonempty. If `tm` outputs `o₁` on `u₁ ++ v₁` within `t₁` steps and `o₂` on `u₂ ++ v₂` within
`t₂` steps, with the same crossing sequence at the boundary after the prefix, then the run on
`u₁ ++ v₂` halts within `t₁ + t₂` steps with that crossing sequence after `u₁`, and any output
`o` of `tm` on `u₁ ++ v₂` begins with the first symbol of `o₁` or of `o₂`. -/
theorem cut_and_paste {u₁ v₁ u₂ v₂ o₁ o₂ : List Symbol} {t₁ t₂ : ℕ}
    (hu : u₁ = [] ↔ u₂ = []) (h₁ : tm.OutputsWithinTime (u₁ ++ v₁) o₁ t₁)
    (h₂ : tm.OutputsWithinTime (u₂ ++ v₂) o₂ t₂)
    (hx : (tm.absInit (u₁ ++ v₁)).crossings u₁.length t₁ =
      (tm.absInit (u₂ ++ v₂)).crossings u₂.length t₂) :
    ((tm.absInit (u₁ ++ v₂)).run (t₁ + t₂)).state = none ∧
      (tm.absInit (u₁ ++ v₂)).crossings u₁.length (t₁ + t₂) =
        (tm.absInit (u₁ ++ v₁)).crossings u₁.length t₁ ∧
      ∀ {o : List Symbol} {t : ℕ}, tm.OutputsWithinTime (u₁ ++ v₂) o t →
        o.head? = o₁.head? ∨ o.head? = o₂.head? := by
  obtain ⟨hL, hLc⟩ := absRun_of_outputsWithinTime h₁
  obtain ⟨hR, hRc⟩ := absRun_of_outputsWithinTime h₂
  obtain ⟨hC, hcL, -, hhead⟩ := cut_and_paste_run hu hL hR hx
  refine ⟨hC, hcL _ le_rfl, fun ho => ?_⟩
  obtain ⟨hO, hOc⟩ := absRun_of_outputsWithinTime ho
  simpa [← hOc, AbsCfg.run_eq_of_halted _ hO hC, ← hLc, ← hRc] using hhead

end Cslib.Turing.SingleTapeTM
