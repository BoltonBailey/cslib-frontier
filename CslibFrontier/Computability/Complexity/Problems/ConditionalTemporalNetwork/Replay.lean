/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Conditional.Game
public import CslibFrontier.Computability.Complexity.Classes.Alternation.MoveBlocks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import Mathlib.Data.List.GetD

/-!
# The observation game of a conditional temporal network in single-bit moves

This file plays the game of `Algorithms.TemporalNetworks.Conditional.Game` on lists of events. An
event is a time-point with its time and the value that it reveals. In a round (`Replay.advance`) the
planner names a time and some time-points, and nature names values. A round at a time that is not
allowed is ignored, and so are time-points that have been executed before.

The time-points are listed, and times are numbers below `2 ^ L`. So a round is a block of single-bit
moves (`Replay.advanceBlock`): the first `L` bits of the planner are the time, and the others say
which time-points are executed.

## Main definitions

* `Cslib.Complexity.ConditionalNetwork.Replay.Events`,
  `Cslib.Complexity.ConditionalNetwork.Replay.look`,
  `Cslib.Complexity.ConditionalNetwork.Replay.executed`: what has happened, the last event first.
* `Cslib.Complexity.ConditionalNetwork.Replay.advance`,
  `Cslib.Complexity.ConditionalNetwork.Replay.advanceBlock`: a round, from choices and from bits.

## Main results

* `Cslib.Complexity.ConditionalNetwork.Replay.alternation_replay_iff`: the planner wins the game of
  single-bit moves if and only if it wins the observation game.
-/

@[expose] public section

namespace Cslib.Complexity.ConditionalNetwork.Replay

open Algorithms.TemporalNetworks Algorithms.TemporalNetworks.ObservationGame Turing.MultiTapeTM

variable {V P K : Type*}

/-! ### Events -/

/-- Time-points with their times and the values that they reveal, the last event first. -/
abbrev Events (V K : Type*) := List (V × K × Bool)

/-- The time `U` is allowed after the last event. -/
def allowed (R : K → K → Bool) (ev : Events V K) (U : K) : Bool :=
  (ev.take 1).all fun (_, T, _) => R T U

private theorem allowed_iff {R : K → K → Bool} {ev : Events V K} {U : K} :
    allowed R ev U = true ↔ ∀ T ∈ ev.head?.map fun e => e.2.1, R T U = true := by
  cases ev <;> simp [allowed]

section Step

variable [DecidableEq V]

/-- The time of a time-point and the value that it reveals, or `(d, false)` if there is none. -/
def look (d : K) (ev : Events V K) (x : V) : K × Bool :=
  (ev.lookup x).getD (d, false)

/-- The executed time-points. -/
def executed (ev : Events V K) : Finset V := (ev.map Prod.fst).toFinset

/-- The chosen time-points that have not been executed. -/
def news (pts : List V) (ev : Events V K) (A : V → Bool) : List V :=
  pts.filter fun x => A x && !(ev.map Prod.fst).contains x

/-- A round, in which the planner chooses the time `U` and the time-points `A`, and nature the
values `o`. -/
def advance (R : K → K → Bool) (pts : List V) (ev : Events V K) (U : K) (A o : V → Bool) :
    Events V K :=
  if allowed R ev U then (news pts ev A).map (fun x => (x, U, o x)) ++ ev else ev

/-- The game of a fixed number of rounds, with the goal `Q`. -/
private def Play (R : K → K → Bool) (pts : List V) (Q : Events V K → Prop) :
    ℕ → Events V K → Prop
  | 0, ev => Q ev
  | r + 1, ev => ∃ (U : K) (A : V → Bool), ∀ o : V → Bool, Play R pts Q r (advance R pts ev U A o)

theorem look_cons (d : K) (a : V) (u : K × Bool) (ev : Events V K) (x : V) :
    look d ((a, u) :: ev) x = if x = a then u else look d ev x := by
  by_cases h : x = a
  · simp [look, h]
  · simp [look, List.lookup_cons, beq_eq_false_iff_ne.mpr h, h]

private theorem look_map_append (d : K) (l : List V) (ev : Events V K) (U : K) (o : V → Bool)
    (x : V) : look d (l.map (fun x => (x, U, o x)) ++ ev) x =
      if x ∈ l then (U, o x) else look d ev x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.cons_append, look_cons, ih]
    by_cases h : x = a
    · simp [h]
    · simp [h]

variable [Fintype V] {obs : P → V} {F : (P → Bool) → (V → K) → Prop} {R : K → K → Bool}

variable (obs F R) in
/-- The position of the game after some events. -/
private def WinsAfter (d : K) (r : ℕ) (ev : Events V K) : Prop :=
  Wins obs F (fun a b => R a b = true) r (ev.head?.map fun e => e.2.1) (executed ev)
    (fun x => (look d ev x).1) fun p => (look d ev (obs p)).2

private theorem winsAfter_advance {d : K} {r : ℕ} {pts : List V} {ev : Events V K} {U : K}
    {A o : V → Bool} (hR : allowed R ev U = true) (hne : news pts ev A ≠ []) :
    WinsAfter obs F R d r (advance R pts ev U A o) ↔
      Wins obs F (fun a b => R a b = true) r (some U) (executed ev ∪ (news pts ev A).toFinset)
        (fun x => if x ∈ (news pts ev A).toFinset then U else (look d ev x).1)
        (reveal obs (news pts ev A).toFinset (fun p => (look d ev (obs p)).2)
          fun p => o (obs p)) := by
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have h1 : (advance R pts ev U A o).head?.map (fun e => e.2.1) = some U := by
    simp [advance, hR, hl]
  have h2 : executed (advance R pts ev U A o) = executed ev ∪ (news pts ev A).toFinset := by
    ext x; simp [executed, advance, hR, or_comm]
  have h3 : ∀ x, look d (advance R pts ev U A o) x =
      if x ∈ (news pts ev A).toFinset then (U, o x) else look d ev x := fun x => by
    rw [advance, ite_eq_left hR, look_map_append]; simp only [List.mem_toFinset]
  simp only [WinsAfter, h1, h2, h3, apply_ite Prod.fst, apply_ite Prod.snd]
  rfl

/-- The replay plays the observation game. -/
private theorem play_iff {d : K} (hobs : Function.Injective obs) {pts : List V}
    (hpts : ∀ x, x ∈ pts) {Q : Events V K → Prop}
    (hQ : ∀ ev, Q ev ↔ executed ev = Finset.univ ∧
      F (fun p => (look d ev (obs p)).2) fun x => (look d ev x).1)
    {r : ℕ} {ev : Events V K} : Play R pts Q r ev ↔ WinsAfter obs F R d r ev := by
  classical
  induction r generalizing ev with
  | zero => exact hQ ev
  | succ r ih =>
    simp only [Play, ih]
    constructor
    · rintro ⟨U, A, h⟩
      -- a round that changes nothing is not needed
      have hskip : advance R pts ev U A (fun _ => false) = ev → WinsAfter obs F R d (r + 1) ev :=
        fun he => (he ▸ h fun _ => false : WinsAfter obs F R d r ev).succ
      by_cases hR : allowed R ev U = true
      swap
      · exact hskip (ite_eq_right hR)
      by_cases hne : news pts ev A = []
      · exact hskip (by simp [advance, hne])
      refine .inr ⟨U, allowed_iff.mp hR, (news pts ev A).toFinset, by simpa using hne, ?_,
        fun o => ?_⟩
      · rw [Finset.disjoint_left]
        intro x hx
        simp only [news, List.mem_toFinset, List.mem_filter, Bool.and_eq_true] at hx
        simpa [executed] using hx.2.2
      · have := (winsAfter_advance hR hne).mp
          (h fun x => if hx : ∃ p, obs p = x then o hx.choose else false)
        convert this using 3 with p
        have hx : ∃ q, obs q = obs p := ⟨p, rfl⟩
        rw [dite_eq_left hx, hobs hx.choose_spec]
    · rintro (h | ⟨U, hU, A, hA, hAD, h⟩)
      · refine ⟨d, fun _ => false, fun o => ?_⟩
        rw [show advance R pts ev d (fun _ => false) o = ev by simp [advance, news]]
        cases r with
        | zero => exact h
        | succ r => exact .inl h
      · have hn : (news pts ev fun x => decide (x ∈ A)).toFinset = A := by
          ext x
          have : x ∈ A → x ∉ executed ev := fun h => Finset.disjoint_left.mp hAD h
          simp only [executed, List.mem_toFinset] at this
          simp only [news, List.mem_toFinset, List.mem_filter, hpts, true_and, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          exact ⟨fun h => h.1, fun h => ⟨h, this h⟩⟩
        refine ⟨U, fun x => decide (x ∈ A), fun o =>
          (winsAfter_advance (allowed_iff.mpr hU) fun h0 => ?_).mpr ?_⟩
        · rw [h0] at hn; exact hA.ne_empty hn.symm
        · rw [hn]; exact h _

/-! ### Examples -/

/-- A round executes what is new, and records what it reveals. -/
private example : advance (fun a b => decide (a < b)) [0, 1] [(0, 3, true)] 5 (fun _ => true)
    (fun _ => false) = [(1, 5, false), (0, 3, true)] := by decide

/-- A round at a time that is not allowed is ignored. -/
private example : advance (fun a b => decide (a < b)) [0, 1] [(0, 3, true)] 3 (fun _ => true)
    (fun _ => false) = [(0, 3, true)] := by decide

/-- It is allowed if an observation can be used at the same time. -/
private example : advance (fun a b => decide (a ≤ b)) [0, 1] [(0, 3, true)] 3 (fun _ => true)
    (fun _ => false) = [(1, 3, false), (0, 3, true)] := by decide

end Step

/-! ### Rounds of single-bit moves -/

/-- The choice of listed numbers by bits. -/
def pick (pts : List ℕ) (bits : List Bool) (x : ℕ) : Bool := bits.getD (pts.idxOf x) false

/-- A round, from the bits of the planner and of nature. -/
def advanceBits (R : ℕ → ℕ → Bool) (L : ℕ) (pts : List ℕ) (ev : Events ℕ ℕ) (x y : List Bool) :
    Events ℕ ℕ :=
  advance R pts ev (ofBits (x.take L)) (pick pts (x.drop L)) (pick pts y)

/-- A round, from a block of `2 * (2 * B)` single-bit moves: first those with the bits of the
planner, then those with the bits of nature. -/
def advanceBlock (R : ℕ → ℕ → Bool) (L : ℕ) (pts : List ℕ) (B : ℕ) (ev : Events ℕ ℕ)
    (z : List Bool) : Events ℕ ℕ :=
  advanceBits R L pts ev (moverBits B true z) (moverBits B false (z.drop (2 * B)))

variable {R : ℕ → ℕ → Bool} {L : ℕ} {pts : List ℕ}

private theorem advanceBlock_take (B : ℕ) (ev : Events ℕ ℕ) (z : List Bool) :
    advanceBlock R L pts B ev (z.take (2 * (2 * B))) = advanceBlock R L pts B ev z := by
  rw [advanceBlock, advanceBlock, ← moverBits_take B true (z.take _), List.take_take,
    min_eq_left (by omega), moverBits_take, List.drop_take,
    show 2 * (2 * B) - 2 * B = 2 * B by omega, moverBits_take]

variable (R L pts) in
/-- The game with the bits of each round as one move. -/
private def PlayBits (B : ℕ) (Q : Events ℕ ℕ → Prop) : ℕ → Events ℕ ℕ → Prop
  | 0, ev => Q ev
  | r + 1, ev => ∃ x : List Bool, x.length = B ∧
      ∀ y : List Bool, y.length = B → PlayBits B Q r (advanceBits R L pts ev x y)

private theorem alternation_foldl (B : ℕ) (Q : Events ℕ ℕ → Prop) (r : ℕ) (ev : Events ℕ ℕ) :
    Alternation true (List.replicate (2 * (2 * B) * r) 1)
      (fun z => Q ((blocks (2 * B) r z).foldl (advanceBlock R L pts B) ev)) ↔
      PlayBits R L pts B Q r ev := by
  induction r generalizing ev with
  | zero => simp [blocks, PlayBits]
  | succ r ih =>
    have hz (z : List Bool) : (blocks (2 * B) (r + 1) z).foldl (advanceBlock R L pts B) ev =
        (blocks (2 * B) r ((z.drop (2 * B)).drop (2 * B))).foldl (advanceBlock R L pts B)
          (advanceBits R L pts ev (moverBits B true z) (moverBits B false (z.drop (2 * B)))) := by
      rw [blocks_succ, List.foldl_cons, advanceBlock_take, List.drop_drop, ← two_mul]; rfl
    rw [show 2 * (2 * B) * (r + 1) = 2 * B + (2 * B + 2 * (2 * B) * r) by ring,
      List.replicate_add, List.replicate_add]
    simp only [hz, PlayBits]
    rw [alternation_moverBits_true (F := fun x z => Q ((blocks (2 * B) r (z.drop (2 * B))).foldl
      (advanceBlock R L pts B) (advanceBits R L pts ev x (moverBits B false z))))]
    refine exists_congr fun x => and_congr_right fun _ => ?_
    rw [alternation_moverBits_false (F := fun y z => Q ((blocks (2 * B) r z).foldl
      (advanceBlock R L pts B) (advanceBits R L pts ev x y)))]
    exact forall₂_congr fun y _ => ih _

/-! ### Events with time-points and bounded times -/

/-- The events as numbers. -/
def toNat (ev : Events {x // x ∈ pts} (Fin (2 ^ L))) : Events ℕ ℕ :=
  ev.map fun (x, T, b) => (x.val, T.val, b)

private theorem toNat_advance (ev : Events {x // x ∈ pts} (Fin (2 ^ L))) (U : Fin (2 ^ L))
    (A o : ℕ → Bool) :
    toNat (advance (fun a b => R a.val b.val) pts.attach ev U (fun x => A x.val) fun x => o x.val) =
      advance R pts (toNat ev) U.val A o := by
  have hn : news pts (toNat ev) A = (news pts.attach ev fun x => A x.val).map Subtype.val := by
    have gen (l : List ℕ) : pts.filter (fun x => A x && !l.contains x) =
        (pts.attach.filter fun x => A x.val && !l.contains x.val).map Subtype.val := by
      conv_lhs => rw [← List.attach_map_subtype_val pts, List.filter_map]
      rfl
    rw [news, gen]
    exact congrArg _ (List.filter_congr fun x _ => by
      refine congrArg (fun b => A x.val && !b) (Bool.eq_iff_iff.mpr ?_)
      simp only [toNat, List.map_map, List.contains_iff_mem, List.mem_map, Function.comp_apply]
      exact exists_congr fun e => and_congr_right fun _ => Subtype.val_inj)
  have hc : allowed R (toNat ev) U.val = allowed (fun a b : Fin (2 ^ L) => R a.val b.val) ev U := by
    cases ev <;> simp [toNat, allowed]
  rw [advance, advance, hc, hn]
  split_ifs <;> simp [toNat, Function.comp_def]

/-- Every choice of listed numbers is given by bits. -/
private theorem exists_pick {l : ℕ} (hl : pts.length ≤ l) (A : {x // x ∈ pts} → Bool) :
    ∃ x : List Bool, x.length = l ∧ ∀ p : {x // x ∈ pts}, pick pts x p.val = A p := by
  let A' : ℕ → Bool := fun x => if h : x ∈ pts then A ⟨x, h⟩ else false
  refine ⟨pts.map A' ++ List.replicate (l - pts.length) false, by simp; omega, fun p => ?_⟩
  have h := List.idxOf_lt_length_of_mem p.property
  rw [pick, List.getD_append _ _ _ _ (by simpa using h)]
  have : (pts.map A').getD (pts.idxOf p.val) false = A' p.val := by
    simp [List.getD_eq_getElem?_getD, h]
  exact this.trans (dite_eq_left p.property)

private theorem playBits_iff {B : ℕ} (hB : L + pts.length ≤ B) (Q : Events ℕ ℕ → Prop) (r : ℕ)
    (ev : Events {x // x ∈ pts} (Fin (2 ^ L))) :
    PlayBits R L pts B Q r (toNat ev) ↔
      Play (fun a b : Fin (2 ^ L) => R a.val b.val) pts.attach (fun ev => Q (toNat ev)) r ev := by
  induction r generalizing ev with
  | zero => exact Iff.rfl
  | succ r ih =>
    constructor
    · rintro ⟨x, hx, h⟩
      have hU : ofBits (x.take L) < 2 ^ L := by
        have := ofBits_lt_two_pow (x.take L)
        rwa [List.length_take, hx, min_eq_left (by omega)] at this
      refine ⟨⟨_, hU⟩, fun p => pick pts (x.drop L) p.val, fun o => ?_⟩
      obtain ⟨y, hy, ho⟩ := exists_pick (l := B) (by omega) o
      have := h y hy
      rw [advanceBits, ← toNat_advance ev ⟨_, hU⟩] at this
      simpa only [ho] using (ih _).mp this
    · rintro ⟨U, A, h⟩
      obtain ⟨u, hu, hn⟩ : ∃ u : List Bool, u.length = L ∧ ofBits u = U.val :=
        ⟨_, Cslib.BitString.length_lowBits _ _, ofBits_lowBits U.isLt⟩
      obtain ⟨a, ha, hA⟩ := exists_pick (l := B - L) (by omega) A
      refine ⟨u ++ a, by simp [hu, ha]; omega, fun y _ => ?_⟩
      rw [advanceBits, List.take_left' hu, List.drop_left' hu, hn, ← toNat_advance ev U]
      refine (ih _).mpr ?_
      simpa only [hA] using h fun p => pick pts y p.val

/-- **The game of single-bit moves is the observation game**, if the goal `Q` says that all
time-points have been executed and that the times and the revealed values meet `F`. The times `d` of
what has not been executed do not matter. -/
theorem alternation_replay_iff {B r : ℕ} (hB : L + pts.length ≤ B) {Q : Events ℕ ℕ → Prop}
    {obs : P → {x // x ∈ pts}} (hobs : Function.Injective obs)
    {F : (P → Bool) → ({x // x ∈ pts} → Fin (2 ^ L)) → Prop} (d : Fin (2 ^ L))
    (hQ : ∀ ev : Events {x // x ∈ pts} (Fin (2 ^ L)), Q (toNat ev) ↔ executed ev = Finset.univ ∧
      F (fun p => (look d ev (obs p)).2) fun x => (look d ev x).1) :
    Alternation true (List.replicate (2 * (2 * B) * r) 1)
      (fun z => Q ((blocks (2 * B) r z).foldl (advanceBlock R L pts B) [])) ↔
      Wins obs F (fun a b => R a.val b.val = true) r none ∅ (fun _ => d) fun _ => false :=
  (alternation_foldl B Q r []).trans <| (playBits_iff hB Q r []).trans <|
    play_iff hobs (List.mem_attach _) hQ

end Cslib.Complexity.ConditionalNetwork.Replay
