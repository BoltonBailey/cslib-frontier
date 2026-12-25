/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Replay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# A referee for the observation game of a conditional network

The referee gets a conditional network and the single-bit moves of a whole play of the observation
game (`ConditionalTemporalNetwork.Replay`). It replays the play, and accepts if all time-points have
been executed and the times meet the constraints. Times are natural numbers in units of `1 / scale`,
with `timeBits` bits. This takes polynomial time, since a round adds at most one event for each
time-point.

With the switch `strict` the time has to increase from round to round, and the unit is `1`.
Otherwise the time must not decrease, and the time-point `zero` has to be at `0`.

## Main definitions

* `Cslib.Complexity.ConditionalNetwork.resolution`: integers are enough as times in units of
  `1 / resolution`.
* `Cslib.Complexity.ConditionalNetwork.scale`, `Cslib.Complexity.ConditionalNetwork.timeBits`: the
  unit and the size of the times.
* `Cslib.Complexity.ConditionalNetwork.verdict`: the answer of the referee.

## Main results

* `Cslib.Complexity.ConditionalNetwork.computableInPolyTime_verdict`: the referee takes polynomial
  time.
-/

@[expose] public section

namespace Cslib.Complexity.ConditionalNetwork

open Replay Turing.MultiTapeTM

/-! ### The referee -/

/-- The listed time-points. -/
def points (N : ConditionalNetwork) : List ℕ := N.zero :: (N.observations ++ N.others)

/-- More than the number of pairs of a scenario and a time-point. In units of `1 / resolution`,
integers are enough as times (`ConditionalTemporalNetwork.Discrete`). -/
def resolution (N : ConditionalNetwork) : ℕ :=
  2 ^ N.observations.length * (N.points.length + 1)

/-- Times are multiples of `1 / scale`. With `strict` the game is only used for integer times. -/
def scale (strict : Bool) (N : ConditionalNetwork) : ℕ := if strict then 1 else N.resolution

/-- The number of bits of a time. -/
def timeBits (N : ConditionalNetwork) : ℕ := 4 * (enc N).length

/-- The number of bits of a move: a time, and a bit for each time-point. -/
def moveBits (N : ConditionalNetwork) : ℕ := N.timeBits + N.points.length

/-- The order of the times of consecutive rounds. -/
def before (strict : Bool) (a b : ℕ) : Bool := if strict then decide (a < b) else decide (a ≤ b)

/-- The events of a play with one round for each time-point. -/
def finalEvents (strict : Bool) (x : ConditionalNetwork × List Bool) : Events ℕ ℕ :=
  (blocks (2 * x.1.moveBits) x.1.points.length x.2).foldl
    (advanceBlock (before strict) x.1.timeBits x.1.points x.1.moveBits) []

/-- A constraint holds after some events. It also holds if a time-point is missing. -/
def holds (N : ConditionalNetwork) (R : ℕ) (ev : Events ℕ ℕ) (c : ConditionalConstraint) : Bool :=
  !(ev.map Prod.fst).contains c.source || !(ev.map Prod.fst).contains c.target ||
  c.label.any (fun l => decide (l.1 < N.observations.length) &&
    (look 0 ev (N.observations.getD (min N.observations.length l.1) 0)).2 != l.2) ||
  decide (((look 0 ev c.target).1 : ℤ) ≤ (look 0 ev c.source).1 + c.bound * R)

/-- The goal of the game: everything has been executed, the constraints hold, and `zero` is at `0`
unless `strict`. -/
def accepts (strict : Bool) (N : ConditionalNetwork) (R : ℕ) (ev : Events ℕ ℕ) : Bool :=
  N.points.all (fun p => (ev.map Prod.fst).contains p) &&
    (N.constraints.all (N.holds R ev) && (strict || decide ((look 0 ev N.zero).1 = 0)))

/-- The answer of the referee. It rejects networks in which two propositions have the same
observation. -/
def verdict (strict : Bool) (x : ConditionalNetwork × List Bool) : Bool :=
  decide x.1.observations.Nodup &&
    accepts strict x.1 (scale strict x.1) (finalEvents strict x)

/-! ### Examples -/

/-- The time-point `1` comes at least `1` after `0`. The unit of time is `1 / 2`. -/
private example : accepts true ⟨0, [], [1], [⟨1, 0, -1, []⟩]⟩ 2 [(1, 2, false), (0, 0, false)] ∧
    ¬accepts true ⟨0, [], [1], [⟨1, 0, -1, []⟩]⟩ 2 [(1, 1, false), (0, 0, false)] := by decide

/-- A play in which something has not been executed is not accepted. -/
private example : ¬accepts true ⟨0, [], [1], []⟩ 1 [(0, 0, false)] := by decide

/-- The time-point `zero` only has to be at `0` without `strict`. -/
private example : accepts true ⟨0, [], [], []⟩ 1 [(0, 1, false)] ∧
    ¬accepts false ⟨0, [], [], []⟩ 1 [(0, 1, false)] := by decide

/-- A constraint only has to hold if its label does. -/
private example : accepts true ⟨0, [0], [], [⟨0, 0, -1, [(0, true)]⟩]⟩ 1 [(0, 0, false)] ∧
    ¬accepts true ⟨0, [0], [], [⟨0, 0, -1, [(0, true)]⟩]⟩ 1 [(0, 0, true)] := by decide

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime

/-- Lists of a time-point in binary, a time in binary and a bit. -/
private abbrev encEvents : Events ℕ ℕ ↪ List Bool :=
  encList (encProd encNat (encProd encNat encBool))

/-- The inputs of the referee. -/
private abbrev encInput : ConditionalNetwork × List Bool ↪ List Bool := encProd enc encBits

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem poly_look {ev : γ → Events ℕ ℕ} {x : γ → ℕ}
    (hev : ComputableInPolyTime ev encIn encEvents) (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun g => look 0 (ev g) (x g)) encIn (encProd encNat encBool) := by
  unfold look
  polytime

private theorem poly_stepBits (strict : Bool) {L : γ → ℕ} {pts : γ → List ℕ} {ev : γ → Events ℕ ℕ}
    {x y : γ → List Bool} (hL : ComputableInPolyTime L encIn encUnary)
    (hp : ComputableInPolyTime pts encIn (encList encNat))
    (hev : ComputableInPolyTime ev encIn encEvents) (hx : ComputableInPolyTime x encIn encBits)
    (hy : ComputableInPolyTime y encIn encBits) :
    ComputableInPolyTime (fun g => advanceBits (before strict) (L g) (pts g) (ev g) (x g) (y g))
      encIn encEvents := by
  have hU : ComputableInPolyTime (fun g => ofBits ((x g).take (L g))) encIn encNat := by polytime
  have hok : ComputableInPolyTime
      (fun g => allowed (before strict) (ev g) (ofBits ((x g).take (L g)))) encIn encBool := by
    have ht : ComputableInPolyTime (fun q : γ × (ℕ × ℕ × Bool) =>
        before strict q.2.2.1 (ofBits ((x q.1).take (L q.1))))
        (encProd encIn (encProd encNat (encProd encNat encBool))) encBool := by
      have hU' := hU.comp (fst encIn (encProd encNat (encProd encNat encBool)))
      have ha : ComputableInPolyTime (fun q : γ × (ℕ × ℕ × Bool) => q.2.2.1)
        (encProd encIn (encProd encNat (encProd encNat encBool))) encNat := by polytime
      exact (const (encOut := encBool) strict).ite' (binary_lt' ha hU') (binary_le' ha hU')
    exact allWithInput (by polytime) ht
  unfold advanceBits advance news pick
  exact ite' hok (by polytime) hev

/-- The inputs for one constraint. -/
private abbrev encHolds :
    ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint ↪ List Bool :=
  encProd (encProd (encProd enc encNat) encEvents) encConditionalConstraint

private theorem poly_holds : ComputableInPolyTime
    (fun p : ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint =>
      holds p.1.1.1 p.1.1.2 p.1.2 p.2) encHolds encBool := by
  have h1 := poly_look (encIn := encHolds) (ev := fun p => p.1.2) (x := fun p => p.2.target)
    (by polytime) (by polytime)
  have h2 := poly_look (encIn := encHolds) (ev := fun p => p.1.2) (x := fun p => p.2.source)
    (by polytime) (by polytime)
  have h3 := poly_look (encIn := encProd encHolds (encProd encNat encBool))
    (ev := fun p => p.1.1.2) (x := fun p =>
      p.1.1.1.1.observations.getD (min p.1.1.1.1.observations.length p.2.1) 0) (by polytime)
    (listGetDWithInput (by polytime) (binary_min_unary' (by polytime) (by polytime)) 0)
  have hb : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint => p.2.bound)
      encHolds encIntBin := by polytime
  have hR : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint => p.1.1.2)
      encHolds encNat := by polytime
  have h4 : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint =>
        decide (((look 0 p.1.2 p.2.target).1 : ℤ) ≤
          (look 0 p.1.2 p.2.source).1 + p.2.bound * p.1.1.2)) encHolds encBool :=
    intBin_le.comp ((intBin_natCast.comp ((fst _ _).comp h1)).prod (intBin_add.comp
      ((intBin_natCast.comp ((fst _ _).comp h2)).prod (intBin_mul.comp
        (hb.prod (intBin_natCast.comp hR))))))
  have h5 : ComputableInPolyTime
      (fun q : (((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint) × (ℕ × Bool) =>
        decide (q.2.1 < q.1.1.1.1.observations.length) && (look 0 q.1.1.2
          (q.1.1.1.1.observations.getD (min q.1.1.1.1.observations.length q.2.1) 0)).2 != q.2.2)
      (encProd encHolds (encProd encNat encBool)) encBool := by polytime
  have h6 := anyWithInput
    (test := fun (p : ((ConditionalNetwork × ℕ) × Events ℕ ℕ) × ConditionalConstraint)
      (l : ℕ × Bool) => decide (l.1 < p.1.1.1.observations.length) && (look 0 p.1.2
        (p.1.1.1.observations.getD (min p.1.1.1.observations.length l.1) 0)).2 != l.2)
    (list := fun p => p.2.label) (by polytime) h5
  unfold holds
  polytime

/-- The list of time-points takes polynomial time. -/
theorem computableInPolyTime_points : ComputableInPolyTime points enc (encList encNat) := by
  unfold points
  polytime

private theorem poly_timeBits : ComputableInPolyTime timeBits enc encUnary := by
  have h : ComputableInPolyTime (fun N => (enc N).length) enc encUnary := encoding_length _
  unfold timeBits
  polytime

private theorem poly_moveBits : ComputableInPolyTime moveBits enc encUnary := by
  have h1 := poly_timeBits
  have h2 := computableInPolyTime_points
  unfold moveBits
  polytime

/-- The resolution takes polynomial time. -/
theorem computableInPolyTime_resolution : ComputableInPolyTime resolution enc encNat := by
  have h := computableInPolyTime_points
  exact binary_mul' (binary_two_pow.comp (by polytime)) (by polytime)

private theorem poly_scale (strict : Bool) : ComputableInPolyTime (scale strict) enc encNat := by
  cases strict
  · exact computableInPolyTime_resolution
  · exact const 1

private theorem poly_advanceBlock (strict : Bool) : ComputableInPolyTime
    (fun p : ((ConditionalNetwork × List Bool) × Events ℕ ℕ) × List Bool =>
      advanceBlock (before strict) p.1.1.1.timeBits p.1.1.1.points p.1.1.1.moveBits p.1.2 p.2)
    (encProd (encProd encInput encEvents) encBits) encEvents := by
  have hN : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × List Bool) × Events ℕ ℕ) × List Bool => p.1.1.1)
      (encProd (encProd encInput encEvents) encBits) enc := by polytime
  have hB := poly_moveBits.comp hN
  have hx : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × List Bool) × Events ℕ ℕ) × List Bool =>
        moverBits p.1.1.1.moveBits true p.2)
      (encProd (encProd encInput encEvents) encBits) (encList encBool) := by polytime
  have hy : ComputableInPolyTime
      (fun p : ((ConditionalNetwork × List Bool) × Events ℕ ℕ) × List Bool =>
        moverBits p.1.1.1.moveBits false (p.2.drop (2 * p.1.1.1.moveBits)))
      (encProd (encProd encInput encEvents) encBits) (encList encBool) := by polytime
  exact poly_stepBits strict (poly_timeBits.comp hN) (computableInPolyTime_points.comp hN)
    (by polytime) (listToBits.comp hx) (listToBits.comp hy)

/-- There are at most as many time-points as bits of the network, and they are not longer. -/
theorem length_points_le (N : ConditionalNetwork) :
    N.points.length ≤ (enc N).length ∧ ∀ p ∈ N.points, (encNat p).length ≤ (enc N).length := by
  have h1 := length_le_length_encList encNat N.observations
  have h2 := length_le_length_encList encNat N.others
  refine ⟨?_, fun p hp => ?_⟩
  · simp only [points, List.length_cons, List.length_append]
    enc_len [enc_apply]
  · rcases List.mem_cons.mp hp with rfl | hp
    · enc_len [enc_apply]
    · rcases List.mem_append.mp hp with hp | hp
      · have : (encNat p).length ≤ (encList encNat N.observations).length :=
          length_le_encList_of_mem encNat hp
        enc_len [enc_apply]
      · have : (encNat p).length ≤ (encList encNat N.others).length :=
          length_le_encList_of_mem encNat hp
        enc_len [enc_apply]

/-- There are at most as many time-points as entries in the lists. -/
theorem card_point_le {N : ConditionalNetwork} : Fintype.card N.Point ≤ N.points.length := by
  have h := Fintype.card_of_subtype (p := fun x => x ∈ N.points) N.points.toFinset
    (fun x => List.mem_toFinset)
  refine le_trans (le_of_eq ?_) (h.le.trans (List.toFinset_card_le _))
  exact Fintype.card_congr (Equiv.refl _)

/-- The resolution is large enough for `Discrete`. -/
theorem card_lt_resolution {N : ConditionalNetwork} :
    Fintype.card ((Fin N.observations.length → Bool) × N.Point) < N.resolution := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le card_point_le) (by positivity)

/-- A round adds at most one event for each time-point. -/
private theorem length_advanceBlock_le (strict : Bool) (N : ConditionalNetwork) (ev : Events ℕ ℕ)
    (z : List Bool) :
    (encEvents (advanceBlock (before strict) N.timeBits N.points N.moveBits ev z)).length ≤
      (encEvents ev).length + (enc N).length * (20 * (enc N).length + 10) := by
  obtain ⟨hN, hp⟩ := length_points_le N
  unfold advanceBlock advanceBits advance news
  generalize moverBits N.moveBits true z = x
  generalize moverBits N.moveBits false _ = y
  split_ifs
  · rw [length_encList, List.map_append, List.sum_append, ← length_encList _ ev, add_comm]
    refine Nat.add_le_add_left ?_ _
    rw [List.map_map]
    refine (List.sum_le_length_nsmul _ (20 * (enc N).length + 10) fun n hn => ?_).trans ?_
    · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hn
      have h1 := hp p (List.mem_of_mem_filter hp')
      have h2 : (encNat (ofBits (x.take N.timeBits))).length ≤ 4 * (enc N).length :=
        (length_encNat_ofBits_le _).trans (List.length_take_le _ _)
      simp only [Function.comp_apply]
      enc_len
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans hN)
  · exact Nat.le_add_right _ _

private theorem poly_finalEvents (strict : Bool) :
    ComputableInPolyTime (finalEvents strict) encInput encEvents := by
  have hB : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool => x.1.moveBits)
      encInput encUnary := poly_moveBits.comp (fst _ _)
  have hp : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool => x.1.points)
      encInput (encList encNat) := computableInPolyTime_points.comp (fst _ _)
  have hblocks : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool =>
      blocks (2 * x.1.moveBits) x.1.points.length x.2) encInput (encList encBits) := by
    have hB' := hB.comp (fst encInput encUnary)
    exact listTabulate (by polytime) (by polytime)
  exact foldlWithInput_of_bounded_growth (encA := encBits) (encL := encList encBits)
    (step := fun x : ConditionalNetwork × List Bool =>
      advanceBlock (before strict) x.1.timeBits x.1.points x.1.moveBits)
    (const [] : ComputableInPolyTime (fun _ => ([] : Events ℕ ℕ)) encInput encEvents)
    ⟨hblocks, poly_advanceBlock strict, inferInstance, inferInstance⟩
    (growth := fun x => (encInput x).length * (20 * (encInput x).length + 10))
    ⟨by growth_poly, fun x st b _ => (length_advanceBlock_le strict x.1 st b).trans (by
      have h : (enc x.1).length ≤ (encInput x).length := length_le_encProd_left _ _ x
      gcongr)⟩

/-- **The referee takes polynomial time.** -/
theorem computableInPolyTime_verdict (strict : Bool) :
    ComputableInPolyTime (verdict strict) (encProd enc encBits) encBool := by
  have hr := poly_finalEvents strict
  have hp : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool => x.1.points)
      encInput (encList encNat) := computableInPolyTime_points.comp (fst _ _)
  have hR := (poly_scale strict).comp (fst enc encBits)
  have h1 : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool => x.1.points.all
      fun p => ((finalEvents strict x).map Prod.fst).contains p) encInput encBool := by polytime
  have h2 : ComputableInPolyTime
      (fun p : (ConditionalNetwork × List Bool) × ConditionalConstraint =>
        holds p.1.1 (scale strict p.1.1) (finalEvents strict p.1) p.2)
      (encProd encInput encConditionalConstraint) encBool :=
    poly_holds.comp (g := fun p : (ConditionalNetwork × List Bool) × ConditionalConstraint =>
      (((p.1.1, scale strict p.1.1), finalEvents strict p.1), p.2))
      ((((by polytime : ComputableInPolyTime
        (fun p : (ConditionalNetwork × List Bool) × ConditionalConstraint => p.1.1)
        (encProd encInput encConditionalConstraint) enc).prod (hR.comp (fst _ _))).prod
          (hr.comp (fst _ _))).prod (snd _ _))
  have h3 : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool =>
      (look 0 (finalEvents strict x) x.1.zero).1) encInput encNat :=
    (fst encNat encBool).comp (poly_look hr (by polytime))
  have h4 : ComputableInPolyTime (fun x : ConditionalNetwork × List Bool =>
      (strict || decide ((look 0 (finalEvents strict x) x.1.zero).1 = 0))) encInput encBool := by
    polytime
  exact bool_and' (decide_nodup (encA := encNat) (by polytime))
    (bool_and' h1 (bool_and' (allWithInput (by polytime) h2) h4))

end PolyTime

end Cslib.Complexity.ConditionalNetwork
