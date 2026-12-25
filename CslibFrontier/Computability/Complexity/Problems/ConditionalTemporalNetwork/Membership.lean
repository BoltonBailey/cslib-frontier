/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Discrete
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Hardness
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.PointLabels
import CslibFrontier.Computability.Complexity.Problems.ConditionalTemporalNetwork.Referee
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Dynamic consistency of conditional temporal networks is `PSPACE`-complete

Is there a strategy for a conditional temporal network that meets all constraints and only uses what
has been observed? For networks with integer bounds this question is in `PSPACE`, and with
`ConditionalTemporalNetwork.Hardness` it is `PSPACE`-complete. This holds with labels on constraints
only, and also if time-points have labels.

A strategy is a way to win a game against nature with one round for each time-point
(`Conditional.Game`). Natural numbers with polynomially many bits are enough as times
(`ConditionalTemporalNetwork.Discrete`), so a play has polynomially many single-bit moves
(`ConditionalTemporalNetwork.Replay`). A referee can tell in polynomial time who has won
(`ConditionalTemporalNetwork.Referee`), and such games are in `PSPACE`
(`IsGameVerifier.mem_PSPACE`). Labels on time-points are first replaced by constraints, which leads
to integer times (`ConditionalTemporalNetwork.PointLabels`).

## Main results

* `Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_pspaceComplete`,
  `Cslib.Complexity.PointLabeledNetwork.dynamicallyConsistentStrict_int_pspaceComplete`:
  time-points can have labels, an observation can only be used later, and times are in an ordered
  field or integers.
* `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_pspaceComplete`,
  `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistentStrict_int_pspaceComplete`: the same
  for networks with labels on constraints only.
* `Cslib.Complexity.ConditionalNetwork.dynamicallyConsistent_pspaceComplete`: an observation can be
  used at the same time, times are in any ordered commutative ring, and only constraints have
  labels.

## Comparison with the source

The first of these, for real times, is [CairoRizzi2016, Theorems 1 and 2][CairoRizzi2016], with
these differences:

* Bounds are integers. In Theorem 2 they are integer multiples of a real number `w`. If `w` is not
  `0`, this is the same up to the unit of time and the sign of the multiples, and if `w` is `0`,
  all bounds are `0`. The source also says, without a proof, that the result extends to all real
  bounds (Section IV.D). That is not claimed here.
* In the source the label of a constraint implies the labels of its time-points (Definition 8). Here
  this is not required, and a constraint only has to hold if both of its time-points are executed.
  For the networks of the source this is the same.
* The algorithm of the source handles labels on time-points directly: a play is over when everything
  that has to be executed has been. Here they are replaced by constraints first, with an idea of
  [CairoHunsbergerPosenatoRizzi2017, Theorem 19][CairoHunsbergerPosenatoRizzi2017].
* The source enumerates the moves with a recursive procedure (Algorithm 1). Here a referee checks
  a whole play, and `PSPACE` is closed under such games.
* The source makes the times small by replacing the multiples of `W * w` in them and their
  fractional parts by ranks, where `W` bounds the multiples of `w` in the constraints (Lemma 13).
  Here a horizon bounds the times first, and then only the fractional parts are replaced by their
  ranks (`ConditionalTemporalNetwork.Discrete`).
* The space bound of Lemma 15 is not proved, only that the space is polynomial. The proof of that
  lemma in the arXiv version omits a term: `log M` is linear in the number of propositions, since
  `K` is `2 ^ |P| * |T|`. The bound that it gives is still polynomial.

The source does not consider integer times, or observations that can be used at the same time.

## References

* [M. Cairo and R. Rizzi, *Dynamic Controllability of Conditional Simple Temporal Networks Is
  PSPACE-complete*][CairoRizzi2016]
* [Cairo, Hunsberger, Posenato and Rizzi, *A Streamlined Model of Conditional Simple Temporal
  Networks*][CairoHunsbergerPosenatoRizzi2017], Definition 18 and Theorem 19
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity.ConditionalNetwork

open Replay Turing.MultiTapeTM Algorithms.TemporalNetworks
  Algorithms.TemporalNetworks.ObservationGame

variable {N : ConditionalNetwork} {L : ℕ}

/-! ### The goal of the game -/

/-- Events of a network with times below `2 ^ L`. -/
private abbrev NetEvents (N : ConditionalNetwork) (L : ℕ) := Events N.Point (Fin (2 ^ L))

/-- The events as numbers. -/
private abbrev numbers (ev : NetEvents N L) : Events ℕ ℕ := toNat (pts := N.points) ev

private theorem look_numbers {ev : NetEvents N L} (d : Fin (2 ^ L)) {x : N.Point}
    (hx : x ∈ executed ev) :
    look 0 (numbers ev) x.val = ((look d ev x).1.val, (look d ev x).2) := by
  induction ev with
  | nil => simp [executed] at hx
  | cons e ev ih =>
    obtain ⟨a, u⟩ := e
    refine (look_cons 0 a.val (u.1.val, u.2) (numbers ev) x.val).trans ?_
    rw [look_cons]
    by_cases h : x = a
    · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (Subtype.ext h')]
      exact ih (by simpa [executed, h] using hx)

private theorem mem_numbers {ev : NetEvents N L} {v : ℕ} :
    v ∈ (numbers ev).map Prod.fst ↔ ∃ x ∈ executed ev, x.val = v := by
  change v ∈ (ev.map fun e : N.Point × Fin (2 ^ L) × Bool =>
    (e.1.val, e.2.1.val, e.2.2)).map Prod.fst ↔ _
  rw [List.map_map, List.mem_map]
  simp only [executed, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e.1, ⟨e, he, rfl⟩, h⟩,
    fun ⟨_, ⟨e, he, h'⟩, h⟩ => ⟨e, he, (congrArg Subtype.val h').trans h⟩⟩

private theorem all_points_iff {ev : NetEvents N L} :
    N.points.all (fun p => ((numbers ev).map Prod.fst).contains p) = true ↔
      executed ev = Finset.univ := by
  simp only [List.all_eq_true, List.contains_iff_mem, mem_numbers, Finset.eq_univ_iff_forall]
  exact ⟨fun h x => by obtain ⟨p, hp, he⟩ := h x.val x.property; rwa [← Subtype.ext he],
    fun h x hx => ⟨⟨x, hx⟩, h _, rfl⟩⟩

/-- The referee reads the labels as intended. -/
private theorem label_iff {ev : NetEvents N L} (d : Fin (2 ^ L)) (hu : executed ev = Finset.univ)
    (l : List (ℕ × Bool)) :
    (l.any fun l => decide (l.1 < N.observations.length) &&
      (look 0 (numbers ev) (N.observations.getD (min N.observations.length l.1) 0)).2 != l.2) =
        false ↔ ∀ p b, ((p : Fin N.observations.length).val, b) ∈ l →
          (look d ev (N.obs p)).2 = b := by
  have ho (p : Fin N.observations.length) : look 0 (numbers ev)
      (N.observations.getD (min N.observations.length p.val) 0) =
        ((look d ev (N.obs p)).1.val, (look d ev (N.obs p)).2) := by
    rw [min_eq_right p.isLt.le, List.getD_eq_getElem _ _ p.isLt]
    exact look_numbers d (x := N.obs p) (by simp [hu])
  rw [List.any_eq_false]
  constructor
  · intro h p b hp
    have := h _ hp
    rw [ho] at this
    simpa [p.isLt] using this
  · rintro h ⟨i, b⟩ hi
    by_cases hlt : i < N.observations.length
    · have := h ⟨i, hlt⟩ b hi
      rw [ho ⟨i, hlt⟩]
      simpa [hlt] using this
    · simp [hlt]

private theorem holds_iff {ev : NetEvents N L} {R : ℕ} (d : Fin (2 ^ L))
    (hu : executed ev = Finset.univ) (c : ConditionalConstraint) :
    N.holds R (numbers ev) c = true ↔ ∀ x y : N.Point, x.val = c.source → y.val = c.target →
      (∀ p b, (p.val, b) ∈ c.label → (look d ev (N.obs p)).2 = b) →
        ((look d ev y).1.val : ℤ) ≤ (look d ev x).1.val + c.bound * R := by
  have hs (v : ℕ) : v ∈ (numbers ev).map Prod.fst ↔ ∃ x : N.Point, x.val = v := by
    simp [mem_numbers, hu]
  have hl (x : N.Point) := look_numbers d (ev := ev) (x := x) (by simp [hu])
  simp only [holds, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  rw [← Bool.not_eq_true, List.contains_iff_mem, ← Bool.not_eq_true, List.contains_iff_mem, hs, hs]
  constructor
  · rintro (((h | h) | h) | h) x y hx hy hp
    · exact absurd ⟨x, hx⟩ h
    · exact absurd ⟨y, hy⟩ h
    · rw [(label_iff d hu _).mpr hp] at h; exact absurd h (by simp)
    · rw [← hx, ← hy, hl, hl] at h; exact h
  · intro h
    by_cases hx : ∃ x : N.Point, x.val = c.source
    swap; · exact .inl (.inl (.inl hx))
    by_cases hy : ∃ y : N.Point, y.val = c.target
    swap; · exact .inl (.inl (.inr hy))
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
    by_cases hp : ∀ p b, ((p : Fin N.observations.length).val, b) ∈ c.label →
        (look d ev (N.obs p)).2 = b
    · right; rw [← hx, ← hy, hl, hl]; exact h x y hx hy hp
    · exact .inl (.inr ((Bool.not_eq_false _).mp fun h' => hp ((label_iff d hu _).mp h')))

/-- The goal of the game, for strategies. -/
private def Goal (strict : Bool) (N : ConditionalNetwork) (R L : ℕ)
    (s : Fin N.observations.length → Bool) (t : N.Point → Fin (2 ^ L)) : Prop :=
  (N.MeetsScaled R s fun x => (t x).val) ∧
    (strict = true ∨ (t ⟨N.zero, List.mem_cons_self⟩).val = 0)

/-- The referee accepts the right plays. -/
private theorem accepts_iff {strict : Bool} {R : ℕ} (d : Fin (2 ^ L)) (ev : NetEvents N L) :
    N.accepts strict R (numbers ev) = true ↔ executed ev = Finset.univ ∧
      Goal strict N R L (fun p => (look d ev (N.obs p)).2) fun x => (look d ev x).1 := by
  rw [accepts, Bool.and_eq_true, all_points_iff]
  refine and_congr_right fun hu => ?_
  have hz := look_numbers d (ev := ev) (x := ⟨N.zero, List.mem_cons_self⟩) (by simp [hu])
  dsimp only at hz
  rw [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, hz]
  exact and_congr_left' (forall₂_congr fun c _ => holds_iff d hu c)

/-! ### The size of the game -/

private theorem neg_le_bound :
    ∀ c ∈ N.constraints, -((2 ^ (enc N).length : ℕ) : ℤ) ≤ c.bound := by
  intro c hc
  have h1 := length_le_encList_of_mem encConditionalConstraint hc
  have h2 : c.bound.natAbs.size ≤ (enc N).length := by
    have h3 := length_encIntBin c.bound
    enc_len [enc_apply, encConditionalConstraint_apply] at h1 ⊢
  have h3 : c.bound.natAbs < 2 ^ (enc N).length := Nat.size_le.mp h2
  omega

private theorem scale_le (strict : Bool) : scale strict N ≤ 2 ^ (2 * (enc N).length) := by
  cases strict
  · have h1 : N.observations.length ≤ (enc N).length := by
      have := length_le_length_encList encNat N.observations
      enc_len [enc_apply]
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h1)
      ((length_points_le N).1.trans_lt Nat.lt_two_pow_self)
  · exact Nat.one_le_two_pow

/-- All times below the horizon have few enough bits. -/
private theorem horizon_lt (strict : Bool) :
    (Nat.card N.Point - 1) * 2 ^ (enc N).length * scale strict N < 2 ^ N.timeBits := by
  have h1 : Nat.card N.Point - 1 < 2 ^ (enc N).length := by
    rw [Nat.card_eq_fintype_card]
    exact (Nat.sub_le _ _).trans_lt
      ((card_point_le.trans (length_points_le N).1).trans_lt Nat.lt_two_pow_self)
  calc _ ≤ (Nat.card N.Point - 1) * 2 ^ (enc N).length * 2 ^ (2 * (enc N).length) :=
        Nat.mul_le_mul_left _ (scale_le strict)
    _ < 2 ^ (enc N).length * 2 ^ (enc N).length * 2 ^ (2 * (enc N).length) := by gcongr
    _ = 2 ^ N.timeBits := by rw [timeBits, ← pow_add, ← pow_add]; congr 1; ring

/-! ### Membership in `PSPACE` -/

/-- The game of single-bit moves is the observation game. -/
private theorem isGameVerifier_verdict {strict : Bool} {A : Set ConditionalNetwork}
    (hA : ∀ N : ConditionalNetwork, N ∈ A ↔ N.observations.Nodup ∧
      Wins N.obs (Goal strict N (scale strict N) N.timeBits)
        (fun a b => before strict a.val b.val = true) N.points.length none ∅
        (fun _ => ⟨0, by positivity⟩) fun _ => false) :
    IsGameVerifier enc (10 * Polynomial.X ^ 2) (verdict strict) A := by
  intro N
  rw [hA]
  by_cases hN : N.observations.Nodup
  swap
  · simp only [verdict, hN, decide_false, Bool.false_and, false_and, Bool.false_eq_true]
    exact (alternation_const ..).symm
  simp only [verdict, hN, decide_true, Bool.true_and, true_and]
  have hm : 2 * (2 * N.moveBits) * N.points.length ≤
      2 * (10 * Polynomial.X ^ 2 : Polynomial ℕ).eval (enc N).length := by
    have := (length_points_le N).1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      moveBits, timeBits]
    nlinarith
  rw [← Nat.add_sub_cancel' hm, List.replicate_add, alternation_append_iff fun z => by
    rw [sum_replicate_one, finalEvents, finalEvents, blocks_take]]
  exact (alternation_replay_iff (pts := N.points) (B := N.moveBits)
    (Q := fun ev => N.accepts strict (scale strict N) ev = true) le_rfl (obs_injective hN) _
    (accepts_iff _)).symm

private theorem strict_wins_iff {R r : ℕ} (hr : Fintype.card N.Point ≤ r) (d : Fin (2 ^ L)) :
    Wins N.obs (Goal true N R L) (fun a b => before true a.val b.val = true) r none ∅
      (fun _ => d) (fun _ => false) ↔
      ∃ σ : (Fin N.observations.length → Bool) → N.Point → Fin (2 ^ L),
        (∀ s, N.MeetsScaled R s fun x => (σ s x).val) ∧ OnlyUsesPast N.obs σ := by
  have hrel : (fun a b : Fin (2 ^ L) => before true a.val b.val = true) = (· < ·) := by
    funext a b; simp [before]
  rw [hrel, wins_lt_iff hr]
  simp [Goal]

/-- **Dynamic consistency is in `PSPACE`**, if an observation can only be used later and times are
integers. -/
theorem dynamicallyConsistentStrict_int_mem_PSPACE :
    dynamicallyConsistentStrict ℤ ∈ PSPACE enc :=
  (isGameVerifier_verdict (strict := true) fun _ =>
    and_congr_right fun _ => (isDynamicallyConsistentStrict_int_iff neg_le_bound
      (by simpa [scale] using horizon_lt true)).trans
        (strict_wins_iff card_point_le _).symm).mem_PSPACE (computableInPolyTime_verdict _)

/-- **Dynamic consistency is in `PSPACE`**, if an observation can be used at the same time. -/
theorem dynamicallyConsistent_mem_PSPACE (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] : dynamicallyConsistent K ∈ PSPACE enc := by
  refine (isGameVerifier_verdict (strict := false) fun N =>
    and_congr_right fun hN => ?_).mem_PSPACE (computableInPolyTime_verdict _)
  have hrel : (fun a b : Fin (2 ^ N.timeBits) => before false a.val b.val = true) = (· ≤ ·) := by
    funext a b; simp [before]
  rw [hrel,
    isDynamicallyConsistent_iff_scaled hN neg_le_bound card_lt_resolution (horizon_lt false)]
  refine Iff.trans ?_ (wins_le_iff (N := N.unconstrained (2 ^ N.timeBits)) (obs_injective hN)
    card_point_le _ _).symm
  simp [Goal, scale]

end Cslib.Complexity.ConditionalNetwork

/-! ### Labels on time-points -/

namespace Cslib.Complexity.PointLabeledNetwork

/-- **Dynamic consistency is in `PSPACE`**, if time-points can have labels, an observation can only
be used later and times are in an ordered field. This is
[Cairo and Rizzi, Theorem 2][CairoRizzi2016] for integer bounds. -/
theorem dynamicallyConsistentStrict_mem_PSPACE (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : dynamicallyConsistentStrict K ∈ PSPACE enc :=
  (dynamicallyConsistentStrict_reducible K).mem_PSPACE
    ConditionalNetwork.dynamicallyConsistentStrict_int_mem_PSPACE

/-- **Dynamic consistency is in `PSPACE`**, if time-points can have labels, an observation can only
be used later and times are integers. -/
theorem dynamicallyConsistentStrict_int_mem_PSPACE : dynamicallyConsistentStrict ℤ ∈ PSPACE enc :=
  dynamicallyConsistentStrict_int_reducible.mem_PSPACE
    ConditionalNetwork.dynamicallyConsistentStrict_int_mem_PSPACE

/-- Networks without labels on time-points are a special case. -/
private theorem reducible_mk_nil (K : Type*) [Ring K] [LinearOrder K] :
    PolyTimeReducible ConditionalNetwork.enc enc (ConditionalNetwork.dynamicallyConsistentStrict K)
      (dynamicallyConsistentStrict K) :=
  ⟨fun N => ⟨N, []⟩, by polytime, fun _ => Iff.rfl⟩

/-- **Dynamic consistency is `PSPACE`-complete**, for networks with integer bounds and with labels
on constraints and time-points, if an observation can only be used later and times are in an ordered
field. This is [Cairo and Rizzi, Theorems 1 and 2][CairoRizzi2016] for integer bounds. -/
theorem dynamicallyConsistentStrict_pspaceComplete (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : PSPACEComplete enc (dynamicallyConsistentStrict K) :=
  ⟨dynamicallyConsistentStrict_mem_PSPACE K,
    (ConditionalNetwork.dynamicallyConsistentStrict_pspaceHard K).trans (reducible_mk_nil K)⟩

/-- **Dynamic consistency is `PSPACE`-complete**, if time-points can have labels, an observation can
only be used later and times are integers. -/
theorem dynamicallyConsistentStrict_int_pspaceComplete :
    PSPACEComplete enc (dynamicallyConsistentStrict ℤ) :=
  ⟨dynamicallyConsistentStrict_int_mem_PSPACE,
    (ConditionalNetwork.dynamicallyConsistentStrict_pspaceHard ℤ).trans (reducible_mk_nil ℤ)⟩

end Cslib.Complexity.PointLabeledNetwork

/-! ### Labels on constraints only -/

namespace Cslib.Complexity.ConditionalNetwork

/-- **Dynamic consistency is in `PSPACE`**, if an observation can only be used later, times are in
an ordered field and time-points have no labels. -/
theorem dynamicallyConsistentStrict_mem_PSPACE (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : dynamicallyConsistentStrict K ∈ PSPACE enc :=
  (PointLabeledNetwork.reducible_mk_nil K).mem_PSPACE
    (PointLabeledNetwork.dynamicallyConsistentStrict_mem_PSPACE K)

/-- **Dynamic consistency is `PSPACE`-complete**, for networks with integer bounds and without
labels on time-points, if an observation can only be used later and times are in an ordered field.
-/
theorem dynamicallyConsistentStrict_pspaceComplete (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : PSPACEComplete enc (dynamicallyConsistentStrict K) :=
  ⟨dynamicallyConsistentStrict_mem_PSPACE K, dynamicallyConsistentStrict_pspaceHard K⟩

/-- **Dynamic consistency is `PSPACE`-complete**, if an observation can only be used later and times
are integers. -/
theorem dynamicallyConsistentStrict_int_pspaceComplete :
    PSPACEComplete enc (dynamicallyConsistentStrict ℤ) :=
  ⟨dynamicallyConsistentStrict_int_mem_PSPACE, dynamicallyConsistentStrict_pspaceHard ℤ⟩

/-- **Dynamic consistency is `PSPACE`-complete**, if an observation can be used at the same time. -/
theorem dynamicallyConsistent_pspaceComplete (K : Type*) [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] : PSPACEComplete enc (dynamicallyConsistent K) :=
  ⟨dynamicallyConsistent_mem_PSPACE K, dynamicallyConsistent_pspaceHard K⟩

end Cslib.Complexity.ConditionalNetwork
