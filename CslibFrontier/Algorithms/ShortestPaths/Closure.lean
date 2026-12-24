/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.DistanceMatrix
public import CslibFrontier.Algorithms.ShortestPaths.Semiring
public import Mathlib.Algebra.Tropical.Basic
import Batteries.Data.Vector.Lemmas

/-!
# Closing a matrix, or finding a negative closed walk

Floyd–Warshall for matrices `D : V → V → WithTop G` that may have negative closed walks. The rounds
(`relax`) go through the pivots of a list in turn (`close`). Before the round through a pivot `k`,
the run stops if the current entry `D k k` is negative. The answer is certified either way:

* a stop at `k` comes with a closed walk at `k` of negative weight in the original graph
  (`exists_isWalk_walkWeight_neg_of_close_eq_inl`);
* a closed matrix satisfies the triangle inequality through every pivot
  (`le_add_of_close_eq_inr`), lies below the original (`le_of_close_eq_inr`), and its finite entries
  are weights of walks (`exists_isWalk_walkWeight_eq_of_close_eq_inr`).

With every vertex a pivot and the diagonal set to `0`, a closed matrix holds the shortest distances
(`isShortestDistanceMatrix_zeroDiag_of_close_eq_inr`).

`CslibFrontier.Algorithms.ShortestPaths.FloydWarshall` has the rounds over a semiring, for matrices
without negative closed walks. Here that is not assumed, but decided.

The proof has no paths in it beyond single arcs and their concatenation. While `D k k` is not
negative, a round through `k` leaves row and column `k` alone, so each new entry is the old one or
a sum of two old ones. From that the triangle inequality through `k` follows, and the ones already
established survive.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.relax`: one Floyd–Warshall round through a vertex; the semiring
  round `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`).
* `Cslib.Algorithms.ShortestPaths.close`: the rounds through a list of pivots, stopping at a
  negative diagonal entry; `Cslib.Algorithms.ShortestPaths.closeWith` is its loop on any
  representation of the matrix, such as an array.

## Main results

* `Cslib.Algorithms.ShortestPaths.exists_isWalk_walkWeight_neg_of_close_eq_inl`: a stop is a
  negative closed walk.
* `Cslib.Algorithms.ShortestPaths.isShortestDistanceMatrix_zeroDiag_of_close_eq_inr`: closing
  through every vertex gives the shortest distances.
* `Cslib.Algorithms.ShortestPaths.exists_isShortestDistanceMatrix_iff_walkWeight_nonneg`: shortest
  distances exist exactly when no closed walk has negative weight.

## References

* [R. W. Floyd, *Algorithm 97: Shortest path*][Floyd1962].
* [R. K. Ahuja, T. L. Magnanti and J. B. Orlin, *Network Flows*][AhujaMagnantiOrlin1993],
  Section 5.6 (pp. 148-149): detecting a negative cycle by the sign of a diagonal entry.
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G]

/-! ### The algorithm -/

/-- One Floyd–Warshall round through `k`: every entry becomes the shorter of itself and the walk
through `k`.

This is `fwStep` over `MinTropical (WithTop G)` (`relax_eq_fwStep`), kept on `WithTop G` itself:
the stop rule compares a diagonal entry with `0` and its proofs add inequalities in `G`. Stated
over `MinTropical`, the same rule reads `D k k < 1`, with `+` as `min` and `*` as addition. -/
@[expose] def relax (D : V → V → WithTop G) (k : V) : V → V → WithTop G :=
  fun i j => min (D i j) (D i k + D k j)

/-- A round is the semiring Floyd–Warshall round over the min-tropical semiring. -/
theorem relax_eq_fwStep (D : V → V → WithTop G) (k : V) :
    relax D k = fun i j =>
      MinTropical.untrop (fwStep (fun i j => MinTropical.trop (D i j)) k i j) := by
  funext i j
  simp [relax, fwStep, MinTropical.untrop_add]

/-- The loop of `close`, on any representation `M` of a matrix that has its entries and its
round given by `entry` and `step`: rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. -/
@[expose] def closeWith {M : Type*} (entry : M → V → V → WithTop G) (step : M → V → M) :
    M → List V → V ⊕ M
  | D, [] => .inr D
  | D, k :: ks => if entry D k k < 0 then .inl k else closeWith entry step (step D k) ks

/-- Floyd–Warshall rounds through the pivots in order, stopping before the round
through the first pivot whose current diagonal entry is negative. Pivots may come in any order
and may repeat. -/
@[expose] def close : (V → V → WithTop G) → List V → V ⊕ (V → V → WithTop G) :=
  closeWith (fun D => D) relax

/-- Evaluates one closed entry `(i, j)` by replaying precomputed pivot rows and columns without
re-entering earlier closures. -/
private def evalClosedSteps {m : ℕ}
    (steps : List (Fin m × Vector (WithTop G) m × Vector (WithTop G) m))
    (val : WithTop G) (row col : Vector (WithTop G) m) : WithTop G :=
  match steps with
  | [] => val
  | (idx, rowP, colP) :: rest =>
    let rt := row.get idx
    let ct := col.get idx
    let val' := min val (rt + ct)
    let row' := Vector.ofFn fun a => min (row.get a) (rt + rowP.get a)
    let col' := Vector.ofFn fun b => min (col.get b) (colP.get b + ct)
    evalClosedSteps rest val' row' col'

/-- Runs Floyd–Warshall rounds on the materialized `m × m` pivot matrix, returning either the first
pivot whose diagonal entry is negative or the saved pivot rows and columns for each round. -/
private def closeStepsAux {m : ℕ} (kv : Vector V m) (t : ℕ)
    (P : Vector (Vector (WithTop G) m) m) :
    V ⊕ List (Fin m × Vector (WithTop G) m × Vector (WithTop G) m) :=
  if ht : t < m then
    let idx : Fin m := ⟨t, ht⟩
    if (P.get idx).get idx < 0 then
      .inl (kv.get idx)
    else
      let rowP := P.get idx
      let colP := Vector.ofFn fun b => (P.get b).get idx
      let P' := Vector.ofFn fun a =>
        let rowA := P.get a
        let ca := colP.get a
        Vector.ofFn fun b => min (rowA.get b) (ca + rowP.get b)
      (closeStepsAux kv (t + 1) P').map id ((idx, rowP, colP) :: ·)
  else
    .inr []
termination_by m - t

private theorem closeStepsAux_spec {m : ℕ} (kv : Vector V m) (t : ℕ) (ht : t ≤ m)
    (D : V → V → WithTop G) (P : Vector (Vector (WithTop G) m) m)
    (hP : ∀ a b : Fin m, (P.get a).get b = D (kv.get a) (kv.get b)) :
    (closeStepsAux kv t P).map id (fun steps i j =>
      evalClosedSteps steps (D i j)
        (Vector.ofFn fun a => D i (kv.get a))
        (Vector.ofFn fun b => D (kv.get b) j)) =
      close D (kv.toList.drop t) := by
  unfold closeStepsAux
  by_cases hlt : t < m
  · rw [dite_eq_left hlt]
    set idx : Fin m := ⟨t, hlt⟩
    have hdrop : kv.toList.drop t = kv.get idx :: kv.toList.drop (t + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]
      simp only [Vector.getElem_toList]
      rfl
    by_cases hneg : (P.get idx).get idx < 0
    · have hdiag : D (kv.get idx) (kv.get idx) < 0 := by simpa only [hP idx idx] using hneg
      rw [ite_eq_left hneg, hdrop, close, closeWith, ite_eq_left hdiag]
      rfl
    · have hdiag : ¬ D (kv.get idx) (kv.get idx) < 0 := by simpa only [hP idx idx] using hneg
      set rowP := P.get idx
      set colP : Vector (WithTop G) m := Vector.ofFn fun b => (P.get b).get idx
      set P' : Vector (Vector (WithTop G) m) m := Vector.ofFn fun a =>
        let rowA := P.get a
        let ca := colP.get a
        Vector.ofFn fun b => min (rowA.get b) (ca + rowP.get b)
      have hP' : ∀ a b : Fin m, (P'.get a).get b = relax D (kv.get idx) (kv.get a) (kv.get b) :=
        fun a b => by simp [P', colP, rowP, relax, hP]
      have ih := closeStepsAux_spec kv (t + 1) hlt (relax D (kv.get idx)) P' hP'
      rw [ite_eq_right hneg, hdrop, close, closeWith, ite_eq_right hdiag, ← close, ← ih,
        Sum.map_map]
      congr 1
      funext steps i j
      simp only [Function.comp_apply, evalClosedSteps, Vector.get_ofFn, relax, hP]
  · rw [dite_eq_right hlt]
    have hdrop : kv.toList.drop t = [] := List.drop_eq_nil_of_le (by simp; omega)
    simp [hdrop, close, closeWith, evalClosedSteps]
termination_by m - t

/-- Compiler implementation of `close`, materializing the pivot matrix at each round. -/
def closeImpl (D : V → V → WithTop G) (ks : List V) : V ⊕ (V → V → WithTop G) :=
  let kv : Vector V ks.length := ⟨ks.toArray, List.size_toArray⟩
  let P₀ := Vector.ofFn fun a : Fin ks.length => Vector.ofFn fun b : Fin ks.length =>
    D (kv.get a) (kv.get b)
  (closeStepsAux kv 0 P₀).map id fun steps i j =>
    evalClosedSteps steps (D i j)
      (Vector.ofFn fun a => D i (kv.get a))
      (Vector.ofFn fun b => D (kv.get b) j)

/-- Proved compiler replacement of `close` by `closeImpl`. -/
@[csimp] theorem close_eq_closeImpl : @close = @closeImpl := by
  funext V G _ _ D ks
  let kv : Vector V ks.length := ⟨ks.toArray, List.size_toArray⟩
  let P₀ := Vector.ofFn fun a : Fin ks.length => Vector.ofFn fun b : Fin ks.length =>
    D (kv.get a) (kv.get b)
  have h := closeStepsAux_spec kv 0 (Nat.zero_le _) D P₀ (fun a b => by simp [P₀])
  simpa [closeImpl, kv, P₀] using h.symm

/-- If its rounds are those of `relax`, then a representation of a matrix is closed exactly as the
matrix is. -/
theorem map_closeWith {M : Type*} {entry : M → V → V → WithTop G} {step : M → V → M}
    (h : ∀ D k, entry (step D k) = relax (entry D) k) (D : M) (ks : List V) :
    (closeWith entry step D ks).map id entry = close (entry D) ks := by
  induction ks generalizing D with
  | nil => rfl
  | cons k ks ih =>
    simp only [close, closeWith]
    split
    · rfl
    · rw [ih, h, close]

/-! ### What a round keeps -/

/-- What a round through `k` establishes: `D k k` is not negative, and the triangle inequality holds
through `k`. -/
private def Through (D : V → V → WithTop G) (k : V) : Prop :=
  0 ≤ D k k ∧ ∀ i j, D i j ≤ D i k + D k j

omit [LinearOrder G] in
private theorem isRealizedByWalks_self (D : V → V → WithTop G) : IsRealizedByWalks D D := by
  intro i j w h
  refine ⟨[⟨(i, j), by simp [h]⟩], ⟨rfl, trivial, rfl⟩, ?_⟩
  simp [distanceGraph, ArcGraph.walkWeight, h]

private theorem isRealizedByWalks_relax {D₀ D : V → V → WithTop G} (h : IsRealizedByWalks D₀ D)
    (k : V) : IsRealizedByWalks D₀ (relax D k) := by
  intro i j w hw
  rcases min_choice (D i j) (D i k + D k j) with e | e
  · exact h i j w (by rw [← e]; exact hw)
  · simp only [ShortestPaths.relax, e] at hw
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hw
    obtain ⟨as, has, haw⟩ := h i k a ha.symm
    obtain ⟨bs, hbs, hbw⟩ := h k j b hb.symm
    refine ⟨as ++ bs, has.append hbs, ?_⟩
    rw [ArcGraph.walkWeight_append, ← hab, haw, hbw]

variable [IsOrderedAddMonoid G]

private theorem relax_row {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (j : V) :
    relax D k k j = D k j :=
  min_eq_left (le_add_of_nonneg_left hk)

private theorem relax_col {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) (i : V) :
    relax D k i k = D i k :=
  min_eq_left (le_add_of_nonneg_right hk)

private theorem through_relax {D : V → V → WithTop G} {k : V} (hk : 0 ≤ D k k) :
    Through (relax D k) k := by
  refine ⟨by rwa [relax_row hk], fun i j => ?_⟩
  rw [relax_col hk, relax_row hk]
  exact min_le_right _ _

private theorem through_relax_of {D : V → V → WithTop G} {k k' : V} (hk : 0 ≤ D k k)
    (h : Through D k') : Through (relax D k) k' := by
  obtain ⟨h0, h⟩ := h
  refine ⟨le_min h0 (hk.trans ((h k k).trans_eq (add_comm _ _))), fun i j => ?_⟩
  have hij : relax D k i j ≤ D i j := min_le_left _ _
  have hvia : relax D k i j ≤ D i k + D k j := min_le_right _ _
  rcases min_choice (D i k') (D i k + D k k') with e1 | e1 <;>
    rcases min_choice (D k' j) (D k' k + D k j) with e2 | e2 <;>
    simp only [ShortestPaths.relax] at e1 e2 ⊢ <;> rw [e1, e2]
  · exact hij.trans (h i j)
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k' + D k' k + D k j := add_le_add_left (h i k) _
      _ = _ := add_assoc _ _ _
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k' + D k' j) := add_le_add_right (h k j) _
      _ = _ := (add_assoc _ _ _).symm
  · calc _ ≤ D i k + D k j := hvia
      _ ≤ D i k + (D k k + D k j) := add_le_add_right (le_add_of_nonneg_left hk) _
      _ ≤ D i k + (D k k' + D k' k + D k j) := add_le_add_right (add_le_add_left (h k k) _) _
      _ = _ := by simp only [add_assoc]

private theorem close_spec (D₀ : V → V → WithTop G) :
    ∀ (ks : List V) (D : V → V → WithTop G) (done : List V),
      IsRealizedByWalks D₀ D → (∀ i j, D i j ≤ D₀ i j) → (∀ k ∈ done, Through D k) →
        match close D ks with
        | .inl k => ∃ arcs, (distanceGraph D₀).IsWalk (fun _ => True) k k arcs ∧
            (distanceGraph D₀).walkWeight arcs < 0
        | .inr D' => (∀ i j, D' i j ≤ D₀ i j) ∧ (∀ k ∈ done ++ ks, Through D' k) ∧
            IsRealizedByWalks D₀ D'
  | [], D, done, hs, hle, hdone => by simpa [close, closeWith] using ⟨hle, hdone, hs⟩
  | k :: ks, D, done, hs, hle, hdone => by
    by_cases hneg : D k k < 0
    · simp only [close, closeWith, hneg, ↓reduceIte]
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (lt_of_lt_of_le hneg le_top).ne
      obtain ⟨arcs, harcs, hweight⟩ := hs k k w hw.symm
      refine ⟨arcs, harcs, hweight.trans_lt ?_⟩
      rw [← hw] at hneg
      exact_mod_cast hneg
    · have hk : 0 ≤ D k k := not_lt.mp hneg
      have := close_spec D₀ ks (relax D k) (done ++ [k])
        (isRealizedByWalks_relax hs k)
        (fun i j => (min_le_left _ _).trans (hle i j)) (by
          intro k' hk'
          rcases List.mem_append.mp hk' with hk' | hk'
          · exact through_relax_of hk (hdone k' hk')
          · rw [List.mem_singleton.mp hk']
            exact through_relax hk)
      simp only [close, closeWith, hneg, ↓reduceIte]
      simpa [close] using this

/-! ### The answers -/

/-- **A stop is a certificate**: when the run stops at `k`, the original graph
has a closed walk at `k` of negative weight. -/
theorem exists_isWalk_walkWeight_neg_of_close_eq_inl {D : V → V → WithTop G} {ks : List V} {k : V}
    (h : close D ks = .inl k) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) k k arcs ∧
      (distanceGraph D).walkWeight arcs < 0 := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this

/-- **A closed matrix** satisfies the triangle inequality through every pivot. -/
theorem le_add_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) (i j : V) : D' i j ≤ D' i k + D' k j := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact (this.2.1 k (by simpa using hk)).2 i j

/-- A closed matrix has no negative diagonal entry at a pivot. -/
theorem zero_le_diag_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {k : V} (hk : k ∈ ks) : 0 ≤ D' k k := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact (this.2.1 k (by simpa using hk)).1

omit [IsOrderedAddMonoid G] in
/-- A matrix that satisfies the triangle inequality is closed. -/
theorem close_eq_inr_self [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}
    (tri : ∀ i j k, D i j ≤ D i k + D k j) : ∀ ks, close D ks = .inr D
  | [] => rfl
  | k :: ks => by
    have hk : relax D k = D := funext₂ fun i j => min_eq_left (tri i j k)
    have ih := close_eq_inr_self tri ks
    simpa only [close, closeWith, not_lt.mpr (zero_le_diag tri k), ite_false, hk] using ih

/-- **Closed entries are walk weights**: a finite entry of a closed matrix is the weight of a walk
in the original graph. The pivots need not include every vertex. -/
theorem exists_isWalk_walkWeight_eq_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') {i j : V} {w : G} (hw : D' i j = w) :
    ∃ arcs, (distanceGraph D).IsWalk (fun _ => True) i j arcs ∧
      (distanceGraph D).walkWeight arcs = w := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.2.2 i j w hw

/-- **A closed matrix** lies below the original. -/
theorem le_of_close_eq_inr {D D' : V → V → WithTop G} {ks : List V}
    (h : close D ks = .inr D') (i j : V) : D' i j ≤ D i j := by
  have := close_spec D ks D [] (isRealizedByWalks_self D) (fun _ _ => le_rfl) (by simp)
  rw [h] at this
  exact this.1 i j

/-- **Closing through every vertex gives the shortest distances**, once the diagonal is set to
`0`. -/
theorem isShortestDistanceMatrix_zeroDiag_of_close_eq_inr [DecidableEq V] {D D' : V → V → WithTop G}
    {ks : List V} (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') :
    IsShortestDistanceMatrix D (zeroDiag D') := by
  have h0 : ∀ i, 0 ≤ D' i i := fun i => zero_le_diag_of_close_eq_inr h (hks i)
  refine ⟨isDistanceMatrix_zeroDiag h0 fun i j k => le_add_of_close_eq_inr h (hks k) i j,
    fun i j => (zeroDiag_le h0 i j).trans (le_of_close_eq_inr h i j), fun i j w hw => ?_⟩
  unfold zeroDiag at hw
  split_ifs at hw with e
  · exact ⟨[], e, by simpa using WithTop.coe_injective hw⟩
  · exact exists_isWalk_walkWeight_eq_of_close_eq_inr h hw

/-- **Shortest distances exist exactly when no closed walk has negative weight.** -/
theorem exists_isShortestDistanceMatrix_iff_walkWeight_nonneg [Finite V] {D : V → V → WithTop G} :
    (∃ d, IsShortestDistanceMatrix D d) ↔
      ∀ v p, (distanceGraph D).IsWalk (fun _ => True) v v p →
        0 ≤ (distanceGraph D).walkWeight p := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨d, hd⟩ v p hp
    have := hd.le_walkWeight hp
    rw [hd.self] at this
    exact_mod_cast this
  · intro h
    cases hc : close D Finset.univ.toList with
    | inl k =>
      obtain ⟨p, hp, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hc
      exact absurd (h k p hp) (not_le.mpr hneg)
    | inr D' => exact ⟨_, isShortestDistanceMatrix_zeroDiag_of_close_eq_inr (by simp) hc⟩

end Cslib.Algorithms.ShortestPaths
