/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Elimination
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Farkas
public import CslibFrontier.Init
public import Mathlib.Data.List.FinRange
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Minimal Support Recovery and Marked-Subspace LP Witness Extraction

This module formalizes Section 2.2–2.3 of [OpenAI2026StronglyPolynomialLP]: reducing a
marked-coordinate subspace decision oracle to exact witness recovery via greedy coordinate
deletion (`deleteCoordinates`, `witness_line_in_pred_queries`) and exact linear-system solving
(`Elimination.solve`).

Given any marked-coordinate subspace decision oracle for presentations of subspaces of
`K ^ (m + 1)`, `solveLP` solves rational or ordered-field LP feasibility `A *ᵥ x ≤ b` in exactly
`m + 1` oracle calls, returning either a primal feasible point `x` or a normalized sparse Farkas
certificate `y` (`0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y = -1`, `|supp y| ≤ A.rank + 1`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.supportSlice`: vectors of `W` vanishing
  outside the support of `x`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.deleteCoordinates`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.witnessSupports`: greedy coordinate
  deletion schedule and feasible support family.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.WitnessResult`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.recoverWitness`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.Presentation`: explicit subspace
  presentations `(equations, output)` and witness recovery.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slackColumns`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.LPResult`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.solveLP`: exact LP feasibility witness
  recovery from a marked-subspace decision oracle.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_witness_support_line`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_witness_supportSlice_finrank_one`:
  every nonnegative witness positive at `i` reduces to a 1-dimensional support slice.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.witness_line_in_pred_queries`: greedy
  coordinate deletion recovers a 1-dimensional witness line in `n - 1` oracle queries.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.recoverWitness_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.recoverColumns_spec`: exact witness
  recovery in `n` subspace queries on the winning side of the `dotOrthogonal` dichotomy.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.solveLP_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.solveLP_service_bound`: `solveLP` uses
  exactly `m + 1` subspace decisions and returns a verified primal point or a sparse normalized
  Farkas certificate of support at most `A.rank + 1`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 2.2–2.3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.MinimalSupport` and
  `OAI.Optimization.LinearProgramming.Recovery.{Witness,Presentation,Matrix,Slack,LP}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Module Submodule Cslib.LinearAlgebra.CircuitImbalance
open scoped BigOperators Matrix

section MinimalSupport

variable {K ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The submodule of vectors in `W` vanishing outside the support of `x`. -/
@[expose] def supportSlice (W : Submodule K (ι → K)) (x : ι → K) : Submodule K (ι → K) where
  carrier := {v | v ∈ W ∧ ∀ j, x j = 0 → v j = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun ⟨hv, hvz⟩ ⟨hw, hwz⟩ =>
    ⟨W.add_mem hv hw, fun j hj => by simp [hvz j hj, hwz j hj]⟩
  smul_mem' a _ hv :=
    ⟨W.smul_mem a hv.1, fun j hj => by simp [hv.2 j hj]⟩

private theorem support_descent [Fintype ι] (W : Submodule K (ι → K)) (i : ι) {x v : ι → K}
    (hxW : x ∈ W) (hx : 0 ≤ x) (hvW : v ∈ W) (hvi : v i = 0)
    (hsupp : ∀ j, x j = 0 → v j = 0) (hpos : ∃ j, 0 < v j) :
    ∃ y ∈ W, 0 ≤ y ∧ y i = x i ∧ (∀ j, x j = 0 → y j = 0) ∧
      (Finset.univ.filter (fun j => y j ≠ 0)).card <
        (Finset.univ.filter (fun j => x j ≠ 0)).card := by
  classical
  let p := Finset.univ.filter (fun j => 0 < v j)
  have hp : p.Nonempty := by simpa [p, Finset.Nonempty] using hpos
  obtain ⟨k, hkp, hmin⟩ := p.exists_min_image (fun j => x j / v j) hp
  have hk : 0 < v k := (Finset.mem_filter.mp hkp).2
  let t := x k / v k
  have ht : 0 ≤ t := div_nonneg (hx k) hk.le
  let y := x - t • v
  have hyW : y ∈ W := W.sub_mem hxW (W.smul_mem t hvW)
  have hy : 0 ≤ y := by
    intro j
    change 0 ≤ x j - t * v j
    apply sub_nonneg.mpr
    by_cases hj : 0 < v j
    · exact (le_div_iff₀ hj).mp (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hj)).trans (hx j)
  have hyi : y i = x i := by simp [y, hvi]
  have hyz (j : ι) (hj : x j = 0) : y j = 0 := by simp [y, hj, hsupp j hj]
  have hyk : y k = 0 := by simp [y, t, hk.ne']
  have hxk : x k ≠ 0 := fun h => hk.ne' (hsupp k h)
  refine ⟨y, hyW, hy, hyi, hyz, Finset.card_lt_card ?_⟩
  apply Finset.ssubset_iff_of_subset ?_ |>.mpr
  · exact ⟨k, by simp [hxk], by simp [hyk]⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact fun h => hj (hyz j h)

/-- Every nonnegative witness positive at `i` reduces to a witness on a support where `W`
restricts to a line, preserving the value at `i`. -/
theorem exists_witness_support_line [Finite ι] (W : Submodule K (ι → K)) (i : ι) {x : ι → K}
    (hxW : x ∈ W) (hx : 0 ≤ x) (hxi : 0 < x i) :
    ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧ (∀ j, x j = 0 → c j = 0) ∧
      ∀ v ∈ W, (∀ j, c j = 0 → v j = 0) → v = (v i / c i) • c := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let size (v : ι → K) := (Finset.univ.filter (fun j => v j ≠ 0)).card
  let Qualified (n : ℕ) := ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧
    (∀ j, x j = 0 → c j = 0) ∧ size c = n
  have hex : ∃ n, Qualified n := ⟨size x, x, hxW, hx, rfl, fun _ hj => hj, rfl⟩
  obtain ⟨c, hcW, hc, hci, hxc, hsize⟩ := Nat.find_spec hex
  have hci0 : c i ≠ 0 := by rw [hci]; exact hxi.ne'
  refine ⟨c, hcW, hc, hci, hxc, ?_⟩
  intro v hvW hcv
  let w := v - (v i / c i) • c
  have hwW : w ∈ W := W.sub_mem hvW (W.smul_mem _ hcW)
  have hwi : w i = 0 := by simp [w, hci0]
  have hwz (j : ι) (hj : c j = 0) : w j = 0 := by simp [w, hj, hcv j hj]
  have hno (d : ι → K) (hd : d ∈ W) (hdi : d i = 0)
      (hdz : ∀ j, c j = 0 → d j = 0) : ¬ ∃ j, 0 < d j := by
    intro hp
    obtain ⟨y, hyW, hy, hyi, hyz, hs⟩ := support_descent W i hcW hc hd hdi hdz hp
    have hqual : Qualified (size y) :=
      ⟨y, hyW, hy, hyi.trans hci, fun j hj => hyz j (hxc j hj), rfl⟩
    have hle := Nat.find_min' hex hqual
    change size y < size c at hs
    exact (not_lt_of_ge hle) (hsize ▸ hs)
  have hw : w = 0 := by
    funext j
    apply le_antisymm
    · exact le_of_not_gt fun hj => hno w hwW hwi hwz ⟨j, hj⟩
    · apply le_of_not_gt
      intro hj
      apply hno (-w) (W.neg_mem hwW) (by simp [hwi]) (fun k hk => by simp [hwz k hk])
      exact ⟨j, by simpa using hj⟩
  exact sub_eq_zero.mp hw

/-- The support-restricted subspace of the reduced witness has dimension exactly `1`. -/
theorem exists_witness_supportSlice_finrank_one [Finite ι] (W : Submodule K (ι → K)) (i : ι)
    {x : ι → K} (hxW : x ∈ W) (hx : 0 ≤ x) (hxi : 0 < x i) :
    ∃ c ∈ W, 0 ≤ c ∧ c i = x i ∧ (∀ j, x j = 0 → c j = 0) ∧
      Module.finrank K (supportSlice W c) = 1 := by
  obtain ⟨c, hcW, hc, hci, hxc, hline⟩ := exists_witness_support_line W i hxW hx hxi
  refine ⟨c, hcW, hc, hci, hxc, ?_⟩
  have heq : supportSlice W c = K ∙ c := by
    apply le_antisymm
    · intro v hv
      exact Submodule.mem_span_singleton.mpr ⟨v i / c i, (hline v hv.1 hv.2).symm⟩
    · apply Submodule.span_le.mpr
      rintro v (rfl : v = c)
      exact ⟨hcW, fun _ hj => hj⟩
  rw [heq]
  apply finrank_span_singleton
  intro heq0
  have : c i = 0 := congrFun heq0 i
  exact hxi.ne' (hci.symm.trans this)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Rank-nullity for restricting the row space of `D` to the zero coordinates of `x`. -/
theorem rank_vanishing_columns_add_finrank [Finite ι] {κ : Type*} [Finite κ]
    (D : Matrix κ ι K) (x : ι → K) :
    (D.submatrix id (Subtype.val : {j // x j = 0} → ι)).rank +
      Module.finrank K (supportSlice (Submodule.span K (Set.range D.row)) x) = D.rank := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  let W := LinearMap.range D.vecMulLinear
  let M := D.submatrix id (Subtype.val : {j // x j = 0} → ι)
  let T := (LinearMap.funLeft K K (Subtype.val : {j // x j = 0} → ι)).domRestrict W
  have hr : LinearMap.range T = LinearMap.range M.vecMulLinear := by
    ext q
    constructor
    · rintro ⟨⟨v, t, rfl⟩, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨D.vecMulLinear t, t, rfl⟩, rfl⟩
  have hs : (LinearMap.ker T).map W.subtype = supportSlice W x := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.property, fun j hj => congrFun (LinearMap.mem_ker.mp ha) ⟨j, hj⟩⟩
    · rintro ⟨hv, hz⟩
      exact ⟨⟨v, hv⟩, LinearMap.mem_ker.mpr (funext fun j => hz j.val j.property), rfl⟩
  have hk := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (LinearMap.ker T)).finrank_eq
  rw [hs] at hk
  have hd := T.finrank_range_add_finrank_ker
  rw [hr, hk] at hd
  change M.rank + _ = D.rank
  rw [← M.finrank_span_range_row, ← D.finrank_span_range_row, ← range_vecMulLinear D,
    ← range_vecMulLinear M]
  exact hd

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- For independent rows `D`, a 1-dimensional support slice leaves `card κ - 1` independent
vanishing columns. -/
theorem rank_vanishing_columns_add_one [Finite ι] {κ : Type*} [Fintype κ]
    {D : Matrix κ ι K} (hD : LinearIndependent K D.row) {c : ι → K}
    (hc : Module.finrank K (supportSlice (Submodule.span K (Set.range D.row)) c) = 1) :
    (D.submatrix id (Subtype.val : {j // c j = 0} → ι)).rank + 1 = Fintype.card κ := by
  simpa only [hc, hD.rank_matrix] using rank_vanishing_columns_add_finrank D c

end MinimalSupport

section GreedyDeletion

variable {ι : Type*} [DecidableEq ι]

/-- Greedily erase coordinates from `s` in `order` whenever the oracle confirms a witness remains.
Returns the surviving support together with the exact list of queried supports. -/
@[expose] def deleteCoordinates (oracle : Finset ι → Bool) :
    List ι → Finset ι → Finset ι × List (Finset ι)
  | [], s => (s, [])
  | j :: js, s =>
    let q := s.erase j
    let result := deleteCoordinates oracle js (if oracle q then q else s)
    (result.1, q :: result.2)

/-- `deleteCoordinates` always issues one query per coordinate in `order`. -/
theorem deleteCoordinates_queries_length (oracle : Finset ι → Bool)
    (order : List ι) (s : Finset ι) :
    (deleteCoordinates oracle order s).2.length = order.length := by
  induction order generalizing s with
  | nil => rfl
  | cons j js ih =>
    simpa only [deleteCoordinates, List.length_cons] using congrArg Nat.succ (ih _)

/-- Correctness and query-count specification of `deleteCoordinates` for any monotone support
predicate `P`. -/
theorem deleteCoordinates_spec {P : Finset ι → Prop}
    (hmono : ∀ {s t}, s ⊆ t → P s → P t) {oracle : Finset ι → Bool}
    (horacle : ∀ s, oracle s = true ↔ P s) (order : List ι) {s : Finset ι} (hs : P s) :
    (deleteCoordinates oracle order s).1 ⊆ s ∧ P (deleteCoordinates oracle order s).1 ∧
    (∀ j ∈ order, j ∈ (deleteCoordinates oracle order s).1 →
      ¬ P ((deleteCoordinates oracle order s).1.erase j)) ∧
    (deleteCoordinates oracle order s).2.length = order.length := by
  induction order generalizing s with
  | nil => simp [deleteCoordinates, hs]
  | cons j js ih =>
    let t := if oracle (s.erase j) then s.erase j else s
    have hts : t ⊆ s := by
      dsimp [t]
      split
      · exact Finset.erase_subset _ _
      · exact fun _ h => h
    have ht : P t := by
      dsimp [t]
      split
      · rename_i h
        exact (horacle _).mp h
      · exact hs
    have hj : j ∈ t → ¬ P (t.erase j) := by
      dsimp [t]; split <;> rename_i h
      · simp
      · exact fun _ hp => h ((horacle _).mpr hp)
    obtain ⟨hout, hpout, hmin, hlen⟩ := ih ht
    simp only [deleteCoordinates, List.length_cons]
    refine ⟨hout.trans hts, hpout, ?_, congrArg Nat.succ hlen⟩
    intro k hk hkout
    rcases List.mem_cons.mp hk with rfl | htail
    · intro hp
      exact hj (hout hkout) (hmono (Finset.erase_subset_erase _ hout) hp)
    · exact hmin k htail hkout

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype ι]

/-- Coordinate supports admitting a nonnegative witness in `W` strictly positive at `i`. -/
@[expose] def witnessSupports (W : Submodule K (ι → K)) (i : ι) : Set (Finset ι) :=
  {s | ∃ v ∈ W, 0 ≤ v ∧ 0 < v i ∧ ∀ j, j ∉ s → v j = 0}

/-- Greedy deletion over any list covering all coordinates other than `i` recovers a support on
which `W` is a line generated by a nonnegative witness positive at `i`. -/
theorem deleteCoordinates_witness_line (W : Submodule K (ι → K)) (i : ι)
    (oracle : Finset ι → Bool) (horacle : ∀ s, oracle s = true ↔ s ∈ witnessSupports W i)
    (order : List ι) (hcovers : ∀ j, j ≠ i → j ∈ order) (hs : Finset.univ ∈ witnessSupports W i) :
    (deleteCoordinates oracle order Finset.univ).2.length = order.length ∧
    ∃ c ∈ W, 0 ≤ c ∧ 0 < c i ∧
      (∀ j, c j ≠ 0 ↔ j ∈ (deleteCoordinates oracle order Finset.univ).1) ∧
      Module.finrank K (supportSlice W c) = 1 := by
  have hmono {s t : Finset ι} (hsub : s ⊆ t) (h : s ∈ witnessSupports W i) :
      t ∈ witnessSupports W i := by
    obtain ⟨v, hvW, hv, hvi, hvz⟩ := h
    exact ⟨v, hvW, hv, hvi, fun j hj => hvz j (fun hjs => hj (hsub hjs))⟩
  obtain ⟨_, hout, hnecess, hlen⟩ := deleteCoordinates_spec hmono horacle order hs
  obtain ⟨v, hvW, hv, hvi, hvout⟩ := hout
  obtain ⟨c, hcW, hc, hci, hcsupp, hdim⟩ := exists_witness_supportSlice_finrank_one W i hvW hv hvi
  have hpositive : 0 < c i := hci ▸ hvi
  have hzero j (hj : j ∉ (deleteCoordinates oracle order Finset.univ).1) : c j = 0 :=
    hcsupp j (hvout j hj)
  refine ⟨hlen, c, hcW, hc, hpositive, ?_, hdim⟩
  intro j
  constructor
  · exact fun h => not_not.mp fun hj => h (hzero j hj)
  · intro hj hz
    have hji : j ≠ i := by rintro rfl; exact hpositive.ne' hz
    apply hnecess j (hcovers j hji) hj
    refine ⟨c, hcW, hc, hpositive, ?_⟩
    intro k hk
    by_cases heq : k = j
    · simpa [heq] using hz
    · exact hzero k fun hkout => hk (Finset.mem_erase.mpr ⟨heq, hkout⟩)

/-- Testing every non-anchor coordinate once recovers a 1-dimensional witness line in exactly
`n - 1` oracle queries. -/
theorem witness_line_in_pred_queries {n : ℕ} (W : Submodule K (Fin n → K)) (i : Fin n)
    (oracle : Finset (Fin n) → Bool)
    (horacle : ∀ s, oracle s = true ↔ s ∈ witnessSupports W i)
    (hs : Finset.univ ∈ witnessSupports W i) :
    let result := deleteCoordinates oracle ((List.finRange n).erase i) Finset.univ
    result.2.length + 1 = n ∧ ∃ c ∈ W, 0 ≤ c ∧ 0 < c i ∧
      (∀ j, c j ≠ 0 ↔ j ∈ result.1) ∧ Module.finrank K (supportSlice W c) = 1 := by
  obtain ⟨hlen, hline⟩ := deleteCoordinates_witness_line W i oracle horacle
    ((List.finRange n).erase i)
    (fun j hji => (List.mem_erase_of_ne hji).mpr (List.mem_finRange j)) hs
  exact ⟨by rw [hlen]; simpa using List.length_erase_add_one (List.mem_finRange i), hline⟩

end GreedyDeletion

section WitnessRecovery

variable {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Output of the decision-to-witness reduction on a marked-coordinate subspace problem. -/
structure WitnessResult (K R : Type*) (n : ℕ) where
  /-- `true` if the primal subspace won, `false` if its `dotOrthogonal` complement won. -/
  primal : Bool
  /-- Surviving allowed support after greedy coordinate deletion. -/
  allowed : Finset (Fin n)
  /-- Normalized nonnegative witness scaled so `point i = 1`. -/
  point : Fin n → K
  /-- Exact list of subspace representations queried during recovery. -/
  queries : List R

/-- Decision-to-witness reduction: test the original subspace once to select the winning side,
delete coordinates greedily, and normalize any nonzero line generator by its marked entry. -/
@[expose] def recoverWitness (decide : R → Bool) (complement : R → R)
    (restrict : R → Finset (Fin n) → R) (generator : R → Fin n → K)
    (original : R) (i : Fin n) : WitnessResult K R n :=
  let primal := decide original
  let side := if primal then original else complement original
  let r := deleteCoordinates (fun s => decide (restrict side s))
    ((List.finRange n).erase i) Finset.univ
  let g := generator (restrict side r.1)
  ⟨primal, r.1, fun j => g j / g i, original :: r.2.map (restrict side)⟩

/-- Semantic fidelity of coordinate restriction on subspace representations. -/
@[expose] def Restricts (denote : R → Submodule K (Fin n → K))
    (restrict : R → Finset (Fin n) → R) : Prop :=
  ∀ u s x, x ∈ denote (restrict u s) ↔ x ∈ denote u ∧ ∀ j, j ∉ s → x j = 0

/-- Dividing any nonzero generator of a 1-dimensional subspace containing a nonnegative witness
positive at `i` by its `i`-th entry yields the unique nonnegative normalized witness. -/
theorem normalizeGenerator {W : Submodule K (Fin n → K)} (i : Fin n)
    (hdim : Module.finrank K W = 1) {g c : Fin n → K} (hg : g ∈ W) (hn : g ≠ 0)
    (hc : c ∈ W) (hc₀ : 0 ≤ c) (hi : 0 < c i) :
    g i ≠ 0 ∧ (fun j => g j / g i) ∈ W ∧ 0 ≤ (fun j => g j / g i) ∧ g i / g i = 1 := by
  have hs : W = K ∙ g := eq_span_singleton_of_mem_of_finrank_eq_one hdim hg hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hs ▸ hc)
  have eq j : a * g j = c j := congrFun ha j
  have hgi : g i ≠ 0 := fun h => hi.ne' (by rw [← eq i, h, mul_zero])
  have ha₀ : a ≠ 0 := fun h => hi.ne' (by rw [← eq i, h, zero_mul])
  refine ⟨hgi, ?_, ?_, div_self hgi⟩
  · have heq : (fun j => g j / g i) = (g i)⁻¹ • g := by
      funext j
      exact div_eq_inv_mul _ _
    rw [heq]
    exact W.smul_mem _ hg
  · intro j
    have e : g j / g i = c j / c i := by
      rw [← eq i, ← eq j, mul_div_mul_left _ _ ha₀]
    change 0 ≤ g j / g i
    rw [e]
    exact div_nonneg (hc₀ j) hi.le

/-- Correctness and exact `n`-query bound for `recoverWitness` over any linearly ordered field. -/
theorem recoverWitness_spec (denote : R → Submodule K (Fin n → K)) (decide : R → Bool)
    (complement : R → R) (restrict : R → Finset (Fin n) → R) (generator : R → Fin n → K)
    (original : R) (i : Fin n)
    (dual : denote (complement original) = dotOrthogonal (denote original))
    (cut : Restricts denote restrict)
    (oracle : ∀ r, decide r = true ↔ ∃ x ∈ denote r, 0 ≤ x ∧ 0 < x i)
    (basis : ∀ r, Module.finrank K (denote r) = 1 → (∃ x ∈ denote r, 0 ≤ x ∧ 0 < x i) →
      generator r ∈ denote r ∧ generator r ≠ 0) :
    let result := recoverWitness decide complement restrict generator original i
    let side := if result.primal then original else complement original
    result.queries.length = n ∧ result.primal = decide original ∧
    Module.finrank K (denote (restrict side result.allowed)) = 1 ∧ result.point ∈ denote side ∧
    0 ≤ result.point ∧ result.point i = 1 ∧
    (∀ j, j ∉ result.allowed → result.point j = 0) := by
  let side := if decide original then original else complement original
  let ask := fun s => decide (restrict side s)
  let out := deleteCoordinates ask ((List.finRange n).erase i) Finset.univ
  have win : ∃ x ∈ denote side, 0 ≤ x ∧ 0 < x i := by
    cases h : decide original with
    | true => simpa only [side, h, ite_true] using (oracle original).mp h
    | false =>
      have no : ¬ ∃ x ∈ denote original, 0 ≤ x ∧ 0 < x i := by
        intro h'
        rw [(oracle original).mpr h'] at h
        contradiction
      have win' : ∃ x ∈ dotOrthogonal (denote original), 0 ≤ x ∧ 0 < x i := by
        by_contra h'
        exact no ((subspace_coordinate_alternative _ _).mpr h')
      simpa only [side, h, Bool.false_eq_true, ite_false, dual] using win'
  have hinit : Finset.univ ∈ witnessSupports (denote side) i := by
    obtain ⟨x, hx, hn, hp⟩ := win
    exact ⟨x, hx, hn, hp, fun j hj => (hj (Finset.mem_univ j)).elim⟩
  have hdec s : ask s = true ↔ s ∈ witnessSupports (denote side) i := by
    rw [show ask s = decide (restrict side s) from rfl, oracle]
    constructor
    · rintro ⟨x, h, nn, pos⟩
      exact ⟨x, ((cut side s x).mp h).1, nn, pos, ((cut side s x).mp h).2⟩
    · rintro ⟨x, h, nn, pos, supp⟩
      exact ⟨x, (cut side s x).mpr ⟨h, supp⟩, nn, pos⟩
  obtain ⟨hlen, c, hc, hn, hp, hs, hline⟩ := witness_line_in_pred_queries (denote side) i ask
    hdec hinit
  have hzero (j : Fin n) : c j = 0 ↔ j ∉ out.1 := by simpa [out] using (not_congr (hs j))
  have hid : denote (restrict side out.1) = supportSlice (denote side) c := by
    ext x
    rw [cut]
    change _ ↔ x ∈ denote side ∧ ∀ j, c j = 0 → x j = 0
    simp only [hzero]
  have hdim : Module.finrank K (denote (restrict side out.1)) = 1 := hid ▸ hline
  have hcs : c ∈ denote (restrict side out.1) := (cut _ _ _).mpr ⟨hc, fun j h => (hzero j).mpr h⟩
  obtain ⟨hg, hg₀⟩ := basis _ hdim ⟨c, hcs, hn, hp⟩
  obtain ⟨_, normalized, hnn, hi⟩ := normalizeGenerator i hdim hg hg₀ hcs hn hp
  have endPoint := (cut side out.1 _).mp normalized
  change (original :: out.2.map (restrict side)).length = n ∧ _
  refine ⟨by simpa [out] using hlen, rfl, hdim, endPoint.1, hnn, hi, endPoint.2⟩

/-- Aggregate service-call bound across a list of subspace queries when each query uses at most
`(restarts + 1) * h` lower-level calls. -/
theorem serviceCalls_le {α : Type*} (calls : α → ℕ) (qs : List α) (restarts h : ℕ)
    (each : ∀ q ∈ qs, calls q ≤ (restarts + 1) * h) :
    (qs.map calls).sum ≤ qs.length * ((restarts + 1) * h) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simpa [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      Nat.add_le_add (each q (by simp)) (ih fun x hx => each x (by simp [hx]))

end WitnessRecovery

section PresentationLP

/-- Explicit matrix presentation of a subspace of `K ^ n` as
`{output *ᵥ z | equations *ᵥ z = 0}`. -/
structure Presentation (K : Type*) (n : ℕ) where
  /-- Number of internal variables `z`. -/
  nVars : ℕ
  /-- Number of homogeneous linear equations on `z`. -/
  rows : ℕ
  /-- Homogeneous equation matrix `equations *ᵥ z = 0`. -/
  equations : Matrix (Fin rows) (Fin nVars) K
  /-- Output linear map `z ↦ output *ᵥ z`. -/
  output : Matrix (Fin n) (Fin nVars) K

namespace Presentation

variable {K : Type*} [Field K] {n t : ℕ}

/-- Subspace of `Fin n → K` denoted by a presentation. -/
@[expose] def denote (u : Presentation K n) : Submodule K (Fin n → K) :=
  (LinearMap.ker u.equations.mulVecLin).map u.output.mulVecLin

@[simp, scoped grind =]
theorem mem_denote (u : Presentation K n) (x : Fin n → K) :
    x ∈ u.denote ↔ ∃ z, u.equations *ᵥ z = 0 ∧ u.output *ᵥ z = x := Iff.rfl

/-- Restrict `u` to vectors vanishing outside `s` by appending zero rows on `s` and the
corresponding rows of `u.output` outside `s`. -/
@[expose] def restrict (u : Presentation K n) (s : Finset (Fin n)) : Presentation K n :=
  { u with
    rows := u.rows + n
    equations := Fin.append (fun r j => u.equations r j)
      (fun j => if j ∈ s then 0 else u.output j) }

/-- Characterization of the kernel of `(u.restrict s).equations`. -/
theorem restrict_equations (u : Presentation K n) (s : Finset (Fin n)) (z : Fin u.nVars → K) :
    (u.restrict s).equations *ᵥ z = 0 ↔
      u.equations *ᵥ z = 0 ∧ ∀ j, j ∉ s → (u.output *ᵥ z) j = 0 := by
  have left (k : Fin u.rows) :
      ((u.restrict s).equations *ᵥ z) (Fin.castAdd n k) = (u.equations *ᵥ z) k := by
    change Fin.append (fun r j => u.equations r j)
      (fun j => if j ∈ s then 0 else u.output j) (Fin.castAdd n k) ⬝ᵥ z = u.equations k ⬝ᵥ z
    rw [Fin.append_left]
  have right (k : Fin n) : ((u.restrict s).equations *ᵥ z) (Fin.natAdd u.rows k) =
      if k ∈ s then (0 : K) else (u.output *ᵥ z) k := by
    change Fin.append (fun r j => u.equations r j)
      (fun j => if j ∈ s then 0 else u.output j) (Fin.natAdd u.rows k) ⬝ᵥ z = _
    rw [Fin.append_right]
    by_cases hk : k ∈ s
    · simp [hk]
    · simp [hk, Matrix.mulVec]
  constructor
  · intro h
    refine ⟨funext fun k => (left k).symm.trans (congrFun h _), fun j hj => ?_⟩
    have h' := congrFun h (Fin.natAdd u.rows j)
    rw [right j, ite_eq_right hj] at h'
    exact h'
  · rintro ⟨h, zout⟩
    funext r
    refine Fin.addCases (fun k => (left k).trans (congrFun h _)) (fun k => ?_) r
    change ((u.restrict s).equations *ᵥ z) (Fin.natAdd u.rows k) = 0
    rw [right]
    split_ifs with hk
    · rfl
    · exact zout k hk

/-- `Presentation.restrict` faithfully implements coordinate support restriction. -/
theorem restrict_spec :
    Restricts (denote (K := K) (n := n)) restrict := by
  intro u s x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hs⟩ := (restrict_equations u s z).mp hz
    exact ⟨⟨z, h, rfl⟩, hs⟩
  · rintro ⟨⟨z, h, rfl⟩, hz⟩
    exact ⟨z, (restrict_equations u s z).mpr ⟨h, hz⟩, rfl⟩

/-- Augmented system enforcing `(u.output *ᵥ z) i = 1` and `u.equations *ᵥ z = 0`. -/
@[expose] def anchorMatrix (u : Presentation K n) (i : Fin n) :
    Matrix (Fin (u.rows + 1)) (Fin u.nVars) K :=
  Fin.cons (u.output i) u.equations

/-- Right-hand side `(1, 0, …, 0)` for the anchored line equation. -/
@[expose] def anchorRhs (r : ℕ) : Fin (r + 1) → K := Fin.cons 1 0

/-- Equivalence between `anchorMatrix *ᵥ z = anchorRhs` and normalized membership in `u.denote`. -/
theorem anchor_equations (u : Presentation K n) (i : Fin n) (z : Fin u.nVars → K) :
    u.anchorMatrix i *ᵥ z = anchorRhs u.rows ↔
      (u.output *ᵥ z) i = 1 ∧ u.equations *ᵥ z = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, funext fun j => congrFun h j.succ⟩
  · rintro ⟨hi, h⟩
    exact funext fun j => Fin.cases hi (fun k => congrFun h k) j

/-- Presentation of the column space `range B.mulVecLin`. -/
@[expose] def fromColumns (B : Matrix (Fin n) (Fin t) K) : Presentation K n :=
  ⟨t, 0, 0, B⟩

/-- Presentation of the kernel `ker B.mulVecLin`. -/
@[expose] def fromKernel {r : ℕ} (B : Matrix (Fin r) (Fin n) K) : Presentation K n :=
  ⟨n, r, B, 1⟩

@[simp, scoped grind =]
theorem denote_columns (B : Matrix (Fin n) (Fin t) K) :
    (fromColumns B).denote = LinearMap.range B.mulVecLin := by
  ext x
  change (∃ z : Fin t → K, (0 : Matrix (Fin 0) (Fin t) K) *ᵥ z = 0 ∧ B *ᵥ z = x) ↔ _
  simp only [Matrix.zero_mulVec, true_and]
  rfl

@[simp, scoped grind =]
theorem denote_kernel {r : ℕ} (B : Matrix (Fin r) (Fin n) K) :
    (fromKernel B).denote = LinearMap.ker B.mulVecLin := by
  ext x
  change (∃ z, B *ᵥ z = 0 ∧ (1 : Matrix (Fin n) (Fin n) K) *ᵥ z = x) ↔ B *ᵥ x = 0
  simp

/-- The transpose kernel presents the `dotOrthogonal` complement of the column space of `B`. -/
theorem transpose_kernel (B : Matrix (Fin n) (Fin t) K) :
    (fromKernel Bᵀ).denote = dotOrthogonal (fromColumns B).denote := by
  rw [denote_kernel, denote_columns]
  ext x
  change Bᵀ *ᵥ x = 0 ↔ ∀ y ∈ LinearMap.range B.mulVecLin, x ⬝ᵥ y = 0
  constructor
  · rintro h _ ⟨z, rfl⟩
    change x ⬝ᵥ (B *ᵥ z) = 0
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, zero_dotProduct]
  · intro h
    apply dotProduct_eq_zero
    intro z
    have hz := h (B *ᵥ z) ⟨z, rfl⟩
    rwa [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hz

/-- Compute a line generator with `i`-th coordinate `1` via `Elimination.solve`. -/
@[expose] def generator [LinearOrder K]
    (i : Fin n) (u : Presentation K n) : Fin n → K :=
  match Elimination.solve (u.anchorMatrix i) (anchorRhs u.rows) with
  | none => 0
  | some z => Elimination.tabulateVec (u.output *ᵥ z)

/-- Whenever `u.denote` contains a vector nonzero at `i`, `generator i u` lies in
`u.denote` with `i`-th coordinate equal to `1`. -/
theorem generator_spec [LinearOrder K] [IsStrictOrderedRing K] (u : Presentation K n) (i : Fin n)
    (h : ∃ x ∈ u.denote, x i ≠ 0) :
    generator i u ∈ u.denote ∧ generator i u i = 1 := by
  obtain ⟨x, ⟨z, hz, hx⟩, hi⟩ := h
  change u.equations *ᵥ z = 0 at hz
  change u.output *ᵥ z = x at hx
  have hex : ∃ y, u.anchorMatrix i *ᵥ y = anchorRhs u.rows := by
    refine ⟨(x i)⁻¹ • z, (anchor_equations u i _).mpr ⟨?_, ?_⟩⟩
    · simp [Matrix.mulVec_smul, hx, hi]
    · simp [Matrix.mulVec_smul, hz]
  obtain ⟨y, hy⟩ := Elimination.solve_complete _ _ hex
  obtain ⟨hanchor, hker⟩ := (anchor_equations u i y).mp (Elimination.solve_sound _ _ _ hy)
  simpa only [generator, hy, Elimination.tabulateVec_eq] using
    And.intro ((mem_denote u _).mpr ⟨y, hker, rfl⟩) hanchor

end Presentation

open Presentation

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n t m d : ℕ}

/-- Concrete witness recovery for the column space of `B` and its `dotOrthogonal` complement
`ker Bᵀ`, using a marked-coordinate subspace decision oracle. -/
@[expose] def recoverColumns (decide : Presentation K n → Bool) (B : Matrix (Fin n) (Fin t) K)
    (i : Fin n) : WitnessResult K (Presentation K n) n :=
  recoverWitness decide (fun _ => fromKernel Bᵀ) restrict (generator i) (fromColumns B) i

/-- `recoverColumns` makes exactly `n` subspace queries and returns a normalized nonnegative
witness on a 1-dimensional restricted support. -/
theorem recoverColumns_spec (decide : Presentation K n → Bool) (B : Matrix (Fin n) (Fin t) K)
    (i : Fin n) (oracle : ∀ r, decide r = true ↔ ∃ x ∈ r.denote, 0 ≤ x ∧ 0 < x i) :
    let r := recoverColumns decide B i
    let side := if r.primal then fromColumns B else fromKernel Bᵀ
    r.queries.length = n ∧ r.primal = decide (fromColumns B) ∧
    Module.finrank K (side.restrict r.allowed).denote = 1 ∧ r.point ∈ side.denote ∧
    0 ≤ r.point ∧ r.point i = 1 ∧ (∀ j, j ∉ r.allowed → r.point j = 0) := by
  apply recoverWitness_spec (denote := denote) (dual := transpose_kernel B) (cut := restrict_spec)
    (oracle := oracle)
  intro u _ h
  obtain ⟨x, hx, _, hi⟩ := h
  obtain ⟨hg, hi'⟩ := generator_spec u i ⟨x, hx, hi.ne'⟩
  refine ⟨hg, fun zero => one_ne_zero (α := K) ?_⟩
  rw [← hi', zero]
  rfl

/-- Explicit column matrix whose range equals `range (slackMap A b)`. -/
@[expose] def slackColumns (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    Matrix (Fin (m + 1)) (Fin (d + 1)) K :=
  Fin.cons (Fin.cons 1 (fun _ => 0)) (fun i => Fin.cons (b i) (fun j => -A i j))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Action of `slackColumns A b` agrees with `slackMap A b`. -/
theorem slackColumns_mulVec (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (z : Fin (d + 1) → K) :
    slackColumns A b *ᵥ z = slackMap A b (z 0, Fin.tail z) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (Fin.cons 1 (fun _ : Fin d => (0 : K)) ⬝ᵥ z) = z 0
    simp [dotProduct, Fin.sum_univ_succ]
  · change (Fin.cons (b j) (fun a => -A j a) ⬝ᵥ z) = z 0 * b j - A j ⬝ᵥ Fin.tail z
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, neg_mul,
      Finset.sum_neg_distrib, Fin.tail]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The column space of `slackColumns A b` equals `range (slackMap A b)`. -/
theorem slackColumns_range (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    LinearMap.range (slackColumns A b).mulVecLin = LinearMap.range (slackMap A b) := by
  ext w
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z 0, Fin.tail z), (slackColumns_mulVec A b z).symm⟩
  · rintro ⟨⟨β, u⟩, rfl⟩
    refine ⟨Fin.cons β u, ?_⟩
    change slackColumns A b *ᵥ Fin.cons β u = _
    simp [slackColumns_mulVec]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A 1-dimensional subspace contains at most one vector with `i`-th coordinate equal to `1`. -/
theorem marked_line_unique (W : Submodule K (Fin n → K)) (i : Fin n)
    (h : Module.finrank K W = 1) {x y : Fin n → K} (hx : x ∈ W) (hy : y ∈ W)
    (hxi : x i = 1) (hyi : y i = 1) : x = y := by
  have hx₀ : x ≠ 0 := fun e => one_ne_zero (α := K) (by rw [← hxi, e]; rfl)
  have line := eq_span_singleton_of_mem_of_finrank_eq_one h hx hx₀
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (line ▸ hy)
  have hi : a * x i = y i := congrFun ha i
  have ha₁ : a = 1 := by simpa [hxi, hyi] using hi
  simpa [ha₁] using ha

/-- Primal slack-space presentation for `A *ᵥ x ≤ b`. -/
@[expose] def primalPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    Presentation K (m + 1) :=
  fromColumns (slackColumns A b)

/-- Dual Farkas-space presentation for `A *ᵥ x ≤ b`. -/
@[expose] def dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    Presentation K (m + 1) :=
  fromKernel (slackColumns A b)ᵀ

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Characterization of vectors in `(dualPresentation A b).denote`. -/
theorem mem_dualPresentation (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (w : Fin (m + 1) → K) :
    w ∈ (dualPresentation A b).denote ↔ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -w 0 := by
  rw [dualPresentation, transpose_kernel, denote_columns, slackColumns_range]
  simpa using slack_orthogonal_iff A b (w 0) (Fin.tail w)

/-- Recover a primal feasible solution `x` from a normalized nonnegative slack vector `w`. -/
theorem decodePrimal (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m + 1) → K)
    (hw : w ∈ (primalPresentation A b).denote) (hn : 0 ≤ w) (hi : w 0 = 1) :
    ∃ x, Elimination.solve A (b - Fin.tail w) = some x ∧ A *ᵥ x ≤ b := by
  rw [primalPresentation, denote_columns, slackColumns_range] at hw
  obtain ⟨⟨β, u⟩, hu⟩ := hw
  have hβ : β = 1 := (congrFun hu 0).trans hi
  have hAu : A *ᵥ u = b - Fin.tail w := by
    funext j
    have he := congrFun hu j.succ
    change β * b j - (A *ᵥ u) j = w j.succ at he
    change (A *ᵥ u) j = b j - w j.succ
    rw [hβ, one_mul] at he
    linarith only [he]
  obtain ⟨x, hx⟩ := Elimination.solve_complete _ _ ⟨u, hAu⟩
  refine ⟨x, hx, ?_⟩
  rw [Elimination.solve_sound _ _ _ hx]
  exact fun j => sub_le_self _ (hn j.succ)

/-- Uniqueness on the recovered dual line forces any normalized sub-supported Farkas certificate
to coincide with `Fin.tail w`, thereby establishing sparsity of the returned vector itself. -/
theorem sameNormalizedMultiplier (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (w : Fin (m + 1) → K) (S : Finset (Fin (m + 1)))
    (hw : w ∈ (dualPresentation A b).denote) (hi : w 0 = 1) (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1)
    (z : Fin m → K) (hAz : Aᵀ *ᵥ z = 0) (hbz : b ⬝ᵥ z = -1)
    (hs : Function.support z ⊆ Function.support (Fin.tail w)) : Fin.tail w = z := by
  let z' : Fin (m + 1) → K := Fin.cons 1 z
  have hwS := (restrict_spec (dualPresentation A b) S w).mpr ⟨hw, hz⟩
  have hz'S : z' ∈ ((dualPresentation A b).restrict S).denote := by
    apply (restrict_spec _ _ _).mpr
    constructor
    · exact (mem_dualPresentation A b z').mpr (by simpa [z'] using And.intro hAz hbz)
    · intro j
      refine Fin.cases ?_ (fun k hk => ?_) j
      · intro h0
        exact False.elim (one_ne_zero (α := K) (hi.symm.trans (hz 0 h0)))
      · change z k = 0
        by_contra hnon
        exact hs hnon (hz k.succ hk)
  have him : w = z' := marked_line_unique _ 0 hrank hwS hz'S hi rfl
  rw [him]
  funext j
  rfl

/-- Decode a recovered dual line generator into a normalized sparse Farkas certificate with
support cardinality at most `A.rank + 1`. -/
theorem decodeDual (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (w : Fin (m + 1) → K)
    (S : Finset (Fin (m + 1))) (hw : w ∈ (dualPresentation A b).denote) (hn : 0 ≤ w)
    (hi : w 0 = 1) (hz : ∀ j, j ∉ S → w j = 0)
    (hrank : Module.finrank K ((dualPresentation A b).restrict S).denote = 1) :
    0 ≤ Fin.tail w ∧ Aᵀ *ᵥ Fin.tail w = 0 ∧ b ⬝ᵥ Fin.tail w = -1 ∧
      (Finset.univ.filter fun j => Fin.tail w j ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨hA, hb⟩ := (mem_dualPresentation A b w).mp hw
  rw [hi] at hb
  have hy : 0 ≤ Fin.tail w := fun j => hn j.succ
  refine ⟨hy, hA, hb, ?_⟩
  obtain ⟨z, _, hAz, hbz, hcard, hs⟩ := sparse_certificate_supported A b (Fin.tail w) hy hA
    (hb.trans_lt neg_one_lt_zero)
  have ht := sameNormalizedMultiplier A b w S hw hi hz hrank z hAz hbz hs
  simpa [ht] using hcard

/-- Result of oracle-based LP feasibility recovery: either a primal point or a Farkas vector,
paired with the transcript of subspace presentations queried. -/
structure LPResult (K : Type*) (m d : ℕ) where
  /-- Returned primal feasible point (`inl x`) or sparse Farkas certificate (`inr y`). -/
  value : Option (Sum (Fin d → K) (Fin m → K))
  /-- Subspace presentations queried during witness recovery. -/
  queries : List (Presentation K (m + 1))

/-- Solve LP feasibility `A *ᵥ x ≤ b` using a marked-coordinate subspace decision oracle and
exact linear elimination. -/
@[expose] def solveLP (decide : Presentation K (m + 1) → Bool)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) : LPResult K m d :=
  let r := recoverColumns decide (slackColumns A b) 0
  let value := if r.primal then (Elimination.solve A (b - Fin.tail r.point)).map Sum.inl
    else some (.inr (Fin.tail r.point))
  ⟨value, r.queries⟩

/-- **Exact `(m + 1)`-query LP witness recovery** ([OpenAI2026StronglyPolynomialLP], Section 2.3):
given a marked-subspace decision oracle, `solveLP` makes exactly `m + 1` subspace queries and
returns either a primal feasible point `A *ᵥ x ≤ b` or a normalized sparse Farkas certificate
`0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y = -1`, `|supp y| ≤ A.rank + 1`. -/
theorem solveLP_spec (decide : Presentation K (m + 1) → Bool)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (oracle : ∀ u, decide u = true ↔ ∃ x ∈ u.denote, 0 ≤ x ∧ 0 < x 0) :
    let r := solveLP decide A b
    r.queries.length = m + 1 ∧
    ((∃ x, r.value = some (.inl x) ∧ A *ᵥ x ≤ b) ∨
      ∃ y, r.value = some (.inr y) ∧ 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
        (Finset.univ.filter fun j => y j ≠ 0).card ≤ A.rank + 1) := by
  let r := recoverColumns decide (slackColumns A b) 0
  obtain ⟨hlen, _, hdim, hm, hn, hi, hz⟩ := recoverColumns_spec decide (slackColumns A b) 0 oracle
  change r.point ∈ (if r.primal then primalPresentation A b else dualPresentation A b).denote at hm
  change Module.finrank K
    ((if r.primal then primalPresentation A b else dualPresentation A b).restrict r.allowed).denote
      = 1 at hdim
  have hvalue : (solveLP decide A b).value = if r.primal then
      (Elimination.solve A (b - Fin.tail r.point)).map Sum.inl
      else some (Sum.inr (Fin.tail r.point)) := rfl
  refine ⟨hlen, ?_⟩
  cases hp : r.primal with
  | true =>
    left
    have hw : r.point ∈ (primalPresentation A b).denote := by simpa only [hp, ite_true] using hm
    obtain ⟨x, hx, ok⟩ := decodePrimal A b r.point hw hn hi
    exact ⟨x, by rw [hvalue]; simp [hp, hx], ok⟩
  | false =>
    right
    have hw : r.point ∈ (dualPresentation A b).denote := by
      simpa only [hp, Bool.false_eq_true, ite_false] using hm
    have hd : Module.finrank K ((dualPresentation A b).restrict r.allowed).denote = 1 := by
      have sideEq : (if r.primal then primalPresentation A b else dualPresentation A b) =
          dualPresentation A b := by simp [hp]
      exact (congrArg (fun side : Presentation K (m + 1) =>
        Module.finrank K (side.restrict r.allowed).denote) sideEq).symm.trans hdim
    exact ⟨Fin.tail r.point, by rw [hvalue]; simp [hp],
      decodeDual A b r.point r.allowed hw hn hi hz hd⟩

omit [IsStrictOrderedRing K] in
/-- Total service-call bound across the `m + 1` subspace queries issued by `solveLP`. -/
theorem solveLP_service_bound (decide : Presentation K (m + 1) → Bool)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (calls : Presentation K (m + 1) → ℕ) (restarts h : ℕ)
    (bounded : ∀ u ∈ (solveLP decide A b).queries, calls u ≤ (restarts + 1) * h) :
    ((solveLP decide A b).queries.map calls).sum ≤ (m + 1) * ((restarts + 1) * h) := by
  have hlen : (solveLP decide A b).queries.length = m + 1 := by
    simp only [solveLP, recoverColumns, recoverWitness, List.length_cons, List.length_map,
      deleteCoordinates_queries_length]
    simpa only [List.length_finRange] using
      List.length_erase_add_one (List.mem_finRange (0 : Fin (m + 1)))
  have hs := serviceCalls_le calls (solveLP decide A b).queries restarts h bounded
  simpa only [hlen] using hs

end PresentationLP

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
