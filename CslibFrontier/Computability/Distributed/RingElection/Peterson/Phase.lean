/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Defs
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Fin.OfNat
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Active Sub-Ring Geometry and Logarithmic Phase Halving

Active sub-ring navigation (`backLen`, `prevActive`, `nextActive`), two-hop peak survival
(`twoHopSurvivors`), per-phase halving (`twoHopSurvivors_card_halving`,
`twoHopAllActive_phase_halving`), and the logarithmic phase bound (`twoHopAllActive_phases_le_log`)
for all-initially-active basic two-hop unidirectional ring election (steps towards
[Peterson][Peterson1982]).

## Main definitions

* `Cslib.Distributed.RingElection.backLen`, `prevActive`, `nextActive`, `twoHopSurvivors`,
  `TwoHopPhaseState`, `twoHopAllActivePhase`, `twoHopAllActivePhases`: active-subring geometry
  and all-active phase evolution.

## Main results

* `Cslib.Distributed.RingElection.twoHopSurvivors_card_halving`,
  `Cslib.Distributed.RingElection.twoHopAllActive_phase_halving`: per-phase halving steps
  `2 * active_{k + 1} ≤ active_k` whenever `2 ≤ active_k`.
* `Cslib.Distributed.RingElection.twoHopAllActive_phases_le_log`: phase-bound step
  `twoHopAllActivePhases uid ≤ Nat.log 2 n` and convergence to a single active processor.

## References

* [G. L. Peterson, *An $O(n \log n)$ Unidirectional Algorithm for the Circular Extrema
  Problem*][Peterson1982]
-/

public section

namespace Cslib.Distributed.RingElection

/-! ### Active sub-ring geometry and per-phase halving -/

/-- Counter-clockwise hop distance `d ∈ {1, …, n}` from `q` to the previous element of `A`,
computed via `arcLen` on the negated set `A.image (fun x => -x)`. -/
@[expose] def backLen {n : ℕ} [NeZero n] (A : Finset (Fin n)) (q : Fin n) : ℕ :=
  arcLen (A.image fun x => -x) (-q)

/-- Immediate counter-clockwise active predecessor of `q` in `A`. -/
@[expose] def prevActive {n : ℕ} [NeZero n] (A : Finset (Fin n)) (q : Fin n) : Fin n :=
  q - Fin.ofNat n (backLen A q)

/-- Immediate clockwise active successor of `p` in `A`. -/
@[expose] def nextActive {n : ℕ} [NeZero n] (A : Finset (Fin n)) (p : Fin n) : Fin n :=
  p + Fin.ofNat n (arcLen A p)

private theorem mem_neg_image_iff {n : ℕ} (A : Finset (Fin n)) (x : Fin n) :
    -x ∈ A.image (fun y : Fin n => -y) ↔ x ∈ A := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, hneg⟩ => neg_injective hneg ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem neg_image_neg {n : ℕ} (A : Finset (Fin n)) :
    (A.image fun y : Fin n => -y).image (fun y : Fin n => -y) = A := by
  ext x
  simpa only [neg_neg] using mem_neg_image_iff (A.image fun y : Fin n => -y) (-x) |>.trans
    (mem_neg_image_iff A x)

private theorem prevActive_eq_neg_nextActive {n : ℕ} [NeZero n] (A : Finset (Fin n)) (q : Fin n) :
    prevActive A q = -nextActive (A.image fun x => -x) (-q) := by
  simp only [prevActive, nextActive, backLen]
  abel

/-- The clockwise active successor of any node lies in `A` whenever `A` is nonempty. -/
theorem nextActive_mem {n : ℕ} [NeZero n] {A : Finset (Fin n)} (hA : A.Nonempty) (p : Fin n) :
    nextActive A p ∈ A := by
  obtain ⟨a, ha⟩ := hA
  rcases eq_or_ne a p with rfl | hap
  · exact (arcLen_bounds_and_mem ha).2.2.1
  · let d := (a - p).val
    have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 =>
      hap (sub_eq_zero.mp (Fin.ext h0))
    have hd_mem : p + Fin.ofNat n d ∈ A := by
      rwa [Fin.ofNat_val_eq_self (a - p), add_sub_cancel]
    dsimp only [nextActive, arcLen]
    cases hfind : (List.range n).find? (fun k => decide (p + Fin.ofNat n (k + 1) ∈ A)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind (d - 1) (List.mem_range.mpr (by omega))
      rw [show d - 1 + 1 = d by omega, decide_eq_true_eq] at hfalse
      exact absurd hd_mem hfalse
    | some k =>
      have h := List.find?_some hfind
      exact of_decide_eq_true h

/-- The counter-clockwise active predecessor of any node lies in `A` whenever `A` is nonempty. -/
theorem prevActive_mem {n : ℕ} [NeZero n] {A : Finset (Fin n)} (hA : A.Nonempty) (q : Fin n) :
    prevActive A q ∈ A := by
  rw [← mem_neg_image_iff, prevActive_eq_neg_nextActive, neg_neg]
  exact nextActive_mem (hA.image _) (-q)

private theorem backLen_nextActive_eq {n : ℕ} [NeZero n] {A : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ A) :
    backLen A (nextActive A p) = arcLen A p := by
  obtain ⟨hd1, _, hqA, hmin⟩ := arcLen_bounds_and_mem hp
  have hnq : -nextActive A p ∈ A.image (fun y : Fin n => -y) := (mem_neg_image_iff A _).mpr hqA
  refine arcLen_eq_of_isFirst hnq hd1 ?_ fun k hk1 hk2 => ?_
  · rwa [nextActive, neg_add_rev, add_right_comm, neg_add_cancel, zero_add, mem_neg_image_iff]
  · have hcast : Fin.ofNat n (arcLen A p) = Fin.ofNat n (arcLen A p - k) + Fin.ofNat n k := by
      rw [Cslib.ForMathlib.Fin.ofNat_add_ofNat, Nat.sub_add_cancel hk2.le]
    have heq : -nextActive A p + Fin.ofNat n k = -(p + Fin.ofNat n (arcLen A p - k)) := by
      rw [nextActive, hcast]
      abel
    rw [heq, mem_neg_image_iff]
    exact hmin (arcLen A p - k) (by omega) (by omega)

private theorem prevActive_nextActive {n : ℕ} [NeZero n] {A : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ A) :
    prevActive A (nextActive A p) = p := by
  rw [prevActive, backLen_nextActive_eq hp, nextActive, add_sub_cancel_right]

private theorem arcLen_prevActive_eq {n : ℕ} [NeZero n] {A : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ A) :
    arcLen A (prevActive A q) = backLen A q := by
  have h := backLen_nextActive_eq ((mem_neg_image_iff A q).mpr hq)
  rwa [backLen, neg_image_neg, ← prevActive_eq_neg_nextActive] at h

/-- Stepping clockwise from `prevActive A q` returns to `q` for every `q ∈ A`. -/
theorem nextActive_prevActive {n : ℕ} [NeZero n] {A : Finset (Fin n)} {q : Fin n}
    (hq : q ∈ A) :
    nextActive A (prevActive A q) = q := by
  rw [nextActive, arcLen_prevActive_eq hq, prevActive, sub_add_cancel]

private theorem prevActive_injOn {n : ℕ} [NeZero n] (A : Finset (Fin n)) :
    Set.InjOn (prevActive A) A := fun _ hr₁ _ hr₂ heq => by
  simpa only [nextActive_prevActive hr₁, nextActive_prevActive hr₂] using
    congrArg (nextActive A) heq

/-- When at least two nodes are active (`2 ≤ A.card`), no node is its own active predecessor. -/
theorem prevActive_ne_self_of_two_le_card {n : ℕ} [NeZero n] {A : Finset (Fin n)}
    (hcard : 2 ≤ A.card) (q : Fin n) :
    prevActive A q ≠ q := by
  obtain ⟨x, hxA, hxq⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) q
  let d := (q - x).val
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h0 =>
    hxq (sub_eq_zero.mp (Fin.ext h0)).symm
  have hd_mem : -q + Fin.ofNat n d ∈ A.image (fun y : Fin n => -y) := by
    have hEq : -q + Fin.ofNat n d = -x := by
      rw [Fin.ofNat_val_eq_self (q - x)]
      abel
    rw [hEq]
    exact (mem_neg_image_iff A x).mpr hxA
  have hbl : 1 ≤ backLen A q ∧ backLen A q < n := by
    dsimp only [backLen, arcLen]
    cases hfind : (List.range n).find?
        (fun k => decide (-q + Fin.ofNat n (k + 1) ∈ A.image fun y : Fin n => -y)) with
    | none =>
      have hfalse := List.find?_eq_none.mp hfind (d - 1) (List.mem_range.mpr (by omega))
      rw [show d - 1 + 1 = d by omega, decide_eq_true_eq] at hfalse
      exact absurd hd_mem hfalse
    | some k =>
      dsimp only
      refine ⟨Nat.succ_pos k, ?_⟩
      by_contra hge
      obtain ⟨_, i, hi, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hfind
      have hik : i = k := by simpa using hget
      have hfalse := hprev (d - 1) (by omega)
      simp only [List.getElem_range, show d - 1 + 1 = d by omega, Bool.not_eq_true',
        decide_eq_false_iff_not] at hfalse
      exact hfalse hd_mem
  intro heq
  have hEq : backLen A q = n :=
    (Cslib.ForMathlib.Fin.ofNat_eq_zero_iff_of_pos_le hbl.1 hbl.2.le).mp (sub_eq_self.mp heq)
  omega

/-- Surviving active nodes after a two-hop comparison phase on active set `A` with temporary
identifier assignment `tidMap`: nodes `r ∈ A` whose predecessor `q = prevActive A r` is a strict
local peak (`tidMap (prevActive A q) < tidMap q ∧ tidMap r < tidMap q`). -/
@[expose] def twoHopSurvivors {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (A : Finset (Fin n)) (tidMap : Fin n → U) : Finset (Fin n) :=
  A.filter fun r =>
    tidMap (prevActive A (prevActive A r)) < tidMap (prevActive A r) ∧
      tidMap r < tidMap (prevActive A r)

/-- A combinatorial active-subring halving step for two-hop peak comparison (a step towards
[Peterson][Peterson1982], not the cited endpoint): adjacent active nodes cannot both be strict
peaks, so `r` and `prevActive A r` for `r ∈ twoHopSurvivors A tidMap` form disjoint subsets of `A`,
giving `2 * (twoHopSurvivors A tidMap).card ≤ A.card`. -/
theorem twoHopSurvivors_card_halving {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (A : Finset (Fin n)) (tidMap : Fin n → U) :
    2 * (twoHopSurvivors A tidMap).card ≤ A.card := by
  let S := twoHopSurvivors A tidMap
  let P := S.image (prevActive A)
  have hSP_sub : S ∪ P ⊆ A := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.image_subset_iff.mpr fun r hr => prevActive_mem ⟨r, (Finset.mem_filter.mp hr).1⟩ r)
  have hSP_disj : Disjoint S P := by
    refine Finset.disjoint_left.mpr fun r₁ hr₁ hr₂ => ?_
    rcases Finset.mem_image.mp hr₂ with ⟨r₂, hr₂S, hprev_eq⟩
    have h1 := (Finset.mem_filter.mp hr₁).2
    have h2 := (Finset.mem_filter.mp hr₂S).2
    rw [hprev_eq] at h2
    exact lt_asymm h1.2 h2.1
  have hP_card : P.card = S.card :=
    Finset.card_image_of_injOn ((prevActive_injOn A).mono (Finset.filter_subset _ _))
  finset_card

/-- Global maximum preservation and nonemptiness of `twoHopSurvivors A tidMap`: when `2 ≤ A.card`
and `tidMap` is injective on `A`, the node `r* = nextActive A q*` immediately clockwise of the
unique `tidMap`-maximizer `q* ∈ A` survives with new temporary identifier `tidMap q*`, and the
updated temporary identifiers remain injective on `twoHopSurvivors A tidMap`. -/
private theorem twoHopSurvivors_nonempty_and_max {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {A : Finset (Fin n)} (hcard : 2 ≤ A.card) {tidMap : Fin n → U}
    (hinj : Set.InjOn tidMap A) :
    let S := twoHopSurvivors A tidMap
    let tidMap' := fun r => tidMap (prevActive A r)
    S.Nonempty ∧
      Set.InjOn tidMap' S ∧
      ∀ M : U, (∃ q ∈ A, tidMap q = M ∧ ∀ x ∈ A, tidMap x ≤ M) →
        ∃ r ∈ S, tidMap' r = M ∧ ∀ x ∈ S, tidMap' x ≤ M := by
  intro S tidMap'
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  rcases Finset.mem_image.mp (Finset.max'_mem (A.image tidMap) (hne.image tidMap)) with
    ⟨qStar, hqA, hqMax⟩
  have hmax_all : ∀ x ∈ A, tidMap x ≤ tidMap qStar := fun x hx =>
    hqMax ▸ Finset.le_max' _ (tidMap x) (Finset.mem_image_of_mem tidMap hx)
  let rStar := nextActive A qStar
  have hrA : rStar ∈ A := nextActive_mem hne qStar
  have hprev_r : prevActive A rStar = qStar := prevActive_nextActive hqA
  have hp_ne_q : prevActive A qStar ≠ qStar := prevActive_ne_self_of_two_le_card hcard qStar
  have hr_ne_q : rStar ≠ qStar := fun h => hp_ne_q ((congrArg (prevActive A) h.symm).trans hprev_r)
  have hp_lt : tidMap (prevActive A qStar) < tidMap qStar :=
    lt_of_le_of_ne (hmax_all _ (prevActive_mem hne qStar)) fun heq =>
      hp_ne_q (hinj (prevActive_mem hne qStar) hqA heq)
  have hr_lt : tidMap rStar < tidMap qStar :=
    lt_of_le_of_ne (hmax_all _ hrA) fun heq => hr_ne_q (hinj hrA hqA heq)
  have hrS : rStar ∈ S := Finset.mem_filter.mpr ⟨hrA, by rw [hprev_r]; exact ⟨hp_lt, hr_lt⟩⟩
  refine ⟨⟨rStar, hrS⟩,
    (hinj.comp (prevActive_injOn A) fun r _ => prevActive_mem hne r).mono
      (Finset.filter_subset _ _),
    ?_⟩
  rintro M ⟨q, hq_in, rfl, hq_le⟩
  have hq_eq : q = qStar :=
    hinj hq_in hqA (le_antisymm (hmax_all q hq_in) (hq_le qStar hqA))
  subst hq_eq
  exact ⟨rStar, hrS, by dsimp only [tidMap']; rw [hprev_r], fun x _ =>
    hmax_all (prevActive A x) (prevActive_mem hne x)⟩

/-- Combinatorial state of active nodes and their temporary identifiers at phase `k`. -/
structure TwoHopPhaseState (n : ℕ) (U : Type*) where
  /-- Active node set `A_k` at phase `k`. -/
  active : Finset (Fin n)
  /-- Temporary identifier assignment on `Fin n` (meaningful on `active`). -/
  tidMap : Fin n → U

/-- Phase-by-phase combinatorial evolution of the all-initially-active basic two-hop protocol
(stabilizing once `active.card ≤ 1`). -/
@[expose] def twoHopAllActivePhase {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) : ℕ → TwoHopPhaseState n U
  | 0 => ⟨Finset.univ, uid⟩
  | k + 1 =>
    let st := twoHopAllActivePhase uid k
    if 2 ≤ st.active.card then
      ⟨twoHopSurvivors st.active st.tidMap, fun r => st.tidMap (prevActive st.active r)⟩
    else st

/-- Total number of elimination phases (`2 ≤ active.card`) executed by the all-initially-active
basic two-hop protocol on `uid` before `active.card = 1`. -/
@[expose] def twoHopAllActivePhases {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) : ℕ :=
  (List.range n).countP fun k => decide (2 ≤ (twoHopAllActivePhase uid k).active.card)

/-- A per-phase active-count halving step for all-initially-active basic two-hop ring election (a
step towards [Peterson][Peterson1982], not the cited endpoint): whenever
`2 ≤ (twoHopAllActivePhase uid k).active.card`, the next phase has at most half as many active
nodes. -/
theorem twoHopAllActive_phase_halving {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (k : ℕ) (h2 : 2 ≤ (twoHopAllActivePhase uid k).active.card) :
    2 * (twoHopAllActivePhase uid (k + 1)).active.card ≤
      (twoHopAllActivePhase uid k).active.card := by
  simp only [twoHopAllActivePhase, h2, ↓reduceIte]
  exact twoHopSurvivors_card_halving (twoHopAllActivePhase uid k).active
    (twoHopAllActivePhase uid k).tidMap

/-- Phase invariant: for every phase `k`, the active set is nonempty, `tidMap` is injective on it,
and some active node holds the global maximum identifier (`uid j₀` with `∀ j, uid j ≤ uid j₀`). -/
theorem twoHopAllActivePhase_inv {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) (k : ℕ) :
    (twoHopAllActivePhase uid k).active.Nonempty ∧
    Set.InjOn (twoHopAllActivePhase uid k).tidMap (twoHopAllActivePhase uid k).active ∧
    ∃ q ∈ (twoHopAllActivePhase uid k).active,
      (∃ j₀ : Fin n, uid j₀ = (twoHopAllActivePhase uid k).tidMap q) ∧
      ∀ j : Fin n, uid j ≤ (twoHopAllActivePhase uid k).tidMap q := by
  obtain ⟨iStar, -, hiStar_max⟩ := Finset.univ.exists_max_image uid Finset.univ_nonempty
  suffices ∀ k : ℕ,
      let st := twoHopAllActivePhase uid k
      st.active.Nonempty ∧
      Set.InjOn st.tidMap st.active ∧
      ∃ q ∈ st.active, st.tidMap q = uid iStar ∧ ∀ x ∈ st.active, st.tidMap x ≤ uid iStar by
    obtain ⟨hne, hinj, q, hq, hqid, _⟩ := this k
    exact ⟨hne, hinj, q, hq, ⟨iStar, hqid.symm⟩, fun j => hqid ▸ hiStar_max j (Finset.mem_univ j)⟩
  intro k
  induction k with
  | zero =>
    exact ⟨Finset.univ_nonempty, huid.injOn, iStar, Finset.mem_univ iStar, rfl,
      fun x _ => hiStar_max x (Finset.mem_univ x)⟩
  | succ k ih =>
    obtain ⟨hne_k, hinj_k, hmax_k⟩ := ih
    dsimp only [twoHopAllActivePhase]
    by_cases h2 : 2 ≤ (twoHopAllActivePhase uid k).active.card
    · obtain ⟨hne', hinj', hmax'⟩ := twoHopSurvivors_nonempty_and_max h2 hinj_k
      simpa only [h2, ↓reduceIte] using ⟨hne', hinj', hmax' (uid iStar) hmax_k⟩
    · simpa only [h2, ↓reduceIte] using ⟨hne_k, hinj_k, hmax_k⟩

private theorem pow_two_mul_phase_card_le {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) :
    ∀ k : ℕ, (∀ j < k, 2 ≤ (twoHopAllActivePhase uid j).active.card) →
      2 ^ k * (twoHopAllActivePhase uid k).active.card ≤ n := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [pow_zero, one_mul, twoHopAllActivePhase, Finset.card_univ, Fintype.card_fin, le_rfl]
  | succ k ih =>
    intro hall
    have hk2 : 2 ≤ (twoHopAllActivePhase uid k).active.card := hall k (Nat.lt_succ_self k)
    have hhalve := twoHopAllActive_phase_halving uid k hk2
    have hprev := ih fun j hj => hall j (Nat.lt_succ_of_lt hj)
    calc 2 ^ (k + 1) * (twoHopAllActivePhase uid (k + 1)).active.card
        = 2 ^ k * (2 * (twoHopAllActivePhase uid (k + 1)).active.card) := by ring
      _ ≤ 2 ^ k * (twoHopAllActivePhase uid k).active.card := Nat.mul_le_mul_left (2 ^ k) hhalve
      _ ≤ n := hprev

private theorem phase_stable_of_lt_two {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) {k₀ : ℕ} (h1 : ¬ 2 ≤ (twoHopAllActivePhase uid k₀).active.card) :
    ∀ m, k₀ ≤ m → twoHopAllActivePhase uid m = twoHopAllActivePhase uid k₀ := by
  suffices ∀ d, twoHopAllActivePhase uid (k₀ + d) = twoHopAllActivePhase uid k₀ by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact this d
  intro d
  induction d with
  | zero => simp only [add_zero]
  | succ d ih =>
    rw [← add_assoc, twoHopAllActivePhase, ih]
    simp only [h1, ↓reduceIte]

/-- Prefix characterization of the elimination-phase count over `List.range m`. -/
private theorem twoHopAllActivePhases_prefix_spec {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (m : ℕ) :
    let cnt := (List.range m).countP fun k => decide (2 ≤ (twoHopAllActivePhase uid k).active.card)
    cnt ≤ m ∧
      (∀ j < cnt, 2 ≤ (twoHopAllActivePhase uid j).active.card) ∧
      (cnt < m → ¬ 2 ≤ (twoHopAllActivePhase uid cnt).active.card) := by
  induction m with
  | zero =>
    exact ⟨Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ m ih =>
    dsimp only at ih ⊢
    obtain ⟨hKm, hall, hstop⟩ := ih
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    simp only [decide_eq_true_eq]
    by_cases hm2 : 2 ≤ (twoHopAllActivePhase uid m).active.card
    · have hK_eq_m :
          ((List.range m).countP fun k =>
            decide (2 ≤ (twoHopAllActivePhase uid k).active.card)) = m := by
        by_contra hne
        exact hstop (lt_of_le_of_ne hKm hne)
          (phase_stable_of_lt_two uid (hstop (lt_of_le_of_ne hKm hne)) m hKm ▸ hm2)
      simp only [hm2, ↓reduceIte]
      rw [hK_eq_m]
      refine ⟨le_rfl, fun j hj => ?_, fun h => by omega⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
      · exact hm2
      · exact hall j (hK_eq_m.symm ▸ hlt)
    · simp only [hm2, ↓reduceIte, add_zero]
      refine ⟨by omega, hall, fun _ => ?_⟩
      rcases eq_or_lt_of_le hKm with heq | hlt
      · rwa [heq]
      · exact hstop hlt

/-- Every elimination phase `j < twoHopAllActivePhases uid` has at least two active nodes. -/
theorem two_le_active_card_of_lt_twoHopAllActivePhases {n : ℕ} [NeZero n] {U : Type*}
    [LinearOrder U] (uid : Fin n → U) {j : ℕ} (hj : j < twoHopAllActivePhases uid) :
    2 ≤ (twoHopAllActivePhase uid j).active.card :=
  (twoHopAllActivePhases_prefix_spec uid n).2.1 j hj

/-- A logarithmic phase-bound step for all-initially-active basic two-hop ring election (a step
towards [Peterson][Peterson1982], not the cited endpoint): for any injective `uid : Fin n → U`, the
number of elimination phases satisfies `twoHopAllActivePhases uid ≤ Nat.log 2 n`, and at phase
`K = twoHopAllActivePhases uid` (as well as at `Nat.log 2 n`), exactly `1` active processor
remains. -/
theorem twoHopAllActive_phases_le_log {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    twoHopAllActivePhases uid ≤ Nat.log 2 n ∧
      (twoHopAllActivePhase uid (twoHopAllActivePhases uid)).active.card = 1 ∧
      (twoHopAllActivePhase uid (Nat.log 2 n)).active.card = 1 := by
  have hstop_log : ¬ 2 ≤ (twoHopAllActivePhase uid (Nat.log 2 n)).active.card := by
    intro h2_log
    have hall : ∀ j < Nat.log 2 n + 1, 2 ≤ (twoHopAllActivePhase uid j).active.card :=
      fun j hj => by_contra fun hnot2 =>
        hnot2 (phase_stable_of_lt_two uid hnot2 (Nat.log 2 n) (by omega) ▸ h2_log)
    have hpow := pow_two_mul_phase_card_le uid (Nat.log 2 n + 1) hall
    have hcard_pos : 1 ≤ (twoHopAllActivePhase uid (Nat.log 2 n + 1)).active.card :=
      Finset.card_pos.mpr (twoHopAllActivePhase_inv huid (Nat.log 2 n + 1)).1
    have h2pow : 2 ^ (Nat.log 2 n + 1) ≤ n := by
      calc 2 ^ (Nat.log 2 n + 1)
          ≤ 2 ^ (Nat.log 2 n + 1) * (twoHopAllActivePhase uid (Nat.log 2 n + 1)).active.card :=
            Nat.le_mul_of_pos_right _ hcard_pos
        _ ≤ n := hpow
    exact absurd (Nat.le_log_of_pow_le (by omega) h2pow) (by omega)
  have hlog_lt_n : Nat.log 2 n < n :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_log_le_self 2 (NeZero.ne n))
  obtain ⟨_, hallK, hstopK⟩ := twoHopAllActivePhases_prefix_spec uid n
  have hK_le_log : twoHopAllActivePhases uid ≤ Nat.log 2 n :=
    not_lt.mp fun hgt => hstop_log (hallK (Nat.log 2 n) hgt)
  have hnot2_K : ¬ 2 ≤ (twoHopAllActivePhase uid (twoHopAllActivePhases uid)).active.card :=
    hstopK (lt_of_le_of_lt hK_le_log hlog_lt_n)
  have hcard_K : (twoHopAllActivePhase uid (twoHopAllActivePhases uid)).active.card = 1 := by
    have := Finset.card_pos.mpr (twoHopAllActivePhase_inv huid (twoHopAllActivePhases uid)).1
    omega
  exact ⟨hK_le_log, hcard_K,
    (congrArg TwoHopPhaseState.active (phase_stable_of_lt_two uid hnot2_K _ hK_le_log) ▸ hcard_K)⟩

end Cslib.Distributed.RingElection
