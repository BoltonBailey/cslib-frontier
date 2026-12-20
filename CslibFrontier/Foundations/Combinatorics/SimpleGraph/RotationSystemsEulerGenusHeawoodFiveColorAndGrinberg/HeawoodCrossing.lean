/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.RotationSystems

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.EulerPoincare
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.RotationSystemsEulerGenusHeawoodFiveColorAndGrinberg.PlanarGenusBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Lemma

/-!
# Combinatorial Crossing-Paths Obstruction for Planar Rotation Systems

Proves the pure rotation-system crossing obstruction underlying Heawood's Planar Five-Color
Theorem: around a degree-`5` vertex `v` in a planar (`eulerGenus = 0`) rotation system `R`,
two vertex-disjoint simple paths connecting opposite pairs `(d0, d2)` and `(d1, d3)` in the
cyclic rotation order at `v` cannot simultaneously exist (`crossing_kempe_false`).

## Main results

* `Cslib.Combinatorics.PlanarAndRotationSystems.crossing_kempe_false`: contradiction from two
  crossing vertex-disjoint simple paths around a degree-`5` vertex in a planar rotation system.

## Implementation notes

The proof forms the crossing spanning subgraph `crossingSubgraph` from two closed loops
`v :: (ps ++ [v])` and `v :: (qs ++ [v])`, extracts an order-preserving rotation system `Rc` via
`exists_rot_of_le`, and computes `eulerGenus Rc = 1` directly (a single face orbit around the four
alternating spokes, with all vertices outside `{v} ∪ ps ∪ qs` isolated), contradicting genus
monotonicity from `eulerGenus R = 0`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PlanarAndRotationSystems

open scoped BigOperators

universe u

section HeawoodCrossing

variable {W : Type u}

private def closedLoop (v : W) (xs : List W) : List W :=
  v :: (xs ++ [v])

private abbrev loopAdj (ls : List W) (x y : W) : Prop :=
  (x, y) ∈ ls.zip ls.tail ∨ (y, x) ∈ ls.zip ls.tail

private lemma mem_zip_tail_iff (ls : List W) (x y : W) :
    (x, y) ∈ ls.zip ls.tail ↔
      ∃ (i : ℕ) (hi : i + 1 < ls.length), ls[i] = x ∧ ls[i + 1] = y := by
  simp only [List.mem_iff_getElem, List.length_zip, List.length_tail, List.getElem_zip,
    List.getElem_tail, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩, fun ⟨i, hi, h⟩ => ⟨i, by omega, h⟩⟩

private lemma mem_zip_tail_reverse (ls : List W) (x y : W) :
    (x, y) ∈ ls.reverse.zip ls.reverse.tail ↔ (y, x) ∈ ls.zip ls.tail := by
  have hmp (l : List W) (a b : W) (h : (a, b) ∈ l.reverse.zip l.reverse.tail) :
      (b, a) ∈ l.zip l.tail := by
    obtain ⟨i, hi, h1, h2⟩ := (mem_zip_tail_iff _ _ _).mp h
    rw [List.length_reverse] at hi
    rw [List.getElem_reverse] at h1 h2
    refine (mem_zip_tail_iff _ _ _).mpr ⟨l.length - 2 - i, by omega, ?_, ?_⟩
    · exact (getElem_congr_idx (by omega)).trans h2
    · exact (getElem_congr_idx (by omega)).trans h1
  exact ⟨hmp ls x y, fun h => hmp ls.reverse y x (by simpa using h)⟩

private lemma mem_of_closedLoop_adj {v : W} {xs : List W} {x y : W}
    (h : loopAdj (closedLoop v xs) x y) : x = v ∨ x ∈ xs := by
  have hm : x ∈ closedLoop v xs := by
    rcases h with h | h <;>
    · obtain ⟨i, hi, rfl, rfl⟩ := (mem_zip_tail_iff _ _ _).mp h
      exact List.getElem_mem _
  simp only [closedLoop, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hm
  exact hm.elim Or.inl fun h => h.elim Or.inr Or.inl

/-- Spanning subgraph formed by the edges of two closed loops `lp` and `lq`. -/
private def crossingSubgraph (lp lq : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < lp.length), lp[i] ≠ lp[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < lq.length), lq[j] ≠ lq[j + 1]) : SimpleGraph W where
  Adj x y := loopAdj lp x y ∨ loopAdj lq x y
  symm := ⟨fun _ _ h => h.imp Or.symm Or.symm⟩
  loopless := ⟨fun x h => by
    have hno {ls : List W} (hne : ∀ i (hi : i + 1 < ls.length), ls[i] ≠ ls[i + 1])
        (hx : loopAdj ls x x) : False := by
      rcases hx with h1 | h1 <;>
      · obtain ⟨i, hi, h1, h2⟩ := (mem_zip_tail_iff ls _ _).mp h1
        exact hne i hi (h1.trans h2.symm)
    exact h.elim (hno hp_ne) (hno hq_ne)⟩

private instance instDecidableRelCrossingSubgraph [DecidableEq W] (lp lq : List W)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < lp.length), lp[i] ≠ lp[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < lq.length), lq[j] ≠ lq[j + 1]) :
    DecidableRel (crossingSubgraph lp lq hp_ne hq_ne).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

private lemma closedLoop_adj_step {H : SimpleGraph W} (v : W) (xs : List W) (hx1 : 1 ≤ xs.length)
    (hch : ∀ (i : ℕ) (hi : i + 1 < xs.length), H.Adj xs[i] xs[i + 1])
    (hv0 : H.Adj v xs[0]) (hvl : H.Adj v xs[xs.length - 1]) :
    ∀ (i : ℕ) (hi : i + 1 < (closedLoop v xs).length),
      H.Adj (closedLoop v xs)[i] (closedLoop v xs)[i + 1] := by
  intro i hi
  simp only [closedLoop, List.length_cons, List.length_append, List.length_nil] at hi
  cases i with
  | zero => simpa [closedLoop, List.getElem_append_left (by omega : 0 < xs.length)] using hv0
  | succ m =>
    by_cases hm : m + 1 < xs.length
    · simpa [closedLoop, List.getElem_append_left (by omega : m < xs.length),
        List.getElem_append_left hm] using hch m hm
    · have hml : m = xs.length - 1 := by omega
      subst hml
      simpa [closedLoop, List.getElem_append_left (by omega : xs.length - 1 < xs.length),
        List.getElem_append_right (by omega : xs.length ≤ xs.length - 1 + 1)] using hvl.symm

private lemma closedLoop_nb (v : W) (xs : List W) (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup)
    (hvn : v ∉ xs) :
    let ls := closedLoop v xs
    (∀ w, loopAdj ls v w ↔ w = xs[0] ∨ w = xs[xs.length - 1]) ∧
    (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length) (w : W),
      loopAdj ls ls[i] w ↔ w = ls[i - 1] ∨ w = ls[i + 1]) ∧
    (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length), ls[i - 1] ≠ ls[i + 1]) := by
  intro ls
  have hlen : ls.length = xs.length + 2 := by simp [ls, closedLoop]
  have hmid (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < ls.length) :
      ls[k] = xs[k - 1]'(by omega) := by
    cases k with
    | zero => omega
    | succ m => simp [ls, closedLoop, List.getElem_append_left (by omega : m < xs.length)]
  have hlast : ls[xs.length + 1]'(by omega) = v := by
    simp [ls, closedLoop, List.getElem_append_right (le_refl xs.length)]
  have hv_idx (k : ℕ) (hk : k < ls.length) (h : ls[k] = v) : k = 0 ∨ k = xs.length + 1 := by
    by_contra hne
    have hvx : v = xs[k - 1]'(by omega) := h.symm.trans (hmid k (by omega) (by omega))
    rw [hvx] at hvn
    exact hvn (List.getElem_mem (by omega))
  have hmid_inj (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length) (k : ℕ) (hk : k < ls.length)
      (h : ls[k] = ls[i]) : k = i := by
    have hkv : ls[k] ≠ v := fun hkv => absurd (hv_idx i (by omega) (h.symm.trans hkv)) (by omega)
    have hk0 : 0 < k := by
      by_contra h0'
      exact hkv ((getElem_congr_idx (c := ls) (by omega : k = 0)).trans rfl)
    have hk1 : k + 1 < ls.length := by
      by_contra hge
      exact hkv ((getElem_congr_idx (c := ls) (by omega : k = xs.length + 1)).trans hlast)
    have := (List.Nodup.getElem_inj_iff hx_nd).mp
      ((hmid k hk0 hk1).symm.trans (h.trans (hmid i h0 hi)))
    omega
  refine ⟨fun w => ⟨fun h => ?_, fun h => ?_⟩, fun i h0 hi w => ⟨fun h => ?_, fun h => ?_⟩,
    fun i h0 hi h => ?_⟩
  · rcases h with h | h <;> obtain ⟨k, hk, h1, h2⟩ := (mem_zip_tail_iff ls _ _).mp h
    · have hk0 : k = 0 := (hv_idx k (by omega) h1).resolve_right (by omega)
      exact Or.inl (h2.symm.trans ((getElem_congr_idx (by omega)).trans
        (hmid 1 (by omega) (by omega))))
    · have hkl : k + 1 = xs.length + 1 := (hv_idx (k + 1) hk h2).resolve_left (by omega)
      exact Or.inr (h1.symm.trans ((getElem_congr_idx (by omega)).trans
        (hmid xs.length (by omega) (by omega))))
  · rcases h with rfl | rfl
    · exact Or.inl ((mem_zip_tail_iff ls _ _).mpr ⟨0, by omega, rfl, hmid 1 (by omega) (by omega)⟩)
    · exact Or.inr ((mem_zip_tail_iff ls _ _).mpr
        ⟨xs.length, by omega, hmid xs.length (by omega) (by omega), hlast⟩)
  · rcases h with h | h <;> obtain ⟨k, hk, h1, h2⟩ := (mem_zip_tail_iff ls _ _).mp h
    · have hki : k = i := hmid_inj i h0 hi k (by omega) h1
      exact Or.inr (h2.symm.trans (getElem_congr_idx (by omega)))
    · have hki : k + 1 = i := hmid_inj i h0 hi (k + 1) hk h2
      exact Or.inl (h1.symm.trans (getElem_congr_idx (by omega)))
  · rcases h with rfl | rfl
    · exact Or.inr ((mem_zip_tail_iff ls _ _).mpr
        ⟨i - 1, by omega, rfl, getElem_congr_idx (by omega)⟩)
    · exact Or.inl ((mem_zip_tail_iff ls _ _).mpr ⟨i, hi, rfl, rfl⟩)
  · by_cases hi1 : i = 1
    · have h0v : ls[i - 1] = v := (getElem_congr_idx (c := ls) (by omega : i - 1 = 0)).trans rfl
      have := hv_idx (i + 1) (by omega) (h.symm.trans h0v)
      omega
    · have := hmid_inj (i - 1) (by omega) (by omega) (i + 1) (by omega) h.symm
      omega

section FiniteCrossing

variable [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] [DecidableEq W]

private lemma rot_eq_other_of_deg_two (R : GraphRotationSystem H)
    {x a b : W} (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b)
    (honly : ∀ w : W, H.Adj x w → w = a ∨ w = b) :
    R.rot ⟨(x, a), ha⟩ = ⟨(x, b), hb⟩ := by
  let da : H.Dart := ⟨(x, a), ha⟩
  have hfst : (R.rot da).fst = x := R.rot_fst da
  rcases honly (R.rot da).snd (hfst ▸ (R.rot da).adj) with h_eq_a | h_eq_b
  · exfalso
    have hfix : R.rot da = da := SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_a)
    obtain ⟨k, hk⟩ := (mem_permOrbitFinset_iff R.rot da ⟨(x, b), hb⟩).mp
      (R.rot_single_orbit da ⟨(x, b), hb⟩ rfl)
    rw [Function.iterate_fixed hfix k] at hk
    exact hab (congrArg (fun d : H.Dart => d.snd) hk)
  · exact SimpleGraph.Dart.ext _ _ (Prod.ext hfst h_eq_b)

private lemma faceNext_loop_mem_orbit (R : GraphRotationSystem H) (ls : List W)
    (hlen : 3 ≤ ls.length)
    (hch : ∀ (i : ℕ) (hi : i + 1 < ls.length), H.Adj ls[i] ls[i + 1])
    (hne : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length), ls[i - 1] ≠ ls[i + 1])
    (hdeg : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length) (w : W),
      H.Adj ls[i] w → w = ls[i - 1] ∨ w = ls[i + 1]) :
    ∀ (i : ℕ) (hi : i + 1 < ls.length),
      (⟨(ls[i], ls[i + 1]), hch i hi⟩ : H.Dart) ∈
        permOrbitFinset (faceNext R) ⟨(ls[0], ls[1]), hch 0 (by omega)⟩ := by
  intro i
  induction i with
  | zero =>
    intro _
    exact mem_permOrbitFinset_self _ _
  | succ m ih =>
    intro hi
    have hm : m + 1 < ls.length := by omega
    have hrot : R.rot ⟨(ls[m + 1], ls[m]), (hch m hm).symm⟩ =
        ⟨(ls[m + 1], ls[m + 2]), hch (m + 1) hi⟩ :=
      rot_eq_other_of_deg_two R (hch m hm).symm (hch (m + 1) hi) (hne (m + 1) (by omega) hi)
        (hdeg (m + 1) (by omega) hi)
    exact permOrbitFinset_trans (ih hm) ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, hrot⟩)

private lemma crossingLoop_props (R : GraphRotationSystem H) (v : W) (xs ys : List W)
    (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hvnx : v ∉ xs) (hxy : ∀ x ∈ xs, x ∉ ys)
    (heq : ∀ a b, H.Adj a b ↔ loopAdj (closedLoop v xs) a b ∨ loopAdj (closedLoop v ys) a b)
    {a0 al : W} (ha0 : xs[0] = a0) (hal : xs[xs.length - 1] = al)
    (hv0 : H.Adj v a0) (hvl : H.Adj v al) :
    let ls := closedLoop v xs
    (⟨(al, v), hvl.symm⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) ⟨(v, a0), hv0⟩ ∧
    (∀ p ∈ ls.zip ls.tail, ∀ hp : H.Adj p.1 p.2,
      (⟨p, hp⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) ⟨(v, a0), hv0⟩) ∧
    (∀ x ∈ xs, H.degree x = 2) ∧
    (∀ x ∈ xs, H.Reachable v x) := by
  intro ls
  have hlen : ls.length = xs.length + 2 := by simp [ls, closedLoop]
  have hnb := closedLoop_nb v xs hx2 hx_nd hvnx
  have hch : ∀ (i : ℕ) (hi : i + 1 < ls.length), H.Adj ls[i] ls[i + 1] := fun i hi =>
    (heq _ _).mpr (Or.inl (Or.inl ((mem_zip_tail_iff ls _ _).mpr ⟨i, hi, rfl, rfl⟩)))
  have hmid (j : ℕ) (hj : j < xs.length) : ls[j + 1]'(by omega) = xs[j] := by
    simp [ls, closedLoop, List.getElem_append_left hj]
  have hlast : ls[xs.length + 1]'(by omega) = v := by
    simp [ls, closedLoop, List.getElem_append_right (le_refl xs.length)]
  have hnb_H : ∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < ls.length) (w : W),
      H.Adj ls[i] w ↔ w = ls[i - 1] ∨ w = ls[i + 1] := fun i h0 hi w => by
    refine ⟨fun hw => ?_, fun hw => (heq _ _).mpr (Or.inl ((hnb.2.1 i h0 hi w).mpr hw))⟩
    rcases (heq _ _).mp hw with h1 | h2
    · exact (hnb.2.1 i h0 hi w).mp h1
    · exfalso
      have hxi : ls[i] = xs[i - 1]'(by omega) := (getElem_congr_idx (by omega)).trans
        (hmid (i - 1) (by omega))
      rcases mem_of_closedLoop_adj h2 with hv' | hy
      · exact hvnx ((hxi ▸ hv') ▸ List.getElem_mem (by omega))
      · exact hxy _ (List.getElem_mem (by omega)) (hxi ▸ hy)
  have horb := faceNext_loop_mem_orbit R ls (by omega) hch hnb.2.2
    (fun i h0 hi w hw => (hnb_H i h0 hi w).mp hw)
  have hd0_eq : (⟨(ls[0], ls[1]), hch 0 (by omega)⟩ : H.Dart) = ⟨(v, a0), hv0⟩ :=
    SimpleGraph.Dart.ext _ _ (Prod.ext rfl ((hmid 0 (by omega)).trans ha0))
  have hpfwd : ∀ p ∈ ls.zip ls.tail, ∀ hp : H.Adj p.1 p.2,
      (⟨p, hp⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) ⟨(v, a0), hv0⟩ := fun p hp hadj => by
    obtain ⟨i, hi, h1, h2⟩ := (mem_zip_tail_iff ls p.1 p.2).mp hp
    have hdeq : (⟨p, hadj⟩ : H.Dart) = ⟨(ls[i], ls[i + 1]), hch i hi⟩ :=
      SimpleGraph.Dart.ext _ _ (Prod.ext h1.symm h2.symm)
    rw [hdeq, ← hd0_eq]
    exact horb i hi
  refine ⟨hpfwd (al, v) ((mem_zip_tail_iff ls _ _).mpr ⟨xs.length, by omega,
    ((getElem_congr_idx (by omega)).trans (hmid (xs.length - 1) (by omega))).trans hal, hlast⟩)
    hvl.symm, hpfwd, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hi' : j + 1 + 1 < (closedLoop v xs).length := by
      simp only [closedLoop, List.length_cons, List.length_append, List.length_nil]
      omega
    have hne : ls[j]'(by omega) ≠ ls[j + 2]'(by omega) := hnb.2.2 (j + 1) (by omega) hi'
    rw [degree_eq_card_filter_adj, show (Finset.univ.filter fun w => H.Adj xs[j] w) =
        {ls[j]'(by omega), ls[j + 2]'(by omega)} from Finset.ext fun w => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, ← hmid j hj]
      exact hnb_H (j + 1) (by omega) (by omega) w, Finset.card_pair hne]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [← hmid j hj]
    suffices ∀ (k : ℕ) (hk : k < ls.length), H.Reachable v ls[k] from this (j + 1) (by omega)
    intro k
    induction k with
    | zero =>
      intro _
      exact SimpleGraph.Reachable.refl v
    | succ m ih =>
      intro hm
      exact (ih (by omega)).trans (hch m hm).reachable

private lemma crossingLoop_rev_orbit (R : GraphRotationSystem H) (v : W) (xs ys : List W)
    (hx2 : 2 ≤ xs.length) (hx_nd : xs.Nodup) (hvnx : v ∉ xs) (hxy : ∀ x ∈ xs, x ∉ ys)
    (heq : ∀ a b, H.Adj a b ↔ loopAdj (closedLoop v xs) a b ∨ loopAdj (closedLoop v ys) a b)
    (hv0 : H.Adj v xs[0]) (hvl : H.Adj v xs[xs.length - 1]) :
    (⟨(xs[0], v), hv0.symm⟩ : H.Dart) ∈
      permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvl⟩ ∧
    ∀ p : W × W, (p.2, p.1) ∈ (closedLoop v xs).zip (closedLoop v xs).tail →
      ∀ hp : H.Adj p.1 p.2,
        (⟨p, hp⟩ : H.Dart) ∈ permOrbitFinset (faceNext R) ⟨(v, xs[xs.length - 1]), hvl⟩ := by
  have hrev_cl : closedLoop v xs.reverse = (closedLoop v xs).reverse := by simp [closedLoop]
  obtain ⟨hend, hfwd, -, -⟩ := crossingLoop_props R v xs.reverse ys (by simpa using hx2)
    (List.nodup_reverse.mpr hx_nd) (by simpa using hvnx) (fun x hx => hxy x (by simpa using hx))
    (fun a b => by
      rw [heq, hrev_cl]
      simp only [loopAdj, mem_zip_tail_reverse, or_comm])
    (by simp) (by simp) hvl hv0
  exact ⟨hend, fun p hp hadj => hfwd p (hrev_cl.symm ▸ (mem_zip_tail_reverse _ _ _).mpr hp) hadj⟩

/-- Pure combinatorial crossing-paths genus-`1` lemma: the crossing subgraph of two
vertex-disjoint simple paths `ps` and `qs` joined to a hub `v` whose rotation orders the four
spokes `ps[0] → qs[0] → ps[p-1] → qs[q-1]` has `eulerGenus Rc = 1`. -/
private lemma crossing_paths_eulerGenus_eq_one (v : W) (ps qs : List W)
    (hp2 : 2 ≤ ps.length) (hq2 : 2 ≤ qs.length)
    (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : v ∉ ps) (hv_not_q : v ∉ qs) (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hp_ne : ∀ (i : ℕ) (hi : i + 1 < (closedLoop v ps).length),
      (closedLoop v ps)[i] ≠ (closedLoop v ps)[i + 1])
    (hq_ne : ∀ (j : ℕ) (hj : j + 1 < (closedLoop v qs).length),
      (closedLoop v qs)[j] ≠ (closedLoop v qs)[j + 1])
    (Rc : GraphRotationSystem (crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne))
    (hv_p0 : (crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne).Adj v ps[0])
    (hv_q0 : (crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne).Adj v qs[0])
    (hv_pl : (crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne).Adj v
      ps[ps.length - 1])
    (hv_ql : (crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne).Adj v
      qs[qs.length - 1])
    (hrot0 : Rc.rot ⟨(v, ps[0]), hv_p0⟩ = ⟨(v, qs[0]), hv_q0⟩)
    (hrot1 : Rc.rot ⟨(v, qs[0]), hv_q0⟩ = ⟨(v, ps[ps.length - 1]), hv_pl⟩)
    (hrot2 : Rc.rot ⟨(v, ps[ps.length - 1]), hv_pl⟩ = ⟨(v, qs[qs.length - 1]), hv_ql⟩) :
    eulerGenus Rc = 1 := by
  let Hc := crossingSubgraph (closedLoop v ps) (closedLoop v qs) hp_ne hq_ne
  let d0 : Hc.Dart := ⟨(v, ps[0]), hv_p0⟩
  have hdisj' : ∀ x ∈ qs, x ∉ ps := fun x hq hp => hdisj x hp hq
  obtain ⟨hp_end, hp_fwd, hdeg_p, hreach_p⟩ := crossingLoop_props Rc v ps qs hp2 hp_nd hv_not_p
    hdisj (fun _ _ => Iff.rfl) rfl rfl hv_p0 hv_pl
  obtain ⟨hq_rev, hq_bwd⟩ := crossingLoop_rev_orbit Rc v qs ps hq2 hq_nd hv_not_q hdisj'
    (fun _ _ => or_comm) hv_q0 hv_ql
  obtain ⟨hp_rev, hp_bwd⟩ := crossingLoop_rev_orbit Rc v ps qs hp2 hp_nd hv_not_p hdisj
    (fun _ _ => Iff.rfl) hv_p0 hv_pl
  obtain ⟨-, hq_fwd, hdeg_q, hreach_q⟩ := crossingLoop_props Rc v qs ps hq2 hq_nd hv_not_q
    hdisj' (fun _ _ => or_comm) rfl rfl hv_q0 hv_ql
  have hnext {a b : Hc.Dart} (ha : a ∈ permOrbitFinset (faceNext Rc) d0) (h : faceNext Rc a = b) :
      b ∈ permOrbitFinset (faceNext Rc) d0 :=
    permOrbitFinset_trans ha ((mem_permOrbitFinset_iff _ _ _).mpr ⟨1, h⟩)
  have hd3_in := hnext hp_end hrot2
  have hd2_in := hnext (permOrbitFinset_trans hd3_in hq_rev) hrot1
  have hd1_in := hnext (permOrbitFinset_trans hd2_in hp_rev) hrot0
  have horb1 : permOrbitCount (faceNext Rc) = 1 := by
    have hall_in (d : Hc.Dart) : d ∈ permOrbitFinset (faceNext Rc) d0 := by
      rcases d.adj with (h | h) | (h | h)
      · exact hp_fwd d.toProd h d.adj
      · exact permOrbitFinset_trans hd2_in (hp_bwd d.toProd h d.adj)
      · exact permOrbitFinset_trans hd1_in (hq_fwd d.toProd h d.adj)
      · exact permOrbitFinset_trans hd3_in (hq_bwd d.toProd h d.adj)
    rw [permOrbitCount,
      Finset.image_congr (g := fun _ => permOrbitFinset (faceNext Rc) d0)
        (fun d _ => permOrbitFinset_eq_of_mem (hall_in d)),
      Finset.image_const ⟨d0, Finset.mem_univ _⟩, Finset.card_singleton]
  let VH : Finset W := insert v (ps.toFinset ∪ qs.toFinset)
  have hv_not_u : v ∉ ps.toFinset ∪ qs.toFinset := by simp [hv_not_p, hv_not_q]
  have hdisj_f : Disjoint ps.toFinset qs.toFinset := Finset.disjoint_left.mpr fun x h1 h2 =>
    hdisj x (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hdeg_v : Hc.degree v = 4 := by
    have hne {xs : List W} (h2 : 2 ≤ xs.length) (hnd : xs.Nodup) : xs[0] ≠ xs[xs.length - 1] :=
      mt (List.Nodup.getElem_inj_iff hnd).mp (show 0 ≠ xs.length - 1 by omega)
    have hpq {i j : ℕ} (hi : i < ps.length) (hj : j < qs.length) : ps[i] ≠ qs[j] := fun h =>
      hdisj ps[i] (List.getElem_mem hi) (h ▸ List.getElem_mem hj)
    have hset : (Finset.univ.filter fun w => Hc.Adj v w) =
        {ps[0], ps[ps.length - 1], qs[0], qs[qs.length - 1]} := Finset.ext fun w => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact (or_congr ((closedLoop_nb v ps hp2 hp_nd hv_not_p).1 w)
        ((closedLoop_nb v qs hq2 hq_nd hv_not_q).1 w)).trans or_assoc
    rw [degree_eq_card_filter_adj, hset,
      Finset.card_insert_of_notMem (by simp [hne hp2 hp_nd, hpq]),
      Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_pair (hne hq2 hq_nd)]
  have hmem_VH {x y : W} (h : Hc.Adj x y) : x ∈ VH := by
    simp only [VH, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
    exact h.elim (fun h1 => (mem_of_closedLoop_adj h1).imp_right Or.inl)
      (fun h2 => (mem_of_closedLoop_adj h2).imp_right Or.inr)
  have hiso (w : W) : (∀ u, ¬ Hc.Adj w u) ↔ w ∈ VHᶜ :=
    ⟨fun h => Finset.mem_compl.mpr fun hw =>
      have h0 : Hc.degree w = 0 := by simp [degree_eq_card_filter_adj, h]
      (Finset.mem_insert.mp hw).elim (fun e => absurd ((e ▸ h0).symm.trans hdeg_v) (by decide))
        fun hwu => (Finset.mem_union.mp hwu).elim
          (fun hp => absurd (h0.symm.trans (hdeg_p w (List.mem_toFinset.mp hp))) (by decide))
          (fun hq => absurd (h0.symm.trans (hdeg_q w (List.mem_toFinset.mp hq))) (by decide)),
     fun hw u hadj => Finset.mem_compl.mp hw (hmem_VH hadj)⟩
  have hiso_eq : isoCount Hc = VHᶜ.card := congrArg Finset.card (Finset.ext fun w => by simp [hiso])
  have hE_eq : Hc.edgeFinset.card = VH.card + 1 := by
    have h2E := Hc.sum_degrees_eq_twice_card_edges
    have hVH_card : VH.card = ps.toFinset.card + qs.toFinset.card + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_u, Finset.card_union_of_disjoint hdisj_f]
    rw [← Finset.sum_add_sum_compl VH,
      Finset.sum_eq_zero (s := VHᶜ) (fun w hw => by
        simp [degree_eq_card_filter_adj, (hiso w).mpr hw]),
      add_zero, Finset.sum_insert hv_not_u, Finset.sum_union hdisj_f, hdeg_v,
      Finset.sum_congr rfl fun x hx => hdeg_p x (List.mem_toFinset.mp hx),
      Finset.sum_congr rfl fun x hx => hdeg_q x (List.mem_toFinset.mp hx),
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h2E
    omega
  have hcomp_eq : graphCompCount Hc = 1 + VHᶜ.card := by
    have hrv {w : W} (hw : w ∈ VH) : Hc.Reachable v w :=
      (Finset.mem_insert.mp hw).elim (fun e => e.symm ▸ SimpleGraph.Reachable.refl v) fun hwu =>
        (Finset.mem_union.mp hwu).elim (fun h => hreach_p w (List.mem_toFinset.mp h))
          (fun h => hreach_q w (List.mem_toFinset.mp h))
    have hreach_out {u w : W} (hu : u ∉ VH) : Hc.Reachable u w → w = u := fun ⟨wk⟩ =>
      match wk with | .nil => rfl | .cons hadj _ => absurd (hmem_VH hadj) hu
    have hcomp_in (u : W) (hu : u ∈ VH) : compFinset Hc u = VH := Finset.ext fun w => by
      rw [(rotationSystem_basic_and_bridge_laws Hc).1]
      exact ⟨fun h => by_contra fun hw => absurd (hreach_out hw h.symm) fun e => hw (e ▸ hu),
        fun hw => (hrv hu).symm.trans (hrv hw)⟩
    have hcomp_out (u : W) (hu : u ∈ VHᶜ) : compFinset Hc u = {u} := Finset.ext fun w => by
      rw [(rotationSystem_basic_and_bridge_laws Hc).1, Finset.mem_singleton]
      exact ⟨hreach_out (Finset.mem_compl.mp hu), fun h => h.symm ▸ SimpleGraph.Reachable.refl u⟩
    have hnot : VH ∉ VHᶜ.image singleton := fun h => by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp h
      exact Finset.mem_compl.mp hu (heq ▸ Finset.mem_singleton_self u)
    rw [graphCompCount, ← Finset.union_compl VH, Finset.image_union,
      Finset.image_congr (s := VH) (g := fun _ => VH) fun u hu => hcomp_in u (Finset.mem_coe.mp hu),
      Finset.image_congr (s := VHᶜ) (g := singleton) fun u hu => hcomp_out u (Finset.mem_coe.mp hu),
      Finset.image_const ⟨v, Finset.mem_insert_self _ _⟩, Finset.singleton_union,
      Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ Finset.singleton_injective, add_comm]
  have heuler := (euler_poincare_and_deleteEdge_laws Rc).2.2.1
  rw [(Finset.card_add_card_compl VH).symm, faceCount, horb1, hiso_eq, hE_eq, hcomp_eq] at heuler
  omega

/-- When an order-preserving subgraph rotation `Rc` retains adjacent spokes `k` and `k + 1` of
`R.rot` at `v`, `Rc.rot` maps spoke `k` directly to spoke `k + 1`. -/
private lemma crossingSubgraph_rot_step {Hc : SimpleGraph W} [DecidableRel Hc.Adj]
    (R : GraphRotationSystem H) (Rc : GraphRotationSystem Hc)
    (hle_c : Hc ≤ H) (v : W) (d0 : H.Dart)
    (hfst_i : ∀ k : ℕ, (R.rot^[k] d0).fst = v)
    (hord_c : ∀ d : Hc.Dart,
      ∃ m : ℕ, 0 < m ∧
        (R.rot^[m] ⟨d.toProd, hle_c d.adj⟩).toProd = (Rc.rot d).toProd ∧
        ∀ j : ℕ, 0 < j → j < m →
          ¬ Hc.Adj (R.rot^[j] ⟨d.toProd, hle_c d.adj⟩).fst
            (R.rot^[j] ⟨d.toProd, hle_c d.adj⟩).snd)
    (k : ℕ) (hvk : Hc.Adj v (R.rot^[k] d0).snd) (hvn : Hc.Adj v (R.rot^[k + 1] d0).snd) :
    Rc.rot ⟨(v, (R.rot^[k] d0).snd), hvk⟩ = ⟨(v, (R.rot^[k + 1] d0).snd), hvn⟩ := by
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := hord_c ⟨(v, (R.rot^[k] d0).snd), hvk⟩
  have hd_k : (⟨(v, (R.rot^[k] d0).snd), hle_c hvk⟩ : H.Dart) = R.rot^[k] d0 :=
    SimpleGraph.Dart.ext _ _ (Prod.ext (hfst_i k).symm rfl)
  have hm1 : m = 1 := by
    by_contra hne
    have h1 := hm_min 1 (by decide) (by omega)
    rw [hd_k, ← Function.iterate_add_apply, Nat.add_comm 1 k, hfst_i (k + 1)] at h1
    exact h1 hvn
  apply SimpleGraph.Dart.ext
  rw [← hm_eq, hd_k, hm1, ← Function.iterate_add_apply, Nat.add_comm 1 k]
  exact Prod.ext (hfst_i (k + 1)) rfl

/-- Standalone contradiction from two crossing vertex-disjoint simple paths joining opposite pairs
`(d0, R.rot^[2] d0)` and `(R.rot d0, R.rot^[3] d0)` around a degree-`5` vertex `d0.fst` in a planar
rotation system `R`. -/
lemma crossing_kempe_false (R : GraphRotationSystem H) (hplan : eulerGenus R = 0)
    (d0 : H.Dart) (hp_per : R.rot^[5] d0 = d0)
    (ps qs : List W) (hp_nd : ps.Nodup) (hq_nd : qs.Nodup)
    (hv_not_p : d0.fst ∉ ps) (hv_not_q : d0.fst ∉ qs) (hdisj : ∀ x ∈ ps, x ∉ qs)
    (hp_adj : ∀ (i : ℕ) (hi : i + 1 < ps.length), H.Adj ps[i] ps[i + 1])
    (hq_adj : ∀ (j : ℕ) (hj : j + 1 < qs.length), H.Adj qs[j] qs[j + 1])
    (hp0 : ps.head? = some d0.snd)
    (hpl : ps.getLast? = some (R.rot^[2] d0).snd)
    (hq0 : qs.head? = some (R.rot^[1] d0).snd)
    (hql : qs.getLast? = some (R.rot^[3] d0).snd) :
    False := by
  set v := d0.fst
  have hfst_i (k : ℕ) : (R.rot^[k] d0).fst = v := by
    induction k with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', R.rot_fst, ih]
  let a (k : ℕ) : W := (R.rot^[k] d0).snd
  have hva (k : ℕ) : H.Adj v (a k) := hfst_i k ▸ (R.rot^[k] d0).adj
  have hp1 : 1 ≤ ps.length := by cases ps <;> simp_all
  have hq1 : 1 ≤ qs.length := by cases qs <;> simp_all
  have hp0' : ps[0]'(by omega) = a 0 := by
    simpa [a, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < ps.length)] using hp0
  have hpl' : ps[ps.length - 1]'(by omega) = a 2 := by
    simpa [a, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : ps.length - 1 < ps.length)] using hpl
  have hq0' : qs[0]'(by omega) = a 1 := by
    simpa [a, List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < qs.length)] using hq0
  have hql' : qs[qs.length - 1]'(by omega) = a 3 := by
    simpa [a, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : qs.length - 1 < qs.length)] using hql
  have hrot2_ne : R.rot^[2] d0 ≠ d0 := fun h2 => by
    have h1 : R.rot d0 = d0 := by
      have h5 : R.rot (R.rot^[2] (R.rot^[2] d0)) = d0 := hp_per
      rwa [h2, h2] at h5
    have ha01 : a 0 = a 1 := (congrArg (fun d : H.Dart => d.snd) h1).symm
    exact hdisj (a 0) (hp0' ▸ List.getElem_mem (by omega))
      (ha01 ▸ hq0' ▸ List.getElem_mem (by omega))
  have hp2 : 2 ≤ ps.length := Nat.lt_of_le_of_ne hp1 fun h => hrot2_ne
    (SimpleGraph.Dart.ext _ _ (Prod.ext (hfst_i 2)
      ((hp0'.symm.trans ((getElem_congr_idx (by omega)).trans hpl')).symm)))
  have hq2 : 2 ≤ qs.length := Nat.lt_of_le_of_ne hq1 fun h => hrot2_ne
    (R.rot.injective (SimpleGraph.Dart.ext _ _ (Prod.ext ((hfst_i 3).trans (hfst_i 1).symm)
      ((hq0'.symm.trans ((getElem_congr_idx (by omega)).trans hql')).symm))))
  have hlp_adj := closedLoop_adj_step v ps hp1 hp_adj (hp0'.symm ▸ hva 0) (hpl'.symm ▸ hva 2)
  have hlq_adj := closedLoop_adj_step v qs hq1 hq_adj (hq0'.symm ▸ hva 1) (hql'.symm ▸ hva 3)
  let Hc := crossingSubgraph (closedLoop v ps) (closedLoop v qs)
    (fun i hi => H.ne_of_adj (hlp_adj i hi)) (fun j hj => H.ne_of_adj (hlq_adj j hj))
  have hle_loop {ls : List W} (hl : ∀ i (hi : i + 1 < ls.length), H.Adj ls[i] ls[i + 1])
      {x y : W} (h : loopAdj ls x y) : H.Adj x y := by
    rcases h with h1 | h1
    · obtain ⟨i, hi, rfl, rfl⟩ := (mem_zip_tail_iff ls _ _).mp h1
      exact hl i hi
    · obtain ⟨i, hi, rfl, rfl⟩ := (mem_zip_tail_iff ls _ _).mp h1
      exact (hl i hi).symm
  have hle_c : Hc ≤ H := fun _ _ h => h.elim (hle_loop hlp_adj) (hle_loop hlq_adj)
  obtain ⟨Rc, hgc, hord_c⟩ := exists_rot_of_le R hle_c
  have hv_p0 : Hc.Adj v ps[0] :=
    Or.inl ((closedLoop_nb v ps hp2 hp_nd hv_not_p).1 _ |>.mpr (Or.inl rfl))
  have hv_pl : Hc.Adj v ps[ps.length - 1] :=
    Or.inl ((closedLoop_nb v ps hp2 hp_nd hv_not_p).1 _ |>.mpr (Or.inr rfl))
  have hv_q0 : Hc.Adj v qs[0] :=
    Or.inr ((closedLoop_nb v qs hq2 hq_nd hv_not_q).1 _ |>.mpr (Or.inl rfl))
  have hv_ql : Hc.Adj v qs[qs.length - 1] :=
    Or.inr ((closedLoop_nb v qs hq2 hq_nd hv_not_q).1 _ |>.mpr (Or.inr rfl))
  have hstep (k : ℕ) {x y : W} (hx : x = a k) (hy : y = a (k + 1))
      (hvx : Hc.Adj v x) (hvy : Hc.Adj v y) :
      Rc.rot ⟨(v, x), hvx⟩ = ⟨(v, y), hvy⟩ := by
    subst hx
    subst hy
    exact crossingSubgraph_rot_step R Rc hle_c v d0 hfst_i hord_c k hvx hvy
  have hg1 : eulerGenus Rc = 1 := crossing_paths_eulerGenus_eq_one v ps qs hp2 hq2 hp_nd hq_nd
    hv_not_p hv_not_q hdisj _ _ Rc hv_p0 hv_q0 hv_pl hv_ql
    (hstep 0 hp0' hq0' hv_p0 hv_q0) (hstep 1 hq0' hpl' hv_q0 hv_pl)
    (hstep 2 hpl' hql' hv_pl hv_ql)
  omega

end FiniteCrossing

end HeawoodCrossing

end Cslib.Combinatorics.PlanarAndRotationSystems
