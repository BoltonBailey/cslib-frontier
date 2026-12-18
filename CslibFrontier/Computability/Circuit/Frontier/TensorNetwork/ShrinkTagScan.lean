/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-!
# Greedy tag offsets for distinct packed sites

Scan the indexed base once. At a vertex, rule out the unary tag collisions on every
incident arc and the binary collisions with the current neighbor labels. On a loop-free
arc the later endpoint enforces the binary condition against its neighbor's final tag.

## Main definitions

* `labelScan` assigns the `firstFree` label at each vertex. The two instances
  `greedyOffsets` and `greedyColor` use `tagForbidden` and `colorForbidden` respectively.

## Main results

* `eq_labelScan_iff` and `eq_firstFree_iff` characterize the deterministic scan.
* `greedyColor_proper` and `greedyOffsets_endpoints` show that the two scans give the coloring
  and offsets in [OpenAI2026EuclideanSpectrum, `compressor-appendix.tex`, lines 29–37 and 56–72].
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset

variable {T D : Type*} {m : ℕ}

/-- Least label outside a strictly smaller forbidden set. -/
def firstFree [LinearOrder T] [Fintype T] (bad : Finset T)
    (h : bad.card < Fintype.card T) : T :=
  (univ \ bad).min' (sdiff_nonempty_of_card_lt_card (by simpa using h))

private theorem firstFree_notMem [LinearOrder T] [Fintype T] (bad : Finset T)
    (h : bad.card < Fintype.card T) : firstFree bad h ∉ bad := by
  exact (mem_sdiff.mp (min'_mem _ _)).2

/-- At rank `k < m` update vertex `k` with the least available label.
Ranks `k ≥ m` leave the table unchanged. -/
def labelScan [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T) :
    ℕ → Fin m → T
  | 0 => init
  | k + 1 =>
    let t := labelScan init bad hb k
    if hk : k < m then
      let i : Fin m := ⟨k, hk⟩
      Function.update t i (firstFree (bad i t) (hb i t))
    else t

private theorem stable [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    {k l : ℕ} (h : k ≤ l) {v : Fin m} (hv : v.val < k) :
    labelScan init bad hb l v = labelScan init bad hb k v := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [labelScan]
    split
    next hm =>
      have hn : v ≠ ⟨l, hm⟩ := Fin.ne_of_val_ne (show v.val ≠ l by omega)
      simpa only [Function.update_of_ne hn] using ih
    next => exact ih

/-- The label retained at a vertex avoids its forbidden set at the moment of its visit.
Every earlier vertex already has its final label at that time. -/
private theorem labelScan_spec [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    (v : Fin m) :
    labelScan init bad hb m v ∉ bad v (labelScan init bad hb v.val) ∧
      ∀ w : Fin m, w < v → labelScan init bad hb v.val w = labelScan init bad hb m w := by
  refine ⟨?_, fun w hw => (stable init bad hb v.isLt.le hw).symm⟩
  rw [stable init bad hb v.isLt (Nat.lt_succ_self v.val), labelScan]
  simpa only [dite_eq_left v.isLt, Function.update_self] using
    firstFree_notMem (bad v (labelScan init bad hb v.val)) (hb _ _)

private theorem unvisited [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    (k : ℕ) (v : Fin m) (later : k ≤ v.val) : labelScan init bad hb k v = init v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : k < m := lt_of_lt_of_le (by omega : k < v.val) v.isLt.le
    have ne : v ≠ (⟨k, hk⟩ : Fin m) := Fin.ne_of_val_ne (show v.val ≠ k by omega)
    simpa only [labelScan, dite_eq_left hk, Function.update_of_ne ne] using ih (by omega)

/-- At the visit to `v`, earlier vertices have their final labels and all other vertices
still have their initial labels. An in-place scan can therefore read the current table
without testing neighbor indices. -/
private theorem labelScan_visit [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    (v : Fin m) :
    let final := labelScan init bad hb m
    let earlier := fun u => if u < v then final u else init u
    final v = firstFree (bad v earlier) (hb v earlier) := by
  intro final earlier
  have current : labelScan init bad hb v.val = earlier := by
    funext u
    by_cases h : u < v
    · simpa only [earlier, ite_eq_left h] using (labelScan_spec init bad hb v).2 u h
    · simpa only [earlier, ite_eq_right h] using unvisited init bad hb v.val u (le_of_not_gt h)
  change labelScan init bad hb m v = _
  rw [stable init bad hb v.isLt (Nat.lt_succ_self v.val), labelScan]
  simp only [dite_eq_left v.isLt, Function.update_self, current]

/-- The local visit equations determine a unique complete label table. -/
private theorem eq_labelScan_of_visit [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    (table : Fin m → T) (visit : ∀ v,
      let earlier := fun u => if u < v then table u else init u
      table v = firstFree (bad v earlier) (hb v earlier)) : table = labelScan init bad hb m := by
  funext v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have eq : (fun u => if u < v then table u else init u) =
        (fun u => if u < v then labelScan init bad hb m u else init u) := by
      funext u
      split <;> first | rfl | exact ih _ (by assumption)
    exact (visit v).trans ((congrArg (fun t => firstFree (bad v t) (hb v t)) eq).trans
      (labelScan_visit init bad hb v).symm)

/-- A proposed label is the first free label exactly when it is free and every
smaller label occurs on the forbidden list. -/
theorem eq_firstFree_iff [LinearOrder T] [Fintype T] (bad : Finset T)
    (hb : bad.card < Fintype.card T) (x : T) :
    x = firstFree bad hb ↔ x ∉ bad ∧ ∀ y < x, y ∈ bad := by
  have least (y : T) (hy : y ∉ bad) : firstFree bad hb ≤ y :=
    min'_le _ _ (mem_sdiff.mpr ⟨mem_univ _, hy⟩)
  have free := firstFree_notMem bad hb
  constructor
  · rintro rfl
    refine ⟨free, fun y hy => ?_⟩
    by_contra h
    exact (not_lt_of_ge (least _ h)) hy
  · rintro ⟨hx, smaller⟩
    exact le_antisymm (le_of_not_gt (fun h => free (smaller _ h))) (least x hx)

/-- Local collision and minimality tests on earlier entries certify exactly one table. -/
theorem eq_labelScan_iff [LinearOrder T] [Fintype T] (init : Fin m → T)
    (bad : Fin m → (Fin m → T) → Finset T) (hb : ∀ i t, (bad i t).card < Fintype.card T)
    (table : Fin m → T) : table = labelScan init bad hb m ↔ ∀ v,
      let forbidden := bad v (fun u => if u < v then table u else init u)
      table v ∉ forbidden ∧ ∀ x < table v, x ∈ forbidden := by
  constructor
  · rintro rfl v
    exact (eq_firstFree_iff _ _ _).mp (labelScan_visit init bad hb v)
  · intro test
    exact eq_labelScan_of_visit init bad hb table fun v => (eq_firstFree_iff _ _ _).mpr (test v)

/-- All prohibited choices can be listed by an incident label and one unary or binary
pair of local offsets. The image bound counts repetitions only once. -/
def tagForbidden [DecidableEq T] [Fintype D] [AddCommGroup T] {l : ℕ}
    (G : RotationMap (Fin m) D) (shift : Fin m × D → T) (localTag : Fin m → Fin l → T)
    (v : Fin m) (t : Fin m → T) : Finset T :=
  univ.image fun p : D × (Fin l ⊕ Fin l × Fin l) =>
    let (i, choice) := p
    match choice with
    | .inl a => shift (v, i) + localTag v a
    | .inr (a, b) => shift (v, i) + localTag v a + localTag (G.neighbor v i) b - t (G.neighbor v i)

/-- Each dart excludes at most one label per local tag and one per ordered tag pair.
The capacity inequality leaves a label available. -/
theorem tagForbidden_card [DecidableEq T] [Fintype T] [Fintype D] [AddCommGroup T] {l : ℕ}
    (G : RotationMap (Fin m) D) (shift : Fin m × D → T) (localTag : Fin m → Fin l → T)
    (cap : Fintype.card D * (l + l * l) < Fintype.card T) (v t) :
    (tagForbidden G shift localTag v t).card < Fintype.card T := by
  apply lt_of_le_of_lt card_image_le
  simpa only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] using cap

/-- The tag-offset table produced by the deterministic base-order scan. -/
def greedyOffsets [LinearOrder T] [Fintype T] [Fintype D] [AddCommGroup T] {l : ℕ}
    (G : RotationMap (Fin m) D) (shift : Fin m × D → T) (localTag : Fin m → Fin l → T)
    (cap : Fintype.card D * (l + l * l) < Fintype.card T) : Fin m → T :=
  labelScan (fun _ => 0) (tagForbidden G shift localTag) (tagForbidden_card G shift localTag cap) m

/-- Choose the tag offsets of the shrinking step. The first inequality separates a
thick opposite end. The second separates all tags of a thin opposite end in both layouts.
For a directed base of degree `d` there are `2*d` incidences and `d+1` local tags. -/
private theorem greedyOffsets_separates [LinearOrder T] [Fintype T] [Fintype D] [AddCommGroup T]
    {l : ℕ} (G : RotationMap (Fin m) D) (loopless : ∀ v i, G.neighbor v i ≠ v)
    (shift : Fin m × D → T) (reverse : ∀ p, shift (G.rot p) = shift p)
    (localTag : Fin m → Fin l → T)
    (cap : Fintype.card D * (l + l * l) < Fintype.card T) :
    let t := greedyOffsets G shift localTag cap
    (∀ v i a, t v ≠ shift (v, i) + localTag v a) ∧
      ∀ v i a b, t v + t (G.neighbor v i) ≠
        shift (v, i) + localTag v a + localTag (G.neighbor v i) b := by
  intro t
  let bad := tagForbidden G shift localTag
  let hb := tagForbidden_card G shift localTag cap
  let init (_ : Fin m) := (0 : T)
  have visit (v) := labelScan_spec init bad hb v
  have unary (v i a) (he : t v = shift (v, i) + localTag v a) : False := by
    apply (visit v).1
    exact mem_image.mpr ⟨(i, .inl a), mem_univ _, he.symm⟩
  have later (v i) (hlt : G.neighbor v i < v) (a b) (he : t v + t (G.neighbor v i) =
      shift (v, i) + localTag v a + localTag (G.neighbor v i) b) : False := by
    apply (visit v).1
    refine mem_image.mpr ⟨(i, .inr (a, b)), mem_univ _, ?_⟩
    change _ - labelScan init bad hb v.val (G.neighbor v i) = t v
    rw [(visit v).2 _ hlt, sub_eq_iff_eq_add]
    exact he.symm
  refine ⟨unary, fun v i a b he => ?_⟩
  rcases lt_or_gt_of_ne (loopless v i) with hl | hl
  · exact later v i hl a b he
  · let w := G.neighbor v i
    let j := (G.rot (v, i)).2
    have hj : G.neighbor w j = v := G.neighbor_neighbor_rot v i
    have hs : shift (w, j) = shift (v, i) := reverse (v, i)
    apply later w j (hj ▸ hl) b a
    rw [hj, hs, add_comm (t w), add_right_comm]
    exact he

/-- Current colors forbidden at one base by its incident neighbors. -/
def colorForbidden [Fintype D] (G : RotationMap (Fin m) D) (v : Fin m)
    (t : Fin m → Fin (Fintype.card D + 1)) : Finset (Fin (Fintype.card D + 1)) :=
  univ.image fun i => t (G.neighbor v i)

/-- A vertex sees at most one color per dart, leaving a color free in a palette
of size one more than the degree. -/
theorem colorForbidden_card [Fintype D] (G : RotationMap (Fin m) D) (v t) :
    (colorForbidden G v t).card < Fintype.card (Fin (Fintype.card D + 1)) :=
  card_image_le.trans_lt (by simp)

/-- Canonical mask colors in increasing base order. -/
def greedyColor [Fintype D] (G : RotationMap (Fin m) D) : Fin m → Fin (Fintype.card D + 1) :=
  labelScan (fun _ => 0) (colorForbidden G) (colorForbidden_card G) m

/-- The actual greedy table gives distinct colors on the two ends of every incidence. -/
theorem greedyColor_proper [Fintype D] (G : RotationMap (Fin m) D)
    (loopless : ∀ v i, G.neighbor v i ≠ v) (v i) :
    greedyColor G v ≠ greedyColor G (G.neighbor v i) := by
  let init (_ : Fin m) := (0 : Fin (Fintype.card D + 1))
  let bad := colorForbidden G
  let hb := colorForbidden_card G
  let color := greedyColor G
  have later (v i) (hl : G.neighbor v i < v) : color v ≠ color (G.neighbor v i) := by
    intro he
    have hv := labelScan_spec init bad hb v
    exact hv.1 (mem_image.mpr ⟨i, mem_univ _, (hv.2 _ hl).trans he.symm⟩)
  rcases lt_or_gt_of_ne (loopless v i) with h | h
  · exact later v i h
  · let w := G.neighbor v i
    let j := (G.rot (v, i)).2
    have hj : G.neighbor w j = v := G.neighbor_neighbor_rot v i
    simpa only [hj] using (later w j (hj ▸ h)).symm

/-- On binary tags, the chosen offsets separate both possible packed endpoint tags
from either possible opposite-end tag. Adding the original lane tag to every expression
preserves these inequalities by cancellation. -/
theorem greedyOffsets_endpoints [LinearOrder T] [Fintype T] [Fintype D] [AddCommGroup T]
    (binary : ∀ x : T, x + x = 0) {l : ℕ} (G : RotationMap (Fin m) D)
    (loopless : ∀ v i, G.neighbor v i ≠ v) (shift : Fin m × D → T)
    (reverse : ∀ p, shift (G.rot p) = shift p) (localTag : Fin m → Fin l → T)
    (cap : Fintype.card D * (l + l * l) < Fintype.card T) :
    let t := greedyOffsets G shift localTag cap
    (∀ v i a, t v + localTag v a ≠ shift (v, i)) ∧
      ∀ v i a b, t v + localTag v a ≠
        shift (v, i) + t (G.neighbor v i) + localTag (G.neighbor v i) b := by
  intro t
  obtain ⟨hu, hb⟩ := greedyOffsets_separates G loopless shift reverse localTag cap
  have cancel (s a : T) : s + a + a = s := by rw [add_assoc, binary, add_zero]
  refine ⟨fun v i a he => hu v i a ?_, fun v i a b he => hb v i a b ?_⟩
  · rw [← he, cancel]
  · let w := G.neighbor v i
    calc
      t v + t w = (t v + localTag v a + localTag v a) + t w := by rw [cancel]
      _ = shift (v, i) + localTag v a + localTag w b + (t w + t w) := by
        rw [he]
        dsimp only [w]
        abel
      _ = _ := by rw [binary, add_zero]

end Cslib.Circuits.Frontier.ShrinkPacking
