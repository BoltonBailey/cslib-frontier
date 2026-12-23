/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.Listing

/-!
# The list of a compressed row as a program enumerates it

A program names the positions of a compressed row by numbers. The candidates of a group are the
numbers of the old list and then those of the terms of the increment. A candidate is a
*representative* if it has a position and no smaller candidate has the same one. The positions of
the new list are the representatives that a test keeps. The test may err between the threshold and
twice the threshold, so it needs approximate sizes only.

## Main definitions

* `Cslib.RowCompression.PosList`: the numbers below `N` list the positions of a row.
* `Cslib.RowCompression.candPos`: the candidates of a group.
* `Cslib.RowCompression.IsRep`: representatives.
* `Cslib.RowCompression.nthPos`: the positions of the candidates that are kept.

## Main results

* `Cslib.RowCompression.PosList.reps`: the representatives list the row with the increment.
* `Cslib.RowCompression.PosList.kept`: the candidates that are kept list the compressed row.
* `Cslib.RowCompression.PosList.threshold_eq`, `Cslib.RowCompression.PosList.newDefault_eq`,
  `Cslib.RowCompression.PosList.firstRank_eq`: order statistics of guarded values.
-/

public section

namespace Cslib.RowCompression

open Finset

variable {ι : Type*}

/-- The numbers below `N`, at the positions `pos`, list the row `w` with the default `z` on `s`. -/
structure PosList (s : Finset ι) (z : ℝ) (w : ι → Fin 2 → ℝ) (N : ℕ) (pos : ℕ → Option ι) :
    Prop where
  inj : ∀ o < N, ∀ o' < N, ∀ y, pos o = some y → pos o' = some y → o = o'
  mem : ∀ o < N, ∀ y, pos o = some y → y ∈ s
  cover : ∀ y, (∀ o < N, pos o ≠ some y) → w y = defaultEntry z

/-- Every entry different from the default has one listed position. -/
theorem PosList.existsUnique_of_ne_default {s : Finset ι} {z : ℝ} {w : ι → Fin 2 → ℝ}
    {N : ℕ} {pos : ℕ → Option ι} (h : PosList s z w N pos) {y : ι}
    (hy : w y ≠ defaultEntry z) : ∃! i : Fin N, pos i.val = some y := by
  classical
  have hp : ∃ i < N, pos i = some y := by
    by_contra! hnone
    exact hy (h.cover y hnone)
  obtain ⟨i, hi, hiy⟩ := hp
  exact ⟨⟨i, hi⟩, hiy, fun j hj => Fin.ext (h.inj j.val j.isLt i hi y hj hiy)⟩

/-- The candidates of a group: an old list of length `N`, and new terms. -/
@[expose] def candPos (N : ℕ) (old new : ℕ → Option ι) (c : ℕ) : Option ι :=
  if c < N then old c else new (c - N)

/-- A candidate that has a position, which no smaller candidate has. -/
@[expose] def IsRep (pos : ℕ → Option ι) (c : ℕ) : Prop :=
  pos c ≠ none ∧ ∀ c' < c, pos c' ≠ pos c

open Classical in
/-- The candidate number `o` with a property, below `N`. -/
@[expose] noncomputable def nthCand (N : ℕ) (p : ℕ → Prop) (o : ℕ) : Option ℕ :=
  ((List.range N).filter fun c => decide (p c))[o]?

/-- The position of the candidate number `o` with a property. -/
@[expose] noncomputable def nthPos (N : ℕ) (p : ℕ → Prop) (pos : ℕ → Option ι) (o : ℕ) :
    Option ι :=
  (nthCand N p o).bind pos

theorem nthCand_spec {N : ℕ} {p : ℕ → Prop} {o c : ℕ} (h : nthCand N p o = some c) :
    c < N ∧ p c := by
  classical
  have hm := List.mem_of_getElem? h
  rw [List.mem_filter] at hm
  exact ⟨List.mem_range.1 hm.1, by simpa using hm.2⟩

/-- Different numbers name different candidates. -/
private theorem nthCand_inj {N : ℕ} {p : ℕ → Prop} {o o' c : ℕ} (h : nthCand N p o = some c)
    (h' : nthCand N p o' = some c) : o = o' := by
  classical
  have hnd : ((List.range N).filter fun c => decide (p c)).Nodup :=
    List.nodup_range.filter _
  obtain ⟨ho, hc⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨ho', hc'⟩ := List.getElem?_eq_some_iff.1 h'
  exact (hnd.getElem_inj_iff).1 (hc.trans hc'.symm)

open Classical in
/-- The candidates below `N` with the property, as a filtered list and as a filtered range. -/
private theorem length_filter_range (N : ℕ) (p : ℕ → Prop) :
    ((List.range N).filter fun c => decide (p c)).length = #{c ∈ range N | p c} := by
  rw [← List.countP_eq_length_filter, ← List.toFinset_range, List.nodup_range.card_eq_countP]

open Classical in
/-- Every candidate with the property below `N` has a number. -/
private theorem exists_nthCand {N : ℕ} {p : ℕ → Prop} {c : ℕ} (hc : c < N) (hp : p c) :
    ∃ o < #{c ∈ range N | p c}, nthCand N p o = some c := by
  have hm : c ∈ (List.range N).filter fun c => decide (p c) := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.2 hc, by simpa using hp⟩
  obtain ⟨o, ho, hoc⟩ := List.getElem_of_mem hm
  exact ⟨o, ho.trans_eq (length_filter_range N p), List.getElem?_eq_some_iff.2 ⟨ho, hoc⟩⟩

open Classical in
/-- The number of the candidate `c` is the number of smaller candidates with the property. -/
private theorem nthCand_count {N : ℕ} {p : ℕ → Prop} {c : ℕ} (hc : c < N) (hp : p c) :
    nthCand N p #{c' ∈ range c | p c'} = some c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hc
  unfold nthCand
  rw [show c + k + 1 = c + (k + 1) by omega, List.range_add, List.filter_append,
    List.range_succ_eq_map, List.map_cons, List.filter_cons, ← length_filter_range]
  simp [hp]

open Classical in
/-- **The number of a candidate**: the candidate number `o` is `c` exactly when `c` is below `N`,
has the property, and `o` candidates below `c` have it. -/
theorem nthCand_eq_some_iff {N : ℕ} {p : ℕ → Prop} {o c : ℕ} :
    nthCand N p o = some c ↔ c < N ∧ p c ∧ #{c' ∈ range c | p c'} = o := by
  constructor
  · intro h
    obtain ⟨hc, hp⟩ := nthCand_spec h
    exact ⟨hc, hp, nthCand_inj (nthCand_count hc hp) h⟩
  · rintro ⟨hc, hp, rfl⟩
    exact nthCand_count hc hp

namespace PosList

variable {s : Finset ι} {z ρ : ℝ} {w : ι → Fin 2 → ℝ} {N n k K : ℕ} {pos : ℕ → Option ι}

/-- The candidates with a position, as a list of the row. -/
theorem lists (h : PosList s z w N pos) : Lists s z w
    (univ : Finset {o : Fin N // (pos o.val).isSome}) fun o => (pos o.val.val).get o.property where
  inj := by
    intro o _ o' _ he
    refine Subtype.ext (Fin.ext (h.inj _ o.val.isLt _ o'.val.isLt _
      (Option.some_get o.property).symm ?_))
    exact (Option.some_get o'.property).symm.trans (congrArg some he.symm)
  mem o _ := h.mem _ o.val.isLt _ (Option.some_get o.property).symm
  cover y hy := h.cover y fun o ho hp => hy ⟨⟨o, ho⟩, by simp [hp]⟩ (mem_univ _) (by simp [hp])

/-- **The representatives** of the old list and the terms list the row with the increment. -/
theorem reps (h : PosList s z w N pos) {T : ℕ} {new : ℕ → Option ι} {Δ : ι → Fin 2 → ℝ}
    (hmem : ∀ e < T, ∀ y, new e = some y → y ∈ s)
    (hΔ : ∀ y, (∀ e < T, new e ≠ some y) → Δ y = 0) [DecidablePred (IsRep (candPos N pos new))] :
    PosList s z (w + Δ) (N + T) fun c =>
      if IsRep (candPos N pos new) c then candPos N pos new c else none where
  inj := by
    intro c hc c' hc' y hy hy'
    split_ifs at hy with h₁
    split_ifs at hy' with h₂
    rcases lt_trichotomy c c' with hlt | rfl | hlt
    · exact absurd (hy.trans hy'.symm) (h₂.2 c hlt)
    · rfl
    · exact absurd (hy'.trans hy.symm) (h₁.2 c' hlt)
  mem c hc y hy := by
    split_ifs at hy with h₁
    unfold candPos at hy
    split_ifs at hy with hcN
    · exact h.mem c hcN y hy
    · exact hmem _ (by omega) y hy
  cover y hy := by
    -- no candidate is at `y`: the first one would be a representative
    have hno : ∀ c < N + T, candPos N pos new c ≠ some y := by
      intro c
      induction c using Nat.strong_induction_on with
      | _ c ih =>
        intro hc hcy
        refine hy c hc ?_
        rw [ite_eq_left ⟨by rw [hcy]; simp, fun c' hc' he => ih c' hc' (by omega) (he.trans hcy)⟩,
          hcy]
    have h₁ : ∀ o < N, pos o ≠ some y := fun o ho he => hno o (by omega) (by
      rw [candPos, ite_eq_left ho, he])
    have h₂ : ∀ e < T, new e ≠ some y := fun e he hp => hno (N + e) (by omega) (by
      rw [candPos, ite_eq_right (by omega), Nat.add_sub_cancel_left, hp])
    rw [Pi.add_apply, h.cover y h₁, hΔ y h₂, add_zero]

open Classical in
/-- **The candidates that are kept** list the compressed row, if all candidates of size above twice
the threshold are kept, and only candidates of size above the threshold. -/
theorem kept (h : PosList s z w N pos) (hz : 0 ≤ z) (hn : 0 < n) {p : ℕ → Prop}
    (hp : ∀ c < N, p c → ∃ y, pos c = some y ∧ threshold s n ρ z w < entrySize (w y))
    (hkeep : ∀ c < N, ∀ y, pos c = some y → 2 * threshold s n ρ z w < entrySize (w y) → p c) :
    PosList s (newDefault s n K ρ z w) (update s n K ρ z w) n (nthPos N p pos) where
  inj := by
    intro o _ o' _ y hy hy'
    obtain ⟨c, hc, hcy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨c', hc', hcy'⟩ := Option.bind_eq_some_iff.1 hy'
    obtain rfl := h.inj c (nthCand_spec hc).1 c' (nthCand_spec hc').1 y hcy hcy'
    exact nthCand_inj hc hc'
  mem o _ y hy := by
    obtain ⟨c, hc, hcy⟩ := Option.bind_eq_some_iff.1 hy
    exact h.mem c (nthCand_spec hc).1 y hcy
  cover y hy := by
    let R : Finset {c : Fin N // (pos c.val).isSome} := univ.filter fun c => p c.val.val
    have hR := h.lists.update (n := n) (K := K) (ρ := ρ) (R' := R) hz (filter_subset _ _)
      fun c _ hc =>
        mem_filter.2 ⟨mem_univ _, hkeep c.val.val c.val.isLt _ (Option.some_get c.property).symm hc⟩
    have hcard : #R < n := by
      refine (card_le_card_of_injOn _ ?_ hR.inj).trans_lt
        (card_candidates_lt (s := s) (ρ := ρ) (z := z) (w := w) hn)
      intro c hc
      obtain ⟨y', hcy, hsize⟩ := hp c.val.val c.val.isLt (mem_filter.1 hc).2
      have hpos := Option.some_inj.1 ((Option.some_get c.property).trans hcy)
      exact mem_filter.2 ⟨hR.mem c hc, by simpa only [hpos] using hsize⟩
    have hcount : #{c ∈ range N | p c} ≤ #R := by
      refine card_le_card_of_surjOn (fun c => c.val.val) ?_
      intro c hc
      obtain ⟨hcN, hpc⟩ := mem_filter.1 hc
      have hcN := mem_range.1 hcN
      obtain ⟨y', hcy, _⟩ := hp c hcN hpc
      exact ⟨⟨⟨c, hcN⟩, by simp [hcy]⟩, mem_filter.2 ⟨mem_univ _, hpc⟩, rfl⟩
    refine hR.cover y fun c hc hcy => ?_
    obtain ⟨o, ho, hoc⟩ := exists_nthCand c.val.isLt (mem_filter.1 hc).2
    exact hy o (ho.trans (hcount.trans_lt hcard)) (by
      rw [nthPos, hoc, Option.bind_some, ← hcy]
      exact (Option.some_get c.property).symm)

/-- The list of a clamped row. -/
theorem clamp {a : State ι} (h : PosList s a.defaultValue a.row N pos) (hz : 0 ≤ a.defaultValue)
    {B : ℝ} (hB : 0 ≤ B) :
    PosList s (clampState B a).defaultValue (clampState B a).row N pos where
  inj := h.inj
  mem := h.mem
  cover y hy := by
    have := h.lists.clamp hz hB
    refine this.cover y fun o _ he => hy o.val.val o.val.isLt ?_
    rw [← he]
    exact (Option.some_get o.property).symm

/-- The list of the zero row. -/
theorem zero : PosList s 0 (0 : ι → Fin 2 → ℝ) N fun _ => none where
  inj := by simp
  mem := by simp
  cover y _ := by
    funext ν
    simp [defaultEntry]

open Classical in
/-- The value at a candidate, zero without a position. -/
@[expose] noncomputable def guarded (pos : ℕ → Option ι) (f : ι → ℝ) (c : ℕ) : ℝ :=
  (pos c).elim 0 f

theorem kthLargest_eq (h : PosList s z w N pos) (hz : 0 ≤ z) (hk : 0 < k) {f : (Fin 2 → ℝ) → ℝ}
    (hf : f (defaultEntry z) ≤ z) : max z (kthLargest k s fun y => f (w y)) =
      max z (kthLargest k (range N) (guarded pos fun y => f (w y))) := by
  classical
  rw [h.lists.max_kthLargest hz hk hf]
  congr 1
  let e : {o : Fin N // (pos o.val).isSome} ↪ ℕ :=
    ⟨fun o => o.val.val, fun _ _ he => Subtype.ext (Fin.ext he)⟩
  have he : (range N).preimage e e.injective.injOn = univ := by
    ext o
    exact ⟨fun _ => mem_univ _, fun _ => mem_preimage.mpr (mem_range.mpr o.val.isLt)⟩
  have hoff : ∀ c ∈ range N, c ∉ Set.range e → guarded pos (fun y => f (w y)) c ≤ 0 := by
    intro c hc hnot
    cases hpos : pos c with
    | none => simp [guarded, hpos]
    | some y => exact (hnot ⟨⟨⟨c, mem_range.mp hc⟩, by simp [hpos]⟩, rfl⟩).elim
  rw [← kthLargest_preimage e hk (range N) _ hoff, he]
  refine kthLargest_congr fun o _ => ?_
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp o.property
  change f (w ((pos o.val.val).get o.property)) = guarded pos (fun y => f (w y)) o.val.val
  simp [guarded, hy]

/-- **The threshold** from the guarded sizes of the candidates. -/
theorem threshold_eq (h : PosList s z w N pos) (hz : 0 ≤ z) (hn : 0 < n) : threshold s n ρ z w =
    max z (max ρ (kthLargest n (range N) (guarded pos fun y => entrySize (w y)))) := by
  rw [threshold, max_left_comm, h.kthLargest_eq hz hn (by rw [entrySize_defaultEntry hz]),
    max_left_comm]

/-- **The new default** from the guarded entries of the candidates. -/
theorem newDefault_eq (h : PosList s z w N pos) (hz : 0 ≤ z) (hK : 0 < K) :
    newDefault s n K ρ z w = max (threshold s n ρ z w)
      (min (max z (kthLargest K (range N) (guarded pos fun y => w y 0)))
        (3 * threshold s n ρ z w)) := by
  rw [newDefault, h.kthLargest_eq (f := fun v => v 0) hz hK (by simp [defaultEntry])]

/-- **The first rank** from the guarded entries of the candidates. -/
theorem firstRank_eq (h : PosList s z w N pos) (hz : 0 ≤ z) (hK : 0 < K) :
    firstRank s K z w = max z (kthLargest K (range N) (guarded pos fun y => w y 0)) := by
  rw [firstRank, h.kthLargest_eq (f := fun v => v 0) hz hK (by simp [defaultEntry])]

end PosList

end Cslib.RowCompression
