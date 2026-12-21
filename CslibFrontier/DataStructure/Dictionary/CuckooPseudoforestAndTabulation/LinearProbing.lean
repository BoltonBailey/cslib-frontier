/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import Mathlib.Data.Fintype.Card

/-!
# Open-Addressed Linear Probing: Order Invariance and Cyclic Overflow Pigeonhole

Zero-`Real`, computable model of open-addressed linear probing on a cyclic table `Fin m`:

1. **Knuth insertion-order invariance** (`linearProbeOccupiedList_perm`): the final set of
   occupied slots depends only on the multiset of raw hash values, not their insertion order.
2. **Cyclic-interval overflow pigeonhole** (`mem_linearProbeOccupiedList_of_overflow`): if at
   least `a + extra` raw hashes land in a cyclic interval of length `a`, then all `extra` slots
   immediately following the interval are occupied.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot`: cyclic slot offset
  `(start + off) mod m`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.skipOccupiedAux`: bounded forward scan
  counting consecutive occupied slots.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeInsertSlot`,
  `linearProbeOccupiedList`: single-step and sequential linear-probing occupancy.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbingProbes`: unsuccessful probe
  count (`1` plus skipped occupied slots).

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.cyclicSlot_add`: additive composition of
  cyclic slot offsets.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.le_skipOccupiedAux_of_forall_mem`: lower
  bound on skipped slots from a contiguous occupied run.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.linearProbeOccupiedList_perm`: Knuth
  insertion-order invariance.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.mem_linearProbeOccupiedList_of_overflow`:
  cyclic-interval overflow pigeonhole lemma.

## Implementation notes

* `skipOccupiedAux` takes an explicit fuel parameter initialized to `m` so termination is
  structural and fully computable; its specification is captured by the private `Prop`-valued
  structures `SkipOccupiedSpec` and `FirstFreeSpec`.
* `linearProbeOccupiedList_perm` is proved via `List.Perm.foldl_eq` by establishing right
  commutativity of `linearProbeInsertSlot`, splitting on whether two insertions collide on their
  first free slot (`cyclicSlot_skipOccupied_insert_eq`) or land in distinct free slots.
* `mem_linearProbeOccupiedList_of_overflow` argues by contradiction on the inductive invariant
  `card_inter_window_ge_of_notMem`: if an overflow slot `start + a + j` remains free, every hash
  landing in `[start, start + a)` must settle strictly before that barrier.

## References

* [PaghPaghRuzic2009]
* [PatrascuThorup2010]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

section Table

variable (m : ℕ) [NeZero m]

/-- Cyclic slot offset `(start + off) mod m` in a table of size `m` (`[NeZero m]`). -/
@[expose] def cyclicSlot (start : Fin m) (off : ℕ) : Fin m :=
  ⟨(start.val + off) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- Bounded forward scan counting consecutive occupied slots starting at `start`. -/
@[expose] def skipOccupiedAux (occ : Finset (Fin m)) (start : Fin m) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if cyclicSlot m start acc ∈ occ then skipOccupiedAux occ start fuel (acc + 1) else acc

/-- Insert one raw hash slot `h : Fin m` into `occ` at the first unoccupied cyclic slot. -/
@[expose] def linearProbeInsertSlot (occ : Finset (Fin m)) (h : Fin m) : Finset (Fin m) :=
  insert (cyclicSlot m h (skipOccupiedAux m occ h m 0)) occ

/-- Sequentially insert a list of raw hash values into an empty table of size `m`. -/
@[expose] def linearProbeOccupiedList (hs : List (Fin m)) : Finset (Fin m) :=
  hs.foldl (linearProbeInsertSlot m) ∅

/-- Cyclic slot shifts compose additively: shifting by `a + b` equals shifting by `a` then `b`. -/
theorem cyclicSlot_add (start : Fin m) (a b : ℕ) :
    cyclicSlot m start (a + b) = cyclicSlot m (cyclicSlot m start a) b :=
  Fin.ext (by simp [cyclicSlot, Nat.add_assoc])

private theorem cyclicSlot_add_right_mod (start : Fin m) (a : ℕ) :
    cyclicSlot m start (a + m) = cyclicSlot m start a :=
  Fin.ext (by simp [cyclicSlot, ← Nat.add_assoc])

private theorem cyclicSlot_surj (start s : Fin m) :
    ∃ j < m, cyclicSlot m start j = s :=
  ⟨(m + s.val - start.val) % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m)), Fin.ext <| by
    simp [cyclicSlot, show start.val + (m + s.val - start.val) = m + s.val by omega,
      Nat.mod_eq_of_lt s.isLt]⟩

/-- Specification of the bounded cyclic scan `skipOccupiedAux m occ start fuel acc`. -/
private structure SkipOccupiedSpec (occ : Finset (Fin m))
    (start : Fin m) (fuel acc : ℕ) : Prop where
  /-- The returned offset is at least the starting accumulator. -/
  ge_acc : acc ≤ skipOccupiedAux m occ start fuel acc
  /-- The scan advances by at most `fuel` steps. -/
  le_add_fuel : skipOccupiedAux m occ start fuel acc ≤ acc + fuel
  /-- Every intermediate offset strictly before the returned offset is occupied. -/
  mem_of_lt : ∀ j, acc ≤ j → j < skipOccupiedAux m occ start fuel acc →
    cyclicSlot m start j ∈ occ
  /-- If the scan stops before exhausting `fuel`, the stopping slot is unoccupied. -/
  notMem_of_lt : skipOccupiedAux m occ start fuel acc < acc + fuel →
    cyclicSlot m start (skipOccupiedAux m occ start fuel acc) ∉ occ

/-- First-free-slot specification of `skipOccupiedAux m occ start m 0` when `occ` is not full. -/
private structure FirstFreeSpec (occ : Finset (Fin m)) (start : Fin m) : Prop where
  /-- The first free offset is strictly less than the table size `m`. -/
  lt_size : skipOccupiedAux m occ start m 0 < m
  /-- The slot at the returned offset is unoccupied. -/
  notMem : cyclicSlot m start (skipOccupiedAux m occ start m 0) ∉ occ
  /-- Every strictly earlier cyclic slot from `start` is already occupied. -/
  mem_of_lt : ∀ j < skipOccupiedAux m occ start m 0, cyclicSlot m start j ∈ occ

private theorem skipOccupiedAux_spec (occ : Finset (Fin m)) (start : Fin m) :
    ∀ fuel acc : ℕ, SkipOccupiedSpec m occ start fuel acc
  | 0, _ => ⟨le_rfl, le_rfl, fun _ h1 h2 => absurd h2 (not_lt.mpr h1),
      fun h => absurd h (lt_irrefl _)⟩
  | fuel + 1, acc => by
    by_cases hmem : cyclicSlot m start acc ∈ occ
    · obtain ⟨h1, h2, h3, h4⟩ := skipOccupiedAux_spec occ start fuel (acc + 1)
      have hrec : skipOccupiedAux m occ start (fuel + 1) acc =
          skipOccupiedAux m occ start fuel (acc + 1) := by simp [skipOccupiedAux, hmem]
      exact ⟨by omega, by omega,
        fun j hj1 hj2 => if h : j = acc then h ▸ hmem else h3 j (by omega) (hrec ▸ hj2),
        fun hlt => hrec ▸ h4 (by omega)⟩
    · have hr : skipOccupiedAux m occ start (fuel + 1) acc = acc := by simp [skipOccupiedAux, hmem]
      exact ⟨by omega, by omega, fun _ _ _ => by omega, fun _ => by rwa [hr]⟩

private theorem skipOccupiedAux_eq_of_first_free (occ : Finset (Fin m))
    (start : Fin m) {d : ℕ} (hd : d < m) (hfree : cyclicSlot m start d ∉ occ)
    (hprev : ∀ j < d, cyclicSlot m start j ∈ occ) :
    skipOccupiedAux m occ start m 0 = d := by
  obtain ⟨_, hle, hmem, hnot⟩ := skipOccupiedAux_spec m occ start m 0
  exact le_antisymm (le_of_not_gt fun h => hfree (hmem d (Nat.zero_le _) h))
    (le_of_not_gt fun h => hnot (by omega) (hprev _ h))

private theorem firstFree_of_notMem {occ : Finset (Fin m)} (start : Fin m)
    {s : Fin m} (hs : s ∉ occ) : FirstFreeSpec m occ start := by
  obtain ⟨j₀, hj₀, rfl⟩ := cyclicSlot_surj m start s
  obtain ⟨_, hle, hmem, hnot⟩ := skipOccupiedAux_spec m occ start m 0
  have hlt : skipOccupiedAux m occ start m 0 < m :=
    lt_of_le_of_ne (by omega) fun heq => hs (hmem j₀ (Nat.zero_le _) (by omega))
  exact ⟨hlt, hnot (by omega), fun j hj => hmem j (Nat.zero_le _) hj⟩

private theorem skipOccupiedAux_lt_of_card_lt (occ : Finset (Fin m))
    (start : Fin m) (hcard : occ.card < m) :
    FirstFreeSpec m occ start := by
  have hpos : 0 < occᶜ.card := by simp only [Finset.card_compl, Fintype.card_fin]; omega
  exact firstFree_of_notMem m start (Finset.mem_compl.mp (Finset.card_pos.mp hpos).choose_spec)

/-- If the first `t ≤ m` cyclic slots from `start` are occupied, then `skipOccupiedAux` advances
by at least `t`. -/
theorem le_skipOccupiedAux_of_forall_mem (occ : Finset (Fin m))
    (start : Fin m) {t : ℕ} (ht : t ≤ m) (hmem : ∀ j < t, cyclicSlot m start j ∈ occ) :
    t ≤ skipOccupiedAux m occ start m 0 :=
  le_of_not_gt fun h => (skipOccupiedAux_spec m occ start m 0).notMem_of_lt (by omega) (hmem _ h)

/-- Coalescing-cluster step: when `sa` is the first free slot from `x` in `occ` and `ds` is the
first free offset from `sa` in `insert sa occ`, scanning from `x` in `insert sa occ` lands at
`cyclicSlot m sa ds`. -/
private theorem cyclicSlot_skipOccupied_insert_eq {occ : Finset (Fin m)} {sa x : Fin m} {dx : ℕ}
    (hxeq : cyclicSlot m x dx = sa)
    (hxprev : ∀ j < dx, cyclicSlot m x j ∈ occ)
    (hfree_sa : FirstFreeSpec m (insert sa occ) sa) :
    cyclicSlot m x (skipOccupiedAux m (insert sa occ) x m 0) =
      cyclicSlot m sa (skipOccupiedAux m (insert sa occ) sa m 0) := by
  set ds := skipOccupiedAux m (insert sa occ) sa m 0
  have hsum_lt : dx + ds < m := lt_of_not_ge fun hge => by
    have heq : cyclicSlot m sa ds = cyclicSlot m x (dx + ds - m) := by
      rw [← hxeq, ← cyclicSlot_add, ← cyclicSlot_add_right_mod m x (dx + ds - m),
        Nat.sub_add_cancel hge]
    exact hfree_sa.notMem <| heq.symm ▸ Finset.mem_insert_of_mem
      (hxprev _ (Nat.sub_lt_right_of_lt_add hge (Nat.add_lt_add_left hfree_sa.lt_size dx)))
  rw [skipOccupiedAux_eq_of_first_free m (insert sa occ) x hsum_lt
    (by simpa only [cyclicSlot_add, hxeq] using hfree_sa.notMem) fun j hj =>
      if hjx : j < dx then Finset.mem_insert_of_mem (hxprev j hjx)
      else by
        rw [show j = dx + (j - dx) by omega, cyclicSlot_add, hxeq]
        exact hfree_sa.mem_of_lt (j - dx) (by omega),
    cyclicSlot_add, hxeq]

private theorem linearProbeInsertSlot_comm (occ : Finset (Fin m)) (a b : Fin m) :
    linearProbeInsertSlot m (linearProbeInsertSlot m occ a) b =
      linearProbeInsertSlot m (linearProbeInsertSlot m occ b) a := by
  by_cases hcard : occ.card + 2 ≤ m
  · have hfa := skipOccupiedAux_lt_of_card_lt m occ a (by omega)
    have hfb := skipOccupiedAux_lt_of_card_lt m occ b (by omega)
    set sa := cyclicSlot m a (skipOccupiedAux m occ a m 0) with hsa
    set sb := cyclicSlot m b (skipOccupiedAux m occ b m 0) with hsb
    by_cases hs : sa = sb
    · have hfs := skipOccupiedAux_lt_of_card_lt m (insert sa occ) sa
        ((Finset.card_insert_of_notMem hfa.notMem).symm ▸ by omega)
      simp only [linearProbeInsertSlot, ← hsa, ← hsb, ← hs]
      rw [cyclicSlot_skipOccupied_insert_eq m hs.symm hfb.mem_of_lt hfs,
        cyclicSlot_skipOccupied_insert_eq m rfl hfa.mem_of_lt hfs]
    · have hskip : ∀ {x y}, FirstFreeSpec m occ x →
          cyclicSlot m x (skipOccupiedAux m occ x m 0) ≠ y →
          skipOccupiedAux m (insert y occ) x m 0 = skipOccupiedAux m occ x m 0 := fun hfx hne =>
        skipOccupiedAux_eq_of_first_free m _ _ hfx.lt_size
          (fun hm => (Finset.mem_insert.mp hm).elim hne hfx.notMem)
          (fun j hj => Finset.mem_insert_of_mem (hfx.mem_of_lt j hj))
      simp only [linearProbeInsertSlot, ← hsa, ← hsb, hskip hfb (Ne.symm hs), hskip hfa hs]
      exact Finset.insert_comm sb sa occ
  · have hstep : ∀ x, linearProbeInsertSlot m occ x = Finset.univ := fun x =>
      Finset.eq_univ_of_card _ <| le_antisymm (Finset.card_le_univ _) <|
        (Fintype.card_fin m).trans_le <| if hlt : occ.card < m then
          (by omega : m ≤ occ.card + 1).trans_eq
            (Finset.card_insert_of_notMem (skipOccupiedAux_lt_of_card_lt m occ x hlt).notMem).symm
        else (by omega : m ≤ occ.card).trans (Finset.card_le_card (Finset.subset_insert _ occ))
    rw [hstep a, hstep b]
    simp [linearProbeInsertSlot]

/-- **Knuth Insertion-Order Invariance:** permuting `hs` preserves `linearProbeOccupiedList`. -/
theorem linearProbeOccupiedList_perm {hs₁ hs₂ : List (Fin m)}
    (hp : hs₁.Perm hs₂) :
    linearProbeOccupiedList m hs₁ = linearProbeOccupiedList m hs₂ :=
  letI : RightCommutative (linearProbeInsertSlot m) := ⟨linearProbeInsertSlot_comm m⟩
  hp.foldl_eq ∅

private theorem subset_foldl_linearProbeInsertSlot :
    ∀ (hs : List (Fin m)) (occ : Finset (Fin m)), occ ⊆ hs.foldl (linearProbeInsertSlot m) occ
  | [], _ => Finset.Subset.rfl
  | _ :: rest, _ => (Finset.subset_insert _ _).trans (subset_foldl_linearProbeInsertSlot rest _)

/-- Inductive barrier invariant for overflow pigeonhole: while the barrier slot
`cyclicSlot m start (a + j)` stays unoccupied, every inserted hash landing in `[start, start + a)`
settles inside `[start, start + a + j)` and increases the intersection cardinality by `1`. -/
private theorem card_inter_window_ge_of_notMem (start : Fin m) {a j : ℕ} :
    ∀ (l : List (Fin m)) (occ : Finset (Fin m)),
      cyclicSlot m start (a + j) ∉ l.foldl (linearProbeInsertSlot m) occ →
      (occ ∩ (Finset.range (a + j)).image (cyclicSlot m start)).card +
        (l.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length ≤
        (l.foldl (linearProbeInsertSlot m) occ ∩
          (Finset.range (a + j)).image (cyclicSlot m start)).card
  | [], _, _ => by simp
  | h :: rest, occ, hslot => by
    have hih := card_inter_window_ge_of_notMem start rest (linearProbeInsertSlot m occ h) hslot
    have hslot' : cyclicSlot m start (a + j) ∉ linearProbeInsertSlot m occ h :=
      fun hm => hslot (subset_foldl_linearProbeInsertSlot m rest _ hm)
    have hfh := firstFree_of_notMem m h fun hm => hslot' (Finset.mem_insert_of_mem hm)
    rw [List.filter_cons]
    split_ifs with hhI
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true hhI)
      have ht_lt := Finset.mem_range.mp ht
      have hδ : cyclicSlot m (cyclicSlot m start t) (a + j - t) = cyclicSlot m start (a + j) := by
        rw [← cyclicSlot_add, Nat.add_sub_of_le (by omega)]
      have hdh : skipOccupiedAux m occ (cyclicSlot m start t) m 0 < a + j - t :=
        lt_of_not_ge fun hge => hslot' <| (eq_or_lt_of_le hge).elim
          (fun heq => hδ ▸ heq ▸ Finset.mem_insert_self _ occ)
          (fun hlt => hδ ▸ Finset.mem_insert_of_mem (hfh.mem_of_lt _ hlt))
      rw [linearProbeInsertSlot, Finset.insert_inter_of_mem
          (Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (by omega), cyclicSlot_add m start t _⟩),
        Finset.card_insert_of_notMem fun hm => hfh.notMem (Finset.mem_inter.mp hm).1] at hih
      simp only [List.foldl_cons, List.length_cons, linearProbeInsertSlot] at hih ⊢; omega
    · exact (Nat.add_le_add_right (Finset.card_le_card
        (Finset.inter_subset_inter_right (Finset.subset_insert _ occ))) _).trans hih

/-- **Cyclic-Interval Overflow Pigeonhole Lemma:** if at least `a + extra` hashes land in the
cyclic interval of length `a` at `start`, then every overflow slot `cyclicSlot m start (a + j)`
(`j < extra`) is occupied in `linearProbeOccupiedList m hs`. -/
theorem mem_linearProbeOccupiedList_of_overflow
    (hs : List (Fin m)) (start : Fin m) {a extra : ℕ}
    (hover : a + extra ≤
      (hs.filter fun h => decide (h ∈ (Finset.range a).image (cyclicSlot m start))).length)
    {j : ℕ} (hj : j < extra) :
    cyclicSlot m start (a + j) ∈ linearProbeOccupiedList m hs := by
  by_contra hnot
  have hbound := card_inter_window_ge_of_notMem m start hs ∅ hnot
  have hleW := (Finset.card_le_card
    (Finset.inter_subset_right (s₁ := linearProbeOccupiedList m hs))).trans
    ((Finset.card_image_le (f := cyclicSlot m start)).trans (Finset.card_range (a + j)).le)
  simp only [linearProbeOccupiedList, Finset.empty_inter, Finset.card_empty,
    Nat.zero_add] at hbound hleW; omega

end Table

/-- Unsuccessful probe count (`1` plus skipped occupied slots) for query `q` after `keys`. -/
@[expose] def linearProbingProbes {K : Type*} (m : ℕ) [NeZero m]
    (h : K → Fin m) (keys : List K) (q : K) : ℕ :=
  skipOccupiedAux m (linearProbeOccupiedList m (keys.map h)) (h q) m 0 + 1

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
