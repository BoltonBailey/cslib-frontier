/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.GetD

/-!
# Dependency DAGs, Minimal Overflow Dichotomy, and BFS Spanning-Tree Witnesses

Purely deterministic open-addressed probe-count decomposition following [SchmidtSiegel1990]
(Theorem 1 and Appendix A, Lemma A): any `OrderedTableRep π s T` decomposes `probeCount T u (π u)`
into normal-regime (`w ∈ [1, L)`) and overflow-regime (`w ∈ [L, 2 * L)`) breadth-first-search
(`BFS`) spanning-tree witnesses (`HasBFSWitness`).

## Main definitions

* `Cslib.DataStructure.Dictionary.DoubleHashing.probeAt`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.bfsQueue`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.bfsStep`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.bfsWitnessFor`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.HasBFSWitness`: probe indexing, prefix-indexed BFS
  slot queue, per-step constraint, and size-`w` BFS dependency witness.

## Main results

* `Cslib.DataStructure.Dictionary.DoubleHashing.probeAt_eq_of_lt`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.card_toFinset_bfsQueue_le`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.probeCount_le_sum_hasBFSWitness`: probe indexing,
  queue cardinality bound, and deterministic pointwise probe-count upper bound by `HasBFSWitness`
  indicator sums.
-/

public section

namespace Cslib.DataStructure.Dictionary.DoubleHashing

open Cslib.DataStructure.Dictionary.UniformProbing
open scoped BigOperators

/-- Slot at step `i : ℕ` along `σ : Equiv.Perm (Fin m)` when `0 < m`. -/
@[expose] def probeAt {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) (i : ℕ) : Fin m :=
  σ ⟨i % m, Nat.mod_lt i hm⟩

private def probePrefix {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) (l : ℕ) : List (Fin m) :=
  (List.range l).map (probeAt hm σ)

/-- For `i < m`, `probeAt hm σ i` equals `σ ⟨i, hi⟩`. -/
theorem probeAt_eq_of_lt {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) {i : ℕ} (hi : i < m) :
    probeAt hm σ i = σ ⟨i, hi⟩ := by
  simp [probeAt, Nat.mod_eq_of_lt hi]

@[local simp]
private theorem length_probePrefix {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin m)) (l : ℕ) :
    (probePrefix hm σ l).length = l := by
  simp [probePrefix]

/-- Cumulative BFS slot queue at step `b ≤ w`, depending only on the first `b + 1` permutations
`σ : Fin (b + 1) → Equiv.Perm (Fin m)` and degree sequence `h`. -/
def bfsQueue {m : ℕ} (hm : 0 < m) (w : ℕ) (h : Fin (w + 1) → ℕ) :
    (b : ℕ) → b ≤ w → (Fin (b + 1) → Equiv.Perm (Fin m)) → List (Fin m)
  | 0, _, σ => probePrefix hm (σ 0) (h 0)
  | b + 1, hb, σ =>
    let q := bfsQueue hm w h b (Nat.le_of_succ_le hb) (Fin.init σ)
    q ++ ((probePrefix hm (σ (Fin.last (b + 1))) w).filter (· ∉ q)).take
      (h ⟨b + 1, Nat.succ_lt_succ hb⟩)

/-- The BFS queue at step `b ≤ w` has at most `∑ a, h a` distinct slots. -/
theorem card_toFinset_bfsQueue_le {m : ℕ} (hm : 0 < m) (w : ℕ) (h : Fin (w + 1) → ℕ)
    {b : ℕ} (hb : b ≤ w) (σ : Fin (b + 1) → Equiv.Perm (Fin m)) :
    (bfsQueue hm w h b hb σ).toFinset.card ≤ ∑ a : Fin (w + 1), h a := by
  have hlen : ∀ (b : ℕ) (hb : b ≤ w) (σ : Fin (b + 1) → Equiv.Perm (Fin m)),
      (bfsQueue hm w h b hb σ).length ≤
        ∑ i : Fin (b + 1), h (i.castLE (Nat.succ_le_succ hb)) := by
    intro b hb σ
    induction b with
    | zero => simp [bfsQueue]
    | succ b ih =>
      rw [bfsQueue, List.length_append, Fin.sum_univ_castSucc]
      exact Nat.add_le_add (ih (Nat.le_of_succ_le hb) (Fin.init σ)) (List.length_take_le _ _)
  have hsub : ∑ i : Fin (b + 1), h (i.castLE (Nat.succ_le_succ hb)) ≤ ∑ a : Fin (w + 1), h a := by
    rw [← Finset.sum_image (f := h) (g := Fin.castLE (Nat.succ_le_succ hb))
      (fun _ _ _ _ heq => Fin.castLE_injective _ heq)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  exact ((List.toFinset_card_le _).trans (hlen b hb σ)).trans hsub

/-- Local BFS step constraint for permutation `σ` landing at `slot_b` with tree degree `d` against
previously enqueued slots `q`. -/
@[expose] def bfsStep {m : ℕ} (hm : 0 < m) (w : ℕ) (q : List (Fin m)) (slot_b : Fin m)
    (d : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  probeAt hm σ d = slot_b ∨
    ∃ k_b : Fin w, ∃ j₁ : Fin w,
      j₁.val < k_b.val ∧ probeAt hm σ j₁.val ∈ q.toFinset ∧ probeAt hm σ k_b.val = slot_b

/-- Predicate that `(h, x)` satisfies all `w` BFS spanning-tree step constraints rooted at `x₀`
under permutation family `π`. -/
@[expose] def bfsWitnessFor {U m : ℕ} (hm : 0 < m) (π : Fin U → Equiv.Perm (Fin m))
    (x₀ : Fin U) (w : ℕ) (h : Fin (w + 1) → ℕ) (x : Fin w → Fin U) : Prop :=
  ∀ b : Fin w,
    let σ : Fin (w + 1) → Equiv.Perm (Fin m) := fun a => π (Fin.cases x₀ x a)
    let q := bfsQueue hm w h b.val b.isLt.le (fun i => σ (i.castLE (Nat.succ_le_succ b.isLt.le)))
    bfsStep hm w q (q.getD b.val ⟨0, hm⟩) (h b.succ) (π (x b))

/-- Existence of a size-`w` BFS dependency witness rooted at `x₀` over stored keys `D`
([SchmidtSiegel1990], Appendix A, Lemma A). -/
@[expose] def HasBFSWitness {U m : ℕ} (hm : 0 < m) (π : Fin U → Equiv.Perm (Fin m))
    (D : Finset (Fin U)) (x₀ : Fin U) (w : ℕ) : Prop :=
  ∃ h : Fin (w + 1) → ℕ, 1 ≤ h 0 ∧ (∑ a : Fin (w + 1), h a = w) ∧
    ∃ x : Fin w → Fin U, Function.Injective x ∧ (∀ b : Fin w, x b ∈ D.erase x₀) ∧
      bfsWitnessFor hm π x₀ w h x

section DependencyDAG

variable {U m : ℕ} {T : Table U m} {π : Fin U → Equiv.Perm (Fin m)} {s : Dictionary.State U}
  {r_ext : Fin U → ℕ}

private abbrev misses (T : Table U m) (π : Fin U → Equiv.Perm (Fin m)) (x : Fin U) : ℕ :=
  missedProbes (otherOccupiedSlots T x) (π x)

private def IsExtRank (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (s : Dictionary.State U) (u : Fin U) (r_ext : Fin U → ℕ) : Prop :=
  ∀ {x : Fin U}, x ∈ insert u (Dictionary.dom s) → ∀ {i : Fin m}, i.val < misses T π x →
    ∃ y ∈ (Dictionary.dom s).erase x, ∃ vy : ℕ, T (π x i) = some (y, vy) ∧ r_ext y < r_ext x

private theorem exists_extRank (hrep : OrderedTableRep π s T) (u : Fin U) :
    ∃ r_ext, IsExtRank T π s u r_ext := by
  classical
  obtain ⟨rank, hrank⟩ := hrep.exists_rank
  refine ⟨fun y => if y ∈ Dictionary.dom s then rank y else (Dictionary.dom s).sup rank + 1,
    fun {x} hx {i} hi => ?_⟩
  by_cases hx_dom : x ∈ Dictionary.dom s
  · obtain ⟨y, hy, vy, hT, hlt⟩ := hrank x hx_dom i hi
    exact ⟨y, hy, vy, hT, by simpa [Finset.mem_of_mem_erase hy, hx_dom] using hlt⟩
  · obtain rfl : x = u := by simpa [hx_dom] using hx
    obtain ⟨y, vy, hT, hyx⟩ := mem_otherOccupiedSlots_iff.mp
      ((le_missedProbes_iff_allOccupied (missedProbes_le _ _) (π x)).mp le_rfl i hi)
    have hy_dom := Dictionary.mem_dom_iff.mpr ⟨vy, (hrep.toTableRep.slot_spec _ y vy hT).1⟩
    exact ⟨y, Finset.mem_erase.mpr ⟨hyx, hy_dom⟩, vy, hT,
      by simpa [hy_dom, hx_dom, Nat.lt_succ_iff] using Finset.le_sup hy_dom⟩

private def directBlockers (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (r_ext : Fin U → ℕ) (x : Fin U) (r : ℕ) : Finset (Fin U) :=
  Finset.univ.filter fun y => r_ext y < r_ext x ∧
    ∃ i : Fin m, i.val < r ∧ i.val < misses T π x ∧ (T (π x i)).map Prod.fst = some y

private def depSet (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (r_ext : Fin U → ℕ) (x : Fin U) : Finset (Fin U) :=
  insert x ((directBlockers T π r_ext x m).attach.biUnion fun ⟨y, hy⟩ =>
    have : r_ext y < r_ext x := (Finset.mem_filter.mp hy).2.1
    depSet T π r_ext y)
termination_by r_ext x

private def partialDepSet (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (r_ext : Fin U → ℕ) (x : Fin U) (r : ℕ) : Finset (Fin U) :=
  (directBlockers T π r_ext x r).biUnion (depSet T π r_ext)

private theorem depSet_eq (x : Fin U) :
    depSet T π r_ext x = insert x (partialDepSet T π r_ext x m) := by
  rw [depSet, partialDepSet]
  simp [Finset.ext_iff]

private theorem self_mem_depSet (x : Fin U) : x ∈ depSet T π r_ext x :=
  depSet_eq x ▸ Finset.mem_insert_self x _

@[local simp]
private theorem partialDepSet_zero (x : Fin U) : partialDepSet T π r_ext x 0 = ∅ := by
  simp [partialDepSet, directBlockers]

private theorem directBlockers_eq_of_misses_le (x : Fin U) {r : ℕ} (hr : misses T π x ≤ r) :
    directBlockers T π r_ext x r = directBlockers T π r_ext x m := by
  ext y
  simp only [directBlockers, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun _ => exists_congr fun i =>
    ⟨fun ⟨_, h2, h3⟩ => ⟨i.isLt, h2, h3⟩, fun ⟨_, h2, h3⟩ => ⟨lt_of_lt_of_le h2 hr, h2, h3⟩⟩

private theorem mem_partialDepSet_of_mem_directBlockers {x y : Fin U} {r : ℕ}
    (hy : y ∈ directBlockers T π r_ext x r) : y ∈ partialDepSet T π r_ext x r :=
  Finset.mem_biUnion.mpr ⟨y, hy, self_mem_depSet y⟩

private theorem depSet_subset_of_closed {C : Finset (Fin U)}
    (hclosed : ∀ z ∈ C, directBlockers T π r_ext z m ⊆ C) {y : Fin U} (hy : y ∈ C) :
    depSet T π r_ext y ⊆ C := by
  induction y using (_root_.measure r_ext).wf.induction with
  | h y ih =>
    intro w hw
    rw [depSet_eq, Finset.mem_insert, partialDepSet, Finset.mem_biUnion] at hw
    exact hw.elim (· ▸ hy) fun ⟨z, hz, hwz⟩ =>
      ih z (Finset.mem_filter.mp hz).2.1 (hclosed y hy hz) hwz

private theorem rank_le_and_depSet_subset_of_mem_depSet (x : Fin U) :
    ∀ {z : Fin U}, z ∈ depSet T π r_ext x →
      r_ext z ≤ r_ext x ∧ depSet T π r_ext z ⊆ depSet T π r_ext x := by
  induction x using (_root_.measure r_ext).wf.induction with
  | h x ih =>
    intro z hz
    rw [depSet_eq, Finset.mem_insert, partialDepSet, Finset.mem_biUnion] at hz
    rcases hz with rfl | ⟨y, hy, hzy⟩
    · exact ⟨le_rfl, subset_rfl⟩
    · have hy_lt := (Finset.mem_filter.mp hy).2.1
      obtain ⟨hzy_le, hsub⟩ := ih y hy_lt hzy
      exact ⟨hzy_le.trans hy_lt.le, hsub.trans fun w hw => depSet_eq x ▸
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hy, hw⟩)⟩

private theorem rank_lt_and_depSet_subset_of_mem_partialDepSet {x z : Fin U} {r : ℕ}
    (hz : z ∈ partialDepSet T π r_ext x r) :
    r_ext z < r_ext x ∧ depSet T π r_ext z ⊆ partialDepSet T π r_ext x r := by
  obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hzy_le, hsub⟩ := rank_le_and_depSet_subset_of_mem_depSet y hzy
  exact ⟨hzy_le.trans_lt (Finset.mem_filter.mp hy).2.1,
    hsub.trans (Finset.subset_biUnion_of_mem _ hy)⟩

private theorem card_depSet_eq (x : Fin U) :
    (depSet T π r_ext x).card = 1 + (partialDepSet T π r_ext x (misses T π x)).card := by
  have hnot : x ∉ partialDepSet T π r_ext x (misses T π x) :=
    fun hx => lt_irrefl _ (rank_lt_and_depSet_subset_of_mem_partialDepSet hx).1
  have hpm : partialDepSet T π r_ext x m = partialDepSet T π r_ext x (misses T π x) := by
    simp only [partialDepSet, directBlockers_eq_of_misses_le x le_rfl]
  rw [depSet_eq, hpm, Finset.card_insert_of_notMem hnot, Nat.add_comm]

private theorem mem_dom_of_mem_partialDepSet (hrep : TableRep π s T) {x z : Fin U} {r : ℕ}
    (hz : z ∈ partialDepSet T π r_ext x r) : z ∈ Dictionary.dom s := by
  have hdir {a b k} (hb : b ∈ directBlockers T π r_ext a k) : b ∈ Dictionary.dom s := by
    obtain ⟨-, -, i, -, -, hTi⟩ := Finset.mem_filter.mp hb
    obtain ⟨⟨_, vy⟩, hT, rfl⟩ := Option.map_eq_some_iff.mp hTi
    exact Dictionary.mem_dom_iff.mpr ⟨vy, (hrep.slot_spec _ _ vy hT).1⟩
  obtain ⟨y, hy, hzy⟩ := Finset.mem_biUnion.mp hz
  exact depSet_subset_of_closed (fun _ _ _ h => hdir h) (hdir hy) hzy

private theorem nodup_probePrefix (hm : 0 < m) (σ : Equiv.Perm (Fin m)) {l : ℕ} (hl : l ≤ m) :
    (probePrefix hm σ l).Nodup :=
  List.nodup_range.map_on fun i hi j hj heq => by
    rw [probeAt_eq_of_lt hm σ ((List.mem_range.mp hi).trans_le hl),
      probeAt_eq_of_lt hm σ ((List.mem_range.mp hj).trans_le hl)] at heq
    exact Fin.mk.inj (σ.injective heq)

private abbrev landingSlot (hm : 0 < m) (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (y : Fin U) : Fin m :=
  probeAt hm (π y) (misses T π y)

private theorem toFinset_probePrefix_eq_image_directBlockers (hm : 0 < m)
    (hrep : TableRep π s T) {u : Fin U} (hr : IsExtRank T π s u r_ext)
    {z : Fin U} (hz : z ∈ insert u (Dictionary.dom s)) {r : ℕ} (hrmp : r ≤ misses T π z) :
    (probePrefix hm (π z) r).toFinset =
      (directBlockers T π r_ext z r).image (landingSlot hm T π) := by
  ext j
  simp only [List.mem_toFinset, probePrefix, List.mem_map, List.mem_range, Finset.mem_image,
    directBlockers, Finset.mem_filter, Finset.mem_univ, true_and]
  have hrm : r ≤ m := hrmp.trans (missedProbes_le _ _)
  have hland {i : Fin m} {y vy} (hT : T (π z i) = some (y, vy)) :
      landingSlot hm T π y = probeAt hm (π z) i.val := by
    obtain ⟨_, hlt, hslot⟩ := hrep.slot_spec _ y vy hT
    rw [landingSlot, probeAt_eq_of_lt hm (π y) hlt, probeAt_eq_of_lt hm (π z) i.isLt, hslot]
  constructor
  · rintro ⟨i, hi_r, rfl⟩
    obtain ⟨y, _, vy, hTy, hlt_y⟩ := hr hz (i := ⟨i, hi_r.trans_le hrm⟩) (hi_r.trans_le hrmp)
    exact ⟨y, ⟨hlt_y, ⟨i, hi_r.trans_le hrm⟩, hi_r, hi_r.trans_le hrmp, by simp [hTy]⟩, hland hTy⟩
  · rintro ⟨y, ⟨_, i, hi_r, _, hTy⟩, rfl⟩
    obtain ⟨⟨_, vy⟩, hTi, rfl⟩ := Option.map_eq_some_iff.mp hTy
    exact ⟨i.val, hi_r, (hland hTi).symm⟩

private theorem card_partialDepSet_ge (hrep : TableRep π s T) {u : Fin U}
    (hr : IsExtRank T π s u r_ext) {x : Fin U} (hx : x ∈ insert u (Dictionary.dom s)) {r : ℕ}
    (hrmp : r ≤ misses T π x) : r ≤ (partialDepSet T π r_ext x r).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact Nat.zero_le _
  · have hm : 0 < m := hr_pos.trans_le (hrmp.trans (missedProbes_le _ _))
    classical
    calc r = (probePrefix hm (π x) r).toFinset.card := by
          rw [List.toFinset_card_of_nodup
            (nodup_probePrefix hm _ (hrmp.trans (missedProbes_le _ _))), length_probePrefix]
      _ = ((directBlockers T π r_ext x r).image (landingSlot hm T π)).card := by
          rw [toFinset_probePrefix_eq_image_directBlockers hm hrep hr hx hrmp]
      _ ≤ (directBlockers T π r_ext x r).card := Finset.card_image_le
      _ ≤ (partialDepSet T π r_ext x r).card :=
          Finset.card_le_card fun _ => mem_partialDepSet_of_mem_directBlockers

private theorem misses_lt_card_partialDepSet (hrep : TableRep π s T) {u : Fin U}
    (hr : IsExtRank T π s u r_ext) {x z : Fin U} {r : ℕ} (hz : z ∈ partialDepSet T π r_ext x r) :
    misses T π z < (partialDepSet T π r_ext x r).card := by
  have h1 := card_depSet_eq (T := T) (π := π) (r_ext := r_ext) z ▸ Finset.card_le_card
    (rank_lt_and_depSet_subset_of_mem_partialDepSet hz).2
  have h2 := card_partialDepSet_ge hrep hr
    (Finset.mem_insert_of_mem (mem_dom_of_mem_partialDepSet hrep hz)) le_rfl
  omega

private theorem partialDepSet_succ_subset_union {u : Fin U} (hr : IsExtRank T π s u r_ext)
    {x : Fin U} (hx : x ∈ insert u (Dictionary.dom s)) {r : ℕ} (hrmp : r < misses T π x) :
    ∃ z ∈ (Dictionary.dom s).erase x, r_ext z < r_ext x ∧
      partialDepSet T π r_ext x (r + 1) ⊆ partialDepSet T π r_ext x r ∪ depSet T π r_ext z := by
  have hrm : r < m := hrmp.trans_le (missedProbes_le _ _)
  obtain ⟨z, hz_erase, _, hTz, hlt_z⟩ := hr hx (i := ⟨r, hrm⟩) hrmp
  refine ⟨z, hz_erase, hlt_z, fun w hw => ?_⟩
  simp only [partialDepSet, directBlockers, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
  obtain ⟨y, ⟨hy_lt, i, hi_lt, hi_mp, hTy⟩, hwy⟩ := hw
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi_lt with hi_r | hi_eq
  · exact .inl ⟨y, ⟨hy_lt, i, hi_r, hi_mp, hTy⟩, hwy⟩
  · obtain rfl : i = ⟨r, hrm⟩ := Fin.ext hi_eq
    obtain rfl : z = y := by simpa [hTz] using hTy
    exact .inr hwy

private theorem dichotomy_partialDepSet (hrep : TableRep π s T) {u : Fin U}
    (hr : IsExtRank T π s u r_ext) {L : ℕ} (hL : 1 ≤ L) :
    (misses T π u < L ∧ (partialDepSet T π r_ext u (misses T π u)).card < L) ∨
      ∃ x₀ ∈ insert u (Dictionary.dom s), r_ext x₀ ≤ r_ext u ∧
        ∃ r₀ : ℕ, 1 ≤ r₀ ∧ r₀ ≤ min (misses T π x₀) L ∧
          L ≤ (partialDepSet T π r_ext x₀ r₀).card ∧
          (partialDepSet T π r_ext x₀ r₀).card < 2 * L := by
  classical
  have key {y} (hy : y ∈ insert u (Dictionary.dom s))
      (hlt : (partialDepSet T π r_ext y (min (misses T π y) L)).card < L) :
      misses T π y < L ∧ (partialDepSet T π r_ext y (misses T π y)).card < L := by
    have hge := card_partialDepSet_ge hrep hr hy (Nat.min_le_left _ L)
    have hlt' : misses T π y < L := by omega
    exact ⟨hlt', by rwa [Nat.min_eq_left hlt'.le] at hlt⟩
  by_cases hnorm : (partialDepSet T π r_ext u (min (misses T π u) L)).card < L
  · exact .inl (key (Finset.mem_insert_self u _) hnorm)
  · right
    let B := (insert u (Dictionary.dom s)).filter fun x =>
      r_ext x ≤ r_ext u ∧ L ≤ (partialDepSet T π r_ext x (min (misses T π x) L)).card
    obtain ⟨x₀, hx₀B, hmin⟩ := B.exists_min_image r_ext
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_insert_self u _, le_rfl, not_lt.mp hnorm⟩⟩
    obtain ⟨hx₀_ins, hx₀_le, hx₀_ge⟩ := Finset.mem_filter.mp hx₀B
    have hex : ∃ r ≤ min (misses T π x₀) L, L ≤ (partialDepSet T π r_ext x₀ r).card :=
      ⟨_, le_rfl, hx₀_ge⟩
    obtain ⟨hr₀_le, hr₀_ge⟩ := Nat.find_spec hex
    have hr₀_pos : 1 ≤ Nat.find hex :=
      (Nat.find_pos hex).mpr fun ⟨_, h⟩ => (by simpa using h : L ≤ 0).not_gt hL
    have hr₀_prev : (partialDepSet T π r_ext x₀ (Nat.find hex - 1)).card < L :=
      not_le.mp fun h => Nat.find_min hex (m := Nat.find hex - 1) (by omega) ⟨by omega, h⟩
    obtain ⟨z, hz_erase, hlt_z, hsub⟩ :=
      partialDepSet_succ_subset_union hr hx₀_ins (r := Nat.find hex - 1) (by omega)
    rw [Nat.sub_add_cancel hr₀_pos] at hsub
    have hz_ins := Finset.mem_insert_of_mem (b := u) (Finset.mem_of_mem_erase hz_erase)
    have hz_lt := (key hz_ins <| not_le.mp fun hge_z => (hmin z (Finset.mem_filter.mpr
      ⟨hz_ins, (hlt_z.trans_le hx₀_le).le, hge_z⟩)).not_gt hlt_z).2
    have hdep_z := card_depSet_eq (T := T) (π := π) (r_ext := r_ext) z
    exact ⟨x₀, hx₀_ins, hx₀_le, _, hr₀_pos, hr₀_le, hr₀_ge, by finset_card⟩

private theorem take_filter_probePrefix_eq (hm : 0 < m) (σ : Equiv.Perm (Fin m)) {k w d : ℕ}
    (hkw : k ≤ w) (p : Fin m → Bool) (hd : ((probePrefix hm σ k).filter p).length = d) :
    ((probePrefix hm σ w).filter p).take d = (probePrefix hm σ k).filter p := by
  have ht : (probePrefix hm σ w).take k = probePrefix hm σ k := by
    rw [probePrefix, probePrefix, ← List.map_take, List.take_range, Nat.min_eq_left hkw]
  rw [← List.take_append_drop k (probePrefix hm σ w), ht, List.filter_append, ← hd, List.take_left]

private abbrev keyAt (T : Table U m) (u₀ : Fin U) (j : Fin m) : Fin U :=
  (T j).elim u₀ Prod.fst

private theorem keyAt_landingSlot_of_mem_dom (hm : 0 < m) (hrep : TableRep π s T) (u₀ : Fin U)
    {y : Fin U} (hy : y ∈ Dictionary.dom s) : keyAt T u₀ (landingSlot hm T π y) = y := by
  obtain ⟨vy, hsy⟩ := Dictionary.mem_dom_iff.mp hy
  obtain ⟨hlt, hTy⟩ := hrep.key_spec y vy hsy
  simp [keyAt, landingSlot, probeAt_eq_of_lt hm (π y) hlt, hTy]

private theorem landingSlot_injOn_dom (hm : 0 < m) (hrep : TableRep π s T) :
    Set.InjOn (landingSlot hm T π) (Dictionary.dom s : Set (Fin U)) := fun y₁ hy₁ y₂ hy₂ heq => by
  rw [← keyAt_landingSlot_of_mem_dom hm hrep y₁ hy₁, heq]
  exact keyAt_landingSlot_of_mem_dom hm hrep y₁ hy₂

private def rawQueue (hm : 0 < m) (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (x₀ : Fin U) (r₀ : ℕ) : ℕ → List (Fin m)
  | 0 => probePrefix hm (π x₀) r₀
  | b + 1 =>
    let q := rawQueue hm T π x₀ r₀ b
    let x_b := keyAt T x₀ (q.getD b ⟨0, hm⟩)
    q ++ (probePrefix hm (π x_b) (misses T π x_b)).filter (· ∉ q)

private abbrev rawKey (hm : 0 < m) (T : Table U m) (π : Fin U → Equiv.Perm (Fin m))
    (x₀ : Fin U) (r₀ b : ℕ) : Fin U :=
  keyAt T x₀ ((rawQueue hm T π x₀ r₀ b).getD b ⟨0, hm⟩)

private theorem mem_rawQueue_succ (hm : 0 < m) (x₀ : Fin U) (r₀ a : ℕ) {j : Fin m} :
    j ∈ rawQueue hm T π x₀ r₀ (a + 1) ↔
      j ∈ rawQueue hm T π x₀ r₀ a ∨
        j ∈ probePrefix hm (π (rawKey hm T π x₀ r₀ a)) (misses T π (rawKey hm T π x₀ r₀ a)) := by
  simp only [rawQueue, rawKey, List.mem_append, List.mem_filter, decide_eq_true_eq]
  tauto

private theorem nodup_rawQueue (hm : 0 < m) (x₀ : Fin U) {r₀ : ℕ} (hr₀ : r₀ ≤ m) :
    ∀ b : ℕ, (rawQueue hm T π x₀ r₀ b).Nodup
  | 0 => nodup_probePrefix hm (π x₀) hr₀
  | b + 1 => List.nodup_append.mpr ⟨nodup_rawQueue hm x₀ hr₀ b,
      (nodup_probePrefix hm _ (missedProbes_le _ _)).filter _,
      fun _ hj₁ _ hj₂ heq => by simpa [heq ▸ hj₁] using (List.mem_filter.mp hj₂).2⟩

private theorem rawQueue_prefix (hm : 0 < m) (x₀ : Fin U) (r₀ : ℕ) {a b : ℕ} (hab : a ≤ b) :
    rawQueue hm T π x₀ r₀ a <+: rawQueue hm T π x₀ r₀ b := by
  induction hab with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (List.prefix_append _ _)

private theorem getD_rawQueue_eq_of_le (hm : 0 < m) (x₀ : Fin U) (r₀ : ℕ) {a b i : ℕ}
    (hab : a ≤ b) (hi : i < (rawQueue hm T π x₀ r₀ a).length) :
    (rawQueue hm T π x₀ r₀ b).getD i ⟨0, hm⟩ = (rawQueue hm T π x₀ r₀ a).getD i ⟨0, hm⟩ := by
  obtain ⟨_, ht⟩ := rawQueue_prefix (T := T) (π := π) hm x₀ r₀ hab
  rw [← ht, List.getD_append _ _ _ _ hi]

private theorem keyAt_getD_mem (hm : 0 < m) (hrep : TableRep π s T) (x₀ : Fin U)
    {W : Finset (Fin U)} (hW : W ⊆ Dictionary.dom s) {q : List (Fin m)}
    (hq : q.toFinset ⊆ W.image (landingSlot hm T π)) {i : ℕ} (hi : i < q.length) :
    keyAt T x₀ (q.getD i ⟨0, hm⟩) ∈ W ∧
      landingSlot hm T π (keyAt T x₀ (q.getD i ⟨0, hm⟩)) = q.getD i ⟨0, hm⟩ := by
  rw [List.getD_eq_getElem q ⟨0, hm⟩ hi]
  obtain ⟨y, hyW, hland⟩ := Finset.mem_image.mp (hq (List.mem_toFinset.mpr (List.getElem_mem hi)))
  rw [← hland, keyAt_landingSlot_of_mem_dom hm hrep x₀ (hW hyW)]
  exact ⟨hyW, rfl⟩

private theorem rawQueue_spec (hm : 0 < m) (hrep : TableRep π s T) {u : Fin U}
    (hr : IsExtRank T π s u r_ext) {x₀ : Fin U} (hx₀ : x₀ ∈ insert u (Dictionary.dom s))
    {r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (hr₀_mp : r₀ ≤ misses T π x₀) :
    ∀ b ≤ (partialDepSet T π r_ext x₀ r₀).card,
      (rawQueue hm T π x₀ r₀ b).toFinset ⊆
        (partialDepSet T π r_ext x₀ r₀).image (landingSlot hm T π) ∧
      min (b + 1) (partialDepSet T π r_ext x₀ r₀).card ≤ (rawQueue hm T π x₀ r₀ b).length := by
  classical
  set W := partialDepSet T π r_ext x₀ r₀
  have hW_dom : W ⊆ Dictionary.dom s := fun _ hz => mem_dom_of_mem_partialDepSet hrep hz
  have hpref {z} (hz : z ∈ W) (j : Fin m) : j ∈ probePrefix hm (π z) (misses T π z) ↔
      ∃ y ∈ directBlockers T π r_ext z m, landingSlot hm T π y = j := by
    rw [← List.mem_toFinset, toFinset_probePrefix_eq_image_directBlockers hm hrep hr
      (Finset.mem_insert_of_mem (hW_dom hz)) le_rfl, directBlockers_eq_of_misses_le z le_rfl,
      Finset.mem_image]
  have hdirW {z} (hz : z ∈ W) : directBlockers T π r_ext z m ⊆ W := fun _ hy =>
    (rank_lt_and_depSet_subset_of_mem_partialDepSet hz).2
      (depSet_eq z ▸ Finset.mem_insert_of_mem (mem_partialDepSet_of_mem_directBlockers hy))
  have h0 := toFinset_probePrefix_eq_image_directBlockers hm hrep hr hx₀ hr₀_mp
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    rcases b with _ | c
    · exact fun _ =>
        ⟨h0 ▸ Finset.image_subset_image fun _ => mem_partialDepSet_of_mem_directBlockers,
          (Nat.min_le_left 1 _).trans (hr₀_pos.trans_eq (length_probePrefix hm (π x₀) r₀).symm)⟩
    · intro hbw
      obtain ⟨hsub_c, hlen_c⟩ := ih c (Nat.lt_succ_self c) (by omega)
      obtain ⟨hxc_W, -⟩ := keyAt_getD_mem hm hrep x₀ hW_dom hsub_c (i := c) (by omega)
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases (mem_rawQueue_succ hm x₀ r₀ c).mp (List.mem_toFinset.mp hj) with h | hj_new
        · exact hsub_c (List.mem_toFinset.mpr h)
        · obtain ⟨y, hy_dir, rfl⟩ := (hpref hxc_W j).mp hj_new
          exact Finset.mem_image_of_mem _ (hdirW hxc_W hy_dir)
      by_contra hlt_succ
      have hlen_le := (rawQueue_prefix (T := T) (π := π) hm x₀ r₀ (Nat.le_succ c)).length_le
      set q' := rawQueue hm T π x₀ r₀ (c + 1)
      let C := W.filter fun y => landingSlot hm T π y ∈ q'
      have hclosed : ∀ z ∈ C, directBlockers T π r_ext z m ⊆ C := fun z hz y hy_dir => by
        obtain ⟨hzW, hz_land⟩ := Finset.mem_filter.mp hz
        obtain ⟨a, ha_lt, hqa⟩ := List.mem_iff_getElem.mp hz_land
        obtain ⟨-, hlen_a⟩ := ih a (by omega) (by omega)
        have hkey_a : rawKey hm T π x₀ r₀ a = z := by
          rw [rawKey, ← getD_rawQueue_eq_of_le hm x₀ r₀ (b := c + 1) (by omega) (by omega),
            List.getD_eq_getElem q' ⟨0, hm⟩ ha_lt, hqa,
            keyAt_landingSlot_of_mem_dom hm hrep x₀ (hW_dom hzW)]
        exact Finset.mem_filter.mpr ⟨hdirW hzW hy_dir,
          (rawQueue_prefix hm x₀ r₀ (b := c + 1) (by omega)).subset <|
            (mem_rawQueue_succ hm x₀ r₀ a).mpr
              (.inr (hkey_a.symm ▸ (hpref hzW _).mpr ⟨y, hy_dir, rfl⟩))⟩
      have hW_sub_C : W ⊆ C := Finset.biUnion_subset.mpr fun _ hy =>
        depSet_subset_of_closed hclosed (Finset.mem_filter.mpr
          ⟨mem_partialDepSet_of_mem_directBlockers hy,
            (rawQueue_prefix hm x₀ r₀ (Nat.zero_le _)).subset
              (List.mem_toFinset.mp (h0 ▸ Finset.mem_image_of_mem _ hy))⟩)
      have hcard := (Finset.card_le_card_of_injOn (landingSlot hm T π)
        (fun _ hy => List.mem_toFinset.mpr (Finset.mem_filter.mp (hW_sub_C hy)).2)
        ((landingSlot_injOn_dom hm hrep).mono hW_dom)).trans (List.toFinset_card_le q')
      omega

private theorem hasBFSWitness_of_partialDepSet (hm : 0 < m) (hrep : TableRep π s T) {u : Fin U}
    (hr : IsExtRank T π s u r_ext) {x₀ : Fin U} (hx₀ : x₀ ∈ insert u (Dictionary.dom s))
    (hx₀_le : r_ext x₀ ≤ r_ext u) {r₀ : ℕ} (hr₀_pos : 1 ≤ r₀) (hr₀_mp : r₀ ≤ misses T π x₀) :
    HasBFSWitness hm π ((Dictionary.dom s).erase u) x₀ (partialDepSet T π r_ext x₀ r₀).card := by
  classical
  have hspec := rawQueue_spec hm hrep hr hx₀ hr₀_pos hr₀_mp
  set W := partialDepSet T π r_ext x₀ r₀
  set w := W.card
  have hW_dom : W ⊆ Dictionary.dom s := fun _ hz => mem_dom_of_mem_partialDepSet hrep hz
  let x : Fin w → Fin U := fun b => rawKey hm T π x₀ r₀ b.val
  let σ : Fin (w + 1) → Equiv.Perm (Fin m) := fun a => π (Fin.cases x₀ x a)
  let h : Fin (w + 1) → ℕ := Fin.cases r₀ fun b : Fin w =>
    ((probePrefix hm (π (x b)) (misses T π (x b))).filter (· ∉ rawQueue hm T π x₀ r₀ b.val)).length
  have hlen_lt (b : Fin w) : b.val < (rawQueue hm T π x₀ r₀ b.val).length :=
    lt_of_lt_of_le (lt_min (Nat.lt_succ_self _) b.isLt) (hspec b.val b.isLt.le).2
  have hxb (b : Fin w) : x b ∈ W ∧
      landingSlot hm T π (x b) = (rawQueue hm T π x₀ r₀ b.val).getD b.val ⟨0, hm⟩ :=
    keyAt_getD_mem hm hrep x₀ hW_dom (hspec b.val b.isLt.le).1 (hlen_lt b)
  have hk_lt (b : Fin w) : misses T π (x b) < w := misses_lt_card_partialDepSet hrep hr (hxb b).1
  have hq_eq : ∀ (b : ℕ) (hb : b ≤ w),
      bfsQueue hm w h b hb (fun i => σ (i.castLE (Nat.succ_le_succ hb))) = rawQueue hm T π x₀ r₀ b ∧
      (rawQueue hm T π x₀ r₀ b).length = ∑ i : Fin (b + 1), h (i.castLE (Nat.succ_le_succ hb)) := by
    intro b hb
    induction b with
    | zero => simp [bfsQueue, rawQueue, h, σ]
    | succ b ih =>
      obtain ⟨ih_q, ih_len⟩ := ih (Nat.le_of_succ_le hb)
      refine ⟨?_, ?_⟩
      · dsimp only [bfsQueue]
        rw [show (Fin.init fun i : Fin (b + 2) => σ (i.castLE (Nat.succ_le_succ hb))) =
          fun i => σ (i.castLE (Nat.succ_le_succ (Nat.le_of_succ_le hb))) from rfl, ih_q]
        exact congrArg (_ ++ ·) (take_filter_probePrefix_eq hm (π (x ⟨b, hb⟩)) (hk_lt ⟨b, hb⟩).le
          (· ∉ rawQueue hm T π x₀ r₀ b) (d := h ⟨b + 1, Nat.succ_lt_succ hb⟩) rfl)
      · rw [Fin.sum_univ_castSucc]
        exact List.length_append.trans (congrArg (· + _) ih_len)
  have hnodup := nodup_rawQueue (T := T) (π := π) hm x₀ (hr₀_mp.trans (missedProbes_le _ _)) w
  have hlen_w : (rawQueue hm T π x₀ r₀ w).length = w := le_antisymm
    (List.toFinset_card_of_nodup hnodup ▸ (Finset.card_le_card (hspec w le_rfl).1).trans_eq
      (Finset.card_image_of_injOn ((landingSlot_injOn_dom hm hrep).mono hW_dom)))
    (by simpa using (hspec w le_rfl).2)
  have hland (b : Fin w) :
      landingSlot hm T π (x b) = (rawQueue hm T π x₀ r₀ w)[b.val]'(hlen_w.symm ▸ b.isLt) := by
    rw [(hxb b).2, ← getD_rawQueue_eq_of_le hm x₀ r₀ b.isLt.le (hlen_lt b), List.getD_eq_getElem]
  refine ⟨h, hr₀_pos, by simpa using (hq_eq w le_rfl).2.symm.trans hlen_w, x,
    fun b₁ b₂ heq => Fin.ext (hnodup.getElem_inj_iff.mp (by rw [← hland, ← hland, heq])),
    fun b => ?_, fun b => ?_⟩
  · have hlt := (rank_lt_and_depSet_subset_of_mem_partialDepSet (hxb b).1).1
    exact Finset.mem_erase.mpr ⟨fun heq => lt_irrefl _ (heq ▸ hlt),
      Finset.mem_erase.mpr ⟨fun heq => (heq ▸ hlt).not_ge hx₀_le, hW_dom (hxb b).1⟩⟩
  · dsimp only [bfsStep]
    rw [(hq_eq b.val b.isLt.le).1]
    have hhb_le : h b.succ ≤ misses T π (x b) :=
      (List.length_filter_le _ _).trans (length_probePrefix hm _ _).le
    rcases eq_or_lt_of_le hhb_le with heq | hlt
    · exact .inl (heq.symm ▸ (hxb b).2)
    · obtain ⟨_, hj_pref, hj_q⟩ := List.length_filter_lt_length_iff_exists.mp
        (hlt.trans_eq (length_probePrefix hm (π (x b)) (misses T π (x b))).symm)
      obtain ⟨j₁, hj₁_lt, rfl⟩ := List.mem_map.mp hj_pref
      exact .inr ⟨⟨misses T π (x b), hk_lt b⟩, ⟨j₁, (List.mem_range.mp hj₁_lt).trans (hk_lt b)⟩,
        List.mem_range.mp hj₁_lt, List.mem_toFinset.mpr (by simpa using hj_q), (hxb b).2⟩

end DependencyDAG

open scoped Classical in
/-- **Pointwise Probe-Count Decomposition via Minimal Overflow Dichotomy and BFS Witnesses**:
for any `OrderedTableRep π s T` with `(Dictionary.dom s).card ≤ n_max`, query key `u : Fin U`,
and cutoff `L ≥ 1`, `probeCount T u (π u)` is bounded by `1` plus the normal-regime witness sum
over `w ∈ [1, L)` plus `n_max` times the overflow-regime witness sum over
`x₀ ∈ insert u (Dictionary.dom s)` and `w ∈ [L, 2 * L)`. -/
theorem probeCount_le_sum_hasBFSWitness {U m n_max : ℕ} (hm : 0 < m)
    {π : Fin U → Equiv.Perm (Fin m)} {s : Dictionary.State U} {T : Table U m}
    (hrep : OrderedTableRep π s T) (hdom : (Dictionary.dom s).card ≤ n_max)
    (u : Fin U) {L : ℕ} (hL : 1 ≤ L) :
    probeCount T u (π u) ≤
      1 +
      (∑ w ∈ Finset.Ico 1 L,
        if HasBFSWitness hm π ((Dictionary.dom s).erase u) u w then w else 0) +
      n_max *
        (∑ x₀ ∈ insert u (Dictionary.dom s),
          ∑ w ∈ Finset.Ico L (2 * L),
            if HasBFSWitness hm π ((Dictionary.dom s).erase u) x₀ w then 1 else 0) := by
  have hite {S : Finset ℕ} {P : ℕ → Prop} {c : ℕ → ℕ} {a : ℕ}
      (hP : P a) (ha : a ∈ S) : c a ≤ ∑ x ∈ S, if P x then c x else 0 := by
    simpa [hP] using Finset.single_le_sum (f := fun x => if P x then c x else 0)
      (fun _ _ => Nat.zero_le _) ha
  have hpc_eq : probeCount T u (π u) = 1 + misses T π u := rfl
  rcases Nat.eq_zero_or_pos (misses T π u) with hk0 | hk_pos
  · omega
  · obtain ⟨r_ext, hr⟩ := exists_extRank hrep u
    rcases dichotomy_partialDepSet hrep.toTableRep hr hL with
      ⟨_, hcard_lt⟩ | ⟨x₀, hx₀_ins, hx₀_le, r₀, hr₀_pos, hr₀_le_min, hw_ge_L, hw_lt_2L⟩
    · have hku_le := card_partialDepSet_ge hrep.toTableRep hr (Finset.mem_insert_self u _) le_rfl
      have hle := hite (S := Finset.Ico 1 L) (c := fun w => w)
        (hasBFSWitness_of_partialDepSet hm hrep.toTableRep hr
          (Finset.mem_insert_self u _) le_rfl hk_pos le_rfl)
        (Finset.mem_Ico.mpr ⟨by omega, hcard_lt⟩)
      omega
    · have hle_in := hite (S := Finset.Ico L (2 * L)) (c := fun _ => 1)
        (hasBFSWitness_of_partialDepSet hm hrep.toTableRep hr hx₀_ins hx₀_le
          hr₀_pos (hr₀_le_min.trans (Nat.min_le_left _ _)))
        (Finset.mem_Ico.mpr ⟨hw_ge_L, hw_lt_2L⟩)
      have hmul := Nat.mul_le_mul_left n_max (hle_in.trans (Finset.single_le_sum
        (f := fun x₀' => ∑ w' ∈ Finset.Ico L (2 * L),
          if HasBFSWitness hm π ((Dictionary.dom s).erase u) x₀' w' then 1 else 0)
        (fun _ _ => Nat.zero_le _) hx₀_ins))
      have hpc_le := probeCount_le_add_one hrep.toTableRep hdom u
      omega

end Cslib.DataStructure.Dictionary.DoubleHashing
