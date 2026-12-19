/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Complexity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Batched Keyed and Indexed Gather via Tagged LSB Radix Sort

Quasi-linear native `MultiTapeTM` batched lookup (`gatherByKey`, `gatherByIndex`) via tag-sorted
`radixSortLSB` (`2 * idx` for data, `2 * idx + 1` for queries), a streaming scan, and a position
re-sort.

## Main definitions

* `Turing.MultiTapeTM.gatherByKey`: batched keyed lookup with default fallback.
* `Turing.MultiTapeTM.gatherByIndex`: batched array lookup `table.getD idx default`.

## Main results

* `Turing.MultiTapeTM.length_gatherByKey`, `.length_gatherByIndex`, `.gatherByKey_nil`,
  `.gatherByIndex_nil`, `.mem_gatherByKey`, `.mem_gatherByIndex`, `.gatherByKey_nil_data`,
  `.gatherByIndex_nil_table`: unconditional structural, length, membership, and empty-input laws.
* `Turing.MultiTapeTM.gatherByKey_eq`, `.gatherByIndex_eq`: exact functional correctness.
* `Turing.MultiTapeTM.computableInO_gatherByKey`, `.computableInO_gatherByIndex`: quasi-linear
  native `MultiTapeTM` complexity bounds.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInPolyTime

/-! ### 1. Tagged payloads, streaming scan, and public gather definitions -/

private structure GatherPayload (α : Type*) where
  isQuery : Bool
  idx : ℕ
  val : α
  pos : ℕ
  deriving DecidableEq

private enc_structure encGatherPayload (α : Type) (encα : α ↪ List Bool) : GatherPayload α where
  isQuery : encBool, idx : encNat, val : encα, pos : encNat

private abbrev encGatherItem (α : Type) (encα : α ↪ List Bool) :
    (List Bool × GatherPayload α) ↪ List Bool :=
  encProd encBits (encGatherPayload α encα)

private structure GatherScanState (α : Type*) where
  hasVal : Bool
  curIdx : ℕ
  curVal : α
  deriving DecidableEq

private enc_structure encGatherScanState (α : Type) (encα : α ↪ List Bool) :
    GatherScanState α where
  hasVal : encBool, curIdx : encNat, curVal : encα

private def mapZipIdxFrom {α β : Type*} (f : ℕ × α → β) : ℕ → List α → List β
  | _, [] => []
  | pos, a :: rest => f (pos, a) :: mapZipIdxFrom f (pos + 1) rest

private abbrev tagDataItem {α : Type*} (p : ℕ × α) : List Bool × GatherPayload α :=
  (false :: Nat.bits p.1, ⟨false, p.1, p.2, 0⟩)

private abbrev tagQueryItem {α : Type*} (default : α) (q : ℕ × ℕ) :
    List Bool × GatherPayload α :=
  (true :: Nat.bits q.2, ⟨true, q.2, default, q.1⟩)

private def gatherScanNext {α : Type*} (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : GatherScanState α :=
  if item.2.isQuery then st else ⟨true, item.2.idx, item.2.val⟩

private def gatherScanEmit {α : Type*} (default : α) (st : GatherScanState α)
    (item : List Bool × GatherPayload α) : List (List Bool × α) :=
  if item.2.isQuery then
    [(Nat.bits item.2.pos,
      if st.hasVal && (st.curIdx == item.2.idx) then st.curVal else default)]
  else []

private def gatherScan {α : Type*} (default : α) :
    GatherScanState α → List (List Bool × GatherPayload α) → List (List Bool × α)
  | _, [] => []
  | st, item :: rest =>
    gatherScanEmit default st item ++ gatherScan default (gatherScanNext st item) rest

private def gatherAnswered {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List (List Bool × α) :=
  gatherScan default ⟨false, 0, default⟩
    (radixSortLSB (b + 1) (data.map tagDataItem ++ mapZipIdxFrom (tagQueryItem default) 0 queries))

/-- Keyed batched lookup via LSB radix sort (tags `2 * idx` for data, `2 * idx + 1` for queries)
followed by a single streaming scan and position re-sort. When `data` has unique keys `< 2 ^ b`
and every query index is `< 2 ^ b`, returns the looked-up value for each query in query order
(falling back to `default` for missing keys). -/
def gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) : List α :=
  (radixSortLSB queries.length.size (gatherAnswered b default data queries)).map Prod.snd

/-- Indexed array gather via `gatherByKey`: looks up `table.getD idx default` for every
`idx ∈ queries` in quasi-linear native `MultiTapeTM` time when `table.length ≤ 2 ^ b` and every
`idx ∈ queries` satisfies `idx < 2 ^ b`. -/
def gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) : List α :=
  gatherByKey b default (mapZipIdxFrom id 0 table) queries

/-! ### 2. Unconditional structural, length, and membership laws -/

private theorem mapZipIdxFrom_eq_zipIdx {α β : Type*} (f : ℕ × α → β) (pos : ℕ) (xs : List α) :
    mapZipIdxFrom f pos xs = (xs.zipIdx pos).map fun p => f (p.2, p.1) := by
  induction xs generalizing pos with
  | nil => rfl
  | cons a rest ih => simp only [mapZipIdxFrom, List.zipIdx_cons, List.map_cons, ih]

private theorem length_mapZipIdxFrom {α β : Type*} (f : ℕ × α → β) (pos : ℕ) (xs : List α) :
    (mapZipIdxFrom f pos xs).length = xs.length := by
  rw [mapZipIdxFrom_eq_zipIdx, List.length_map, List.length_zipIdx]

private theorem length_gatherScan {α : Type*} (default : α) (st : GatherScanState α)
    (items : List (List Bool × GatherPayload α)) :
    (gatherScan default st items).length = items.countP (fun item => item.2.isQuery) := by
  induction items generalizing st with
  | nil => rfl
  | cons item rest ih =>
    rw [gatherScan, List.length_append, ih, List.countP_cons]
    by_cases hq : item.2.isQuery <;> simp [gatherScanEmit, hq, Nat.add_comm]

private theorem gatherScan_mem {α : Type*} (default : α)
    (st₀ : GatherScanState α) (l : List (List Bool × GatherPayload α))
    {p : List Bool × α} (hp : p ∈ gatherScan default st₀ l) :
    (∃ item ∈ l, p.1 = Nat.bits item.2.pos) ∧
      (p.2 = default ∨ p.2 = st₀.curVal ∨ ∃ item ∈ l, p.2 = item.2.val) := by
  induction l generalizing st₀ with
  | nil => simp [gatherScan] at hp
  | cons a t ih =>
    rcases List.mem_append.mp hp with he | ht
    · cases hq : a.2.isQuery
      · simp [gatherScanEmit, hq] at he
      · simp only [gatherScanEmit, hq, ↓reduceIte, List.mem_singleton] at he
        subst he
        refine ⟨⟨a, List.mem_cons_self .., rfl⟩, ?_⟩
        split_ifs <;> simp
    · obtain ⟨⟨it, hit, h1⟩, hv⟩ := ih (gatherScanNext st₀ a) ht
      refine ⟨⟨it, List.mem_cons_of_mem _ hit, h1⟩, ?_⟩
      rcases hv with h | hst | ⟨it', hit', h⟩
      · exact Or.inl h
      · cases hq : a.2.isQuery <;>
          simp only [gatherScanNext, hq, Bool.false_eq_true, ↓reduceIte] at hst
        · exact Or.inr (Or.inr ⟨a, List.mem_cons_self .., hst⟩)
        · exact Or.inr (Or.inl hst)
      · exact Or.inr (Or.inr ⟨it', List.mem_cons_of_mem _ hit', h⟩)

/-- Unconditionally, `gatherByKey` outputs one answer per query. -/
theorem length_gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) :
    (gatherByKey b default data queries).length = queries.length := by
  unfold gatherByKey gatherAnswered
  rw [List.length_map, (perm_radixSortLSB queries.length.size _).length_eq, length_gatherScan,
    (perm_radixSortLSB (b + 1) _).countP_eq, List.countP_append,
    List.countP_eq_zero.2 fun _ ha => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
      exact Bool.false_ne_true,
    Nat.zero_add, mapZipIdxFrom_eq_zipIdx, List.countP_map]
  exact (List.countP_eq_length.2 fun _ _ => rfl).trans (List.length_zipIdx ..)

/-- Unconditionally, `gatherByIndex` outputs one answer per query. -/
theorem length_gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) :
    (gatherByIndex b default table queries).length = queries.length := by
  rw [gatherByIndex, length_gatherByKey]

/-- On an empty query list, `gatherByKey` unconditionally returns `[]`. -/
theorem gatherByKey_nil {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α)) :
    gatherByKey b default data [] = [] :=
  List.eq_nil_of_length_eq_zero (length_gatherByKey b default data [])

/-- On an empty query list, `gatherByIndex` unconditionally returns `[]`. -/
theorem gatherByIndex_nil {α : Type*} (b : ℕ) (default : α) (table : List α) :
    gatherByIndex b default table [] = [] :=
  List.eq_nil_of_length_eq_zero (length_gatherByIndex b default table [])

/-- Every element returned by `gatherByKey` is either `default` or a value stored in `data`. -/
theorem mem_gatherByKey {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) {y : α} (hy : y ∈ gatherByKey b default data queries) :
    y = default ∨ ∃ p ∈ data, p.2 = y := by
  unfold gatherByKey gatherAnswered at hy
  obtain ⟨⟨_, v⟩, hp_mem, rfl⟩ := List.mem_map.mp hy
  rw [(perm_radixSortLSB queries.length.size _).mem_iff] at hp_mem
  obtain ⟨_, hval⟩ := gatherScan_mem default ⟨false, 0, default⟩ _ hp_mem
  rcases hval with rfl | rfl | ⟨it, hit, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl rfl
  · rw [(perm_radixSortLSB (b + 1) _).mem_iff, List.mem_append, List.mem_map,
      mapZipIdxFrom_eq_zipIdx, List.mem_map] at hit
    exact hit.elim (fun ⟨p, hp, h⟩ => Or.inr ⟨p, hp, h ▸ rfl⟩) fun ⟨_, _, h⟩ => Or.inl (h ▸ rfl)

/-- Every element returned by `gatherByIndex` is either `default` or an entry of `table`. -/
theorem mem_gatherByIndex {α : Type*} (b : ℕ) (default : α) (table : List α)
    (queries : List ℕ) {y : α} (hy : y ∈ gatherByIndex b default table queries) :
    y = default ∨ y ∈ table := by
  rcases mem_gatherByKey b default (mapZipIdxFrom id 0 table) queries hy with rfl | ⟨p, hp, rfl⟩
  · exact Or.inl rfl
  · rw [mapZipIdxFrom_eq_zipIdx, List.mem_map] at hp
    obtain ⟨⟨v, _⟩, hv, rfl⟩ := hp
    exact Or.inr (List.fst_mem_of_mem_zipIdx hv)

/-- On an empty data table, `gatherByKey` unconditionally returns `queries.length` copies of
`default` regardless of `b` or query magnitudes. -/
theorem gatherByKey_nil_data {α : Type*} (b : ℕ) (default : α) (queries : List ℕ) :
    gatherByKey b default [] queries = List.replicate queries.length default :=
  List.eq_replicate_iff.2 ⟨length_gatherByKey b default [] queries, fun _ hy =>
    (mem_gatherByKey b default [] queries hy).elim id fun ⟨_, hmem, _⟩ => by cases hmem⟩

/-- On an empty table, `gatherByIndex` unconditionally returns `queries.length` copies of
`default` regardless of `b` or query magnitudes. -/
theorem gatherByIndex_nil_table {α : Type*} (b : ℕ) (default : α) (queries : List ℕ) :
    gatherByIndex b default [] queries = List.replicate queries.length default := by
  rw [gatherByIndex, mapZipIdxFrom, gatherByKey_nil_data]

/-! ### 3. Functional correctness (`gatherByKey_eq`, `gatherByIndex_eq`) -/

private theorem gatherScan_append {α : Type*} (default : α) (st : GatherScanState α)
    (l₁ l₂ : List (List Bool × GatherPayload α)) :
    gatherScan default st (l₁ ++ l₂) =
      gatherScan default st l₁ ++ gatherScan default (l₁.foldl gatherScanNext st) l₂ := by
  induction l₁ generalizing st with
  | nil => simp [gatherScan]
  | cons a t ih =>
    simp only [List.cons_append, gatherScan, List.foldl_cons, ih, List.append_assoc]

private theorem gatherScan_queries {α : Type*} (default : α) (st : GatherScanState α)
    (i : ℕ) (qs : List (List Bool × GatherPayload α))
    (hqs : ∀ item ∈ qs, item.2.isQuery = true ∧ item.2.idx = i) :
    qs.foldl gatherScanNext st = st ∧
      gatherScan default st qs =
        qs.map fun item =>
          (Nat.bits item.2.pos, if st.hasVal && (st.curIdx == i) then st.curVal else default) := by
  induction qs with
  | nil => simp [gatherScan]
  | cons a t ih =>
    obtain ⟨hq, hi⟩ := hqs a (List.mem_cons_self ..)
    have ht := ih fun item hmem => hqs item (List.mem_cons_of_mem _ hmem)
    exact ⟨by simp [gatherScanNext, hq, ht.1],
      by simp [gatherScan, gatherScanEmit, gatherScanNext, hq, hi, ht.2]⟩

private theorem filter_unique_of_nodup_fst {α : Type*} (data : List (ℕ × α))
    (hnodup : (data.map Prod.fst).Nodup) (i : ℕ) :
    (data.find? fun p => p.1 == i) = none ∧ data.filter (fun p => p.1 == i) = [] ∨
      ∃ v, (data.find? fun p => p.1 == i) = some (i, v) ∧
        data.filter (fun p => p.1 == i) = [(i, v)] := by
  have hsub := hnodup.sublist ((List.filter_sublist (p := fun p => p.1 == i) (l := data)).map
    Prod.fst)
  have hkey {p} (hp : p ∈ data.filter (fun p => p.1 == i)) : p.1 = i :=
    eq_of_beq (List.mem_filter.mp hp).2
  rw [← List.head?_filter]
  generalize hf : data.filter (fun p => p.1 == i) = l at hsub ⊢
  rcases l with _ | ⟨⟨k, v⟩, _ | ⟨⟨k', v'⟩, t⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · obtain rfl : k = i := hkey (hf.symm ▸ List.mem_singleton_self _)
    exact Or.inr ⟨v, rfl, rfl⟩
  · have hk : k = i := hkey (hf.symm ▸ List.mem_cons_self ..)
    have hk' : k' = i := hkey (hf.symm ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp [hk, hk'] at hsub

private theorem gatherScan_bucket_step {α : Type*} (default : α) (data : List (ℕ × α))
    (queries : List ℕ) (hnodup : (data.map Prod.fst).Nodup) (K : ℕ) (stK : GatherScanState α)
    (hstK : stK.hasVal = true → stK.curIdx < K) :
    let bucketD := (data.filter fun p => p.1 == K).map tagDataItem
    let bucketQ := (queries.zipIdx.filter fun p => p.1 == K).map fun p =>
      tagQueryItem default (p.2, p.1)
    (((bucketD ++ bucketQ).foldl gatherScanNext stK).hasVal = true →
      ((bucketD ++ bucketQ).foldl gatherScanNext stK).curIdx < K + 1) ∧
    gatherScan default stK (bucketD ++ bucketQ) =
      (queries.zipIdx.filter fun p => p.1 == K).map
        fun p => (Nat.bits p.2, (data.find? fun q => q.1 == K).elim default Prod.snd) := by
  intro bucketD bucketQ
  have hqs := gatherScan_queries default (bucketD.foldl gatherScanNext stK) K bucketQ
    fun item hmem => by
      obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hmem
      exact ⟨rfl, eq_of_beq (List.mem_filter.mp hzip).2⟩
  rw [List.foldl_append, gatherScan_append, hqs.1, hqs.2]
  rcases filter_unique_of_nodup_fst data hnodup K with ⟨hfind, hnil⟩ | ⟨v, hfind, hsingle⟩
  · have hfalse : (stK.hasVal && (stK.curIdx == K)) = false := by
      cases hh : stK.hasVal
      · rfl
      · simp [Nat.ne_of_lt (hstK hh)]
    refine ⟨fun hh => ?_, by simp [bucketD, hnil, gatherScan, hfalse, hfind, bucketQ]⟩
    simp only [bucketD, hnil, List.map_nil, List.foldl_nil] at hh ⊢
    exact (hstK hh).trans (Nat.lt_succ_self K)
  · exact ⟨fun _ => by simp [bucketD, hsingle, gatherScanNext],
      by simp [bucketD, hsingle, gatherScan, gatherScanEmit, gatherScanNext, hfind, bucketQ]⟩

/-- Correctness of `gatherByKey`: when `data` has unique keys `< 2 ^ b` and every query index is
`< 2 ^ b`, `gatherByKey` returns the lookup value for each query in query order (with `default`
for missing keys). -/
theorem gatherByKey_eq {α : Type*} (b : ℕ) (default : α) (data : List (ℕ × α))
    (queries : List ℕ) (hnodup : (data.map Prod.fst).Nodup)
    (hd : ∀ p ∈ data, p.1 < 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByKey b default data queries =
      queries.map fun idx => (data.find? fun p => p.1 == idx).elim default Prod.snd := by
  let bucketD (i : ℕ) := (data.filter fun p => p.1 == i).map tagDataItem
  let bucketQ (i : ℕ) := (queries.zipIdx.filter fun p => p.1 == i).map fun p =>
    tagQueryItem default (p.2, p.1)
  have hsorted : radixSortLSB (b + 1)
      (data.map tagDataItem ++ mapZipIdxFrom (tagQueryItem default) 0 queries) =
      (List.range (2 ^ b)).flatMap fun i => bucketD i ++ bucketQ i := by
    rw [radixSortLSB_interleaved_even_odd (b + 1) _ _ (·.2.idx) (·.2.idx)
      (fun item hmem => by
        obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := List.mem_map.mp hmem
        simp [evalBits_cons, evalBits_bits b idx (hd (idx, v) hdv)])
      (fun item hmem => by
        rw [mapZipIdxFrom_eq_zipIdx] at hmem
        obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hmem
        simp [evalBits_cons, evalBits_bits b idx (hq idx (List.fst_mem_of_mem_zipIdx hzip))])]
    refine List.flatMap_congr fun i _ => ?_
    simp only [bucketD, bucketQ, mapZipIdxFrom_eq_zipIdx, List.filter_map]
    rfl
  have hscan_prefix (K : ℕ) :
      let stK := ((List.range K).flatMap fun i => bucketD i ++ bucketQ i).foldl
        gatherScanNext ⟨false, 0, default⟩
      (stK.hasVal = true → stK.curIdx < K) ∧
      gatherScan default ⟨false, 0, default⟩
        ((List.range K).flatMap fun i => bucketD i ++ bucketQ i) =
      (List.range K).flatMap fun i =>
        (queries.zipIdx.filter fun p => p.1 == i).map
          fun p => (Nat.bits p.2, (data.find? fun q => q.1 == i).elim default Prod.snd) := by
    induction K with
    | zero => simp [gatherScan]
    | succ K ih =>
      have hstep := gatherScan_bucket_step default data queries hnodup K _ ih.1
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_append,
        List.flatMap_singleton, List.foldl_append, gatherScan_append, ih.2]
      exact ⟨hstep.1, congrArg (_ ++ ·) hstep.2⟩
  unfold gatherByKey gatherAnswered
  rw [hsorted, (hscan_prefix (2 ^ b)).2]
  exact radixSortLSB_reassemble_zipIdx queries id
    (fun idx => (data.find? fun p => p.1 == idx).elim default Prod.snd)
    (2 ^ b) queries.length.size hq (Nat.lt_size_self _).le

/-- Correctness of `gatherByIndex`: when `table.length ≤ 2 ^ b` and every query index is `< 2 ^ b`,
`gatherByIndex b default table queries = queries.map (fun idx => table.getD idx default)`. -/
theorem gatherByIndex_eq {α : Type*} (b : ℕ) (default : α) (table : List α) (queries : List ℕ)
    (ht : table.length ≤ 2 ^ b) (hq : ∀ idx ∈ queries, idx < 2 ^ b) :
    gatherByIndex b default table queries = queries.map fun idx => table.getD idx default := by
  unfold gatherByIndex
  have hfst : ((mapZipIdxFrom id 0 table).map Prod.fst) = List.range table.length := by
    rw [mapZipIdxFrom_eq_zipIdx, List.map_map]
    exact List.ext_getElem (by simp) fun j _ _ => by simp
  rw [gatherByKey_eq b default _ queries (hfst ▸ List.nodup_range)
    (fun p hp => (List.mem_range.1 (hfst ▸ List.mem_map.2 ⟨p, hp, rfl⟩)).trans_le ht) hq]
  refine List.map_congr_left fun idx _ => ?_
  rw [mapZipIdxFrom_eq_zipIdx, ← List.head?_filter, List.filter_map]
  simp only [Function.comp_def, id_eq, List.zipIdx_filter_snd_beq]
  by_cases hlt : idx < table.length <;> simp [hlt, List.getD_eq_getElem?_getD]

/-! ### 4. Scaled box combinators and streaming complexity of gather stages -/

private abbrev scaledPolyBox (base scale len width d : ℕ) : ℕ :=
  base + (scale + 1) * ((len + 1) * (width + 1) ^ d + 1)

private theorem scaledPolyBox_exp_le {ι : Type*} {E K N W : ι → ℕ} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    (fun q => scaledPolyBox (E q) (K q) (N q) (W q) d₁) ≼
      fun q => scaledPolyBox (E q) (K q) (N q) (W q) d₂ :=
  BigOLe.of_le fun q => Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) hd)) 1)) (E q)

private theorem BigOLe.to_scaledPolyBox {ι : Type*} {u E K N W : ι → ℕ} {d : ℕ}
    (hu : u ≼ fun q => linearPolyBox (E q) (N q) (W q) d) :
    u ≼ fun q => scaledPolyBox (E q) (K q) (N q) (W q) d :=
  hu.trans (BigOLe.of_le fun _ =>
    Nat.add_le_add_left ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _)

private theorem BigOLe.scaledPolyBox_term {ι : Type*} {E K N W k l u : ι → ℕ} {d₁ d₂ : ℕ}
    (hk : k ≼ K) (hl : l ≼ N) (hu : u ≼ W) (hd : d₁ ≤ d₂) :
    (fun q => k q * (l q * u q ^ d₁ + 1)) ≼ fun q => scaledPolyBox (E q) (K q) (N q) (W q) d₂ :=
  (hk.mul (((BigOLe.mul_pow_linearPolyBox (e := fun _ => 0) hl hu hd).trans_le fun _ => by
    simp [linearPolyBox]).add (BigOLe.const 1 _))).trans_le fun _ => Nat.le_add_left _ _

private theorem BigOLe.encList_mul_succ {α β : Type} (enc : β ↪ List Bool) {g : List α → List β}
    {B : List α → ℕ} (c : ℕ) (hB : ∀ L, 1 ≤ B L) (hlen : ∀ L, (g L).length ≤ L.length)
    (hmem : ∀ L, ∀ r ∈ g L, (enc r).length ≤ c * B L) :
    (fun L => (encList enc (g L)).length) ≼ fun L => (L.length + 1) * B L :=
  ⟨2 * c + 1, fun L => by
    have h2 := (length_encList_le enc (g L) (hmem L)).trans (Nat.mul_le_mul
      ((hlen L).trans (Nat.le_succ _)) (by nlinarith [hB L] : _ ≤ (2 * c + 1) * B L))
    rw [Nat.mul_left_comm] at h2
    nlinarith⟩

private theorem weaken_streamFold_symm {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {g : List α → List β} {u : List α → ℕ} {d : ℕ}
    (h : ComputableInOWithOutput g (encList encA) (encList encB)
      (fun L => (encList encA L).length + (L.length + 1) * (u L + 1) ^ d)
      (fun L => (encList encA L).length + (u L + 1) ^ d + (L.length + 1) * (u L + 1))) :
    ComputableInOWithOutput g (encList encA) (encList encB)
      (fun L => (encList encA L).length + (L.length + 1) * (u L + 1) ^ max d 1)
      (fun L => (encList encA L).length + (L.length + 1) * (u L + 1) ^ max d 1) :=
  h.weaken
    (BigOLe.of_le fun _ => Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1))) _)
    (BigOLe.add
      (BigOLe.of_le fun _ => Nat.add_le_add_left
        ((Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d 1)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _)
      (BigOLe.of_le fun _ => (Nat.mul_le_mul_left _ ((pow_one _).symm.le.trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 1)))).trans (Nat.le_add_left _ _)))

private theorem BigOLe.streamPost_linearPolyBox {ι α : Type} (enc : α ↪ List Bool)
    {E N W u : ι → ℕ} {L : ι → List α} {d₁ D : ℕ}
    (hL_len : (fun x => (L x).length) ≼ N)
    (hL_mem : ∃ c, ∀ x, ∀ a ∈ L x, (enc a).length ≤ c * (W x + 1))
    (hu : u ≼ W) (hd : d₁ ≤ D) (hD1 : 1 ≤ D) :
    (fun x => (encList enc (L x)).length + ((L x).length + 1) * (u x) ^ d₁) ≼
      fun x => linearPolyBox (E x) (N x) (W x) D :=
  (BigOLe.encList_linearPolyBox (e := E) enc hL_len hL_mem hD1).add
    (BigOLe.mul_pow_linearPolyBox (hL_len.add (BigOLe.const 1 N)) hu hd)

private theorem computableInO_radixSort_post {ι α β : Type}
    {encIn : ι ↪ List Bool} {encItem : α ↪ List Bool} {encOut : β ↪ List Bool}
    {ET ES K N W : ι → ℕ} {db dL dPost : ℕ}
    {bFn : ι → ℕ} {LFn : ι → List (List Bool × α)} {post : List (List Bool × α) → β}
    (hb : ComputableInOWithOutput bFn encIn encNat
      (fun q => linearPolyBox (ET q) (N q) (W q) db)
      (fun q => linearPolyBox (ES q) (N q) (W q) db))
    (hL : ComputableInOWithOutput LFn encIn (encRadixList encItem)
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) dL)
      (fun q => linearPolyBox (ES q) (N q) (W q) dL))
    (hpost : ComputableInOWithOutput post (encRadixList encItem) encOut
      (fun L => (encRadixList encItem L).length +
        (L.length + 1) * (listMax (fun p => (encProd encBits encItem p).length) L + 1) ^ dPost)
      (fun L => (encRadixList encItem L).length +
        (L.length + 1) * (listMax (fun p => (encProd encBits encItem p).length) L + 1) ^ dPost))
    (hEnc : (fun q => (encIn q).length) ≼ ET) (hb_K : bFn ≼ K)
    (hb_enc : (fun q => (encNat (bFn q)).length) ≼ W)
    (hL_len : (fun q => (LFn q).length) ≼ N)
    (hL_mem : ∃ c, ∀ q, ∀ r ∈ LFn q, (encProd encBits encItem r).length ≤ c * (W q + 1)) :
    ∃ d, ComputableInOWithOutput (fun q => post (radixSortLSB (bFn q) (LFn q))) encIn encOut
      (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) d)
      (fun q => linearPolyBox (ES q) (N q) (W q) d) := by
  obtain ⟨cM, hcM⟩ := hL_mem
  obtain ⟨ds, hsort_raw⟩ := computableInO_radixSortLSB hb hL (M := fun q => cM * (W q + 1)) hcM
  let D := max (max db dL) (max (max ds dPost) 1)
  have hD1 : 1 ≤ D := by omega
  have hL1 : (fun q => (LFn q).length + 1) ≼ N := by bigO
  have hM1 : (fun q => cM * (W q + 1) + 1) ≼ W := by bigO
  have hU : (fun q => (encNat (bFn q)).length + cM * (W q + 1) + 1) ≼ W := by bigO
  have hsort : ComputableInOWithOutput (fun q => radixSortLSB (bFn q) (LFn q)) encIn
      (encRadixList encItem) (fun q => scaledPolyBox (ET q) (K q) (N q) (W q) D)
      (fun q => linearPolyBox (ES q) (N q) (W q) D) :=
    hsort_raw.weaken
      ((((hEnc.trans (BigOLe.of_le fun _ => Nat.le_add_right _ _)).add
        (linearPolyBox_exp_le (by omega)).to_scaledPolyBox).add
        (scaledPolyBox_exp_le (by omega))).add
        (BigOLe.scaledPolyBox_term (by bigO) hL1 hU (by omega)))
      ((((linearPolyBox_exp_le (by omega)).add (linearPolyBox_exp_le (by omega))).add
        (BigOLe.mul_linearPolyBox hL1 hM1 hD1)).add
        (BigOLe.pow_linearPolyBox (d₁ := ds) hU (by omega)))
  have hmem_s : ∀ q, ∀ p ∈ radixSortLSB (bFn q) (LFn q),
      (encProd encBits encItem p).length ≤ cM * (W q + 1) :=
    fun q p hp => hcM q p ((perm_radixSortLSB _ _).mem_iff.mp hp)
  have hstep (E : ι → ℕ) := BigOLe.streamPost_linearPolyBox (E := E) (N := N) (W := W)
    (d₁ := dPost) (D := D) (encProd encBits encItem)
    ((BigOLe.of_le fun q => (perm_radixSortLSB (bFn q) (LFn q)).length_eq.le).trans hL_len)
    ⟨cM, hmem_s⟩ ((BigOLe.listMax_of_mem_le hmem_s).add (BigOLe.const 1 W)) (by omega) hD1
  exact ⟨D, (hpost.comp hsort).weaken ((BigOLe.refl _).add (hstep ET).to_scaledPolyBox)
    ((BigOLe.refl _).add (hstep ES))⟩

private theorem length_encNat_of_mem_zipIdx {α : Type*} {L : List α} {a : α} {pos : ℕ}
    (h : (a, pos) ∈ L.zipIdx) : (encNat pos).length ≤ L.length.size :=
  (length_encNat_eq_size pos).trans_le
    (Nat.size_le_size (Nat.le_of_lt (by simpa using List.snd_lt_of_mem_zipIdx h)))

private theorem computableInO_mapZipIdx_box {ι α β : Type}
    {encIn : ι ↪ List Bool} (encα : α ↪ List Bool) (encβ : β ↪ List Bool)
    {ET ES N W TL SL : ι → ℕ} {LFn : ι → List α} (f : ℕ × α → β)
    (hL : ComputableInOWithOutput LFn encIn (encList encα) TL SL)
    (hTL : TL ≼ ET) (hSL : SL ≼ ES)
    (hL_len : ∀ x, (LFn x).length ≤ N x) (hL_sz : ∀ x, (LFn x).length.size ≤ W x)
    (hL_mem : ∀ x, ∀ a ∈ LFn x, (encα a).length ≤ W x)
    (hf : ComputableInPolyTime f (encProd encNat encα) encβ) (c : ℕ)
    (hbound : ∀ p : ℕ × α,
      (encβ (f p)).length ≤ c * ((encNat p.1).length + (encα p.2).length + 1)) :
    ∃ d, 1 ≤ d ∧ ComputableInOWithOutput (fun x => mapZipIdxFrom f 0 (LFn x)) encIn (encList encβ)
      (fun x => linearPolyBox (ET x) (N x) (W x) d)
      (fun x => linearPolyBox (ES x) (N x) (W x) d) := by
  have hstream (pos : ℕ) (L : List α) : encList encβ (mapZipIdxFrom f pos L) =
      streamEmit (fun r : ℕ × α => r.1 + 1) (fun r => encList encβ [f r]) pos L := by
    induction L generalizing pos with
    | nil => rfl
    | cons a rest ih => simp only [mapZipIdxFrom, streamEmit, encList_cons, encList_nil,
        List.append_nil, ih]
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_const (encA := encα) (encS := encNat)
    (encB := encβ) (0 : ℕ) (by fun_prop) (by fun_prop) (hstream 0)
    (lMax := fun L => L.length.size + listMax (fun v => (encα v).length) L)
    (B := fun L => (L.length + 1) * (L.length.size + listMax (fun v => (encα v).length) L + 1)) 1
    (fun L j _ => by
      rw [length_encNat_eq_size, Nat.one_mul]
      exact (Nat.size_le_size (by simp [streamState])).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
    (fun L j hj => by
      rw [Nat.one_mul]
      exact (le_listMax (f := fun v => (encα v).length) (List.getElem_mem hj)).trans
        ((Nat.le_add_left _ _).trans (Nat.le_succ _)))
    (BigOLe.encList_mul_succ encβ c (fun _ => Nat.succ_pos _)
      (fun L => (length_mapZipIdxFrom f 0 L).le) fun L r hr => by
        rw [mapZipIdxFrom_eq_zipIdx, List.mem_map] at hr
        obtain ⟨⟨a, pos⟩, hzip, rfl⟩ := hr
        exact (hbound (pos, a)).trans (Nat.mul_le_mul_left c (Nat.add_le_add_right
          (Nat.add_le_add (length_encNat_of_mem_zipIdx hzip)
            (le_listMax (f := fun v => (encα v).length) (List.fst_mem_of_mem_zipIdx hzip))) 1)))
  have hpost (E : ι → ℕ) := BigOLe.streamPost_linearPolyBox (E := E) (N := N) (W := W)
    (u := fun x => (LFn x).length.size + listMax (fun v => (encα v).length) (LFn x) + 1)
    (d₁ := max d 1) (D := max d 1) encα (BigOLe.of_le hL_len)
    ⟨1, fun x a ha => (hL_mem x a ha).trans (by omega)⟩
    (((BigOLe.of_le hL_sz).add (BigOLe.of_le fun x => listMax_le (hL_mem x))).add
      (BigOLe.const 1 W)) le_rfl (le_max_right d 1)
  exact ⟨max d 1, le_max_right d 1, ((weaken_streamFold_symm hsf).comp hL).weaken
    ((hTL.trans BigOLe.linearPolyBox_base).add (hpost ET))
    ((hSL.trans BigOLe.linearPolyBox_base).add (hpost ES))⟩

private theorem gatherScan_enc_bound {α : Type} (encα : α ↪ List Bool) (default : α)
    {L : List (List Bool × GatherPayload α)} {P V : ℕ}
    (hP : ∀ it ∈ L, (encNat it.2.pos).length ≤ P) (hV : ∀ it ∈ L, (encα it.2.val).length ≤ V)
    {r : List Bool × α} (hr : r ∈ gatherScan default ⟨false, 0, default⟩ L) :
    (encProd encBits encα r).length ≤ 2 * P + V + (encα default).length + 1 := by
  obtain ⟨⟨it, hit, hr1⟩, hv⟩ := gatherScan_mem default ⟨false, 0, default⟩ L hr
  have hpos : (encBits r.1).length ≤ P := hr1 ▸ hP it hit
  have hval : (encα r.2).length ≤ V + (encα default).length := by
    rcases hv with h | h | ⟨it', hit', h⟩
    · exact h ▸ Nat.le_add_left _ _
    · exact h ▸ Nat.le_add_left _ _
    · exact h ▸ (hV it' hit').trans (Nat.le_add_right _ _)
  enc_len at hpos ⊢

private theorem foldl_gatherScanNext_mem {α : Type*} (st₀ : GatherScanState α)
    (l : List (List Bool × GatherPayload α)) :
    l.foldl gatherScanNext st₀ = st₀ ∨
      ∃ item ∈ l, l.foldl gatherScanNext st₀ = ⟨true, item.2.idx, item.2.val⟩ := by
  induction l generalizing st₀ with
  | nil => exact Or.inl rfl
  | cons a t ih =>
    rcases ih (gatherScanNext st₀ a) with h | ⟨it, hit, h⟩
    · rw [List.foldl_cons, h]
      by_cases hq : a.2.isQuery
      · exact Or.inl (by simp [gatherScanNext, hq])
      · exact Or.inr ⟨a, List.mem_cons_self .., by simp [gatherScanNext, hq]⟩
    · exact Or.inr ⟨it, List.mem_cons_of_mem _ hit, h⟩

private theorem computableInO_gatherScan {α : Type} (encα : α ↪ List Bool) (default : α) :
    ∃ d, ComputableInOWithOutput
      (fun L : List (List Bool × GatherPayload α) => gatherScan default ⟨false, 0, default⟩ L)
      (encList (encGatherItem α encα)) (encList (encProd encBits encα))
      (fun L => (encList (encGatherItem α encα) L).length +
        (L.length + 1) * (listMax (fun p => (encGatherItem α encα p).length) L + 1) ^ d)
      (fun L => (encList (encGatherItem α encα) L).length +
        (L.length + 1) * (listMax (fun p => (encGatherItem α encα p).length) L + 1) ^ d) := by
  let encItem := encGatherItem α encα
  let M L := listMax (fun p => (encItem p).length) L
  let cDef := (encα default).length
  have hfield (a : List Bool × GatherPayload α) :
      (encNat a.2.idx).length ≤ (encItem a).length ∧
      (encα a.2.val).length ≤ (encItem a).length ∧
      (encNat a.2.pos).length ≤ (encItem a).length := by
    enc_len [encItem, encGatherItem, encGatherPayload_apply, encGatherPayloadFields]
  have hstream (st : GatherScanState α) (L : List (List Bool × GatherPayload α)) :
      encList (encProd encBits encα) (gatherScan default st L) =
        streamEmit (fun q => gatherScanNext q.1 q.2)
          (fun q => encList (encProd encBits encα) (gatherScanEmit default q.1 q.2)) st L := by
    induction L generalizing st with
    | nil => rfl
    | cons a t ih => simp only [gatherScan, encList_append, streamEmit, ih]
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_const (encA := encItem)
    (encS := encGatherScanState α encα) (encB := encProd encBits encα) ⟨false, 0, default⟩
    (by
      unfold gatherScanNext
      fun_prop)
    (by
      unfold gatherScanEmit
      fun_prop)
    (g := fun L => gatherScan default ⟨false, 0, default⟩ L) (hstream ⟨false, 0, default⟩)
    (lMax := M) (B := fun L => (L.length + 1) * (M L + 1)) (cDef + 9)
    (fun L j _ => by
      change (encGatherScanState α encα
        ((L.take j).foldl gatherScanNext ⟨false, 0, default⟩)).length ≤ _
      rcases foldl_gatherScanNext_mem ⟨false, 0, default⟩ (L.take j) with h | ⟨it, hit, h⟩
      · rw [h]
        have : (encGatherScanState α encα ⟨false, 0, default⟩).length ≤ cDef + 6 := by
          enc_len [encGatherScanState_apply, encGatherScanStateFields, cDef,
            length_encNat_eq_size, Nat.size_zero]
        nlinarith
      · rw [h]
        have := le_listMax (f := fun p => (encItem p).length) (List.mem_of_mem_take hit)
        have := hfield it
        have : (encGatherScanState α encα ⟨true, it.2.idx, it.2.val⟩).length ≤ 3 * M L + 6 := by
          enc_len [encGatherScanState_apply, encGatherScanStateFields, M]
        nlinarith)
    (fun L j hj => (le_listMax (f := fun p => (encItem p).length) (List.getElem_mem hj)).trans
      (by nlinarith))
    (BigOLe.encList_mul_succ (encProd encBits encα) (cDef + 4) (fun _ => Nat.succ_pos _)
      (fun L => (length_gatherScan ..).le.trans List.countP_le_length) fun L r hr => by
        have := gatherScan_enc_bound encα default (P := M L) (V := M L)
          (fun it hit => (hfield it).2.2.trans (le_listMax (f := fun p => (encItem p).length) hit))
          (fun it hit => (hfield it).2.1.trans
            (le_listMax (f := fun p => (encItem p).length) hit)) hr
        dsimp only [cDef]
        nlinarith)
  exact ⟨max d 1, weaken_streamFold_symm hsf⟩

private theorem gather_item_enc_bounds {α : Type} (encα : α ↪ List Bool) (default : α)
    {data : List (ℕ × α)} {queries : List ℕ} {b M : ℕ}
    (hMD : ∀ p ∈ data, (encNat p.1).length ≤ M ∧ (encα p.2).length ≤ M)
    (hMQ : ∀ q ∈ queries, (encNat q).length ≤ M) :
    let W := (encNat b).length + queries.length.size + M
    let comb := data.map tagDataItem ++ mapZipIdxFrom (tagQueryItem default) 0 queries
    (∀ item ∈ comb,
      (encGatherItem α encα item).length ≤ (2 * (encα default).length + 18) * (W + 1)) ∧
    (∀ r ∈ gatherAnswered b default data queries,
      (encProd encBits encα r).length ≤ (2 * (encα default).length + 6) * (W + 1)) := by
  intro W comb
  have hcomb {item : List Bool × GatherPayload α} (hmem : item ∈ comb) :
      (encBits item.1).length ≤ M + 1 ∧ (encNat item.2.idx).length ≤ M ∧
      (encα item.2.val).length ≤ M + (encα default).length ∧
      (encNat item.2.pos).length ≤ queries.length.size := by
    rcases List.mem_append.mp hmem with hd | hq
    · obtain ⟨⟨idx, v⟩, hdv, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hi, hv⟩ := hMD (idx, v) hdv
      exact ⟨by simpa [encBits_apply, encNat_apply] using Nat.add_le_add_right hi 1, hi,
        hv.trans (Nat.le_add_right _ _), by simp [encNat_apply]⟩
    · rw [mapZipIdxFrom_eq_zipIdx] at hq
      obtain ⟨⟨idx, pos⟩, hzip, rfl⟩ := List.mem_map.mp hq
      have hi := hMQ idx (List.fst_mem_of_mem_zipIdx hzip)
      exact ⟨by simpa [encBits_apply, encNat_apply] using Nat.add_le_add_right hi 1, hi,
        Nat.le_add_left _ _, length_encNat_of_mem_zipIdx hzip⟩
  refine ⟨fun item hmem => ?_, fun r hr => ?_⟩
  · obtain ⟨hbits, hi, hv, hpos⟩ := hcomb hmem
    have hitem : (encGatherItem α encα item).length ≤
        2 * (encBits item.1).length + 2 * (encNat item.2.idx).length +
        2 * (encα item.2.val).length + (encNat item.2.pos).length + 8 := by
      enc_len [encGatherItem, encGatherPayload_apply, encGatherPayloadFields]
    dsimp only [W]
    nlinarith
  · have := gatherScan_enc_bound encα default (P := queries.length.size)
      (V := M + (encα default).length)
      (fun _ hit => (hcomb ((perm_radixSortLSB _ _).mem_iff.mp hit)).2.2.2)
      (fun _ hit => (hcomb ((perm_radixSortLSB _ _).mem_iff.mp hit)).2.2.1) hr
    dsimp only [W]
    nlinarith

/-! ### 5. Native `MultiTapeTM` complexity (`computableInO_gatherByKey` & `..._gatherByIndex`) -/

/-- Native `MultiTapeTM` complexity of `gatherByKey`: quasi-linear in `|data| + |queries|` times
the key bit-widths and a polynomial in `|enc b|`, `|queries|.size`, and max entry encoding
length `M`. -/
theorem computableInO_gatherByKey {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {data : γ → List (ℕ × α)} {queries : γ → List ℕ}
    {Tb Sb TD SD TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (hdata : ComputableInOWithOutput data encIn (encList (encProd encNat encα)) TD SD)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMD : ∀ x, ∀ p ∈ data x, (encNat p.1).length ≤ M x ∧ (encα p.2).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => gatherByKey (b x) default (data x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TD x + TQ x +
        (b x + (queries x).length.size + 1) *
          (((data x).length + (queries x).length + 1) *
            ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d + 1))
      (fun x => (encIn x).length + Sb x + SD x + SQ x +
        ((data x).length + (queries x).length + 1) *
          ((encNat (b x)).length + (queries x).length.size + M x + 1) ^ d) := by
  let cDef := (encα default).length
  let BT (x : γ) := (encIn x).length + Tb x + TD x + TQ x
  let BS (x : γ) := (encIn x).length + Sb x + SD x + SQ x
  let K (x : γ) := b x + (queries x).length.size
  let N (x : γ) := (data x).length + (queries x).length
  let W (x : γ) := (encNat (b x)).length + (queries x).length.size + M x
  have hle {a b c d : ℕ} : a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d := by omega
  have hle3 {a b c : ℕ} : a ≤ a + b + c ∧ b ≤ a + b + c := by omega
  have hEncBT : (fun x => (encIn x).length) ≼ BT := BigOLe.of_le fun _ => hle.1
  have hbox (E : γ → ℕ) {f : γ → ℕ} {d : ℕ} (h : ∀ x, f x ≤ E x) :=
    BigOLe.of_le (u := f) (v := fun x => linearPolyBox (E x) (N x) (W x) d)
      fun x => (h x).trans (Nat.le_add_right _ _)
  have hW1 : (fun x => (encNat (b x)).length) ≼ W := BigOLe.of_le fun _ => hle3.1
  have hW2 : (fun x => (queries x).length.size) ≼ W := BigOLe.of_le fun _ => hle3.2
  obtain ⟨_, hdm⟩ := computableInO_streamMap_box (f := tagDataItem) (encB := encGatherItem α encα)
    (hdata.weaken (hbox BT (d := 1) fun _ => hle.2.2) (hbox BS (d := 1) fun _ => hle.2.2))
    (by fun_prop) (BigOLe.of_le fun _ => Nat.le_add_right _ _)
    ⟨3, fun x p hp => by
      obtain ⟨h1, h2⟩ := hMD x p hp
      enc_len [W]⟩
  obtain ⟨_, _, htq⟩ := computableInO_mapZipIdx_box encNat (encGatherItem α encα)
    (ET := BT) (ES := BS) (N := N) (W := W) (tagQueryItem default) hqueries
    (BigOLe.of_le fun _ => Nat.le_add_left _ _) (BigOLe.of_le fun _ => Nat.le_add_left _ _)
    (fun _ => Nat.le_add_left _ _) (fun _ => hle3.2)
    (fun x q hq => (hMQ x q hq).trans (Nat.le_add_left _ _)) (by fun_prop) (2 * cDef + 10)
    fun ⟨pos, idx⟩ => by
      have : (encGatherItem α encα (tagQueryItem default (pos, idx))).length ≤
          4 * (encNat idx).length + 2 * cDef + (encNat pos).length + 10 := by
        enc_len [encGatherItem, tagQueryItem, encGatherPayload_apply, encGatherPayloadFields,
          encBits_apply, encNat_apply, cDef]
      nlinarith
  have hb1 := (ComputableInOWithOutput.natSucc.comp hb).weaken
    ((hbox BT (d := 2) fun _ => hle.2.1).add (BigOLe.pow_linearPolyBox (by bigO) le_rfl))
    ((hbox BS (d := 2) fun _ => hle.2.1).add (BigOLe.width_linearPolyBox (by bigO) (by decide)))
  obtain ⟨_, hsc⟩ := computableInO_gatherScan encα default
  obtain ⟨_, hans⟩ := computableInO_radixSort_post hb1
    ((computableInO_append_box hdm htq).weaken (BigOLe.refl _).to_scaledPolyBox (BigOLe.refl _))
    hsc hEncBT ((BigOLe.of_le fun _ => Nat.le_add_right _ _).add (BigOLe.const 1 K))
    ((BigOLe.of_le fun x => length_encNat_add_le (b x) 1).trans (by bigO))
    (BigOLe.of_le fun x => by simp [length_mapZipIdxFrom, N])
    ⟨2 * cDef + 18, fun x => (gather_item_enc_bounds encα default (hMD x) (hMQ x)).1⟩
  obtain ⟨_, _, hszDeg⟩ := (unary_to_binary.comp binary_size).exists_degree
  have hencQ (E f : γ → ℕ) (hf : ∀ x, f x ≤ E x) := (hbox E (d := 1) hf).add
    (BigOLe.encList_linearPolyBox (e := E) (N := N) (W := W) encNat
      (BigOLe.of_le fun _ => Nat.le_add_left _ _)
      ⟨1, fun x q hq => ((hMQ x q hq).trans (Nat.le_add_left (M x) _)).trans
        ((Nat.le_succ (W x)).trans_eq (Nat.one_mul _).symm)⟩ le_rfl)
  have hqSize := computableInO_comp_polyBox
    (((ComputableInOWithOutput.listLengthBin encNat).comp hqueries).weaken
      (hencQ BT TQ fun _ => Nat.le_add_left _ _) (hencQ BS SQ fun _ => Nat.le_add_left _ _))
    hszDeg.inO (((BigOLe.of_le fun x => (length_encNat_eq_size _).le).trans hW2).add
      (BigOLe.const 1 W))
  obtain ⟨_, hsnd⟩ := ComputableInOWithOutput.streamMap (f := Prod.snd) (snd encBits encα)
  obtain ⟨D, hres⟩ := computableInO_radixSort_post hqSize hans hsnd hEncBT
    (BigOLe.of_le fun _ => Nat.le_add_left _ _)
    ((BigOLe.of_le fun x => length_encNat_le_self _).trans hW2)
    (BigOLe.of_le fun x => ((length_gatherScan ..).le.trans List.countP_le_length).trans_eq
      ((perm_radixSortLSB _ _).length_eq.trans (by simp [length_mapZipIdxFrom, N])))
    ⟨2 * cDef + 6, fun x => (gather_item_enc_bounds encα default (hMD x) (hMQ x)).2⟩
  exact ⟨D, hres.of_enc_eq fun _ => rfl⟩

/-- Native `MultiTapeTM` complexity of `gatherByIndex`: quasi-linear in `|table| + |queries|`
times the index bit-widths and a polynomial in `|enc b|`, `(|table| + |queries|).size`, and max
entry encoding length `M`. -/
theorem computableInO_gatherByIndex {α γ : Type} {encα : α ↪ List Bool}
    {encIn : γ ↪ List Bool} (default : α)
    {b : γ → ℕ} {table : γ → List α} {queries : γ → List ℕ}
    {Tb Sb TT ST TQ SQ : γ → ℕ}
    (hb : ComputableInOWithOutput b encIn encNat Tb Sb)
    (htable : ComputableInOWithOutput table encIn (encList encα) TT ST)
    (hqueries : ComputableInOWithOutput queries encIn (encList encNat) TQ SQ)
    {M : γ → ℕ}
    (hMT : ∀ x, ∀ v ∈ table x, (encα v).length ≤ M x)
    (hMQ : ∀ x, ∀ q ∈ queries x, (encNat q).length ≤ M x) :
    ∃ d, ComputableInOWithOutput (fun x => gatherByIndex (b x) default (table x) (queries x))
      encIn (encList encα)
      (fun x => (encIn x).length + Tb x + TT x + TQ x +
        (b x + ((table x).length + (queries x).length).size + 1) *
          (((table x).length + (queries x).length + 1) *
            ((encNat (b x)).length + ((table x).length + (queries x).length).size + M x + 1) ^ d +
            1))
      (fun x => (encIn x).length + Sb x + ST x + SQ x +
        ((table x).length + (queries x).length + 1) *
          ((encNat (b x)).length + ((table x).length + (queries x).length).size +
            M x + 1) ^ d) := by
  let N (x : γ) := (table x).length + (queries x).length
  let W (x : γ) := (encNat (b x)).length + (N x).size + M x
  let M' (x : γ) : ℕ := M x + (N x).size
  let BT (x : γ) := (encIn x).length + Tb x + TT x + TQ x
  let BS (x : γ) := (encIn x).length + Sb x + ST x + SQ x
  let K (x : γ) := b x + (N x).size
  obtain ⟨di, _, hdata⟩ := computableInO_mapZipIdx_box encα (encProd encNat encα)
    (ET := BT) (ES := BS) (N := N) (W := W) id htable
    (BigOLe.of_le fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (BigOLe.of_le fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
    (fun _ => Nat.le_add_right _ _)
    (fun x => (Nat.size_le_size (Nat.le_add_right _ _ : (table x).length ≤ N x)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    (fun x v hv => (hMT x v hv).trans (Nat.le_add_left _ _)) id' 2 fun _ => by enc_len [id_eq]
  have hMD : ∀ x, ∀ p ∈ mapZipIdxFrom id 0 (table x),
      (encNat p.1).length ≤ M' x ∧ (encα p.2).length ≤ M' x := fun x p hp => by
    rw [mapZipIdxFrom_eq_zipIdx, List.mem_map] at hp
    obtain ⟨⟨v, pos⟩, hzip, rfl⟩ := hp
    exact ⟨((length_encNat_of_mem_zipIdx hzip).trans
        (Nat.size_le_size (Nat.le_add_right _ _))).trans (Nat.le_add_left _ _),
      (hMT x v (List.fst_mem_of_mem_zipIdx hzip)).trans (Nat.le_add_right _ _)⟩
  obtain ⟨dk, hk⟩ := computableInO_gatherByKey default hb hdata hqueries (M := M') hMD
    (fun x q hq => (hMQ x q hq).trans (Nat.le_add_right _ _))
  let D := max di dk + 1
  have hK : (fun x => b x + (queries x).length.size + 1) ≼ K :=
    (BigOLe.of_le fun x => Nat.add_le_add_left
      (Nat.size_le_size (Nat.le_add_left _ _)) (b x)).add (BigOLe.const 1 K)
  have hN : (fun x => (mapZipIdxFrom id 0 (table x)).length + (queries x).length + 1) ≼ N :=
    ⟨1, fun x => by simp [length_mapZipIdxFrom, N]⟩
  have hU : (fun x => (encNat (b x)).length + (queries x).length.size + M' x + 1) ≼ W :=
    ⟨2, fun x => by
      have := Nat.size_le_size (Nat.le_add_left (queries x).length (table x).length)
      dsimp only [M', W, N]
      omega⟩
  have hpre (E f1 f3 : γ → ℕ) (h : ∀ x, (encIn x).length + f1 x + f3 x ≤ E x) :
      (fun x => (encIn x).length + f1 x + linearPolyBox (E x) (N x) (W x) di + f3 x) ≼
        fun x => linearPolyBox (E x) (N x) (W x) D :=
    (BigOLe.of_le fun x => by
      have := h x
      omega : _ ≼ fun x => E x + linearPolyBox (E x) (N x) (W x) di).trans
      (BigOLe.linearPolyBox_base.add (linearPolyBox_exp_le (by omega)))
  have h124 {a b c d : ℕ} : a + b + d ≤ a + b + c + d := by omega
  refine ⟨D, (hk.of_enc_eq
    (g := fun x => gatherByIndex (b x) default (table x) (queries x)) fun _ => rfl).weaken
    ((BigOLe.to_scaledPolyBox (hpre BT Tb TQ fun _ => h124)).add
      (BigOLe.scaledPolyBox_term (E := BT) hK hN hU (by omega : dk ≤ D)))
    ((hpre BS Sb SQ fun _ => h124).add
      (BigOLe.mul_pow_linearPolyBox (e := BS) hN hU (by omega : dk ≤ D)))⟩

end Turing.MultiTapeTM
