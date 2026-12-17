/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CuckooHashing.HashFamily
public import CslibFrontier.Probability.HashFamily
import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.FinIndex

/-!
# Stash-0 Cuckoo Hashing and Simple-Hash Sender Expansion

Provides an abstract `d`-hash stash-0 Cuckoo hashing interface (`CuckooScheme`) together with
dummy-padded receiver bin query keys (`receiverQueryKeys`) and simple-hash sender expansion
(`SenderPoint`, `simpleHashSender`), together with deterministic first-match key alignment and
probabilistic collision bounds.

Unlike the concrete two-table displacement model in
`CslibFrontier.DataStructure.Dictionary.CuckooHashing.Basic`, `CuckooScheme` abstracts over an
arbitrary number `p.numHashes` of candidate hash functions, an arbitrary seed distribution
`seedDist : PMF CSeed`, and a deterministic stash-0 placement function `cuckooPlace` returning
`none` on placement failure (including eviction-cap exhaustion for replay).
`CuckooScheme.ofCuckooHashPair` instantiates this interface from any `IsCuckooHashPair`
(`CslibFrontier.DataStructure.Dictionary.CuckooHashing.HashFamily`) using `pureReplay` across
`m + m` bins with failure bound `1 / 2`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooHashing.CuckooParams`, `.BinEntry`: hash/bin configuration
  and occupied-bin metadata `(itemIndex, hashIndex)`.
* `Cslib.DataStructure.Dictionary.CuckooHashing.CuckooPlacementValid`: stash-0 placement invariant
  (index bounds, bin-hash consistency, zero-stash completeness, and unique bin per item).
* `Cslib.DataStructure.Dictionary.CuckooHashing.CuckooScheme`: abstract `d`-hash stash-0 Cuckoo
  scheme with seed distribution `seedDist` and placement-failure bound `failBound : ℝ≥0∞`.
* `Cslib.DataStructure.Dictionary.CuckooHashing.receiverQueryKeys`: receiver per-bin query keys
  padded with dummy keys in empty bins.
* `Cslib.DataStructure.Dictionary.CuckooHashing.SenderPoint`, `.simpleHashSender`: simple-hash
  sender expansion emitting `items.length * p.numHashes` points in row-major `(j, l)` order.
* `Cslib.DataStructure.Dictionary.CuckooHashing.DummiesDisjointFrom`: empty-bin dummy disjointness
  from sender query keys.
* `Cslib.DataStructure.Dictionary.CuckooHashing.CuckooScheme.ofCuckooHashPair`: `2`-hash instance
  from `IsCuckooHashPair` and `pureReplay`.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooHashing.find_senderPoint_some`,
  `.find_senderPoint_none`: exact first-match lookup correspondence between receiver Cuckoo bins
  and sender simple-hash points (without requiring duplicate-free sender lists).
* `Cslib.DataStructure.Dictionary.CuckooHashing.toOuterMeasure_not_dummiesDisjointFrom_le`: union
  bound `p.numBins * pts.length / |F|` for empty-bin dummies colliding with sender query keys.
* `Cslib.DataStructure.Dictionary.CuckooHashing.toOuterMeasure_not_queryKeyInjOn_le`: universal
  hash union bound on query-key collisions over `Fin p.numHashes × (X ∪ Y)`.

## References

* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*]
  [RindalSchoppmann2021].
* [R. Pagh, F. F. Rodler, *Cuckoo hashing*][PaghRodler2004].
-/

public section

namespace Cslib.DataStructure.Dictionary.CuckooHashing

open Cslib Cslib.Probability
open scoped ENNReal NNReal

section Definitions

/-- Configuration parameters for `d`-hash stash-0 Cuckoo and simple hashing. -/
structure CuckooParams : Type where
  /-- Number of candidate hash functions per item. -/
  numHashes : ℕ
  /-- Total number of Cuckoo table bins `m`. -/
  numBins : ℕ

/-- Metadata stored in an occupied Cuckoo table bin: the placed item's list index and the hash
index under which it was placed. -/
structure BinEntry (numHashes : ℕ) : Type where
  /-- Index of the placed item in the receiver's item list. -/
  itemIndex : ℕ
  /-- Hash index in `Fin numHashes` that mapped the item to this bin. -/
  hashIndex : Fin numHashes

/-- Stash-0 Cuckoo placement validity invariant for a bin assignment table over `items`. -/
structure CuckooPlacementValid {ID : Type*} {p : CuckooParams}
    (hashBin : Fin p.numHashes → ID → Fin p.numBins) (items : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) : Prop where
  /-- Every occupied bin stores an index within `items.length`. -/
  index_lt : ∀ b e, table b = some e → e.itemIndex < items.length
  /-- Every placed item sits in the bin designated by `hashBin` for its stored hash index. -/
  bin_matches : ∀ b e (h : table b = some e),
    hashBin e.hashIndex (items[e.itemIndex]'(index_lt b e h)) = b
  /-- Zero-stash completeness: every item in `items` is placed in some bin. -/
  every_item_placed : ∀ i : Fin items.length, ∃ b l, table b = some ⟨i.val, l⟩
  /-- Each item index appears in at most one bin. -/
  unique_bin_per_item : ∀ b₁ b₂ e₁ e₂,
    table b₁ = some e₁ → table b₂ = some e₂ → e₁.itemIndex = e₂.itemIndex → b₁ = b₂

/-- Abstract `d`-hash stash-0 Cuckoo hashing scheme over seed distribution `seedDist`. -/
structure CuckooScheme (ID CSeed : Type*) (p : CuckooParams) where
  /-- Seed distribution for candidate bin hashes and placement. -/
  seedDist : PMF CSeed
  /-- Maximum number of receiver items supported by this parameter choice. -/
  maxItems : ℕ
  /-- Candidate bin index for hash function `l` and item `x` under `seed`. -/
  hashBin : CSeed → Fin p.numHashes → ID → Fin p.numBins
  /-- Deterministic stash-0 placement returning `none` on placement failure (including eviction-cap
  exhaustion for replay). -/
  cuckooPlace : CSeed → List ID → Option (Fin p.numBins → Option (BinEntry p.numHashes))
  /-- Upper bound on placement failure probability over `seedDist`. -/
  failBound : ℝ≥0∞
  /-- Any successful placement on a duplicate-free list satisfies `CuckooPlacementValid`. -/
  cuckooPlace_spec : ∀ seed items table, items.Nodup → cuckooPlace seed items = some table →
    CuckooPlacementValid (hashBin seed) items table
  /-- Placement failure probability over `seedDist` is at most `failBound`. -/
  cuckooPlace_fail_le : ∀ items, items.Nodup → items.length ≤ maxItems →
    seedDist.toOuterMeasure {s | cuckooPlace s items = none} ≤ failBound

/-- Receiver per-bin query keys derived from `deriveQueryKey`, `items`, and `table`, padded with
`dummies b` in empty bins. -/
@[expose] def receiverQueryKeys {ID F : Type*} {p : CuckooParams}
    (deriveQueryKey : Fin p.numHashes → ID → F) (items : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) (dummies : Fin p.numBins → F)
    (b : Fin p.numBins) : F :=
  match table b with
  | some e =>
    match items[e.itemIndex]? with
    | some y => deriveQueryKey e.hashIndex y
    | none => dummies b
  | none => dummies b

/-- One sender simple-hashing point `(queryKey, bin, itemIndex, hashIndex)`. -/
structure SenderPoint (F : Type*) (p : CuckooParams) where
  /-- Domain-separated query key for `(hashIndex, item)`. -/
  queryKey : F
  /-- Candidate destination bin `hashBin hashIndex item`. -/
  bin : Fin p.numBins
  /-- Index of the originating sender item. -/
  itemIndex : ℕ
  /-- Candidate hash index in `Fin p.numHashes`. -/
  hashIndex : Fin p.numHashes

/-- Expand `items` into `items.length * p.numHashes` sender points in row-major `(j, l)` order. -/
@[expose] def simpleHashSender {ID F : Type*} {p : CuckooParams}
    (hashBin : Fin p.numHashes → ID → Fin p.numBins)
    (deriveQueryKey : Fin p.numHashes → ID → F) (items : List ID) :
    List (SenderPoint F p) :=
  (List.finRange items.length).flatMap fun j =>
    (List.finRange p.numHashes).map fun l =>
      { queryKey := deriveQueryKey l items[j]
        bin := hashBin l items[j]
        itemIndex := j.val
        hashIndex := l }

/-- Empty-bin dummy keys in `dummies` never collide with any sender point's `queryKey`. -/
@[expose] def DummiesDisjointFrom {F : Type*} {p : CuckooParams}
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) (dummies : Fin p.numBins → F)
    (pts : List (SenderPoint F p)) : Prop :=
  ∀ b, table b = none → ∀ pt ∈ pts, dummies b ≠ pt.queryKey

end Definitions

section StructuralLemmas

variable {ID F : Type*} {p : CuckooParams}
  (hashBin : Fin p.numHashes → ID → Fin p.numBins)
  (deriveQueryKey : Fin p.numHashes → ID → F)

/-- `simpleHashSender` always emits `items.length * p.numHashes` points. -/
@[simp]
theorem simpleHashSender_length (items : List ID) :
    (simpleHashSender hashBin deriveQueryKey items).length = items.length * p.numHashes := by
  simp only [simpleHashSender, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

private theorem simpleHashSender_mem_iff (items : List ID) (pt : SenderPoint F p) :
    pt ∈ simpleHashSender hashBin deriveQueryKey items ↔
      ∃ (j : Fin items.length) (l : Fin p.numHashes),
        pt = { queryKey := deriveQueryKey l items[j]
               bin := hashBin l items[j]
               itemIndex := j.val
               hashIndex := l } := by
  unfold simpleHashSender
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hmem⟩
    rw [List.mem_map] at hmem
    rcases hmem with ⟨l, _, rfl⟩
    exact ⟨j, l, rfl⟩
  · rintro ⟨j, l, rfl⟩
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [List.mem_map]
    exact ⟨l, List.mem_finRange l, rfl⟩

end StructuralLemmas

section KeyAlignment

variable {ID F : Type*} {p : CuckooParams}
  (hashBin : Fin p.numHashes → ID → Fin p.numBins)
  (deriveQueryKey : Fin p.numHashes → ID → F)

private theorem key_alignment (X Y : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) (dummies : Fin p.numBins → F)
    (ht : CuckooPlacementValid hashBin Y table)
    (hInj : Set.InjOn (Function.uncurry deriveQueryKey) (Set.univ ×ˢ {x | x ∈ X ∨ x ∈ Y}))
    (hDum : DummiesDisjointFrom table dummies (simpleHashSender hashBin deriveQueryKey X))
    (b : Fin p.numBins) (pt : SenderPoint F p)
    (hpt : pt ∈ simpleHashSender hashBin deriveQueryKey X)
    (hdec : pt.queryKey = receiverQueryKeys deriveQueryKey Y table dummies b) :
    ∃ e y, table b = some e ∧ Y[e.itemIndex]? = some y ∧
      X[pt.itemIndex]? = some y ∧ pt.bin = b ∧ pt.hashIndex = e.hashIndex := by
  obtain ⟨j, l', rfl⟩ := (simpleHashSender_mem_iff hashBin deriveQueryKey X pt).mp hpt
  have hXget : X[j.val]? = some X[j] := List.getElem?_eq_getElem j.isLt
  cases htb : table b with
  | none =>
    have hqk : receiverQueryKeys deriveQueryKey Y table dummies b = dummies b := by
      simp only [receiverQueryKeys, htb]
    exact absurd (hqk ▸ hdec) (Ne.symm (hDum b htb _ hpt))
  | some e =>
    have hidx : e.itemIndex < Y.length := ht.index_lt b e htb
    have hYget : Y[e.itemIndex]? = some (Y[e.itemIndex]'hidx) := List.getElem?_eq_getElem hidx
    have hqk : receiverQueryKeys deriveQueryKey Y table dummies b =
        deriveQueryKey e.hashIndex (Y[e.itemIndex]'hidx) := by
      simp only [receiverQueryKeys, htb, hYget]
    rw [hqk] at hdec
    rcases Prod.mk.inj (hInj (x₁ := (l', X[j])) (x₂ := (e.hashIndex, Y[e.itemIndex]'hidx))
      ⟨trivial, Or.inl (List.getElem_mem j.isLt)⟩
      ⟨trivial, Or.inr (List.getElem_mem hidx)⟩ hdec) with ⟨hl, hxy⟩
    exact ⟨e, Y[e.itemIndex]'hidx, rfl, hYget, hxy ▸ hXget,
      by dsimp only; rw [hl, hxy]; exact ht.bin_matches b e htb, hl⟩

/-- Positive first-match lookup lemma: when `List.find?` finds a sender point matching receiver bin
`b`'s query key under valid placement, query-key injectivity, and dummy disjointness, bin `b` holds
that item at `pt.bin = b` and `pt.hashIndex = e.hashIndex`, and `pt.itemIndex` is the earliest index
in `X` with value `y` (requiring no `X.Nodup` hypothesis). -/
theorem find_senderPoint_some [DecidableEq F] (X Y : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) (dummies : Fin p.numBins → F)
    (ht : CuckooPlacementValid hashBin Y table)
    (hInj : Set.InjOn (Function.uncurry deriveQueryKey) (Set.univ ×ˢ {x | x ∈ X ∨ x ∈ Y}))
    (hDum : DummiesDisjointFrom table dummies (simpleHashSender hashBin deriveQueryKey X))
    (b : Fin p.numBins) {pt : SenderPoint F p}
    (hfind : (simpleHashSender hashBin deriveQueryKey X).find?
        (fun pt => decide (pt.queryKey =
          receiverQueryKeys deriveQueryKey Y table dummies b)) = some pt) :
    ∃ e y, table b = some e ∧ Y[e.itemIndex]? = some y ∧
      X[pt.itemIndex]? = some y ∧ pt.bin = b ∧ pt.hashIndex = e.hashIndex ∧
      ∀ j < pt.itemIndex, X[j]? ≠ some y := by
  have hpt : pt ∈ simpleHashSender hashBin deriveQueryKey X := List.mem_of_find?_eq_some hfind
  have hdec : pt.queryKey = receiverQueryKeys deriveQueryKey Y table dummies b := by
    simpa only [decide_eq_true_eq] using List.find?_some hfind
  obtain ⟨e, y, htb, hYget, hXget, hbin, hl⟩ :=
    key_alignment hashBin deriveQueryKey X Y table dummies ht hInj hDum b pt hpt hdec
  refine ⟨e, y, htb, hYget, hXget, hbin, hl, fun j hj hXj => ?_⟩
  obtain ⟨hj_lt, hXj_eq⟩ := List.getElem?_eq_some_iff.mp hXj
  let row : Fin X.length → List (SenderPoint F p) := fun k =>
    (List.finRange p.numHashes).map fun l =>
      ⟨deriveQueryKey l X[k], hashBin l X[k], k.val, l⟩
  let pre := ((List.finRange X.length).take pt.itemIndex).flatMap row
  let suf := ((List.finRange X.length).drop pt.itemIndex).flatMap row
  have hsplit : simpleHashSender hashBin deriveQueryKey X = pre ++ suf := by
    rw [simpleHashSender, ← List.flatMap_append, List.take_append_drop]
  have hpre_mem : ⟨deriveQueryKey e.hashIndex X[j], hashBin e.hashIndex X[j], j, e.hashIndex⟩ ∈
      pre := by
    refine List.mem_flatMap.mpr ⟨⟨j, hj_lt⟩, ?_,
      List.mem_map.mpr ⟨e.hashIndex, List.mem_finRange _, rfl⟩⟩
    exact List.mem_take_iff_getElem.mpr ⟨j, by simp [hj_lt, hj], by simp⟩
  have hmatch : decide (deriveQueryKey e.hashIndex X[j] =
      receiverQueryKeys deriveQueryKey Y table dummies b) = true := by
    simp [receiverQueryKeys, htb, hYget, hXj_eq]
  rw [hsplit, List.find?_append] at hfind
  cases hpf : pre.find? (fun pt => decide (pt.queryKey =
      receiverQueryKeys deriveQueryKey Y table dummies b)) with
  | none => exact absurd (List.find?_eq_none.mp hpf _ hpre_mem) (by simp [hmatch])
  | some q =>
    have hqpt : q = pt := Option.some.inj (by simpa [hpf] using hfind)
    obtain ⟨k, hk, hptk⟩ := List.mem_flatMap.mp (hqpt ▸ List.mem_of_find?_eq_some hpf)
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hptk
    obtain ⟨m, hm, hkm⟩ := List.mem_take_iff_getElem.mp hk
    have hlt_m : m < pt.itemIndex := (Nat.lt_min.mp hm).1
    have hkv : k.val = m := by simpa using (congrArg Fin.val hkm).symm
    have hitem : pt.itemIndex = m := (congrArg SenderPoint.itemIndex hEq).symm.trans hkv
    exact lt_irrefl m (hitem ▸ hlt_m)

/-- Negative lookup lemma: when `List.find?` returns `none` for receiver bin `b`'s query key,
bin `b` cannot hold any item `y ∈ X` (unconditionally, without placement or injectivity
hypotheses). -/
theorem find_senderPoint_none [DecidableEq F] (X Y : List ID)
    (table : Fin p.numBins → Option (BinEntry p.numHashes)) (dummies : Fin p.numBins → F)
    (b : Fin p.numBins)
    (hfind : (simpleHashSender hashBin deriveQueryKey X).find?
        (fun pt => decide (pt.queryKey =
          receiverQueryKeys deriveQueryKey Y table dummies b)) = none) :
    ¬ ∃ e y, table b = some e ∧ Y[e.itemIndex]? = some y ∧ y ∈ X := by
  rintro ⟨e, y, htb, hYget, hyX⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hyX
  let pt : SenderPoint F p :=
    { queryKey := deriveQueryKey e.hashIndex X[j]
      bin := hashBin e.hashIndex X[j]
      itemIndex := j
      hashIndex := e.hashIndex }
  have hpt : pt ∈ simpleHashSender hashBin deriveQueryKey X :=
    (simpleHashSender_mem_iff hashBin deriveQueryKey X pt).mpr ⟨⟨j, hj⟩, e.hashIndex, rfl⟩
  exact List.find?_eq_none.mp hfind pt hpt
    (decide_eq_true (by simp [pt, receiverQueryKeys, htb, hYget]))

end KeyAlignment

section CollisionBounds

/-- Union bound over all bins and sender points for empty-bin dummy keys colliding with any
sender point's `queryKey`. -/
theorem toOuterMeasure_not_dummiesDisjointFrom_le {F : Type*} [Fintype F] [Nonempty F]
    {p : CuckooParams} (table : Fin p.numBins → Option (BinEntry p.numHashes))
    (pts : List (SenderPoint F p)) :
    (PMF.uniformOfFintype (Fin p.numBins → F)).toOuterMeasure
        {d | ¬ DummiesDisjointFrom table d pts} ≤
      ((p.numBins * pts.length : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hsub : {d : Fin p.numBins → F | ¬ DummiesDisjointFrom table d pts} ⊆
      {d | ∃ b : Fin p.numBins, d b ∈ pts.map SenderPoint.queryKey} := by
    intro d hd
    simp only [DummiesDisjointFrom, not_forall, not_not] at hd
    rcases hd with ⟨b, _, pt, hpt, heq⟩
    exact ⟨b, List.mem_map.mpr ⟨pt, hpt, heq.symm⟩⟩
  refine ((PMF.uniformOfFintype _).toOuterMeasure.mono hsub).trans
    ((PMF.toOuterMeasure_uniformOfFintype_pi_exists_mem_le
      (fun _ : Fin p.numBins => pts.map SenderPoint.queryKey)).trans ?_)
  simp only [List.length_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, le_refl]

/-- Universal-hash collision bound for query-key injectivity on `Fin p.numHashes × (X ∪ Y)`. -/
theorem toOuterMeasure_not_queryKeyInjOn_le {ID F CSeed : Type*} {p : CuckooParams}
    {seedDist : PMF CSeed} {deriveQueryKey : CSeed → Fin p.numHashes → ID → F} {ε : ℝ≥0∞}
    (hUniv : IsUniversalHash seedDist (fun s => Function.uncurry (deriveQueryKey s)) ε)
    (X Y : List ID) :
    seedDist.toOuterMeasure
        {s | ¬ Set.InjOn (Function.uncurry (deriveQueryKey s))
          (Set.univ ×ˢ {x | x ∈ X ∨ x ∈ Y})} ≤
      ((Nat.choose (p.numHashes * (X.length + Y.length)) 2 : ℕ) : ℝ≥0∞) * ε := by
  classical
  have hset : (Set.univ ×ˢ {x : ID | x ∈ X ∨ x ∈ Y}) =
      (((Finset.univ : Finset (Fin p.numHashes)) ×ˢ (X ++ Y).toFinset :
        Finset (Fin p.numHashes × ID)) : Set (Fin p.numHashes × ID)) := by
    ext ⟨l, x⟩; simp
  rw [hset]
  have hbd := hUniv.toOuterMeasure_not_injOn_le
    ((Finset.univ : Finset (Fin p.numHashes)) ×ˢ (X ++ Y).toFinset)
  refine hbd.trans ?_
  have hcard : ((Finset.univ : Finset (Fin p.numHashes)) ×ˢ (X ++ Y).toFinset).card ≤
      p.numHashes * (X.length + Y.length) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left p.numHashes
      ((List.toFinset_card_le (X ++ Y)).trans_eq List.length_append)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hcard)) zero_le

end CollisionBounds

section Instances

private def ofCuckooHashPairTable {U m : ℕ} (tbl : PureTable U m) :
    Fin (m + m) → Option (BinEntry 2) :=
  Fin.append
    (fun j => (tbl.t1 j).map fun e => ⟨e.idx, ⟨0, Nat.zero_lt_two⟩⟩)
    (fun j => (tbl.t2 j).map fun e => ⟨e.idx, ⟨1, Nat.one_lt_two⟩⟩)

private theorem ofCuckooHashPairTable_eq_some_iff {U m : ℕ} (tbl : PureTable U m)
    (b : Fin (m + m)) (e : BinEntry 2) :
    ofCuckooHashPairTable tbl b = some e ↔
      (∃ j d, b = Fin.castAdd m j ∧ tbl.t1 j = some d ∧ e = ⟨d.idx, ⟨0, Nat.zero_lt_two⟩⟩) ∨
      (∃ j d, b = Fin.natAdd m j ∧ tbl.t2 j = some d ∧ e = ⟨d.idx, ⟨1, Nat.one_lt_two⟩⟩) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · simp only [ofCuckooHashPairTable, Fin.append_left, Option.map_eq_some_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact Or.inl ⟨j, d, rfl, hd, rfl⟩
    · rintro (⟨j', d, hbj, hd, rfl⟩ | ⟨j', _, hbj, _⟩)
      · cases Fin.castAdd_injective m m hbj
        exact ⟨d, hd, rfl⟩
      · exact absurd (congrArg Fin.val hbj) (by fin_index)
  · simp only [ofCuckooHashPairTable, Fin.append_right, Option.map_eq_some_iff]
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact Or.inr ⟨j, d, rfl, hd, rfl⟩
    · rintro (⟨j', _, hbj, _⟩ | ⟨j', d, hbj, hd, rfl⟩)
      · exact absurd (congrArg Fin.val hbj) (by fin_index)
      · cases Fin.natAdd_injective m m hbj
        exact ⟨d, hd, rfl⟩

private theorem ofCuckooHashPair_spec {Θ : Type*} {U m MaxLoop : ℕ}
    {h₁ h₂ : Θ → Fin U → Fin m} (θ : Θ) (items : List (Fin U))
    (table : Fin (m + m) → Option (BinEntry 2)) (hnd : items.Nodup)
    (hsome : (pureReplay (h₁ θ) (h₂ θ) MaxLoop items).map ofCuckooHashPairTable = some table) :
    CuckooPlacementValid (p := ⟨2, m + m⟩)
      (fun l u => if l.val = 0 then Fin.castAdd m (h₁ θ u) else Fin.natAdd m (h₂ θ u))
      items table := by
  rw [Option.map_eq_some_iff] at hsome
  obtain ⟨tbl, hrep, rfl⟩ := hsome
  obtain ⟨hwp, hent⟩ := pureReplay_spec hnd hrep
  have hget : TableIdxValid items tbl := pureReplay_tableIdxValid hnd hrep
  have hHome : ∀ b e, ofCuckooHashPairTable tbl b = some e →
      ∃ d, EntryIn tbl d ∧ e.itemIndex = d.idx ∧
        (if e.hashIndex.val = 0 then Fin.castAdd m (h₁ θ d.key)
          else Fin.natAdd m (h₂ θ d.key)) = b := fun b e hb => by
    rcases (ofCuckooHashPairTable_eq_some_iff tbl b e).mp hb with
      ⟨j, d, rfl, hd, rfl⟩ | ⟨j, d, rfl, hd, rfl⟩
    · exact ⟨d, Or.inl ⟨j, hd⟩, rfl, by simp [hwp.t1_home j d hd]⟩
    · exact ⟨d, Or.inr ⟨j, hd⟩, rfl, by simp [hwp.t2_home j d hd]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b e hb
    obtain ⟨d, hd, hidx, _⟩ := hHome b e hb
    exact hidx ▸ (hget d hd).1
  · intro b e hb
    obtain ⟨d, hd, hidx, hbin⟩ := hHome b e hb
    have hdg := hget d hd
    have hEq : items[e.itemIndex]'(hidx ▸ hdg.1) = d.key := by
      have h1 : items[d.idx]'hdg.1 = d.key :=
        Option.some.inj ((List.getElem?_eq_getElem hdg.1).symm.trans hdg.2)
      simpa only [hidx] using h1
    simpa only [hEq] using hbin
  · intro i
    have hin : EntryIn tbl ⟨items[i], i.val⟩ :=
      (hent ⟨items[i], i.val⟩).mpr (List.mem_zipIdx_iff_getElem?.mpr (by simp [i.isLt]))
    rcases hin with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨Fin.castAdd m j, ⟨0, Nat.zero_lt_two⟩, by
        simp only [ofCuckooHashPairTable, Fin.append_left, hj, Option.map_some]⟩
    · exact ⟨Fin.natAdd m j, ⟨1, Nat.one_lt_two⟩, by
        simp only [ofCuckooHashPairTable, Fin.append_right, hj, Option.map_some]⟩
  · intro b₁ b₂ e₁ e₂ hb₁ hb₂ hidx
    have hkey_eq : ∀ {d₁ d₂}, EntryIn tbl d₁ → EntryIn tbl d₂ → d₁.idx = d₂.idx →
        d₁.key = d₂.key := fun {d₁ d₂} hd₁ hd₂ heq =>
      Option.some.inj ((hget d₁ hd₁).2.symm.trans (heq ▸ (hget d₂ hd₂).2))
    rcases (ofCuckooHashPairTable_eq_some_iff tbl b₁ e₁).mp hb₁ with
      ⟨j₁, d₁, rfl, hd₁, rfl⟩ | ⟨j₁, d₁, rfl, hd₁, rfl⟩ <;>
    rcases (ofCuckooHashPairTable_eq_some_iff tbl b₂ e₂).mp hb₂ with
      ⟨j₂, d₂, rfl, hd₂, rfl⟩ | ⟨j₂, d₂, rfl, hd₂, rfl⟩ <;>
    dsimp only at hidx
    · have hk := hkey_eq (Or.inl ⟨j₁, hd₁⟩) (Or.inl ⟨j₂, hd₂⟩) hidx
      rw [← hwp.t1_home j₁ d₁ hd₁, ← hwp.t1_home j₂ d₂ hd₂, hk]
    · exact (hwp.disjoint_keys j₁ j₂ d₁ d₂ hd₁ hd₂
        (hkey_eq (Or.inl ⟨j₁, hd₁⟩) (Or.inr ⟨j₂, hd₂⟩) hidx)).elim
    · exact (hwp.disjoint_keys j₂ j₁ d₂ d₁ hd₂ hd₁
        (hkey_eq (Or.inr ⟨j₁, hd₁⟩) (Or.inl ⟨j₂, hd₂⟩) hidx).symm).elim
    · have hk := hkey_eq (Or.inr ⟨j₁, hd₁⟩) (Or.inr ⟨j₂, hd₂⟩) hidx
      rw [← hwp.t2_home j₁ d₁ hd₁, ← hwp.t2_home j₂ d₂ hd₂, hk]

private theorem ofCuckooHashPair_fail_le {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh)
    (items : List (Fin U)) (hnd : items.Nodup) (hlen : items.length ≤ n_max)
    {β : Type*} (f : PureTable U m → β) :
    μ.toOuterMeasure {θ | (pureReplay (h₁ θ) (h₂ θ) MaxLoop items).map f = none} ≤ 1 / 2 := by
  have hcard : items.toFinset.card ≤ n_max := (List.toFinset_card_le items).trans hlen
  refine (μ.toOuterMeasure.mono ?_).trans (hp.rehash_prob_le_half items.toFinset hcard)
  intro θ hθ hgood
  have his := hgood items hnd fun u hu => List.mem_toFinset.mpr hu
  rw [Set.mem_ofPred_eq, Option.map_eq_none_iff] at hθ
  simp [hθ] at his

/-- Instantiate a `2`-hash stash-0 `CuckooScheme` over `m + m` bins with `failBound = 1 / 2` from
any two-table cuckoo hash pair `IsCuckooHashPair` (`pureReplay`, `WellPlaced`, `GoodForSet`). -/
noncomputable def CuckooScheme.ofCuckooHashPair {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh) :
    CuckooScheme (Fin U) Θ ⟨2, m + m⟩ where
  seedDist := μ
  maxItems := n_max
  hashBin θ l u :=
    if l.val = 0 then Fin.castAdd m (h₁ θ u) else Fin.natAdd m (h₂ θ u)
  cuckooPlace θ items :=
    (pureReplay (h₁ θ) (h₂ θ) MaxLoop items).map ofCuckooHashPairTable
  failBound := 1 / 2
  cuckooPlace_spec θ items table hnd hsome := ofCuckooHashPair_spec θ items table hnd hsome
  cuckooPlace_fail_le items hnd hlen := ofCuckooHashPair_fail_le hp items hnd hlen _

@[simp]
theorem CuckooScheme.ofCuckooHashPair_seedDist {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh) :
    (CuckooScheme.ofCuckooHashPair hp).seedDist = μ := by rfl

@[simp]
theorem CuckooScheme.ofCuckooHashPair_maxItems {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh) :
    (CuckooScheme.ofCuckooHashPair hp).maxItems = n_max := by rfl

@[simp]
theorem CuckooScheme.ofCuckooHashPair_failBound {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh) :
    (CuckooScheme.ofCuckooHashPair hp).failBound = 1 / 2 := by rfl

@[simp]
theorem CuckooScheme.ofCuckooHashPair_hashBin {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh)
    (θ : Θ) (l : Fin 2) (u : Fin U) :
    (CuckooScheme.ofCuckooHashPair hp).hashBin θ l u =
      if l.val = 0 then Fin.castAdd m (h₁ θ u) else Fin.natAdd m (h₂ θ u) := by rfl

/-- Observation rule for `CuckooScheme.ofCuckooHashPair`'s `cuckooPlace` on a successful
`pureReplay`: left-half bins `Fin.castAdd m j` carry `t1 j` with hash tag `0`, and right-half bins
`Fin.natAdd m j` carry `t2 j` with hash tag `1`. -/
theorem CuckooScheme.ofCuckooHashPair_cuckooPlace_eq_some {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh)
    (θ : Θ) (items : List (Fin U)) (tbl : PureTable U m)
    (hrep : pureReplay (h₁ θ) (h₂ θ) MaxLoop items = some tbl) :
    ∃ table, (CuckooScheme.ofCuckooHashPair hp).cuckooPlace θ items = some table ∧
      (∀ j : Fin m, table (Fin.castAdd m j) =
        (tbl.t1 j).map fun e => ⟨e.idx, ⟨0, Nat.zero_lt_two⟩⟩) ∧
      (∀ j : Fin m, table (Fin.natAdd m j) =
        (tbl.t2 j).map fun e => ⟨e.idx, ⟨1, Nat.one_lt_two⟩⟩) :=
  ⟨ofCuckooHashPairTable tbl, by simp [CuckooScheme.ofCuckooHashPair, hrep],
    fun j => Fin.append_left _ _ j, fun j => Fin.append_right _ _ j⟩

/-- `CuckooScheme.ofCuckooHashPair`'s placement fails iff `pureReplay` fails. -/
theorem CuckooScheme.ofCuckooHashPair_cuckooPlace_eq_none_iff {Θ : Type*} {μ : PMF Θ}
    {U m n_max MaxLoop C_walk C_reh : ℕ} {h₁ h₂ : Θ → Fin U → Fin m}
    (hp : IsCuckooHashPair μ h₁ h₂ n_max MaxLoop C_walk C_reh)
    (θ : Θ) (items : List (Fin U)) :
    (CuckooScheme.ofCuckooHashPair hp).cuckooPlace θ items = none ↔
      pureReplay (h₁ θ) (h₂ θ) MaxLoop items = none :=
  Option.map_eq_none_iff

/-- Right-table displacement check through the public `ofCuckooHashPair` API: when `h₁` maps both
`0` and `1` to slot `0`, replaying `[0, 1]` displaces item `0` into the right-hand table at
`Fin.natAdd 2 0` with hash tag `1`, matching `ofCuckooHashPair_hashBin`. -/
private example :
    let μ := PMF.pure ()
    let h₁ : Unit → Fin 2 → Fin 2 := fun _ _ => 0
    let h₂ : Unit → Fin 2 → Fin 2 := fun _ x => x
    let S := CuckooScheme.ofCuckooHashPair (isCuckooHashPair_le_two μ h₁ h₂ le_rfl Nat.zero_lt_one)
    ∃ table, S.cuckooPlace () [0, 1] = some table ∧
      table (S.hashBin () ⟨1, by decide⟩ 0) = some ⟨0, ⟨1, by decide⟩⟩ ∧
      table (S.hashBin () ⟨0, by decide⟩ 1) = some ⟨1, ⟨0, by decide⟩⟩ := by
  intro μ h₁ h₂ S
  have hrep : ∃ tbl, pureReplay (h₁ ()) (h₂ ()) 1 [0, 1] = some tbl ∧
      tbl.t1 0 = some ⟨1, 1⟩ ∧ tbl.t2 0 = some ⟨0, 0⟩ :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨tbl, hrep, ht1, ht2⟩ := hrep
  obtain ⟨table, hplace, hleft, hright⟩ :=
    CuckooScheme.ofCuckooHashPair_cuckooPlace_eq_some _ () [0, 1] tbl hrep
  refine ⟨table, hplace, ?_, ?_⟩
  · simpa [S, h₂, show (⟨2, by decide⟩ : Fin (2 + 2)) = Fin.natAdd 2 0 from rfl, ht2] using
      hright 0
  · simpa [S, h₁, show (⟨0, by decide⟩ : Fin (2 + 2)) = Fin.castAdd 2 0 from rfl, ht1] using
      hleft 0

end Instances

end Cslib.DataStructure.Dictionary.CuckooHashing
