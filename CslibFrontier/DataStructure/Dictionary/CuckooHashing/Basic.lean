/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import CslibFrontier.Tactic.WramOmega.Init

/-!
# Pure cuckoo tables, displacement, and replay

This module defines the pure two-table cuckoo model used by the graph analysis and the Word-RAM
implementation. It has no dependency on a machine model. The table scale and eviction cap are the
parameters used by the quantitative analysis; `SlotEntry`, `PureTable`, `WellPlaced`, `pureEvict`,
and `pureReplay` describe table contents and insertion-order replay independently of memory layout.

`GoodForSet` requires successful replay for every duplicate-free insertion order in a set.
`cuckooWalkRounds` is the supremum of the displacement rounds over every `ValidPlacement` of that
set and every allocation index. These are original strengthened sufficient notions inspired by
Pagh and Rodler [PaghRodler2004], Section 2.3 (8 December 2003 manuscript, pp. 6–10): Lemma 1 on
p. 7 concerns the distinct-subsequence structure of displacement walks, Eq. (3) on p. 9 bounds
expected displacement iterations, and pp. 9–10 analyze rehashing. The chosen sub-table size
`2 ^ tableBits n_max ≥ 32 * max n_max 4` is a stronger load condition than their
`m ≥ (1 + ε) n`.

## Main definitions

* `tableBits`, `tableSize`, `maxEvictions`, `cuckooK`: table scale, eviction cap, and required
  independence level.
* `SlotEntry`, `PureTable`, `WellPlaced`, `lookupEntry`, `pureEvictRound`, `pureEvict`,
  `pureReplay`:
  pure two-table state, lookup, displacement, and replay.
* `GoodForSet`, `ValidPlacement`, `cuckooWalkRounds`, `survivingSeeds`: uniform replay goodness,
  worst-case walk counts, and the set of successful replay seeds.

## Main results

* `pureReplay_append_singleton`, `pureReplay_lookupEntry_of_mem`: incremental insertion agrees
  with replay, and lookup recovers the inserted key's allocation index.
* `survivingSeeds_append_subset`, `mem_survivingSeeds_of_goodForSet`: surviving replay seeds shrink
  on insertion, and set-level goodness implies successful replay.
* `pureReplay_isSome_of_length_le_two`: replay of at most two keys succeeds for every hash pair
  with a positive eviction cap.

## References

* [R. Pagh and F. F. Rodler, "Cuckoo hashing"][PaghRodler2004] (8 December 2003 author manuscript,
  Section 2.3, pp. 6–10).
-/

public section

namespace Cslib.DataStructure.Dictionary.CuckooHashing

open scoped Finset

/-! ### Section 1: Table scale and eviction cap parameters -/

/-- Sub-table bit-width `M = ⌈log₂ (32 * max n_max 4)⌉`, ensuring each of the two cuckoo sub-tables
has size `m = 2 ^ M ≥ 32 * max n_max 4`. -/
@[expose]
def tableBits (n_max : ℕ) : ℕ :=
  Nat.clog 2 (32 * max n_max 4)

/-- Sub-table capacity `m = 2 ^ tableBits n_max`. -/
@[expose]
def tableSize (n_max : ℕ) : ℕ :=
  2 ^ tableBits n_max

/-- Maximum number of two-table cuckoo displacement rounds `6 * (⌈log₂ max(n_max, 2)⌉ + 2)` before
triggering a full-table rehash. -/
@[expose, wram_arith]
def maxEvictions (n_max : ℕ) : ℕ :=
  6 * (Nat.clog 2 (max n_max 2) + 2)

theorem seven_le_tableBits (n_max : ℕ) : 7 ≤ tableBits n_max :=
  (by decide : 7 = Nat.clog 2 128) ▸ Nat.clog_mono_right 2 (by omega)

theorem two_le_tableBits (n_max : ℕ) : 2 ≤ tableBits n_max :=
  (by decide : 2 ≤ 7).trans (seven_le_tableBits n_max)

theorem tableBits_pos (n_max : ℕ) : 0 < tableBits n_max :=
  (by decide : 0 < 7).trans_le (seven_le_tableBits n_max)

theorem tableBits_le (n_max : ℕ) : tableBits n_max ≤ Nat.clog 2 (max n_max 4) + 5 :=
  Nat.clog_le_of_le_pow <| (Nat.mul_le_mul_left 32 (Nat.le_pow_clog (by decide) _)).trans_eq
    ((mul_comm _ _).trans (pow_add 2 _ 5).symm)

theorem thirtyTwo_mul_max_le_tableSize (n_max : ℕ) :
    32 * max n_max 4 ≤ tableSize n_max :=
  Nat.le_pow_clog (by decide) _

theorem four_mul_max_le_tableSize (n_max : ℕ) :
    max (4 * n_max) 4 ≤ tableSize n_max :=
  le_trans (by omega) (thirtyTwo_mul_max_le_tableSize n_max)

theorem four_mul_le_tableSize (n_max : ℕ) : 4 * n_max ≤ tableSize n_max :=
  le_trans (le_max_left _ _) (four_mul_max_le_tableSize n_max)

theorem four_le_tableSize (n_max : ℕ) : 4 ≤ tableSize n_max :=
  le_trans (le_max_right _ _) (four_mul_max_le_tableSize n_max)

theorem tableSize_pos (n_max : ℕ) : 0 < tableSize n_max :=
  (by decide : 0 < 4).trans_le (four_le_tableSize n_max)

theorem tableSize_le_sixtyFour_mul_max (n_max : ℕ) :
    tableSize n_max ≤ 64 * max n_max 4 :=
  have h1 := (tableBits_le n_max).trans <|
    Nat.add_le_add_right (Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) _).le) 5
  (Nat.pow_le_pow_right (by decide) h1).trans <| (pow_add 2 _ 6).trans_le <|
    (mul_comm _ 64).trans_le (Nat.mul_le_mul_left 64 (Nat.pow_log_le_self 2 (by omega)))

theorem eighteen_le_maxEvictions (n_max : ℕ) : 18 ≤ maxEvictions n_max :=
  Nat.mul_le_mul_left 6 <| Nat.add_le_add_right
    ((by decide : 1 = Nat.clog 2 2) ▸ Nat.clog_mono_right 2 (le_max_right n_max 2)) 2

theorem maxEvictions_pos (n_max : ℕ) : 0 < maxEvictions n_max :=
  (by decide : 0 < 18).trans_le (eighteen_le_maxEvictions n_max)

theorem maxEvictions_le_thirtyTwo_mul_max (n_max : ℕ) :
    maxEvictions n_max ≤ 32 * max n_max 4 := by
  have := (Nat.clog_le_iff_le_pow (by decide)).mpr (max n_max 2).lt_two_pow_self.le
  simp only [maxEvictions]; omega

theorem maxEvictions_le_tableSize (n_max : ℕ) :
    maxEvictions n_max ≤ tableSize n_max :=
  le_trans (maxEvictions_le_thirtyTwo_mul_max n_max) (thirtyTwo_mul_max_le_tableSize n_max)

/-- Independence parameter `k = 2 * maxEvictions n_max + 2` required by the two-table cuckoo hashing
analysis on eviction walks of length up to `maxEvictions n_max`. -/
@[expose, wram_arith]
def cuckooK (n_max : ℕ) : ℕ :=
  2 * maxEvictions n_max + 2

theorem thirtyEight_le_cuckooK (n_max : ℕ) : 38 ≤ cuckooK n_max :=
  Nat.add_le_add_right (Nat.mul_le_mul_left 2 (eighteen_le_maxEvictions n_max)) 2

/-! ### Section 2: Pure two-table cuckoo displacement and replay model -/

/-- A stored slot entry in one of the two cuckoo sub-tables, recording a key `key : Fin U` and its
allocation index `idx : ℕ` in the insertion-order arrays `insKeys` / `insVals`. -/
structure SlotEntry (U : ℕ) where
  /-- Stored dictionary key. -/
  key : Fin U
  /-- Index into `insKeys` and `insVals`. -/
  idx : ℕ
  deriving DecidableEq, Repr

/-- Pure state of the two cuckoo sub-tables `T₁` and `T₂`, each of size `m`. -/
structure PureTable (U m : ℕ) where
  /-- First cuckoo sub-table `T₁`. -/
  t1 : Fin m → Option (SlotEntry U)
  /-- Second cuckoo sub-table `T₂`. -/
  t2 : Fin m → Option (SlotEntry U)

/-- The empty cuckoo table pair in which every slot of `T₁` and `T₂` is `none`. -/
@[expose]
def PureTable.empty (U m : ℕ) : PureTable U m where
  t1 := fun _ => none
  t2 := fun _ => none

/-- Entry `e` occupies some slot of `T₁` or `T₂`. -/
@[expose]
def EntryIn {U m : ℕ} (tbl : PureTable U m) (e : SlotEntry U) : Prop :=
  (∃ i, tbl.t1 i = some e) ∨ (∃ i, tbl.t2 i = some e)

/-- Key `k` is present in some slot of `T₁` or `T₂`. -/
@[expose]
def HasKey {U m : ℕ} (tbl : PureTable U m) (k : Fin U) : Prop :=
  ∃ e, EntryIn tbl e ∧ e.key = k

/-- Well-placed cuckoo table invariant under hash pair `(h₁, h₂)`:
every entry in `T₁` sits at its `h₁`-home slot, every entry in `T₂` sits at its `h₂`-home slot,
and no key appears simultaneously in both `T₁` and `T₂`. -/
structure WellPlaced {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (tbl : PureTable U m) : Prop where
  /-- Every entry in `T₁` is stored at index `h₁ e.key`. -/
  t1_home : ∀ i e, tbl.t1 i = some e → h₁ e.key = i
  /-- Every entry in `T₂` is stored at index `h₂ e.key`. -/
  t2_home : ∀ i e, tbl.t2 i = some e → h₂ e.key = i
  /-- No key is present in both `T₁` and `T₂`. -/
  disjoint_keys : ∀ i₁ i₂ e₁ e₂, tbl.t1 i₁ = some e₁ → tbl.t2 i₂ = some e₂ → e₁.key ≠ e₂.key

theorem wellPlaced_empty {U m : ℕ} (h₁ h₂ : Fin U → Fin m) :
    WellPlaced h₁ h₂ (PureTable.empty U m) :=
  ⟨fun _ _ => (nomatch ·), fun _ _ => (nomatch ·), fun _ _ _ _ h _ => nomatch h⟩

@[simp]
theorem not_entryIn_empty {U m : ℕ} (e : SlotEntry U) :
    ¬ EntryIn (PureTable.empty U m) e := by
  rintro (⟨i, h⟩ | ⟨i, h⟩) <;> cases h

@[simp]
theorem not_hasKey_empty {U m : ℕ} (k : Fin U) :
    ¬ HasKey (PureTable.empty U m) k :=
  fun ⟨e, h, _⟩ => not_entryIn_empty e h

/-- Two-probe cuckoo lookup for key `u`: probes `T₁[h₁ u]` first, then `T₂[h₂ u]`. -/
@[expose]
def lookupEntry {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (tbl : PureTable U m) (u : Fin U) :
    Option (SlotEntry U) :=
  match tbl.t1 (h₁ u) with
  | some e₁ =>
    if e₁.key = u then some e₁
    else
      match tbl.t2 (h₂ u) with
      | some e₂ => if e₂.key = u then some e₂ else none
      | none => none
  | none =>
    match tbl.t2 (h₂ u) with
    | some e₂ => if e₂.key = u then some e₂ else none
    | none => none

theorem WellPlaced.entryIn_iff_home {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    (hwp : WellPlaced h₁ h₂ tbl) (e : SlotEntry U) :
    EntryIn tbl e ↔ tbl.t1 (h₁ e.key) = some e ∨ tbl.t2 (h₂ e.key) = some e :=
  ⟨fun h => h.elim (fun ⟨_, hi⟩ => .inl (hwp.t1_home _ _ hi ▸ hi))
      (fun ⟨_, hi⟩ => .inr (hwp.t2_home _ _ hi ▸ hi)),
    fun h => h.elim (fun h => .inl ⟨_, h⟩) (fun h => .inr ⟨_, h⟩)⟩

theorem WellPlaced.entry_unique_of_key_eq {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    (hwp : WellPlaced h₁ h₂ tbl) {e₁ e₂ : SlotEntry U}
    (h₁in : EntryIn tbl e₁) (h₂in : EntryIn tbl e₂) (hk : e₁.key = e₂.key) :
    e₁ = e₂ := by
  rcases (hwp.entryIn_iff_home e₁).mp h₁in with h₁t | h₁t <;>
    rcases (hwp.entryIn_iff_home e₂).mp h₂in with h₂t | h₂t
  · exact Option.some.inj (h₁t.symm.trans (hk ▸ h₂t))
  · exact absurd hk (hwp.disjoint_keys _ _ e₁ e₂ h₁t h₂t)
  · exact absurd hk.symm (hwp.disjoint_keys _ _ e₂ e₁ h₂t h₁t)
  · exact Option.some.inj (h₁t.symm.trans (hk ▸ h₂t))

theorem WellPlaced.lookupEntry_eq_some_iff {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    (hwp : WellPlaced h₁ h₂ tbl) (u : Fin U) (e : SlotEntry U) :
    lookupEntry h₁ h₂ tbl u = some e ↔ EntryIn tbl e ∧ e.key = u := by
  rw [hwp.entryIn_iff_home]
  unfold lookupEntry
  have ht2_branch (hno1 : ∀ e₁, tbl.t1 (h₁ u) = some e₁ → e₁.key ≠ u) :
      (match tbl.t2 (h₂ u) with
        | some e₂ => if e₂.key = u then some e₂ else none
        | none => none) = some e ↔
        (tbl.t1 (h₁ e.key) = some e ∨ tbl.t2 (h₂ e.key) = some e) ∧ e.key = u := by
    cases ht2 : tbl.t2 (h₂ u) with
    | none =>
      refine ⟨nofun, fun ⟨hin, hk⟩ => hin.elim (fun h1 => False.elim (hno1 e (hk ▸ h1) hk))
        (fun h2 => nomatch (hk ▸ h2).symm.trans ht2)⟩
    | some e₂ =>
      dsimp only
      split_ifs with he2
      · refine ⟨fun h => Option.some.inj h ▸ ⟨.inr (he2 ▸ ht2), he2⟩, fun ⟨hin, hk⟩ =>
          hin.elim (fun h1 => absurd hk (hno1 e (hk ▸ h1))) (fun h2 => ht2.symm.trans (hk ▸ h2))⟩
      · refine ⟨nofun, fun ⟨hin, hk⟩ => hin.elim (fun h1 => False.elim (hno1 e (hk ▸ h1) hk))
          (fun h2 => False.elim (he2 (Option.some.inj (ht2.symm.trans (hk ▸ h2)) ▸ hk)))⟩
  cases ht1 : tbl.t1 (h₁ u) with
  | none => exact ht2_branch fun _ h => nomatch h.symm.trans ht1
  | some e₁ =>
    dsimp only
    split_ifs with he1
    · refine ⟨fun h => Option.some.inj h ▸ ⟨.inl (he1 ▸ ht1), he1⟩, fun ⟨hin, hk⟩ =>
        hin.elim (fun h1 => ht1.symm.trans (hk ▸ h1))
          (fun h2 => absurd (he1.trans hk.symm) (hwp.disjoint_keys _ _ e₁ e ht1 h2))⟩
    · exact ht2_branch fun _ h => Option.some.inj (h.symm.trans ht1) ▸ he1

theorem WellPlaced.lookupEntry_eq_none_iff {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    (hwp : WellPlaced h₁ h₂ tbl) (u : Fin U) :
    lookupEntry h₁ h₂ tbl u = none ↔ ¬ HasKey tbl u :=
  Option.eq_none_iff_forall_not_mem.trans (by simp [hwp.lookupEntry_eq_some_iff, HasKey])

/-- Place entry `e` into `T₁[h₁ e.key]`, returning the updated table and any displaced entry. -/
@[expose]
def putT1 {U m : ℕ} (h₁ : Fin U → Fin m) (tbl : PureTable U m) (e : SlotEntry U) :
    PureTable U m × Option (SlotEntry U) :=
  let i₁ := h₁ e.key
  ({ tbl with t1 := Function.update tbl.t1 i₁ (some e) }, tbl.t1 i₁)

/-- Place entry `e` into `T₂[h₂ e.key]`, returning the updated table and any displaced entry. -/
@[expose]
def putT2 {U m : ℕ} (h₂ : Fin U → Fin m) (tbl : PureTable U m) (e : SlotEntry U) :
    PureTable U m × Option (SlotEntry U) :=
  let i₂ := h₂ e.key
  ({ tbl with t2 := Function.update tbl.t2 i₂ (some e) }, tbl.t2 i₂)

/-- One two-table displacement round: places `e` in `T₁[h₁ e.key]`; if that slot was occupied by
`e₁`, places `e₁` in `T₂[h₂ e₁.key]` and returns any entry displaced from `T₂`. -/
@[expose]
def pureEvictRound {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (tbl : PureTable U m) (e : SlotEntry U) :
    PureTable U m × Option (SlotEntry U) :=
  match (putT1 h₁ tbl e).2 with
  | none => ((putT1 h₁ tbl e).1, none)
  | some e₁ => putT2 h₂ (putT1 h₁ tbl e).1 e₁

private theorem putT1_entryIn_or_old {U m : ℕ} (h₁ : Fin U → Fin m) (tbl : PureTable U m)
    (e d : SlotEntry U) :
    EntryIn (putT1 h₁ tbl e).1 d ∨ (putT1 h₁ tbl e).2 = some d ↔ EntryIn tbl d ∨ d = e := by
  conv_rhs => rw [EntryIn, ← Function.update_eq_self (h₁ e.key) tbl.t1]
  rw [EntryIn, putT1, Function.exists_update_iff tbl.t1 (p := fun _ s => s = some d),
    Function.exists_update_iff tbl.t1 (p := fun _ s => s = some d), Option.some.injEq]
  grind

theorem putT1_wellPlaced {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m} {e : SlotEntry U}
    (hwp : WellPlaced h₁ h₂ tbl) (hno : ¬ HasKey tbl e.key) :
    WellPlaced h₁ h₂ (putT1 h₁ tbl e).1 :=
  ⟨fun i d hd => by
      simp only [putT1, Function.update_apply] at hd
      split_ifs at hd with hi
      · exact Option.some.inj hd ▸ hi.symm
      · exact hwp.t1_home i d hd,
    hwp.t2_home, fun i₁ i₂ e₁ e₂ ht1 ht2 => by
      simp only [putT1, Function.update_apply] at ht1
      split_ifs at ht1 with hi
      · exact fun heq => hno ⟨e₂, .inr ⟨i₂, ht2⟩, (Option.some.inj ht1).symm ▸ heq.symm⟩
      · exact hwp.disjoint_keys i₁ i₂ e₁ e₂ ht1 ht2⟩

theorem putT1_entryIn_none {U m : ℕ} {h₁ : Fin U → Fin m} {tbl : PureTable U m}
    {e : SlotEntry U} (hold : (putT1 h₁ tbl e).2 = none) (d : SlotEntry U) :
    EntryIn (putT1 h₁ tbl e).1 d ↔ EntryIn tbl d ∨ d = e := by
  simpa [hold] using putT1_entryIn_or_old h₁ tbl e d

theorem putT1_some_spec {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    {e e₁ : SlotEntry U} (hwp : WellPlaced h₁ h₂ tbl) (hno : ¬ HasKey tbl e.key)
    (hold : (putT1 h₁ tbl e).2 = some e₁) :
    ¬ HasKey (putT1 h₁ tbl e).1 e₁.key ∧
      (∀ d, EntryIn (putT1 h₁ tbl e).1 d ∨ d = e₁ ↔ EntryIn tbl d ∨ d = e) :=
  ⟨fun ⟨d, hd, hdk⟩ => (((putT1_wellPlaced hwp hno).entryIn_iff_home d).mp hd).elim
    (fun ht1 => hno ⟨e₁, .inl ⟨_, hold⟩,
      Option.some.inj (by simpa [putT1, hdk, hwp.t1_home _ e₁ hold] using ht1) ▸ hdk.symm⟩)
    (fun ht2 => hwp.disjoint_keys _ _ e₁ d hold ht2 hdk.symm),
    fun d => by simpa [hold, eq_comm] using putT1_entryIn_or_old h₁ tbl e d⟩

/-- Exchange of the two sub-tables. It turns `putT2 h₂` into `putT1 h₂`, so the `putT2` lemmas
below follow from their `putT1` counterparts. -/
private def PureTable.swap {U m : ℕ} (tbl : PureTable U m) : PureTable U m := ⟨tbl.t2, tbl.t1⟩

private theorem entryIn_swap {U m : ℕ} {tbl : PureTable U m} {d : SlotEntry U} :
    EntryIn tbl.swap d ↔ EntryIn tbl d := or_comm

private theorem hasKey_swap {U m : ℕ} {tbl : PureTable U m} {k : Fin U} :
    HasKey tbl.swap k ↔ HasKey tbl k := by
  simp only [HasKey, entryIn_swap]

private theorem WellPlaced.swap {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    (hwp : WellPlaced h₁ h₂ tbl) : WellPlaced h₂ h₁ tbl.swap :=
  ⟨hwp.t2_home, hwp.t1_home, fun _ _ _ _ h h' hk => hwp.disjoint_keys _ _ _ _ h' h hk.symm⟩

theorem putT2_wellPlaced {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m} {e : SlotEntry U}
    (hwp : WellPlaced h₁ h₂ tbl) (hno : ¬ HasKey tbl e.key) :
    WellPlaced h₁ h₂ (putT2 h₂ tbl e).1 :=
  (putT1_wellPlaced (e := e) hwp.swap (mt hasKey_swap.mp hno)).swap

theorem putT2_entryIn_none {U m : ℕ} {h₂ : Fin U → Fin m} {tbl : PureTable U m}
    {e : SlotEntry U} (hold : (putT2 h₂ tbl e).2 = none) (d : SlotEntry U) :
    EntryIn (putT2 h₂ tbl e).1 d ↔ EntryIn tbl d ∨ d = e :=
  (entryIn_swap (tbl := (putT1 h₂ tbl.swap e).1)).trans <|
    (putT1_entryIn_none (tbl := tbl.swap) hold d).trans (or_congr_left entryIn_swap)

theorem putT2_some_spec {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {tbl : PureTable U m}
    {e e₂ : SlotEntry U} (hwp : WellPlaced h₁ h₂ tbl) (hno : ¬ HasKey tbl e.key)
    (hold : (putT2 h₂ tbl e).2 = some e₂) :
    ¬ HasKey (putT2 h₂ tbl e).1 e₂.key ∧
      (∀ d, EntryIn (putT2 h₂ tbl e).1 d ∨ d = e₂ ↔ EntryIn tbl d ∨ d = e) :=
  let ⟨hno₂, hent⟩ := putT1_some_spec (e := e) hwp.swap (mt hasKey_swap.mp hno) hold
  ⟨mt (hasKey_swap (tbl := (putT1 h₂ tbl.swap e).1)).mp hno₂, fun d =>
    (or_congr_left (entryIn_swap (tbl := (putT1 h₂ tbl.swap e).1))).trans <|
      (hent d).trans (or_congr_left entryIn_swap)⟩

/-- Run up to `fuel` two-table cuckoo displacement rounds starting with displaced entry `e`. -/
@[expose]
def pureEvict {U m : ℕ} (h₁ h₂ : Fin U → Fin m) :
    ℕ → PureTable U m → SlotEntry U → Option (PureTable U m)
  | 0, _, _ => none
  | fuel + 1, tbl, e =>
    match pureEvictRound h₁ h₂ tbl e with
    | (tbl', none) => some tbl'
    | (tbl', some e') => pureEvict h₁ h₂ fuel tbl' e'

/-- Number of displacement rounds executed by `pureEvict` before either settling or exhausting
`fuel`. -/
@[expose]
def evictRounds {U m : ℕ} (h₁ h₂ : Fin U → Fin m) :
    ℕ → PureTable U m → SlotEntry U → ℕ
  | 0, _, _ => 0
  | fuel + 1, tbl, e =>
    match pureEvictRound h₁ h₂ tbl e with
    | (_, none) => 1
    | (tbl', some e') => 1 + evictRounds h₁ h₂ fuel tbl' e'

theorem evictRounds_le {U m : ℕ} (h₁ h₂ : Fin U → Fin m) :
    ∀ (fuel : ℕ) (tbl : PureTable U m) (e : SlotEntry U),
      evictRounds h₁ h₂ fuel tbl e ≤ fuel
  | 0, _, _ => le_rfl
  | fuel + 1, tbl, e => by
    unfold evictRounds
    rcases pureEvictRound h₁ h₂ tbl e with ⟨tbl', _ | e'⟩
    · exact Nat.succ_pos _
    · exact Nat.add_comm 1 fuel ▸ Nat.add_le_add_left (evictRounds_le h₁ h₂ fuel tbl' e') 1

theorem pureEvict_spec {U m : ℕ} {h₁ h₂ : Fin U → Fin m} :
    ∀ (fuel : ℕ) {tbl tbl' : PureTable U m} {e : SlotEntry U},
      WellPlaced h₁ h₂ tbl → ¬ HasKey tbl e.key →
      pureEvict h₁ h₂ fuel tbl e = some tbl' →
      WellPlaced h₁ h₂ tbl' ∧ (∀ d, EntryIn tbl' d ↔ EntryIn tbl d ∨ d = e)
  | 0, _, _, _, _, _, h => nomatch h
  | fuel + 1, tbl, tbl', e, hwp, hno, hev => by
    have hwp₁ := putT1_wellPlaced hwp hno
    rcases h1 : (putT1 h₁ tbl e).2 with _ | e₁ <;> simp only [pureEvict, pureEvictRound, h1] at hev
    · exact Option.some.inj hev ▸ ⟨hwp₁, putT1_entryIn_none h1⟩
    obtain ⟨hno₁, hent₁⟩ := putT1_some_spec hwp hno h1
    have hwp₂ := putT2_wellPlaced hwp₁ hno₁
    rcases h2 : (putT2 h₂ (putT1 h₁ tbl e).1 e₁).2 with _ | e₂ <;>
      rw [← Prod.mk.eta (p := putT2 h₂ (putT1 h₁ tbl e).1 e₁), h2] at hev
    · exact Option.some.inj hev ▸ ⟨hwp₂, fun d => (putT2_entryIn_none h2 d).trans (hent₁ d)⟩
    obtain ⟨hno₂, hent₂⟩ := putT2_some_spec hwp₁ hno₁ h2
    obtain ⟨hwp', hent'⟩ := pureEvict_spec fuel hwp₂ hno₂ hev
    exact ⟨hwp', fun d => (hent' d).trans ((hent₂ d).trans (hent₁ d))⟩

/-- Replay a list of distinct inserted keys `ks` in exact insertion order starting from
`PureTable.empty`. -/
@[expose]
def pureReplay {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ) (ks : List (Fin U)) :
    Option (PureTable U m) :=
  ks.zipIdx.foldlM (fun tbl p => pureEvict h₁ h₂ maxLoop tbl ⟨p.1, p.2⟩) (PureTable.empty U m)

@[simp]
theorem pureReplay_nil {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ) :
    pureReplay h₁ h₂ maxLoop [] = some (PureTable.empty U m) := rfl

theorem pureReplay_append_singleton {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ)
    (ks : List (Fin U)) (u : Fin U) :
    pureReplay h₁ h₂ maxLoop (ks ++ [u]) =
      (pureReplay h₁ h₂ maxLoop ks).bind
        (fun tbl => pureEvict h₁ h₂ maxLoop tbl ⟨u, ks.length⟩) := by
  simp [pureReplay, List.zipIdx_append, List.foldlM_append]

private theorem foldlM_zipIdx_spec {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ} :
    ∀ (ks : List (Fin U)) (start : ℕ) {tbl₀ tbl : PureTable U m},
      WellPlaced h₁ h₂ tbl₀ →
      ks.Nodup →
      (∀ u ∈ ks, ¬ HasKey tbl₀ u) →
      (ks.zipIdx start).foldlM (fun t p => pureEvict h₁ h₂ maxLoop t ⟨p.1, p.2⟩) tbl₀ = some tbl →
      WellPlaced h₁ h₂ tbl ∧
        (∀ d, EntryIn tbl d ↔ EntryIn tbl₀ d ∨ (d.key, d.idx) ∈ ks.zipIdx start)
  | [], _, _, _, hwp₀, _, _, hfold => Option.some.inj hfold ▸ ⟨hwp₀, fun _ => by simp⟩
  | u :: ks, start, tbl₀, tbl, hwp₀, hnodup, hdisj, hfold => by
    obtain ⟨tbl₁, hev₁, hfold⟩ := Option.bind_eq_some_iff.mp hfold
    obtain ⟨hu, hnd⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hwp₁, hent₁⟩ := pureEvict_spec maxLoop hwp₀ (hdisj u List.mem_cons_self) hev₁
    obtain ⟨hwp, hent⟩ := foldlM_zipIdx_spec ks (start + 1) hwp₁ hnd
      (fun w hw ⟨d, hd, hk⟩ => ((hent₁ d).mp hd).elim
        (fun h0 => hdisj w (List.mem_cons_of_mem u hw) ⟨d, h0, hk⟩)
        (fun h => hu (Eq.mp (congrArg (· ∈ ks) (hk.symm.trans (congrArg SlotEntry.key h))) hw)))
      hfold
    exact ⟨hwp, fun ⟨_, _⟩ => by
      simp only [hent, hent₁, List.zipIdx_cons, List.mem_cons, SlotEntry.mk.injEq,
        Prod.mk.injEq, or_assoc]⟩

theorem pureReplay_spec {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {tbl : PureTable U m} (hnodup : ks.Nodup)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl) :
    WellPlaced h₁ h₂ tbl ∧
      (∀ d : SlotEntry U, EntryIn tbl d ↔ (d.key, d.idx) ∈ ks.zipIdx) :=
  let ⟨hwp, hent⟩ := foldlM_zipIdx_spec ks 0 (wellPlaced_empty h₁ h₂) hnodup
    (fun u _ => not_hasKey_empty u) hrep
  ⟨hwp, fun d => by simp [hent d]⟩

/-- Every entry in `tbl` comes from `ks` at its recorded index `e.idx`. -/
@[expose]
def TableIdxValid {U m : ℕ} (ks : List (Fin U)) (tbl : PureTable U m) : Prop :=
  ∀ e : SlotEntry U, EntryIn tbl e → e.idx < ks.length ∧ ks[e.idx]? = some e.key

theorem pureReplay_tableIdxValid {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {tbl : PureTable U m} (hnodup : ks.Nodup)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl) :
    TableIdxValid ks tbl := fun e he =>
  let h := List.mem_zipIdx_iff_getElem?.mp (((pureReplay_spec hnodup hrep).2 e).mp he)
  ⟨(List.getElem?_eq_some_iff.mp h).1, h⟩

theorem pureReplay_hasKey_iff {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {tbl : PureTable U m} (hnodup : ks.Nodup)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl) (u : Fin U) :
    HasKey tbl u ↔ u ∈ ks := by
  simp only [HasKey, (pureReplay_spec hnodup hrep).2, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ⟨⟨_, _⟩, h, rfl⟩ => List.mem_of_getElem? h, fun hu =>
    let ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp hu
    ⟨⟨u, idx⟩, by simp [hlt, hget], rfl⟩⟩

theorem pureReplay_lookupEntry_of_mem {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {tbl : PureTable U m} (hnodup : ks.Nodup)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl)
    {idx : ℕ} (hlt : idx < ks.length) :
    lookupEntry h₁ h₂ tbl ks[idx] = some ⟨ks[idx], idx⟩ :=
  let ⟨hwp, hent⟩ := pureReplay_spec hnodup hrep
  (hwp.lookupEntry_eq_some_iff _ _).mpr
    ⟨(hent _).mpr (List.mem_zipIdx_iff_getElem?.mpr (by simp [hlt])), rfl⟩

theorem pureReplay_lookupEntry_of_notMem {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {tbl : PureTable U m} (hnodup : ks.Nodup)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl)
    {u : Fin U} (hu : u ∉ ks) :
    lookupEntry h₁ h₂ tbl u = none :=
  ((pureReplay_spec hnodup hrep).1.lookupEntry_eq_none_iff u).mpr
    (mt (pureReplay_hasKey_iff hnodup hrep u).mp hu)

/-! ### Section 3: Set-monotone cuckoo goodness, walk bounds, and conditional-uniform invariance -/

/-- Original strengthened sufficient goodness predicate: a hash pair `(h₁, h₂)` is good for key set
`S` with cap `maxLoop` if replaying every duplicate-free (`Nodup`) key list `ks` with `ks ⊆ S`
succeeds within `maxLoop` displacement rounds per insertion. -/
@[expose]
def GoodForSet {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ) (S : Finset (Fin U)) : Prop :=
  ∀ ks : List (Fin U), ks.Nodup → (∀ u ∈ ks, u ∈ S) →
    (pureReplay h₁ h₂ maxLoop ks).isSome

theorem GoodForSet.mono {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {S S' : Finset (Fin U)} (hsub : S ⊆ S') (hgood : GoodForSet h₁ h₂ maxLoop S') :
    GoodForSet h₁ h₂ maxLoop S :=
  fun ks hnodup hks => hgood ks hnodup fun u hu => hsub (hks u hu)

@[simp]
theorem goodForSet_empty {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ) :
    GoodForSet h₁ h₂ maxLoop ∅
  | [], _, _ => rfl
  | u :: _, _, hks => (Finset.notMem_empty u (hks u List.mem_cons_self)).elim

/-- Pure predicate that `tbl` is well-placed under `(h₁, h₂)` and every key in `tbl` belongs to
`S`. -/
@[expose]
def ValidPlacement {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (S : Finset (Fin U))
    (tbl : PureTable U m) : Prop :=
  WellPlaced h₁ h₂ tbl ∧ ∀ u, HasKey tbl u → u ∈ S

theorem pureReplay_validPlacement {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {ks : List (Fin U)} {S : Finset (Fin U)} {tbl : PureTable U m}
    (hnodup : ks.Nodup) (hsub : ∀ u ∈ ks, u ∈ S)
    (hrep : pureReplay h₁ h₂ maxLoop ks = some tbl) :
    ValidPlacement h₁ h₂ S tbl :=
  ⟨(pureReplay_spec hnodup hrep).1, fun _ h => hsub _ ((pureReplay_hasKey_iff hnodup hrep _).mp h)⟩

/-- Original strengthened worst-case displacement round count: supremum (`sSup`) of `evictRounds`
to insert `u` over all `ValidPlacement`s of `S` under `(h₁, h₂)` with cap `maxLoop`. -/
@[expose]
noncomputable def cuckooWalkRounds {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ)
    (S : Finset (Fin U)) (u : Fin U) : ℕ :=
  sSup {r : ℕ | ∃ tbl : PureTable U m, ValidPlacement h₁ h₂ S tbl ∧
    ∃ idx : ℕ, r = evictRounds h₁ h₂ maxLoop tbl ⟨u, idx⟩}

private theorem bddAbove_cuckooWalkRounds_set {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ)
    (S : Finset (Fin U)) (u : Fin U) :
    BddAbove {r : ℕ | ∃ tbl : PureTable U m, ValidPlacement h₁ h₂ S tbl ∧
      ∃ idx : ℕ, r = evictRounds h₁ h₂ maxLoop tbl ⟨u, idx⟩} :=
  ⟨maxLoop, fun _ ⟨tbl, _, idx, h⟩ => h ▸ evictRounds_le h₁ h₂ maxLoop tbl ⟨u, idx⟩⟩

theorem evictRounds_le_cuckooWalkRounds {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {S : Finset (Fin U)} {tbl : PureTable U m} (hvp : ValidPlacement h₁ h₂ S tbl)
    (u : Fin U) (idx : ℕ) :
    evictRounds h₁ h₂ maxLoop tbl ⟨u, idx⟩ ≤ cuckooWalkRounds h₁ h₂ maxLoop S u :=
  le_csSup (bddAbove_cuckooWalkRounds_set h₁ h₂ maxLoop S u) ⟨tbl, hvp, idx, rfl⟩

/-- `cuckooWalkRounds` is at most any common bound on the `evictRounds` of the valid placements
it ranges over (the supremum of the empty set is `0`). -/
private theorem cuckooWalkRounds_le_of_forall {U m : ℕ} {h₁ h₂ : Fin U → Fin m} {maxLoop : ℕ}
    {S : Finset (Fin U)} {u : Fin U} {B : ℕ}
    (h : ∀ tbl, ValidPlacement h₁ h₂ S tbl → ∀ idx, evictRounds h₁ h₂ maxLoop tbl ⟨u, idx⟩ ≤ B) :
    cuckooWalkRounds h₁ h₂ maxLoop S u ≤ B :=
  csSup_le' fun _ ⟨tbl, hvp, idx, hr⟩ => hr ▸ h tbl hvp idx

theorem cuckooWalkRounds_le_maxLoop {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ)
    (S : Finset (Fin U)) (u : Fin U) :
    cuckooWalkRounds h₁ h₂ maxLoop S u ≤ maxLoop :=
  cuckooWalkRounds_le_of_forall fun tbl _ idx => evictRounds_le h₁ h₂ maxLoop tbl ⟨u, idx⟩

/-- In any valid placement of a key set `S` of cardinality at most `1`, if `T₁` contains an entry
`e₁`, then every slot of `T₂` is empty (by key disjointness between `T₁` and `T₂`). -/
theorem t2_eq_none_of_validPlacement_card_le_one {U m : ℕ} {h₁ h₂ : Fin U → Fin m}
    {S : Finset (Fin U)} {tbl : PureTable U m} (hvp : ValidPlacement h₁ h₂ S tbl)
    (hcard : S.card ≤ 1) {i₁ : Fin m} {e₁ : SlotEntry U} (ht1 : tbl.t1 i₁ = some e₁)
    (i₂ : Fin m) : tbl.t2 i₂ = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun e₂ ht2 =>
    hvp.1.disjoint_keys i₁ i₂ e₁ e₂ ht1 ht2 <| Finset.card_le_one_iff.mp hcard
      (hvp.2 _ ⟨e₁, .inl ⟨i₁, ht1⟩, rfl⟩) (hvp.2 _ ⟨e₂, .inr ⟨i₂, ht2⟩, rfl⟩)

/-- In any valid placement of a key set `S` of cardinality at most `1`, a single two-table
displacement round `pureEvictRound` always terminates without displacing an entry from `T₂`. -/
theorem pureEvictRound_snd_eq_none_of_card_le_one {U m : ℕ} {h₁ h₂ : Fin U → Fin m}
    {S : Finset (Fin U)} {tbl : PureTable U m} (hvp : ValidPlacement h₁ h₂ S tbl)
    (hcard : S.card ≤ 1) (e : SlotEntry U) :
    (pureEvictRound h₁ h₂ tbl e).2 = none := by
  unfold pureEvictRound
  rcases h : (putT1 h₁ tbl e).2 with _ | e₁
  exacts [rfl, t2_eq_none_of_validPlacement_card_le_one hvp hcard h (h₂ e₁.key)]

/-- Whenever `S.card ≤ 1`, inserting any key `u` into any valid placement of `S` completes in at
most `1` displacement round for every hash pair `(h₁, h₂)`. -/
theorem cuckooWalkRounds_le_one_of_card_le_one {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ)
    {S : Finset (Fin U)} (hcard : S.card ≤ 1) (u : Fin U) :
    cuckooWalkRounds h₁ h₂ maxLoop S u ≤ 1 :=
  cuckooWalkRounds_le_of_forall fun tbl hvp idx => match maxLoop with
    | 0 => Nat.zero_le _
    | _ + 1 => by rw [evictRounds, ← Prod.mk.eta (p := pureEvictRound h₁ h₂ tbl ⟨u, idx⟩),
        pureEvictRound_snd_eq_none_of_card_le_one hvp hcard ⟨u, idx⟩]

/-- Inserting into a valid placement of the empty set takes at most one displacement round. -/
theorem cuckooWalkRounds_empty {U m : ℕ} (h₁ h₂ : Fin U → Fin m) (maxLoop : ℕ) (u : Fin U) :
    cuckooWalkRounds h₁ h₂ maxLoop ∅ u ≤ 1 :=
  cuckooWalkRounds_le_one_of_card_le_one h₁ h₂ maxLoop (by simp) u

/-- Finset of hash seeds `θ : Θ` under which insertion-order replay
`pureReplay (h₁ θ) (h₂ θ) maxLoop ks` succeeds without exhausting the displacement cap `maxLoop`. -/
@[expose]
noncomputable def survivingSeeds {Θ : Type*} [Fintype Θ] {U m : ℕ}
    (h₁ h₂ : Θ → Fin U → Fin m) (maxLoop : ℕ) (ks : List (Fin U)) : Finset Θ :=
  open scoped Classical in
  Finset.univ.filter fun θ => (pureReplay (h₁ θ) (h₂ θ) maxLoop ks).isSome

@[simp]
theorem mem_survivingSeeds {Θ : Type*} [Fintype Θ] {U m : ℕ}
    {h₁ h₂ : Θ → Fin U → Fin m} {maxLoop : ℕ} {ks : List (Fin U)} {θ : Θ} :
    θ ∈ survivingSeeds h₁ h₂ maxLoop ks ↔ (pureReplay (h₁ θ) (h₂ θ) maxLoop ks).isSome := by
  simp [survivingSeeds]

@[simp]
theorem survivingSeeds_nil {Θ : Type*} [Fintype Θ] {U m : ℕ}
    (h₁ h₂ : Θ → Fin U → Fin m) (maxLoop : ℕ) :
    survivingSeeds h₁ h₂ maxLoop [] = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun _ => mem_survivingSeeds.mpr rfl

theorem survivingSeeds_append_subset {Θ : Type*} [Fintype Θ] {U m : ℕ}
    (h₁ h₂ : Θ → Fin U → Fin m) (maxLoop : ℕ) (ks : List (Fin U)) (u : Fin U) :
    survivingSeeds h₁ h₂ maxLoop (ks ++ [u]) ⊆ survivingSeeds h₁ h₂ maxLoop ks := by
  intro θ hθ
  cases h : pureReplay (h₁ θ) (h₂ θ) maxLoop ks <;>
    simp_all [mem_survivingSeeds, pureReplay_append_singleton]

theorem mem_survivingSeeds_of_goodForSet {Θ : Type*} [Fintype Θ] {U m : ℕ}
    {h₁ h₂ : Θ → Fin U → Fin m} {maxLoop : ℕ} {ks : List (Fin U)} {S : Finset (Fin U)} {θ : Θ}
    (hnodup : ks.Nodup) (hsub : ∀ u ∈ ks, u ∈ S)
    (hgood : GoodForSet (h₁ θ) (h₂ θ) maxLoop S) :
    θ ∈ survivingSeeds h₁ h₂ maxLoop ks :=
  mem_survivingSeeds.mpr (hgood ks hnodup hsub)

private theorem pureEvict_isSome_of_card_le_one {U m : ℕ} {h₁ h₂ : Fin U → Fin m}
    {maxLoop : ℕ} (hloop : 0 < maxLoop) {S : Finset (Fin U)} {tbl : PureTable U m}
    (hvp : ValidPlacement h₁ h₂ S tbl) (hcard : S.card ≤ 1) (e : SlotEntry U) :
    (pureEvict h₁ h₂ maxLoop tbl e).isSome := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hloop.ne'
  rw [pureEvict, ← Prod.mk.eta (p := pureEvictRound h₁ h₂ tbl e),
    pureEvictRound_snd_eq_none_of_card_le_one hvp hcard e]
  rfl

/-- When `ks` has length at most `1` and `0 < maxLoop`, `pureReplay` succeeds for every hash pair
`(h₁, h₂)` in a single probe into `T₁`. -/
theorem pureReplay_isSome_of_length_le_one {U m : ℕ} (h₁ h₂ : Fin U → Fin m)
    {maxLoop : ℕ} (hloop : 0 < maxLoop) {ks : List (Fin U)} (hlen : ks.length ≤ 1) :
    (pureReplay h₁ h₂ maxLoop ks).isSome := match ks with
  | [] => rfl
  | [u] => by
    simpa [pureReplay] using pureEvict_isSome_of_card_le_one hloop (S := ∅)
      ⟨wellPlaced_empty h₁ h₂, fun _ h => (not_hasKey_empty _ h).elim⟩ (Nat.zero_le 1) ⟨u, 0⟩
  | _ :: _ :: _ => by simp at hlen

/-- When `ks` has length at most `2` and `0 < maxLoop`, `pureReplay` succeeds for every hash pair
`(h₁, h₂)` in at most `1` displacement round per key: the first key lands in `T₁`, and even if the
second key collides with the first in `T₁`, the displaced first key lands in `T₂`, which is
empty. -/
theorem pureReplay_isSome_of_length_le_two {U m : ℕ} (h₁ h₂ : Fin U → Fin m)
    {maxLoop : ℕ} (hloop : 0 < maxLoop) {ks : List (Fin U)} (hlen : ks.length ≤ 2) :
    (pureReplay h₁ h₂ maxLoop ks).isSome := match ks with
  | [] | [_] => pureReplay_isSome_of_length_le_one h₁ h₂ hloop (by simp)
  | [u, v] => by
    obtain ⟨tbl₁, htbl₁⟩ := Option.isSome_iff_exists.mp
      (pureReplay_isSome_of_length_le_one h₁ h₂ (ks := [u]) hloop le_rfl)
    rw [show [u, v] = [u] ++ [v] from rfl, pureReplay_append_singleton, htbl₁, Option.bind_some]
    exact pureEvict_isSome_of_card_le_one hloop
      (pureReplay_validPlacement (S := {u}) (List.nodup_singleton u) (by simp) htbl₁)
      (Finset.card_singleton u).le ⟨v, 1⟩
  | _ :: _ :: _ :: _ => by simp at hlen

end Cslib.DataStructure.Dictionary.CuckooHashing
