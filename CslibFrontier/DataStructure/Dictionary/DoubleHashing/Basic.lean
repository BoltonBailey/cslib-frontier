/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.UniformProbing
public import CslibFrontier.Tactic.WramOmega.Init

/-!
# Acyclic Insertion-Order Invariant and Odd-Stride Double-Hashing Permutations

Core definitions for power-of-two odd-stride double hashing ([CLRS2009], Section 11.4,
pp. 272–274) over open-addressed tables: the acyclic insertion-order invariant `OrderedTableRep`,
full-cycle odd-stride permutations `oddStrideSeq` / `oddStridePermOfPair` / `oddStridePerm`, and
the probe-depth cutoff `maxProbeCutoff` ([SchmidtSiegel1990], Theorem 1).

## Main definitions

* `Cslib.DataStructure.Dictionary.DoubleHashing.OrderedTableRep`: acyclic insertion-order invariant.
* `Cslib.DataStructure.Dictionary.DoubleHashing.oddStrideSeq`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.oddStridePermOfPair`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.oddStridePerm`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.maxProbeCutoff`: odd-stride permutations and cutoff.

## Main results

* `Cslib.DataStructure.Dictionary.DoubleHashing.OrderedTableRep.tableInsert`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.orderedTableRep_runTable`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.exists_orderedTableRep`,
  `Cslib.DataStructure.Dictionary.DoubleHashing.bijective_oddStrideSeq`: preservation, existence,
  and full-cycle bijectivity.
-/

public section

namespace Cslib.DataStructure.Dictionary.DoubleHashing

open Cslib.DataStructure.Dictionary.UniformProbing

/-- Open-addressed table representation invariant extending `TableRep π s T` with an acyclic
insertion-order witness `rank : Fin U → ℕ`: for every stored key `w ∈ Dictionary.dom s` and every
failed probe index `i : Fin m` with `i.val < missedProbes (otherOccupiedSlots T w) (π w)`, the slot
`π w i` holds a distinct key `y ∈ (Dictionary.dom s).erase w` with `rank y < rank w`. -/
structure OrderedTableRep {U m : ℕ} (π : Fin U → Equiv.Perm (Fin m)) (s : Dictionary.State U)
    (T : Table U m) : Prop extends TableRep π s T where
  /-- Existence of an insertion-order ranking under which every failed probe of a stored key `w`
  is blocked by a strictly lower-ranked key `y ∈ (Dictionary.dom s).erase w`. -/
  exists_rank : ∃ rank : Fin U → ℕ,
    ∀ w ∈ Dictionary.dom s, ∀ i : Fin m,
      i.val < missedProbes (otherOccupiedSlots T w) (π w) →
        ∃ y ∈ (Dictionary.dom s).erase w, ∃ vy : ℕ,
          T (π w i) = some (y, vy) ∧ rank y < rank w

/-- The empty table satisfies `OrderedTableRep` under any permutation family `π`. -/
theorem OrderedTableRep.empty {U m : ℕ} (π : Fin U → Equiv.Perm (Fin m)) :
    OrderedTableRep π (Dictionary.empty U) (emptyTable U m) where
  toTableRep := tableRep_empty π
  exists_rank := ⟨fun _ => 0, fun w hw => by simp [Dictionary.empty, Dictionary.dom] at hw⟩

/-- **Preservation of `OrderedTableRep` under `tableInsert`**: if `OrderedTableRep π s T` and
`(otherOccupiedSlots T u).card < m`, then `tableInsert hm π T u v` satisfies
`OrderedTableRep π (Function.update s u (some v))`. -/
theorem OrderedTableRep.tableInsert {U m : ℕ} (hm : 0 < m) {π : Fin U → Equiv.Perm (Fin m)}
    {s : Dictionary.State U} {T : Table U m} (hrep : OrderedTableRep π s T) (u : Fin U) (v : ℕ)
    (hO : (otherOccupiedSlots T u).card < m) :
    OrderedTableRep π (Function.update s u (some v))
      (UniformProbing.tableInsert hm π T u v) where
  toTableRep := hrep.toTableRep.tableInsert hm u v hO
  exists_rank := by
    classical
    obtain ⟨rank, hrank⟩ := hrep.exists_rank
    have htarget := hrep.toTableRep.apply_targetSlot u hO
    have hval {j y vy} (hT : T j = some (y, vy)) :
        ∃ vy', UniformProbing.tableInsert hm π T u v j = some (y, vy') := by
      rw [tableInsert_eq_update_targetSlot hm π T u v hO]
      by_cases hj : j = targetSlot π T u hO
      · rw [hj, Function.update_self]
        rw [← hj, hT] at htarget
        cases hsu : s u <;> simp_all
      · exact ⟨vy, by rw [Function.update_of_ne hj, hT]⟩
    refine ⟨fun y => if y ∈ Dictionary.dom s then rank y else (Dictionary.dom s).sup rank + 1,
      fun w hw i hi => ?_⟩
    rw [Dictionary.dom_insert] at hw ⊢
    by_cases hw_dom : w ∈ Dictionary.dom s
    · rw [hrep.toTableRep.missedProbes_tableInsert_of_isSome hm u v hO
        (Dictionary.mem_dom_iff_isSome.mp hw_dom)] at hi
      obtain ⟨y, hy, _, hTwi, hlt⟩ := hrank w hw_dom i hi
      obtain ⟨vy', h⟩ := hval hTwi
      exact ⟨y, Finset.erase_subset_erase w (Finset.subset_insert u _) hy, vy', h,
        by simpa [Finset.mem_of_mem_erase hy, hw_dom] using hlt⟩
    · obtain rfl : w = u := by simpa [hw_dom] using hw
      rw [otherOccupiedSlots_tableInsert_self hm hrep.toTableRep w v hO] at hi
      obtain ⟨y, vy, hTwi, hyw⟩ := mem_otherOccupiedSlots_iff.mp (mem_of_lt_probeSlotIndex hO hi)
      have hy_dom := Dictionary.mem_dom_iff.mpr ⟨vy, (hrep.toTableRep.slot_spec _ y vy hTwi).1⟩
      obtain ⟨vy', h⟩ := hval hTwi
      exact ⟨y, by simp [hyw, hy_dom], vy', h,
        by simpa [hy_dom, hw_dom, Nat.lt_succ_iff] using Finset.le_sup hy_dom⟩

/-- Convenience wrapper for `OrderedTableRep.tableInsert` when `(Dictionary.dom s).card < m`. -/
theorem OrderedTableRep.tableInsert_of_card_lt {U m : ℕ} {π : Fin U → Equiv.Perm (Fin m)}
    {s : Dictionary.State U} {T : Table U m} (hrep : OrderedTableRep π s T)
    (hcard : (Dictionary.dom s).card < m) (u : Fin U) (v : ℕ) :
    OrderedTableRep π (Function.update s u (some v))
      (UniformProbing.tableInsert (Nat.pos_of_ne_zero (by omega)) π T u v) :=
  hrep.tableInsert (Nat.pos_of_ne_zero (by omega)) u v
    (lt_of_le_of_lt (hrep.toTableRep.card_otherOccupiedSlots_le u) hcard)

/-- Any valid operation history preserves `OrderedTableRep`. -/
theorem orderedTableRep_runTableFrom {U V n_max m : ℕ} (hm : 0 < m) (hcap : n_max ≤ m)
    (π : Fin U → Equiv.Perm (Fin m)) {s : Dictionary.State U} {T : Table U m}
    (hrep : OrderedTableRep π s T) (hs : (Dictionary.dom s).card ≤ n_max)
    {ops : List (Dictionary.Op U)} (hvh : (Dictionary.spec U V n_max).ValidHistory s ops) :
    OrderedTableRep π ((Dictionary.spec U V n_max).run s ops).1 (runTableFrom hm π T ops) := by
  induction ops generalizing s T with
  | nil => exact hrep
  | cons o os ih =>
    have hs' := Dictionary.card_dom_step_le_of_valid hs hvh.1
    cases o with
    | query u => exact ih hrep hs' hvh.2
    | insert u v =>
      exact ih (hrep.tableInsert hm u v
        (hrep.toTableRep.card_otherOccupiedSlots_lt_of_valid hm hcap hs hvh.1)) hs' hvh.2

/-- Running any valid operation history from `emptyTable U m` produces a table satisfying
`OrderedTableRep`. -/
theorem orderedTableRep_runTable {U V n_max m : ℕ} (hm : 0 < m) (hcap : n_max ≤ m)
    (π : Fin U → Equiv.Perm (Fin m)) {ops : List (Dictionary.Op U)}
    (hvh : (Dictionary.spec U V n_max).ValidHistory (Dictionary.empty U) ops) :
    OrderedTableRep π ((Dictionary.spec U V n_max).run (Dictionary.empty U) ops).1
      (runTable hm π ops) :=
  orderedTableRep_runTableFrom hm hcap π (OrderedTableRep.empty π) (by simp) hvh

/-- Every finite dictionary state `s` with `(Dictionary.dom s).card ≤ m` admits an open-addressed
table `T : Table U m` satisfying `OrderedTableRep π s T` for any permutation family
`π : Fin U → Equiv.Perm (Fin m)`. -/
theorem exists_orderedTableRep {U m : ℕ} (π : Fin U → Equiv.Perm (Fin m))
    (s : Dictionary.State U) (hcard : (Dictionary.dom s).card ≤ m) :
    ∃ T : Table U m, OrderedTableRep π s T := by
  induction hD : Dictionary.dom s using Finset.induction_on generalizing s with
  | empty =>
    exact ⟨emptyTable U m, (funext fun w => Dictionary.notMem_dom_iff.mp (by simp [hD]) :
      s = Dictionary.empty U) ▸ .empty π⟩
  | @insert a D' ha ih =>
    obtain ⟨va, hsa⟩ := Dictionary.mem_dom_iff.mp (hD ▸ Finset.mem_insert_self a D')
    rw [hD, Finset.card_insert_of_notMem ha] at hcard
    have hD' : Dictionary.dom (Function.update s a none) = D' := by
      rw [← Finset.erase_insert ha, ← hD]
      ext w
      by_cases hwa : w = a <;> simp [hwa]
    obtain ⟨T', hrep'⟩ := ih _ (hD' ▸ Nat.le_of_succ_le hcard) hD'
    have hrep := hrep'.tableInsert_of_card_lt (hD' ▸ hcard) a va
    rw [Function.update_idem, Function.update_eq_self_iff.mpr hsa.symm] at hrep
    exact ⟨_, hrep⟩

/-- Power-of-two odd-stride double-hashing probe sequence
`oddStrideSeq M p s i = (p + i * (2 * s + 1)) mod 2 ^ M` on `Fin (2 ^ M)` ([CLRS2009], Section 11.4,
"Double hashing", pp. 272–274). -/
@[expose] def oddStrideSeq (M : ℕ) (p : Fin (2 ^ M)) (s : Fin (2 ^ (M - 1)))
    (i : Fin (2 ^ M)) : Fin (2 ^ M) :=
  ⟨(p.val + i.val * (2 * s.val + 1)) % 2 ^ M, Nat.mod_lt _ (Nat.two_pow_pos M)⟩

/-- Because `2 * s.val + 1` is odd and therefore coprime to `2 ^ M`, `oddStrideSeq M p s` is a
bijection on `Fin (2 ^ M)` for every `p` and `s`. -/
theorem bijective_oddStrideSeq (M : ℕ) (p : Fin (2 ^ M)) (s : Fin (2 ^ (M - 1))) :
    Function.Bijective (oddStrideSeq M p s) :=
  Function.Injective.bijective_of_finite fun i j heq => Fin.ext <|
    (Nat.ModEq.cancel_right_of_coprime
      ((Nat.coprime_two_left.mpr (odd_two_mul_add_one s.val)).pow_left M)
      (Nat.ModEq.add_left_cancel' _ (Fin.ext_iff.mp heq))).eq_of_lt_of_lt i.isLt j.isLt

/-- Noncomputable full-cycle permutation `Equiv.Perm (Fin (2 ^ M))` induced by primary hash value
`p : Fin (2 ^ M)` and stride index `s : Fin (2 ^ (M - 1))`. -/
noncomputable def oddStridePermOfPair (M : ℕ) (p : Fin (2 ^ M)) (s : Fin (2 ^ (M - 1))) :
    Equiv.Perm (Fin (2 ^ M)) :=
  Equiv.ofBijective (oddStrideSeq M p s) (bijective_oddStrideSeq M p s)

/-- Evaluating `oddStridePermOfPair M p s` recovers `oddStrideSeq M p s`. -/
@[simp]
theorem oddStridePermOfPair_apply (M : ℕ) (p : Fin (2 ^ M)) (s : Fin (2 ^ (M - 1)))
    (i : Fin (2 ^ M)) : oddStridePermOfPair M p s i = oddStrideSeq M p s i := by
  rfl

/-- Odd-stride double-hashing permutation family `Fin U → Equiv.Perm (Fin (2 ^ M))` constructed
from a primary hash function `h₁ : Fin U → Fin (2 ^ M)` and a half-range stride hash function
`h₂ : Fin U → Fin (2 ^ (M - 1))`. -/
noncomputable def oddStridePerm {U M : ℕ} (h₁ : Fin U → Fin (2 ^ M))
    (h₂ : Fin U → Fin (2 ^ (M - 1))) (u : Fin U) : Equiv.Perm (Fin (2 ^ M)) :=
  oddStridePermOfPair M (h₁ u) (h₂ u)

/-- Evaluating `oddStridePerm h₁ h₂ u` recovers `oddStrideSeq M (h₁ u) (h₂ u)`. -/
@[simp]
theorem oddStridePerm_apply {U M : ℕ} (h₁ : Fin U → Fin (2 ^ M))
    (h₂ : Fin U → Fin (2 ^ (M - 1))) (u : Fin U) (i : Fin (2 ^ M)) :
    oddStridePerm h₁ h₂ u i = oddStrideSeq M (h₁ u) (h₂ u) i := by
  rfl

/-- Natural-number value of the `i`-th slot probed by `oddStridePerm h₁ h₂ u`. -/
theorem val_oddStridePerm {U M : ℕ} (h₁ : Fin U → Fin (2 ^ M))
    (h₂ : Fin U → Fin (2 ^ (M - 1))) (u : Fin U) (i : Fin (2 ^ M)) :
    (oddStridePerm h₁ h₂ u i).val = ((h₁ u).val + i.val * (2 * (h₂ u).val + 1)) % 2 ^ M := by
  rfl

/-- Maximum probe-depth cutoff `L = Nat.clog 2 (max n_max 4) + 4` for the partial dependency
dichotomy ([SchmidtSiegel1990], Theorem 1). -/
@[expose, wram_arith] def maxProbeCutoff (n_max : ℕ) : ℕ :=
  Nat.clog 2 (max n_max 4) + 4

end Cslib.DataStructure.Dictionary.DoubleHashing
