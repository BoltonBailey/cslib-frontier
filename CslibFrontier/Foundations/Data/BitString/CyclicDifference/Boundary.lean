/-
Copyright (c) 2026 OpenAI, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.CyclicDifference
public import CslibFrontier.Foundations.Data.BitString.Flip
import CslibFrontier.Foundations.GroupTheory.Perm.Fin
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.FinIndex

/-!
# Ordered boundary operations on cyclic differences

Explicit coordinate maps for adjacent identification and the two-difference cap. These are
operations on Boolean tuples, with the cyclic order retained. In particular the last edge of
an adjacent identification is the last-to-first edge, rather than an implicit permutation.

The prescribed `zeroPort` quotient identifies exactly the selected cyclic pair. Its public
retained-port identities supply the characterization, including the two-port and wrap cases,
without unfolding the coordinate arithmetic or using graph infrastructure.

## Main definitions

* `Cslib.BitString.zeroPort`: identifies the endpoints of one cyclic edge.
* `Cslib.BitString.differencePort`: lists the remaining difference coordinates in order.
* `Cslib.BitString.capPort`: identifies old ports 1 and 3 and hides old port 2.

## Main results

* `Cslib.BitString.mem_cyclicDifferenceRelation_zeroRestriction`: exact conditioned deletion.
* `Cslib.BitString.mem_cyclicDifferenceRelation_capRelation`: exact cap semantics.
* `Cslib.BitString.capDifferencePort_eq_zero_iff`: only the first retained difference maps to zero.
* `Cslib.BitString.three_le_val_capDifferencePort`: every other retained difference follows
  the two hidden coordinates.
-/

public section

namespace Cslib.BitString

attribute [local grind =] Nat.mod_eq_of_lt

/-- Identify old ports `i` and `i+1`, keeping `i`; at the last edge identify the last
port with port 0 and keep port 0. All other free ports keep their order. -/
@[expose] def zeroPort {n : ℕ} (i j : Fin (n + 2)) : Fin (n + 1) :=
  if h : j.val ≤ i.val ∧ j.val < n + 1 then ⟨j.val, h.2⟩
  else if i.val = n + 1 then 0 else ⟨j.val - 1, by omega⟩

/-- The retained difference coordinates after deleting difference `i`, in increasing order. -/
@[expose] def differencePort {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Fin (n + 2) :=
  i.succAbove j

/-- The retained original ports; this is a right inverse of `zeroPort`. -/
@[expose] def retainPort {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    Fin (n + 2) :=
  if j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- Retaining ports after adjacent identification recovers the new free-port labels. -/
@[simp] theorem zeroPort_retainPort {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    zeroPort i (retainPort i j) = j := by
  fin_index [zeroPort, retainPort]

/-- The deleted edge has equal endpoint labels, including the wraparound case. -/
theorem zeroPort_next {n : ℕ} (i : Fin (n + 2)) :
    zeroPort i (finRotate (n + 2) i) = zeroPort i i := by
  fin_index [zeroPort, val_finRotate]

/-- Each retained edge starts at its corresponding new port. -/
theorem zeroPort_differencePort {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    zeroPort i (differencePort i j) = j := by
  fin_index [zeroPort, differencePort, Fin.succAbove]

/-- Each retained edge ends at the cyclic successor of its corresponding new port. -/
theorem zeroPort_next_differencePort {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    zeroPort i (finRotate (n + 2) (differencePort i j)) = finRotate (n + 1) j := by
  fin_index [zeroPort, val_finRotate, differencePort, Fin.succAbove]

/-- Adjacent identification forces exactly the deleted difference to zero. -/
theorem cyclicDifference_zeroPort {n : ℕ} (i : Fin (n + 2)) (y : Fin (n + 1) → Bool) :
    cyclicDifference (y ∘ zeroPort i) i = false := by
  simp only [cyclicDifference, Function.comp_apply, zeroPort_next, Bool.xor_self]

/-- All remaining differences are retained in their original cyclic order. -/
theorem cyclicDifference_zeroPort_differencePort {n : ℕ} (i : Fin (n + 2))
    (y : Fin (n + 1) → Bool) :
    cyclicDifference (y ∘ zeroPort i) ∘ differencePort i = cyclicDifference y :=
  funext fun _ => by
    simp only [cyclicDifference, Function.comp_apply, zeroPort_differencePort,
      zeroPort_next_differencePort]

/-- Old ports 1 and 3 share new free port 1; old port 2 becomes the fresh auxiliary.
The free order is old ports `0,1,4,5,…`, with no permutation of the surviving ports. -/
@[expose] def capPort {n : ℕ} (j : Fin (n + 4)) : Fin (n + 2) ⊕ Fin 1 :=
  if j.val = 2 then .inr 0
  else .inl (if h : j.val < 2 then ⟨j.val, by omega⟩
    else if j.val = 3 then 1 else ⟨j.val - 2, by omega⟩)

/-- Difference coordinates surviving the cap, in the order `0,3,4,…`. -/
@[expose] def capDifferencePort {n : ℕ} (j : Fin (n + 2)) : Fin (n + 4) :=
  if j.val = 0 then 0 else ⟨j.val + 2, by omega⟩

/-- Original ports retained by the cap, in the order `0,1,4,5,…`. -/
@[expose] def capRetainPort {n : ℕ} (j : Fin (n + 2)) : Fin (n + 4) :=
  if h : j.val < 2 then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩

/-- Complementing a cap assignment complements all old ports, including the hidden one. -/
theorem capPort_not {n : ℕ} (y : Fin (n + 2) → Bool) (z : Fin 1 → Bool) :
    (Sum.elim (fun i => !y i) (fun i => !z i)) ∘ capPort =
      fun i => !((Sum.elim y z) (capPort i)) :=
  funext fun i => by cases h : capPort i <;> simp [h]

/-- Re-expanding a retained port returns the original port except for the merged endpoint. -/
theorem retainPort_zeroPort {n : ℕ} (i j : Fin (n + 2)) :
    retainPort i (zeroPort i j) = j ∨
      (j = finRotate (n + 2) i ∧ retainPort i (zeroPort i j) = i) ∨
      (j = i ∧ retainPort i (zeroPort i j) = finRotate (n + 2) i) := by
  fin_index [zeroPort, retainPort, val_finRotate]

/-- An assignment with zero difference at `i` is exactly the expansion of its retained ports. -/
theorem comp_retainPort_zeroPort {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 2) → Bool)
    (h : cyclicDifference x i = false) : (x ∘ retainPort i) ∘ zeroPort i = x :=
  funext fun j => by grind [cyclicDifference, retainPort_zeroPort i j]

/-- Adjacent equality restriction followed by deletion of the redundant port. -/
@[expose] def zeroRestriction {n : ℕ} (i : Fin (n + 2))
    (P : Set (Fin (n + 2) → Bool)) : Set (Fin (n + 1) → Bool) :=
  {y | y ∘ zeroPort i ∈ P}

instance {n : ℕ} (i : Fin (n + 2)) (P : Set (Fin (n + 2) → Bool))
    [DecidablePred (· ∈ P)] : DecidablePred (· ∈ zeroRestriction i P) := fun y =>
  inferInstanceAs (Decidable (y ∘ zeroPort i ∈ P))

/-- Exact difference semantics of adjacent identification, including deletion of the last edge.
The deleted coordinate must be zero; this is conditioned restriction, not plain projection. -/
theorem mem_cyclicDifferenceRelation_zeroRestriction {n : ℕ} (i : Fin (n + 2))
    (P : Set (Fin (n + 2) → Bool)) (d : Fin (n + 1) → Bool) :
    d ∈ cyclicDifferenceRelation (zeroRestriction i P) ↔
      ∃ s ∈ cyclicDifferenceRelation P, s i = false ∧ s ∘ differencePort i = d :=
  ⟨fun ⟨y, hy, h⟩ => ⟨_, ⟨_, hy, rfl⟩, cyclicDifference_zeroPort i y,
      h ▸ cyclicDifference_zeroPort_differencePort i y⟩,
    fun ⟨_, ⟨x, hx, hs⟩, hi, hd⟩ =>
      let h := comp_retainPort_zeroPort i x (hs ▸ hi)
      ⟨x ∘ retainPort i, by simpa [zeroRestriction, h] using hx,
        by rw [← hd, ← hs, ← cyclicDifference_zeroPort_differencePort, h]⟩⟩

/-- Old port 0 is retained as free port 0. -/
@[simp] theorem capPort_zero (n : ℕ) : @capPort n 0 = Sum.inl 0 := by
  simp [capPort]

/-- Old port 1 is retained as free port 1. -/
@[simp] theorem capPort_one (n : ℕ) : @capPort n 1 = Sum.inl 1 := by
  simp [capPort]

/-- Old port 2 becomes the fresh hidden port. -/
@[simp] theorem capPort_two (n : ℕ) : @capPort n 2 = Sum.inr 0 := by
  simp [capPort]

/-- Old port 3 is identified with free port 1. -/
@[simp] theorem capPort_three (n : ℕ) : @capPort n 3 = Sum.inl 1 := by
  simp [capPort, Nat.mod_eq_of_lt (by omega : 3 < n + 4)]

/-- Old ports from 4 onward retain their order, shifted down by two. -/
theorem capPort_of_four_le {n : ℕ} (j : Fin (n + 4)) (h : 4 ≤ j.val) :
    capPort j = Sum.inl ⟨j.val - 2, by omega⟩ := by
  grind [capPort]

/-- Retained difference edges start at the corresponding new free ports of a cap. -/
theorem capPort_capDifferencePort {n : ℕ} (j : Fin (n + 2)) :
    capPort (capDifferencePort j) = Sum.inl j := by
  grind [capPort, capDifferencePort]

/-- Retained difference edges end at the corresponding cyclic successors after a cap. -/
theorem capPort_next_capDifferencePort {n : ℕ} (j : Fin (n + 2)) :
    capPort (finRotate (n + 4) (capDifferencePort j)) =
      Sum.inl (finRotate (n + 2) j) := by
  grind [capPort, capDifferencePort, val_finRotate]

/-- The cap retains precisely the differences in order `0,3,4,…`. -/
theorem cyclicDifference_capPort {n : ℕ} (y : Fin (n + 2) → Bool) (z : Fin 1 → Bool) :
    cyclicDifference ((Sum.elim y z) ∘ capPort) ∘ capDifferencePort =
      cyclicDifference y :=
  funext fun _ => by
    simp only [cyclicDifference, Function.comp_apply, capPort_capDifferencePort,
      capPort_next_capDifferencePort, Sum.elim_inl]

/-- A cap imposes equality of old differences 1 and 2. -/
theorem cyclicDifference_capPort_pair {n : ℕ} (y : Fin (n + 2) → Bool)
    (z : Fin 1 → Bool) :
    cyclicDifference ((Sum.elim y z) ∘ capPort) 1 =
      cyclicDifference ((Sum.elim y z) ∘ capPort) 2 :=
  Bool.xor_comm (y 1) (z 0)

/-- Equality of adjacent differences is equality of the two outside ports. -/
theorem cyclicDifference_pair_eq_iff {n : ℕ} (x : Fin (n + 4) → Bool) :
    cyclicDifference x 1 = cyclicDifference x 2 ↔ x 1 = x 3 :=
  (Bool.xor_comm (x 2) (x 1) ▸ Bool.xor_right_inj : ((x 1 ^^ x 2) = (x 2 ^^ x 3)) ↔ x 1 = x 3)

/-- Reconstruct an old assignment from its retained and hidden cap ports. -/
theorem comp_capRetainPort_capPort {n : ℕ} (x : Fin (n + 4) → Bool)
    (h : x 1 = x 3) :
    (Sum.elim (x ∘ capRetainPort) (fun _ : Fin 1 => x 2)) ∘ capPort = x :=
  funext fun _ => by grind [capPort, capRetainPort]

/-- Identify old ports 1 and 3, hide old port 2, and retain the other free ports in order. -/
@[expose] def capRelation {n : ℕ} (P : Set (Fin (n + 4) → Bool)) :
    Set (Fin (n + 2) → Bool) :=
  {y | ∃ z : Fin 1 → Bool, (Sum.elim y z) ∘ capPort ∈ P}

instance {n : ℕ} (P : Set (Fin (n + 4) → Bool)) [DecidablePred (· ∈ P)] :
    DecidablePred (· ∈ capRelation P) := fun y =>
  inferInstanceAs (Decidable (∃ z : Fin 1 → Bool, (Sum.elim y z) ∘ capPort ∈ P))

/-- Exact two-difference cap semantics. Both inclusions account for the hidden witness. -/
theorem mem_cyclicDifferenceRelation_capRelation {n : ℕ}
    (P : Set (Fin (n + 4) → Bool)) (d : Fin (n + 2) → Bool) :
    d ∈ cyclicDifferenceRelation (capRelation P) ↔
      ∃ s ∈ cyclicDifferenceRelation P, s 1 = s 2 ∧ s ∘ capDifferencePort = d :=
  ⟨fun ⟨y, ⟨z, hz⟩, h⟩ => ⟨_, ⟨_, hz, rfl⟩, cyclicDifference_capPort_pair y z,
      h ▸ cyclicDifference_capPort y z⟩,
    fun ⟨_, ⟨x, hx, hs⟩, hi, hd⟩ =>
      let he := comp_capRetainPort_capPort x ((cyclicDifference_pair_eq_iff x).mp (hs ▸ hi))
      ⟨x ∘ capRetainPort, ⟨fun _ => x 2, he.symm ▸ hx⟩,
        by rw [← hd, ← hs, ← cyclicDifference_capPort _ (fun _ => x 2), he]⟩⟩

/-- The retained difference map is the standard increasing embedding omitting `i`. -/
theorem differencePort_eq_succAbove {n : ℕ} (i : Fin (n + 2)) :
    differencePort i = i.succAbove := rfl

/-- Deleting an edge other than 0 leaves the distinguished difference at 0. -/
@[simp] theorem differencePort_zero {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) :
    differencePort i 0 = 0 :=
  Fin.succAbove_of_castSucc_lt i 0 (Fin.pos_iff_ne_zero.mpr hi)

/-- A pair containing difference 0 has exactly the same pair as its zero-conditioned lift. -/
theorem eq_pair_of_zero_restriction {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0)
    (j : Fin (n + 1)) (s : Fin (n + 2) → Bool) (hs : s i = false)
    (hd : s ∘ differencePort i = flipOn {0, j} (fun _ => false)) :
    s = flipOn {0, differencePort i j} (fun _ => false) :=
  funext fun k => i.succAboveCases (by simp [hs, flipOn, differencePort, hi, Fin.ne_succAbove])
    (fun l => by
      grind [flipOn, differencePort, differencePort_zero i hi, Fin.succAbove_right_injective,
        congrFun hd l]) k

/-- The cap's retained differences are distinct. -/
theorem capDifferencePort_injective {n : ℕ} :
    Function.Injective (@capDifferencePort n) := by
  fin_index [capDifferencePort]

/-- The cap preserves the distinguished zero coordinate and sends no other coordinate to it. -/
@[simp] theorem capDifferencePort_eq_zero_iff {n : ℕ} (j : Fin (n + 2)) :
    capDifferencePort j = 0 ↔ j = 0 :=
  (capDifferencePort_injective (n := n)).eq_iff' rfl

/-- Every nonzero retained difference lies after the two differences hidden by the cap. -/
theorem three_le_val_capDifferencePort {n : ℕ} {j : Fin (n + 2)} (hj : j ≠ 0) :
    3 ≤ (capDifferencePort j).val := by
  fin_index [capDifferencePort]

/-- The first hidden difference is not in the cap's retained coordinates. -/
@[simp] theorem capDifferencePort_ne_one {n : ℕ} (j : Fin (n + 2)) :
    capDifferencePort j ≠ 1 := by
  fin_index [capDifferencePort]

/-- The second hidden difference is not in the cap's retained coordinates. -/
@[simp] theorem capDifferencePort_ne_two {n : ℕ} (j : Fin (n + 2)) :
    capDifferencePort j ≠ 2 := by
  grind [capDifferencePort]

/-- Exactly differences 1 and 2 are hidden by the cap. -/
theorem exists_capDifferencePort {n : ℕ} (k : Fin (n + 4))
    (h1 : k ≠ 1) (h2 : k ≠ 2) : ∃ j, capDifferencePort j = k :=
  ⟨if k.val = 0 then 0 else ⟨k.val - 2, by omega⟩, by grind [capDifferencePort]⟩

/-- A pair after the cap lifts to exactly the old pair or the old quartet. -/
theorem eq_pair_or_quartet_of_cap {n : ℕ} (j : Fin (n + 2)) (hj : j ≠ 0)
    (s : Fin (n + 4) → Bool) (hs : s 1 = s 2)
    (hd : s ∘ capDifferencePort = flipOn {0, j} (fun _ => false)) :
    s = flipOn {0, capDifferencePort j} (fun _ => false) ∨
      s = flipOn {0, 1, 2, capDifferencePort j} (fun _ => false) := by
  have := hj
  have he {k} (h1 : k ≠ 1) (h2 : k ≠ 2) :
      s k = flipOn {0, capDifferencePort j} (fun _ => false) k :=
    let ⟨l, hl⟩ := exists_capDifferencePort k h1 h2
    by simpa [← hl, flipOn, capDifferencePort_injective.eq_iff] using congrFun hd l
  cases hb : s 1
  · exact Or.inl <| funext fun k => by
      grind [flipOn, capDifferencePort_ne_one j, capDifferencePort_ne_two j]
  · exact Or.inr <| funext fun k => by grind [flipOn]

/-- Cyclic translation commutes with cyclic differences; orientation is preserved. -/
theorem cyclicDifference_comp_finCycle {n : ℕ} (e : Fin n) (x : Fin n → Bool) :
    cyclicDifference (x ∘ finCycle e) = cyclicDifference x ∘ finCycle e := by
  have := e.neZero
  exact funext fun _ => by simp [cyclicDifference, finCycle_apply, finRotate_apply, add_right_comm]

/-- Cyclic translation by the inverse shift also commutes with cyclic differences. -/
theorem cyclicDifference_comp_finCycle_symm {n : ℕ} (e : Fin n) (x : Fin n → Bool) :
    cyclicDifference (x ∘ (finCycle e).symm) =
      cyclicDifference x ∘ (finCycle e).symm := by
  have := e.neZero
  exact funext fun _ => by
    simp [cyclicDifference, finCycle_symm_apply, finRotate_apply, add_sub_right_comm]

end Cslib.BitString

namespace Cslib.BitString

/-- The prescribed adjacent quotient merges exactly the selected cyclic pair. -/
theorem zeroPort_kernel {n : ℕ} (i a b : Fin (n + 2)) :
    zeroPort i a = zeroPort i b ↔
      Function.update id (finRotate (n + 2) i) i a =
        Function.update id (finRotate (n + 2) i) i b := by
  rw [Cslib.ForMathlib.Function.update_id_apply_eq_iff]
  grind [retainPort_zeroPort i a, retainPort_zeroPort i b, zeroPort_next i]

end Cslib.BitString
