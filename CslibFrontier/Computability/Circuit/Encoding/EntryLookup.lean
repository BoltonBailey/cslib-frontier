/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Looking up individual entries of composite circuit codes

A local query can select the relevant component and rename just the wires of the
requested gate or output. The results apply to raw code lists over any operation
alphabet, including out-of-range queries and replications of empty lists.

## Main results

* `getElem?_compCode_fst` and `getElem?_compCode_snd` describe sequential composition.
  The wire map in either formula can use a partial output lookup by
  `compCodeWire_eq_of_lookup`.
* `getElem?_appendCode_fst` and `getElem?_appendCode_snd` describe shared-input append.
* `getElem?_replicateCode_fst` and `getElem?_replicateCode_snd` recover the copy number
  and local offset of a gate or output in disjoint-input replication.
* `appendCode_output_iff` recovers the child and its output index from a successful lookup.
* `shiftCodeWire_eq_iff` and `shiftCodeWire_parallelRight_eq_iff` invert the offsets in
  shared-input append and parallel composition; `shiftCodeWire_eq_iff_of_lt` and
  `shiftCodeWire_eq_iff_of_le` specialize the first to input wires and to wires past the gap,
  and `not_mem_map_shiftCodeWire` says that no shifted wire lies in the gap.
* `compCodeWire_eq_iff_of_lt` and `compCodeWire_eq_iff_of_le` separate substituted outputs
  from translated gate indices.
* `replicateWire_eq_iff` recovers the copy and local wire even if one region has width zero.
-/

public section

namespace Cslib.Circuits.Circuit

variable {Op : Type*}

/-- Read the inner outputs through any lookup correct on the actual output positions. -/
theorem compCodeWire_eq_of_lookup (n : ℕ) (c : List (Op × List ℕ) × List ℕ)
    (out : ℕ → Option ℕ) (hout : ∀ w < c.2.length, out w = c.2[w]?) (w : ℕ) :
    compCodeWire n c w =
      if w < c.2.length then (out w).getD 0 else n + c.1.length + (w - c.2.length) := by
  unfold compCodeWire
  split_ifs with h
  · rw [hout w h, List.getD_eq_getElem?_getD]
  · rfl

/-- The inner gates come first. Outer gates read through the inner output list. -/
theorem getElem?_compCode_fst (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) (g : ℕ) :
    (compCode n d c).1[g]? =
      if g < c.1.length then c.1[g]?
      else (d.1[g - c.1.length]?).map (Prod.map _root_.id (List.map (compCodeWire n c))) := by
  rw [compCode, List.getElem?_append, List.getElem?_map]
  rfl

/-- Each output comes from the outer code and is renamed through the inner code. -/
theorem getElem?_compCode_snd (n : ℕ) (d c : List (Op × List ℕ) × List ℕ) (o : ℕ) :
    (compCode n d c).2[o]? = (d.2[o]?).map (compCodeWire n c) := by
  simp [compCode]

/-- In an append, only gates in the second code have their wires shifted. -/
theorem getElem?_appendCode_fst (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) (g : ℕ) :
    (appendCode n c d).1[g]? =
      if g < c.1.length then c.1[g]?
      else (d.1[g - c.1.length]?).map
        (Prod.map _root_.id (List.map (shiftCodeWire n c.1.length))) := by
  rw [appendCode, List.getElem?_append, List.getElem?_map]
  rfl

/-- An output in the second block sees the same shift as that block's gates. -/
theorem getElem?_appendCode_snd (n : ℕ) (c d : List (Op × List ℕ) × List ℕ) (o : ℕ) :
    (appendCode n c d).2[o]? = if o < c.2.length then c.2[o]?
      else (d.2[o - c.2.length]?).map (shiftCodeWire n c.1.length) := by
  rw [appendCode, List.getElem?_append, List.getElem?_map]

/-- For disjoint copies, divide the gate position by the gate count of one copy. -/
theorem getElem?_replicateCode_fst (n k : ℕ) (c : List (Op × List ℕ) × List ℕ) (g : ℕ) :
    (replicateCode n k c).1[g]? =
      if 0 < c.1.length ∧ g / c.1.length < k then
        (c.1[g % c.1.length]?).map
          (Prod.map _root_.id (List.map (replicateWire n c.1.length k (g / c.1.length))))
      else none :=
  ForMathlib.List.getElem?_flatMap_range_map c.1
    (fun t => Prod.map _root_.id (List.map (replicateWire n c.1.length k t))) k g

/-- For disjoint copies, divide the output position by the output count of one copy. -/
theorem getElem?_replicateCode_snd (n k : ℕ) (c : List (Op × List ℕ) × List ℕ) (o : ℕ) :
    (replicateCode n k c).2[o]? =
      if 0 < c.2.length ∧ o / c.2.length < k then
        (c.2[o % c.2.length]?).map (replicateWire n c.1.length k (o / c.2.length))
      else none :=
  ForMathlib.List.getElem?_flatMap_range_map c.2 (replicateWire n c.1.length k) k o

/-! ### Inverting wire references -/

/-- An offset leaves input indices fixed and introduces a gap before the first gate. -/
theorem shiftCodeWire_eq_iff {n off u w : ℕ} :
    shiftCodeWire n off u = w ↔
      (w < n ∧ u = w) ∨ (n + off ≤ w ∧ n ≤ u ∧ u = w - off) := by
  unfold shiftCodeWire
  split_ifs with hu <;> omega

/-- An input wire is the shift of itself only. -/
theorem shiftCodeWire_eq_iff_of_lt {n off u w : ℕ} (hw : w < n) :
    shiftCodeWire n off u = w ↔ u = w := by
  rw [shiftCodeWire_eq_iff]
  omega

/-- A wire past the gap is the shift of the wire `off` below it only. -/
theorem shiftCodeWire_eq_iff_of_le {n off u w : ℕ} (hw : n + off ≤ w) :
    shiftCodeWire n off u = w ↔ u = w - off := by
  rw [shiftCodeWire_eq_iff]
  omega

/-- A wire in the gap left by the shift is not a shifted wire. -/
theorem not_mem_map_shiftCodeWire {l : List ℕ} {n off w : ℕ} (hlo : n ≤ w) (hhi : w < n + off) :
    w ∉ l.map (shiftCodeWire n off) := by
  simp [List.mem_map, shiftCodeWire_eq_iff, Nat.not_lt.mpr hlo, Nat.not_le.mpr hhi]

/-- A shifted output is either an unchanged input or a translated gate wire. -/
theorem map_shiftCodeWire_eq_some {n off w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire n off) = some w ↔
      (w < n ∧ o = some w) ∨ (n + off ≤ w ∧ o = some (w - off)) := by
  cases o with
  | none => simp
  | some v => simp only [Option.map_some, Option.some.injEq, shiftCodeWire_eq_iff]; omega

/-- Split the preimage of an output wire of an append into the two local preimages. -/
theorem appendCode_output_iff {n i w : ℕ} {l r : List (Op × List ℕ) × List ℕ} :
    (i < (appendCode n l r).2.length ∧ (appendCode n l r).2[i]? = some w) ↔
      (i < l.2.length ∧ l.2[i]? = some w) ∨
        ∃ j, (j < r.2.length ∧ (r.2[j]?).map (shiftCodeWire n l.1.length) = some w) ∧
          l.2.length + j = i := by
  rw [length_appendCode_outputs, getElem?_appendCode_snd]
  split
  · next hi =>
    constructor
    · exact fun h => Or.inl ⟨hi, h.2⟩
    · rintro (⟨_, h⟩ | ⟨_, _, he⟩)
      · exact ⟨by omega, h⟩
      · omega
  · next hi =>
    constructor
    · exact fun h => Or.inr ⟨i - l.2.length, ⟨by omega, h.2⟩, by omega⟩
    · rintro (⟨h, _⟩ | ⟨j, ⟨hj, he⟩, rfl⟩)
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact ⟨by omega, he⟩

/-- A wire below the gate boundary must be one of the substituted outputs. -/
theorem compCodeWire_eq_iff_of_lt {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hw : w < n + c.1.length) :
    compCodeWire n c i = w ↔ i < c.2.length ∧ c.2[i]? = some w := by
  unfold compCodeWire
  split
  · next hi => simp [hi, List.getD_eq_getElem?_getD]
  · omega

/-- A wire above all substituted outputs comes from the translated gate range. -/
theorem compCodeWire_eq_iff_of_le {n i w : ℕ} {c : List (Op × List ℕ) × List ℕ}
    (hb : ∀ u ∈ c.2, u < n + c.1.length) (hw : n + c.1.length ≤ w) :
    compCodeWire n c i = w ↔ i = c.2.length + (w - (n + c.1.length)) := by
  unfold compCodeWire
  split
  · next hi =>
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    have := hb _ (List.getElem_mem hi)
    omega
  · omega

/-- Invert the two offsets of the right branch, separating input and gate indices. -/
theorem shiftCodeWire_parallelRight_eq_iff {n p sa u w : ℕ} :
    shiftCodeWire (n + p) sa (shiftCodeWire 0 n u) = w ↔
      (n ≤ w ∧ w < n + p ∧ u = w - n) ∨ (n + p + sa ≤ w ∧ p ≤ u ∧ u = w - (n + sa)) := by
  unfold shiftCodeWire
  split_ifs <;> omega

/-- Invert a successful optional lookup into the shifted right branch. -/
theorem map_shiftCodeWire_parallelRight_eq_some {n p sa w : ℕ} {o : Option ℕ} :
    o.map (shiftCodeWire (n + p) sa ∘ shiftCodeWire 0 n) = some w ↔
      (n ≤ w ∧ w < n + p ∧ o = some (w - n)) ∨
      (n + p + sa ≤ w ∧ o = some (w - (n + sa))) := by
  cases o with
  | none => simp
  | some v =>
    simp only [Option.map_some, Option.some.injEq, Function.comp_apply,
      shiftCodeWire_parallelRight_eq_iff]
    omega

/-- Recover the copy number and local index in either nonempty range. -/
theorem replicateWire_eq_iff {n sc k q u w : ℕ} (hq : q < k) (hu : u < n + sc) :
    replicateWire n sc k q u = w ↔
      (w < k * n ∧ 0 < n ∧ q = w / n ∧ u = w % n) ∨
      (k * n ≤ w ∧ 0 < sc ∧ q = (w - k * n) / sc ∧ u = n + (w - k * n) % sc) := by
  constructor
  · rintro rfl
    unfold replicateWire
    split_ifs with h
    · have bit := Nat.zero_lt_of_lt h
      refine Or.inl ⟨?_, bit, ?_⟩
      · rw [Nat.mul_comm q]
        exact Nat.mul_add_lt_mul_of_lt_of_lt hq h
      · rw [eq_comm (a := q), eq_comm (a := u), Nat.div_mod_unique bit]
        exact ⟨by ac_rfl, h⟩
    · have slot : u - n < sc := by omega
      rw [Nat.add_assoc]
      refine Or.inr ⟨Nat.le_add_right _ _, Nat.zero_lt_of_lt slot, ?_⟩
      rw [Nat.add_sub_cancel_left]
      have parts : (q * sc + (u - n)) / sc = q ∧ (q * sc + (u - n)) % sc = u - n :=
        (Nat.div_mod_unique (Nat.zero_lt_of_lt slot)).mpr ⟨by ac_rfl, slot⟩
      rw [parts.1, parts.2, Nat.add_sub_of_le (le_of_not_gt h)]
      exact ⟨rfl, rfl⟩
  · rintro (⟨_, hn, rfl, rfl⟩ | ⟨hw, _, rfl, rfl⟩)
    · rw [replicateWire, ite_eq_left (Nat.mod_lt _ hn), Nat.div_add_mod']
    · rw [replicateWire, ite_eq_right (Nat.not_lt_of_le (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, Nat.add_assoc, Nat.div_add_mod', Nat.add_sub_of_le hw]

/-- An output of a replicated code belongs to one copy, with its wire relocated by
`replicateWire`. This also covers an empty output list or zero copies. -/
theorem replicateCode_output_iff {n k w o : ℕ} {c : List (Op × List ℕ) × List ℕ} :
    (o < (replicateCode n k c).2.length ∧ (replicateCode n k c).2[o]? = some w) ↔
      ∃ q < k, ∃ r, (r < c.2.length ∧
        c.2[r]?.map (replicateWire n c.1.length k q) = some w) ∧ q * c.2.length + r = o := by
  rw [length_replicateCode_outputs, getElem?_replicateCode_snd]
  constructor
  · rintro ⟨_, he⟩
    split at he
    · next h => exact ⟨_, h.2, _, ⟨Nat.mod_lt _ h.1, he⟩, Nat.div_add_mod' _ _⟩
    · contradiction
  · rintro ⟨q, hq, r, ⟨hr, he⟩, rfl⟩
    have hpos := Nat.zero_lt_of_lt hr
    obtain ⟨hd, hm⟩ := (Nat.div_mod_unique (a := q * c.2.length + r)
      (d := q) hpos).mpr ⟨by ac_rfl, hr⟩
    refine ⟨(Nat.div_lt_iff_lt_mul hpos).1 (by rw [hd]; exact hq), ?_⟩
    rw [hd, ite_eq_left ⟨hpos, hq⟩, hm, he]

end Cslib.Circuits.Circuit
