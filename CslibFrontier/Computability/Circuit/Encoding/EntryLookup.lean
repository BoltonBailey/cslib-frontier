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

end Cslib.Circuits.Circuit
