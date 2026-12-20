/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Three-Partition

Strong and binary NP-completeness of *3-Partition* (`ThreePartition`)
[Garey and Johnson][GareyJohnson1975]; [Garey and Johnson, Section 4.2 and Appendix A3.1,
Problem SP15][GareyJohnson1979].

An instance of `ThreePartition` consists of item sizes `numbers`, group count `numGroups`, and
target sum `target`, satisfying `0 < numGroups`, `numbers.length = 3 * numGroups`,
`numbers.sum = numGroups * target`, and `target < 4 * s ∧ 2 * s < target` for all `s ∈ numbers`
(`ThreePartitionInstance.Valid`). It is a yes-instance when the items partition into `numGroups`
groups each summing to `target`, which automatically forces every group to have cardinality `3`
(`fiber_card_eq_three`).

We prove strong NP-completeness under unary encoding `encThreePartitionUnary`
(`ThreePartition_npComplete_unary`) and deduce standard NP-completeness under binary encoding
`encThreePartition` (`ThreePartition_npComplete`). Whereas Garey and Johnson factor the hardness
proof through 4-Partition, we reduce `ThreeDM` (`encThreeDM`) directly to `ThreePartition` in a
single step via a carry-free four-level positional encoding with `3 * k` groups, `9 * k` items, and
polynomially bounded item magnitudes `O(q * k)` (where `q = inst.size` and
`k = inst.triples.length`), handling degenerate and uncovered instances with fixed yes/no gadgets.

## Main definitions

* `Cslib.Complexity.ThreePartitionInstance`, `Cslib.Complexity.encThreePartitionUnary`,
  `Cslib.Complexity.encThreePartition`: instances with unary and binary encodings.
* `Cslib.Complexity.ThreePartitionInstance.Valid`, `Cslib.Complexity.IsThreePartition`,
  `Cslib.Complexity.ThreePartition`: validity, partition predicate, and decision problem.
* `Cslib.Complexity.ThreePartition.toThreePartition`: unary polynomial-time reduction from
  `ThreeDM`.

## Main results

* `Cslib.Complexity.fiber_card_eq_three`: every group in a valid 3-partition has size `3`.
* `Cslib.Complexity.ThreePartition_mem_NP`, `Cslib.Complexity.ThreePartition_mem_NP_unary`:
  membership in `NP` under binary and unary encodings.
* `Cslib.Complexity.ThreePartition.computableInPolyTime_toThreePartition_unary`,
  `Cslib.Complexity.ThreePartition.toThreePartition_mem_iff`: polynomial-time computability and
  correctness of the reduction.
* `Cslib.Complexity.polyTimeReducible_ThreeDM_ThreePartition_unary`,
  `Cslib.Complexity.ThreePartition_npHard_unary`,
  `Cslib.Complexity.ThreePartition_npComplete_unary`: strong NP-completeness.
* `Cslib.Complexity.ThreePartition_npHard`, `Cslib.Complexity.ThreePartition_npComplete`:
  binary NP-completeness.

## References

* [M. R. Garey and D. S. Johnson, *Complexity Results for Multiprocessor Scheduling under Resource
  Constraints*][GareyJohnson1975]
* [M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*][GareyJohnson1979]
-/

public section

namespace Cslib.Complexity

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of 3-Partition: a list of item sizes `numbers`, a number of groups `numGroups`,
and a common group target sum `target`. -/
@[ext]
structure ThreePartitionInstance where
  /-- The list of item sizes. -/
  numbers : List ℕ
  /-- The number of groups into which the items are partitioned. -/
  numGroups : ℕ
  /-- The target sum for each group. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Unary encoding of a `ThreePartitionInstance` (every number, `numGroups`, and `target` in
unary), used for strong NP-completeness. -/
enc_structure encThreePartitionUnary : ThreePartitionInstance where
  numbers : (encList encUnary),
  numGroups : encUnary,
  target : encUnary

/-- Binary encoding of a `ThreePartitionInstance` (every number, `numGroups`, and `target` in
binary). -/
enc_structure encThreePartition : ThreePartitionInstance where
  numbers : (encList encNat),
  numGroups : encNat,
  target : encNat

/-- Standard validity conditions for a 3-Partition instance: positive group count,
`3 * numGroups` items, total sum `numGroups * target`, and every item strictly between
`target / 4` and `target / 2`. -/
structure ThreePartitionInstance.Valid (inst : ThreePartitionInstance) : Prop where
  /-- There is at least one group. -/
  numGroups_pos : 0 < inst.numGroups
  /-- There are `3 * numGroups` items. -/
  length_eq : inst.numbers.length = 3 * inst.numGroups
  /-- The items sum to `numGroups * target`. -/
  sum_eq : inst.numbers.sum = inst.numGroups * inst.target
  /-- Every item lies strictly between `target / 4` and `target / 2`. -/
  bounds : ∀ s ∈ inst.numbers, inst.target < 4 * s ∧ 2 * s < inst.target

/-- An assignment `assign : Fin inst.numbers.length → Fin inst.numGroups` is a valid 3-partition
if each group sums to `inst.target`. -/
@[expose] def IsThreePartition (inst : ThreePartitionInstance)
    (assign : Fin inst.numbers.length → Fin inst.numGroups) : Prop :=
  ∀ j : Fin inst.numGroups,
    (Finset.univ.filter fun i => assign i = j).sum (fun i => inst.numbers[i]) = inst.target

private theorem card_eq_three_of_sum_bounds {α : Type*} {F : Finset α} {f : α → ℕ} {T : ℕ}
    (hT : 0 < T) (hsum : ∑ x ∈ F, f x = T) (hb : ∀ x ∈ F, T < 4 * f x ∧ 2 * f x < T) :
    F.card = 3 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp at hsum; omega
  · have h1 := Finset.sum_lt_sum_of_nonempty hne fun x hx => (hb x hx).2
    have h2 := Finset.sum_lt_sum_of_nonempty hne fun x hx => (hb x hx).1
    simp only [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at h1 h2
    nlinarith

/-- In any valid 3-Partition instance, the strict bounds `target < 4 * s` and `2 * s < target`
force every group in a valid assignment to have cardinality exactly `3`. -/
theorem fiber_card_eq_three {inst : ThreePartitionInstance}
    (hvalid : ThreePartitionInstance.Valid inst)
    {assign : Fin inst.numbers.length → Fin inst.numGroups}
    (hpart : IsThreePartition inst assign) (j : Fin inst.numGroups) :
    (Finset.univ.filter fun i => assign i = j).card = 3 := by
  obtain ⟨hpos, hlen, -, hbounds⟩ := hvalid
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_length_pos (by omega : 0 < inst.numbers.length)
  exact card_eq_three_of_sum_bounds (by have := (hbounds s₀ hs₀).2; omega) (hpart j)
    fun i _ => hbounds _ (List.getElem_mem i.isLt)

/-- **3-Partition**: valid instances having a partition into `numGroups` groups each summing to
`target`. -/
@[expose] def ThreePartition : Set ThreePartitionInstance :=
  {inst | ThreePartitionInstance.Valid inst ∧ ∃ assign, IsThreePartition inst assign}

namespace ThreePartition

/-! ### Membership in NP (binary and unary) -/

private def check (x : ThreePartitionInstance × List ℕ) : Bool :=
  decide (0 < x.1.numGroups) &&
  decide (x.1.numbers.length = 3 * x.1.numGroups) &&
  decide (x.1.numbers.sum = x.1.numGroups * x.1.target) &&
  (x.1.numbers.all fun s => decide (x.1.target < 4 * s) && decide (2 * s < x.1.target)) &&
  decide (x.2.length = x.1.numbers.length) &&
  (x.2.all fun j => decide (j < x.1.numGroups)) &&
  ((List.range (x.1.numbers.length / 3)).all fun j =>
    decide ((((List.range x.1.numbers.length).filter fun i => x.2.getD i 0 == j).map
      fun i => x.1.numbers.getD i 0).sum = x.1.target))

private theorem sum_filter_range_eq_finset_sum {n m : ℕ} (nums g : List ℕ)
    (hnums : nums.length = n) (j : Fin m) :
    (((List.range n).filter fun i => g.getD i 0 == j.val).map fun i => nums.getD i 0).sum =
      (Finset.univ.filter fun i : Fin n => g.getD i.val 0 = j.val).sum
        fun i => nums[i.val]'(by omega) := by
  classical
  rw [← List.sum_toFinset _ (List.nodup_range.filter _)]
  have hmem (i : ℕ) :
      i ∈ ((List.range n).filter fun i => g.getD i 0 == j.val).toFinset ↔
        i < n ∧ g.getD i 0 = j.val := by
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
  refine Finset.sum_bij (fun i hi => ⟨i, ((hmem i).mp hi).1⟩)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hmem i).mp hi).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i hi => ⟨i.val, (hmem i.val).mpr ⟨i.isLt, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
    fun i hi => List.getD_eq_getElem nums 0 (hnums.symm ▸ ((hmem i).mp hi).1)

private theorem check_iff (inst : ThreePartitionInstance) (g : List ℕ) :
    check (inst, g) = true ↔
      ThreePartitionInstance.Valid inst ∧ g.length = inst.numbers.length ∧
      (∀ j ∈ g, j < inst.numGroups) ∧
      ∀ j : Fin inst.numGroups,
        (Finset.univ.filter fun i : Fin inst.numbers.length =>
          g.getD i.val 0 = j.val).sum (fun i => inst.numbers[i]) = inst.target := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    and_assoc]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
      ⟨⟨h1, h2, h3, h4⟩, h5, h6, fun j => by
        have h := h7 j.val (by omega)
        rwa [sum_filter_range_eq_finset_sum inst.numbers g rfl j] at h⟩,
    fun ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, fun j hj =>
        (sum_filter_range_eq_finset_sum inst.numbers g rfl ⟨j, by omega⟩).trans
          (h7 ⟨j, by omega⟩)⟩⟩

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encThreePartition (encList encUnary)) encBool := by
  polytime [check]

private theorem computableInPolyTime_id_unary_to_binary :
    ComputableInPolyTime (fun x : ThreePartitionInstance => x)
      encThreePartitionUnary encThreePartition := by
  have h1 : ComputableInPolyTime (fun x : ThreePartitionInstance => x.numbers)
      encThreePartitionUnary (encList encNat) := by
    simpa only [Function.comp_def, List.map_id'] using
      (ComputableInPolyTime.map unary_to_binary).comp
        (encThreePartitionUnary_numbers_polyTime id')
  exact encThreePartition_mk_polyTime h1 (by polytime) (by polytime)

/-! ### Strong NP-hardness reduction from `ThreeDM` -/

private def coordProj : Fin 3 → ThreeDMTriple → ℕ
  | ⟨0, _⟩, t => t.w
  | ⟨1, _⟩, t => t.x
  | ⟨2, _⟩, t => t.y

private def coordCount (triples : List ThreeDMTriple) (c : Fin 3) (v : ℕ) : ℕ :=
  triples.countP fun t => coordProj c t == v

private def rReal (c : Fin 3) : ℕ := if c.val = 2 then 0 else 2

private def rDummy (c : Fin 3) : ℕ := if c.val = 2 then 2 else 1

private def gadgetBase1 : ℕ := 16

private def gadgetBase2 (q : ℕ) : ℕ := 96 * q

private def gadgetBase3 (q k : ℕ) : ℕ := 288 * q * k

private def gadgetTarget (q k : ℕ) : ℕ :=
  315 * gadgetBase3 q k + (k - 1) * gadgetBase2 q + (3 * q - 1) * gadgetBase1 + 10

private def coreNumbers (q k : ℕ) (triples : List ThreeDMTriple) : List ℕ :=
  (List.range k).flatMap fun i =>
    let t := triples.getD i ⟨0, 0, 0⟩
    [100 * gadgetBase3 q k + i * gadgetBase2 q + (3 * q - 1 - t.w) * gadgetBase1 + 8,
     100 * gadgetBase3 q k + i * gadgetBase2 q + (3 * q - 1 - (q + t.x)) * gadgetBase1 + 7,
     100 * gadgetBase3 q k + i * gadgetBase2 q + (3 * q - 1 - (2 * q + t.y)) * gadgetBase1 + 8]

private def linkNumbers (q k : ℕ) : List ℕ :=
  (List.range k).flatMap fun i =>
    [104 * gadgetBase3 q k + (k - 1 - i) * gadgetBase2 q,
     104 * gadgetBase3 q k + (k - 1 - i) * gadgetBase2 q + 1,
     104 * gadgetBase3 q k + (k - 1 - i) * gadgetBase2 q + 2]

private def vertexNumbers (q k : ℕ) (triples : List ThreeDMTriple) (c : Fin 3) : List ℕ :=
  (List.range q).flatMap fun v =>
    (111 * gadgetBase3 q k + (c.val * q + v) * gadgetBase1 + rReal c) ::
      List.replicate (coordCount triples c v - 1)
        (111 * gadgetBase3 q k + (c.val * q + v) * gadgetBase1 + rDummy c)

private def gadgetNumbers (inst : ThreeDMInstance) : List ℕ :=
  let q := inst.size
  let k := inst.triples.length
  coreNumbers q k inst.triples ++ linkNumbers q k ++
    vertexNumbers q k inst.triples 0 ++ vertexNumbers q k inst.triples 1 ++
    vertexNumbers q k inst.triples 2

private def validThreeDMCheck (inst : ThreeDMInstance) : Bool :=
  decide (0 < inst.size) && decide (0 < inst.triples.length) &&
  (inst.triples.all fun t =>
    decide (t.w < inst.size) && decide (t.x < inst.size) && decide (t.y < inst.size)) &&
  ((List.range inst.size).all fun u =>
    decide (0 < coordCount inst.triples 0 u) &&
    decide (0 < coordCount inst.triples 1 u) &&
    decide (0 < coordCount inst.triples 2 u))

private def yesInstance : ThreePartitionInstance := ⟨[2, 2, 2], 1, 6⟩

private def noInstance : ThreePartitionInstance := ⟨[5, 5, 5, 5, 6, 8], 2, 17⟩

/-- Unary polynomial-time reduction from `ThreeDM` to `ThreePartition`. -/
def toThreePartition (inst : ThreeDMInstance) : ThreePartitionInstance :=
  if inst.size == 0 && inst.triples.isEmpty then yesInstance
  else if validThreeDMCheck inst then
    ⟨gadgetNumbers inst, 3 * inst.triples.length, gadgetTarget inst.size inst.triples.length⟩
  else noInstance

/-! ### Polynomial-time computability of the unary reduction -/

@[local fun_prop]
private theorem computableInPolyTime_coordProj {β : Type} {encIn : β ↪ List Bool}
    {ft : β → ThreeDMTriple} (ht : ComputableInPolyTime ft encIn encThreeDMTriple) (c : Fin 3) :
    ComputableInPolyTime (fun b => coordProj c (ft b)) encIn encUnary := by
  rcases c with ⟨_ | _ | _ | _, hc⟩
  · exact encThreeDMTriple_w_polyTime ht
  · exact encThreeDMTriple_x_polyTime ht
  · exact encThreeDMTriple_y_polyTime ht
  · omega

@[local fun_prop]
private theorem computableInPolyTime_coordCount {β : Type} {encIn : β ↪ List Bool}
    {ftr : β → List ThreeDMTriple} {fv : β → ℕ}
    (htr : ComputableInPolyTime ftr encIn (encList encThreeDMTriple))
    (hv : ComputableInPolyTime fv encIn encUnary) (c : Fin 3) :
    ComputableInPolyTime (fun b => coordCount (ftr b) c (fv b)) encIn encUnary := by
  polytime [coordCount]

@[local fun_prop]
private theorem computableInPolyTime_coreNumbers :
    ComputableInPolyTime (fun inst : ThreeDMInstance =>
      coreNumbers inst.size inst.triples.length inst.triples) encThreeDM (encList encUnary) := by
  polytime [coreNumbers, gadgetBase1, gadgetBase2, gadgetBase3]

@[local fun_prop]
private theorem computableInPolyTime_linkNumbers :
    ComputableInPolyTime (fun inst : ThreeDMInstance =>
      linkNumbers inst.size inst.triples.length) encThreeDM (encList encUnary) := by
  polytime [linkNumbers, gadgetBase2, gadgetBase3]

@[local fun_prop]
private theorem computableInPolyTime_vertexNumbers (c : Fin 3) :
    ComputableInPolyTime (fun inst : ThreeDMInstance =>
      vertexNumbers inst.size inst.triples.length inst.triples c)
      encThreeDM (encList encUnary) := by
  polytime [vertexNumbers, gadgetBase1, gadgetBase3]

@[local fun_prop]
private theorem computableInPolyTime_validThreeDMCheck :
    ComputableInPolyTime validThreeDMCheck encThreeDM encBool := by
  polytime [validThreeDMCheck]

/-- The reduction `toThreePartition` is computable in polynomial time under unary encodings. -/
@[fun_prop]
theorem computableInPolyTime_toThreePartition_unary :
    ComputableInPolyTime toThreePartition encThreeDM encThreePartitionUnary := by
  have hc := computableInPolyTime_coreNumbers
  have hl := computableInPolyTime_linkNumbers
  have hv0 := computableInPolyTime_vertexNumbers 0
  have hv1 := computableInPolyTime_vertexNumbers 1
  have hv2 := computableInPolyTime_vertexNumbers 2
  polytime [toThreePartition, gadgetNumbers, gadgetTarget, gadgetBase1, gadgetBase2, gadgetBase3]

/-! ### Tagged items, unified coordinates, and zero-carry digit extraction -/

private inductive Item
  | core (i : ℕ) (coord : Fin 3) (u : ℕ)
  | link (i : ℕ) (r : Fin 3)
  | vertex (u : ℕ) (isReal : Bool) (copy : ℕ)
  deriving DecidableEq

private def itemVal (q k : ℕ) : Item → ℕ
  | .core i c u =>
    100 * gadgetBase3 q k + i * gadgetBase2 q + (3 * q - 1 - u) * gadgetBase1 +
      (if c = 1 then 7 else 8)
  | .link i r => 104 * gadgetBase3 q k + (k - 1 - i) * gadgetBase2 q + r.val
  | .vertex u isReal _ =>
    111 * gadgetBase3 q k + u * gadgetBase1 +
      (if u < 2 * q then (if isReal then 2 else 1) else (if isReal then 0 else 2))

private def itemType : Item → ℕ
  | .core _ _ _ => 100
  | .link _ _ => 104
  | .vertex _ _ _ => 111

private def itemRem3 (q k : ℕ) : Item → ℕ
  | .core i c u => i * gadgetBase2 q + (3 * q - 1 - u) * gadgetBase1 + (if c = 1 then 7 else 8)
  | .link i r => (k - 1 - i) * gadgetBase2 q + r.val
  | .vertex u isReal _ =>
    u * gadgetBase1 +
      (if u < 2 * q then (if isReal then 2 else 1) else (if isReal then 0 else 2))

private def itemValid (q k : ℕ) : Item → Prop
  | .core i _ u => i < k ∧ u < 3 * q
  | .link i _ => i < k
  | .vertex u _ _ => u < 3 * q

private def coreItems (inst : ThreeDMInstance) : List Item :=
  (List.range inst.triples.length).flatMap fun i =>
    let t := inst.triples.getD i ⟨0, 0, 0⟩
    [Item.core i 0 t.w, Item.core i 1 (inst.size + t.x), Item.core i 2 (2 * inst.size + t.y)]

private def linkItems (k : ℕ) : List Item :=
  (List.range k).flatMap fun i => [Item.link i 0, Item.link i 1, Item.link i 2]

private def vertexBlockItems (inst : ThreeDMInstance) (c : Fin 3) : List Item :=
  (List.range inst.size).flatMap fun v =>
    Item.vertex (c.val * inst.size + v) true 0 ::
      (List.range (coordCount inst.triples c v - 1)).map
        (Item.vertex (c.val * inst.size + v) false)

private def itemList (inst : ThreeDMInstance) : List Item :=
  coreItems inst ++ linkItems inst.triples.length ++
    vertexBlockItems inst 0 ++ vertexBlockItems inst 1 ++ vertexBlockItems inst 2

private theorem div_lt_three {u q : ℕ} (_ : 0 < q) (hu : u < 3 * q) : u / q < 3 :=
  Nat.div_lt_of_lt_mul (by linarith)

private theorem div_block {q c v : ℕ} (_ : 0 < q) (hv : v < q) : (c * q + v) / q = c :=
  Nat.div_eq_of_lt_le (by nlinarith) (by nlinarith)

private theorem mod_block {q c v : ℕ} (_ : 0 < q) (hv : v < q) : (c * q + v) % q = v := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

private theorem map_vertexBlockItems (inst : ThreeDMInstance) (c : Fin 3) :
    (vertexBlockItems inst c).map (itemVal inst.size inst.triples.length) =
      vertexNumbers inst.size inst.triples.length inst.triples c := by
  rw [vertexBlockItems, vertexNumbers, List.map_flatMap]
  refine List.flatMap_congr fun v hv => ?_
  have hvlt : v < inst.size := List.mem_range.mp hv
  have hval (b : Bool) (cp : ℕ) :
      itemVal inst.size inst.triples.length (Item.vertex (c.val * inst.size + v) b cp) =
        111 * gadgetBase3 inst.size inst.triples.length +
          (c.val * inst.size + v) * gadgetBase1 + (if b then rReal c else rDummy c) := by
    rcases c with ⟨_ | _ | _ | _, hc⟩
    · simp [itemVal, rReal, rDummy, show v < 2 * inst.size by omega]
    · simp [itemVal, rReal, rDummy, show inst.size + v < 2 * inst.size by omega]
    · simp [itemVal, rReal, rDummy, show ¬(2 * inst.size + v < 2 * inst.size) by omega]
    · omega
  simp [hval, List.map_map, Function.comp_def, List.map_const']

private theorem gadgetNumbers_eq_map_itemList (inst : ThreeDMInstance) :
    gadgetNumbers inst = (itemList inst).map (itemVal inst.size inst.triples.length) := by
  have h1 : (coreItems inst).map (itemVal inst.size inst.triples.length) =
      coreNumbers inst.size inst.triples.length inst.triples :=
    (List.map_flatMap ..).trans (List.flatMap_congr fun _ _ => by simp [itemVal])
  have h2 : (linkItems inst.triples.length).map (itemVal inst.size inst.triples.length) =
      linkNumbers inst.size inst.triples.length :=
    (List.map_flatMap ..).trans (List.flatMap_congr fun _ _ => by simp [itemVal])
  simp only [gadgetNumbers, itemList, List.map_append, h1, h2, map_vertexBlockItems]

private theorem mem_vertexBlockItems {inst : ThreeDMInstance} {c : Fin 3} {a : Item} :
    a ∈ vertexBlockItems inst c ↔
      ∃ v < inst.size, a = Item.vertex (c.val * inst.size + v) true 0 ∨
        ∃ cp < coordCount inst.triples c v - 1,
          a = Item.vertex (c.val * inst.size + v) false cp := by
  simp only [vertexBlockItems, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    eq_comm]

private theorem nodup_vertexBlockItems (inst : ThreeDMInstance) (c : Fin 3) :
    (vertexBlockItems inst c).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun v _ =>
    List.nodup_cons.mpr ⟨by simp, List.nodup_range.map fun a b h => by simpa using h⟩, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun v₁ _ v₂ _ hv =>
    List.disjoint_left.mpr fun a ha₁ ha₂ => ?_
  simp only [List.mem_cons, List.mem_map, List.mem_range] at ha₁ ha₂
  rcases ha₁ with rfl | ⟨_, _, rfl⟩ <;> rcases ha₂ with h | ⟨_, _, h⟩ <;>
    simp only [Item.vertex.injEq] at h <;> omega

private theorem vertexBlockItems_disjoint {inst : ThreeDMInstance} {c₁ c₂ : Fin 3}
    (hc : c₁ ≠ c₂) {a b : Item} (ha : a ∈ vertexBlockItems inst c₁)
    (hb : b ∈ vertexBlockItems inst c₂) : a ≠ b := by
  rintro rfl
  obtain ⟨v₁, hv₁, h₁ | ⟨_, _, h₁⟩⟩ := mem_vertexBlockItems.mp ha <;>
    obtain ⟨v₂, hv₂, h₂ | ⟨_, _, h₂⟩⟩ := mem_vertexBlockItems.mp hb <;>
    exact hc (Fin.ext ((div_block (by omega) hv₁).symm.trans
      ((congrArg (· / inst.size) (Item.vertex.inj (h₁.symm.trans h₂)).1).trans
        (div_block (by omega) hv₂))))

private theorem nodup_itemList (inst : ThreeDMInstance) : (itemList inst).Nodup := by
  have hcores : (coreItems inst).Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => by simp,
    List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hij => by simp [Function.onFun, hij.symm]⟩
  have hlinks : (linkItems inst.triples.length).Nodup := List.nodup_flatMap.mpr ⟨fun _ _ => by simp,
    List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hij => by simp [Function.onFun, hij.symm]⟩
  have htC : ∀ a ∈ coreItems inst, itemType a = 100 := by
    simp only [coreItems, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨_, _, rfl | rfl | rfl⟩ <;> rfl
  have htL : ∀ a ∈ linkItems inst.triples.length, itemType a = 104 := by
    simp only [linkItems, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨_, _, rfl | rfl | rfl⟩ <;> rfl
  have htV : ∀ c, ∀ a ∈ vertexBlockItems inst c, itemType a = 111 := fun c _ ha => by
    obtain ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := mem_vertexBlockItems.mp ha <;> rfl
  have h01 := @vertexBlockItems_disjoint inst 0 1 (by decide)
  have h02 := @vertexBlockItems_disjoint inst 0 2 (by decide)
  have h12 := @vertexBlockItems_disjoint inst 1 2 (by decide)
  simp only [itemList, List.nodup_append, List.mem_append, hcores, hlinks,
    nodup_vertexBlockItems, true_and]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rintro a ha b hb rfl <;> grind

private theorem validThreeDMCheck_iff (inst : ThreeDMInstance) :
    validThreeDMCheck inst = true ↔
      0 < inst.size ∧ 0 < inst.triples.length ∧
      (∀ t ∈ inst.triples, t.w < inst.size ∧ t.x < inst.size ∧ t.y < inst.size) ∧
      ∀ c : Fin 3, ∀ u < inst.size, 0 < coordCount inst.triples c u := by
  simp only [validThreeDMCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, and_assoc]
  exact ⟨fun ⟨hq, hk, hb, hc⟩ => ⟨hq, hk, hb, fun c u hu => by
      rcases c with ⟨_ | _ | _ | _, _⟩
      exacts [(hc u hu).1, (hc u hu).2.1, (hc u hu).2.2, by omega]⟩,
    fun ⟨hq, hk, hb, hc⟩ => ⟨hq, hk, hb, fun u hu => ⟨hc 0 u hu, hc 1 u hu, hc 2 u hu⟩⟩⟩

private theorem itemValid_of_mem_itemList {inst : ThreeDMInstance}
    (hv : validThreeDMCheck inst = true) {x : Item} (hx : x ∈ itemList inst) :
    itemValid inst.size inst.triples.length x := by
  obtain ⟨_, _, hbounds, -⟩ := (validThreeDMCheck_iff inst).mp hv
  have hV (c : Fin 3) (h : x ∈ vertexBlockItems inst c) :
      itemValid inst.size inst.triples.length x := by
    have := c.isLt
    obtain ⟨v, hvlt, rfl | ⟨_, _, rfl⟩⟩ := mem_vertexBlockItems.mp h <;>
      · dsimp only [itemValid]
        nlinarith
  simp only [itemList, List.mem_append, coreItems, linkItems, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (((⟨i, hi, h⟩ | ⟨i, hi, h⟩) | hx) | hx) | hx
  · have := hbounds _ ((List.getD_eq_getElem inst.triples ⟨0, 0, 0⟩ hi).symm ▸ List.getElem_mem hi)
    rcases h with rfl | rfl | rfl <;> exact ⟨hi, by omega⟩
  · rcases h with rfl | rfl | rfl <;> exact hi
  · exact hV 0 hx
  · exact hV 1 hx
  · exact hV 2 hx

private theorem itemVal_eq_type_add_rem3 (q k : ℕ) (x : Item) :
    itemVal q k x = itemType x * gadgetBase3 q k + itemRem3 q k x := by
  cases x <;> simp [itemVal, itemType, itemRem3, Nat.add_assoc]

private theorem itemRem3_lt {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {x : Item}
    (hx : itemValid q k x) : itemRem3 q k x < k * gadgetBase2 q := by
  cases x with
  | core i c u =>
    have h1 := Nat.mul_le_mul_right 16 (show 3 * q - 1 - u ≤ 3 * q by omega)
    have h2 := Nat.mul_le_mul_right (96 * q) hx.1
    simp only [itemRem3, gadgetBase2, gadgetBase1]
    split_ifs <;> nlinarith
  | link i r =>
    have := r.isLt
    have h1 := Nat.mul_le_mul_right (96 * q) (show k - 1 - i + 1 ≤ k by omega)
    simp only [itemRem3, gadgetBase2]
    nlinarith
  | vertex u _ _ =>
    simp only [itemRem3, gadgetBase2, gadgetBase1, itemValid] at hx ⊢
    split_ifs <;> nlinarith

private theorem itemVal_bounds_of_itemValid {q k : ℕ} (hq : 0 < q) (hk : 0 < k) {x : Item}
    (hvx : itemValid q k x) :
    gadgetTarget q k < 4 * itemVal q k x ∧ 2 * itemVal q k x < gadgetTarget q k := by
  have hrem := itemRem3_lt hq hk hvx
  have hval := itemVal_eq_type_add_rem3 q k x
  have htype : 100 ≤ itemType x ∧ itemType x ≤ 111 := by cases x <;> simp [itemType]
  have hk1 : (k - 1) * (96 * q) ≤ k * (96 * q) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h3q1 : (3 * q - 1) * 16 ≤ 48 * q := by omega
  simp only [gadgetTarget, gadgetBase1, gadgetBase2, gadgetBase3] at hrem hval ⊢
  constructor <;> nlinarith

private theorem core_mem_itemList_iff {inst : ThreeDMInstance} {i u : ℕ} {c : Fin 3} :
    Item.core i c u ∈ itemList inst ↔
      i < inst.triples.length ∧
      u = c.val * inst.size + coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) := by
  simp only [itemList, List.mem_append, coreItems, linkItems, mem_vertexBlockItems,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, reduceCtorEq,
    or_false, and_false, exists_false]
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨hi, hu⟩ => ⟨i, hi, ?_⟩⟩
  · rcases h with h | h | h <;> simp only [Item.core.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> exact ⟨hj, by simp [coordProj]⟩
  · subst hu
    rcases c with ⟨_ | _ | _ | _, hc⟩
    exacts [Or.inl (by simp [coordProj]), Or.inr (Or.inl (by simp [coordProj])),
      Or.inr (Or.inr (by simp [coordProj])), by omega]

private theorem link_mem_itemList_iff {inst : ThreeDMInstance} {i : ℕ} {r : Fin 3} :
    Item.link i r ∈ itemList inst ↔ i < inst.triples.length := by
  simp only [itemList, List.mem_append, coreItems, linkItems, mem_vertexBlockItems,
    List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or,
    or_false, and_false, exists_false]
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun hi => ⟨i, hi, ?_⟩⟩
  · rcases h with h | h | h <;> simp only [Item.link.injEq] at h <;> exact h.1 ▸ hj
  · rcases r with ⟨_ | _ | _ | _, hr⟩
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]

private theorem vertex_mem_itemList_iff {inst : ThreeDMInstance} {c : Fin 3} {v copy : ℕ}
    (hv : v < inst.size) {isReal : Bool} :
    Item.vertex (c.val * inst.size + v) isReal copy ∈ itemList inst ↔
      (isReal = true ∧ copy = 0) ∨
      (isReal = false ∧ copy < coordCount inst.triples c v - 1) := by
  have hblock (c' : Fin 3) (hm : Item.vertex (c.val * inst.size + v) isReal copy ∈
      vertexBlockItems inst c') :
      (isReal = true ∧ copy = 0) ∨ (isReal = false ∧ copy < coordCount inst.triples c v - 1) := by
    obtain ⟨v', hv', h | ⟨cp, hcp, h⟩⟩ := mem_vertexBlockItems.mp hm <;>
      obtain ⟨hu, hr, hcp'⟩ := Item.vertex.inj h
    · exact Or.inl ⟨hr, hcp'⟩
    · exact Or.inr ⟨hr,
        (Fin.ext ((div_block (by omega) hv).symm.trans
          ((congrArg (· / inst.size) hu).trans (div_block (by omega) hv'))) : c = c') ▸
        ((mod_block (by omega) hv).symm.trans
          ((congrArg (· % inst.size) hu).trans (mod_block (by omega) hv')) : v = v') ▸
        hcp' ▸ hcp⟩
  simp only [itemList, List.mem_append, coreItems, linkItems, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, reduceCtorEq, false_or, or_false, and_false, exists_false]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with (h | h) | h
    exacts [hblock 0 h, hblock 1 h, hblock 2 h]
  · have hm : Item.vertex (c.val * inst.size + v) isReal copy ∈ vertexBlockItems inst c :=
      mem_vertexBlockItems.mpr ⟨v, hv,
        h.elim (fun ⟨h1, h2⟩ => Or.inl (by rw [h1, h2]))
          (fun ⟨h1, hm⟩ => Or.inr ⟨copy, hm, by rw [h1]⟩)⟩
    rcases c with ⟨_ | _ | _ | _, hc⟩
    exacts [Or.inl (Or.inl hm), Or.inl (Or.inr hm), Or.inr hm, by omega]

private theorem ordered_match_of_sum_eq {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {i j u u' : ℕ} {coord r : Fin 3} {isReal : Bool} {copy : ℕ}
    (hK : itemValid q k (Item.core i coord u)) (hL : itemValid q k (Item.link j r))
    (hV : itemValid q k (Item.vertex u' isReal copy))
    (hsum : itemVal q k (Item.core i coord u) + itemVal q k (Item.link j r) +
      itemVal q k (Item.vertex u' isReal copy) = gadgetTarget q k) :
    j = i ∧ u' = u ∧
    (if coord = 1 then 7 else 8) + r.val +
      (if u < 2 * q then (if isReal then 2 else 1) else (if isReal then 0 else 2)) = 10 := by
  dsimp only [itemValid] at hK hL hV
  set d0K := if coord = 1 then 7 else 8
  set d0V := if u' < 2 * q then (if isReal then 2 else 1) else (if isReal then 0 else 2)
  have hd0 : d0K ≤ 8 ∧ d0V ≤ 2 := by grind
  have hrem : (96 * q) * (i + (k - 1 - j)) + ((3 * q - 1 - u + u') * 16 + (d0K + r.val + d0V)) =
      (96 * q) * (k - 1) + ((3 * q - 1) * 16 + 10) := by
    simp only [itemVal, gadgetTarget, gadgetBase1, gadgetBase2] at hsum
    dsimp only [d0K, d0V]
    rw [Nat.mul_add, Nat.mul_comm (96 * q) i, Nat.mul_comm (96 * q) (k - 1 - j),
      Nat.mul_comm (96 * q) (k - 1)]
    omega
  have hB2_eq : i + (k - 1 - j) = k - 1 := by
    have hdiv := congrArg (· / (96 * q)) hrem
    rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hdiv
    omega
  rw [hB2_eq] at hrem
  have hu'u : u' = u := by omega
  exact ⟨by omega, hu'u, by simpa only [d0K, d0V, hu'u] using (by omega : d0K + r.val + d0V = 10)⟩

private theorem triple_match_of_sum_eq {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {a b c : Item} (ha : itemValid q k a) (hb : itemValid q k b) (hc : itemValid q k c)
    (hsum : itemVal q k a + itemVal q k b + itemVal q k c = gadgetTarget q k) :
    ∃ (i : ℕ) (coord : Fin 3) (u : ℕ) (r : Fin 3) (isReal : Bool) (copy : ℕ),
      ({a, b, c} : Finset Item) =
        {Item.core i coord u, Item.link i r, Item.vertex u isReal copy} ∧
      (if coord = 1 then 7 else 8) + r.val +
        (if u < 2 * q then (if isReal then 2 else 1) else (if isReal then 0 else 2)) = 10 := by
  have htype : itemType a + itemType b + itemType c = 315 := by
    have hrem_lt : itemRem3 q k a + itemRem3 q k b + itemRem3 q k c < gadgetBase3 q k := by
      have := itemRem3_lt hq hk ha
      have := itemRem3_lt hq hk hb
      have := itemRem3_lt hq hk hc
      simp only [gadgetBase3, gadgetBase2] at *
      nlinarith
    have hTrem_lt : (k - 1) * gadgetBase2 q + (3 * q - 1) * gadgetBase1 + 10 < gadgetBase3 q k := by
      have := Nat.mul_le_mul_right (96 * q) (Nat.sub_le k 1)
      have : (3 * q - 1) * 16 ≤ 48 * q := by omega
      simp only [gadgetBase1, gadgetBase2, gadgetBase3]
      nlinarith
    have hsum' : gadgetBase3 q k * (itemType a + itemType b + itemType c) +
        (itemRem3 q k a + itemRem3 q k b + itemRem3 q k c) =
        gadgetBase3 q k * 315 + ((k - 1) * gadgetBase2 q + (3 * q - 1) * gadgetBase1 + 10) := by
      rw [itemVal_eq_type_add_rem3 q k a, itemVal_eq_type_add_rem3 q k b,
        itemVal_eq_type_add_rem3 q k c, gadgetTarget] at hsum
      linarith
    have hB3 : 0 < gadgetBase3 q k := by simp only [gadgetBase3]; nlinarith
    have hdiv := congrArg (· / gadgetBase3 q k) hsum'
    rw [Nat.mul_add_div hB3, Nat.mul_add_div hB3, Nat.div_eq_of_lt hrem_lt,
      Nat.div_eq_of_lt hTrem_lt] at hdiv
    omega
  cases a <;> cases b <;> cases c <;> simp only [itemType] at htype <;> try omega
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk ha hb hc hsum
    exact ⟨_, _, _, _, _, _, rfl, h⟩
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk ha hc hb (by omega)
    exact ⟨_, _, _, _, _, _, by rw [Finset.pair_comm], h⟩
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk hb ha hc (by omega)
    exact ⟨_, _, _, _, _, _, by rw [Finset.insert_comm], h⟩
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk hc ha hb (by omega)
    exact ⟨_, _, _, _, _, _, by rw [Finset.pair_comm, Finset.insert_comm], h⟩
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk hb hc ha (by omega)
    exact ⟨_, _, _, _, _, _, by rw [Finset.insert_comm, Finset.pair_comm], h⟩
  · obtain ⟨rfl, rfl, h⟩ := ordered_match_of_sum_eq hq hk hc hb ha (by omega)
    exact ⟨_, _, _, _, _, _, by rw [Finset.insert_comm, Finset.pair_comm, Finset.insert_comm], h⟩

private theorem sum_filter_itemList_eq {inst : ThreeDMInstance} {m : ℕ}
    (g : Item → Fin m) (j : Fin m) :
    let L := itemList inst
    let f := itemVal inst.size inst.triples.length
    (Finset.univ.filter fun i : Fin (L.map f).length =>
      g (L[i.val]'(by simpa using i.isLt)) = j).sum (fun i => (L.map f)[i]) =
    (L.toFinset.filter fun x => g x = j).sum f :=
  Finset.sum_bij (fun i _ => (itemList inst)[i.val]'(by simpa using i.isLt))
    (fun i hi => Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
      (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ h => Fin.ext ((nodup_itemList inst).getElem_inj_iff.mp h))
    (fun x hx =>
      let ⟨hxm, hxg⟩ := Finset.mem_filter.mp hx
      let ⟨idx, hidx, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxm)
      ⟨⟨idx, by simpa using hidx⟩, by simp [hget, hxg], hget⟩)
    (fun _ _ => by simp)

private theorem r_cycle_sync {b0 b1 b2 : Bool} {r0 r1 r2 : Fin 3}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (he0 : 8 + r0.val + (if b0 then 2 else 1) = 10)
    (he1 : 7 + r1.val + (if b1 then 2 else 1) = 10)
    (he2 : 8 + r2.val + (if b2 then 0 else 2) = 10) : b0 = b1 ∧ b1 = b2 := by
  have ⟨_, _, _⟩ : r0.val < 3 ∧ r1.val < 3 ∧ r2.val < 3 := ⟨r0.isLt, r1.isLt, r2.isLt⟩
  cases b0 <;> cases b1 <;> cases b2 <;> grind

/-! ### Backward direction: 3-Partition implies 3DM -/

private def GoodDecomp (inst : ThreeDMInstance) (g : Item → Fin (3 * inst.triples.length)) : Prop :=
  ∀ j : Fin (3 * inst.triples.length),
    ∃ (i : ℕ) (coord : Fin 3) (u : ℕ) (r : Fin 3) (isReal : Bool) (copy : ℕ),
      (itemList inst).toFinset.filter (fun x => g x = j) =
        {Item.core i coord u, Item.link i r, Item.vertex u isReal copy} ∧
      (if coord = 1 then 7 else 8) + r.val +
        (if u < 2 * inst.size then (if isReal then 2 else 1)
         else (if isReal then 0 else 2)) = 10

private theorem core_group_members_of_decomp {inst : ThreeDMInstance}
    {g : Item → Fin (3 * inst.triples.length)} (hgroup : GoodDecomp inst g)
    {i u : ℕ} {c : Fin 3} (hK : Item.core i c u ∈ (itemList inst).toFinset) :
    ∃ (r : Fin 3) (b : Bool) (cp : ℕ),
      (itemList inst).toFinset.filter (fun x => g x = g (Item.core i c u)) =
        {Item.core i c u, Item.link i r, Item.vertex u b cp} ∧
      g (Item.link i r) = g (Item.core i c u) ∧
      Item.vertex u b cp ∈ (itemList inst).toFinset ∧
      g (Item.vertex u b cp) = g (Item.core i c u) ∧
      (if c = 1 then 7 else 8) + r.val +
        (if u < 2 * inst.size then (if b then 2 else 1) else (if b then 0 else 2)) = 10 := by
  obtain ⟨i', c', u', r, b, cp, hF, hd0⟩ := hgroup (g (Item.core i c u))
  obtain ⟨rfl, rfl, rfl⟩ : i = i' ∧ c = c' ∧ u = u' := by
    simpa using (hF ▸ Finset.mem_filter.mpr ⟨hK, rfl⟩ :
      Item.core i c u ∈ ({Item.core i' c' u', Item.link i' r, Item.vertex u' b cp} : Finset Item))
  have hL := Finset.mem_filter.mp (hF.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hV := Finset.mem_filter.mp
    (hF.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  exact ⟨r, b, cp, hF, hL.2, hV.1, hV.2, hd0⟩

private theorem core_uniq_of_decomp {inst : ThreeDMInstance}
    {g : Item → Fin (3 * inst.triples.length)} (hgroup : GoodDecomp inst g)
    {i₁ i₂ u₁ u₂ : ℕ} {c₁ c₂ : Fin 3}
    (h1 : Item.core i₁ c₁ u₁ ∈ (itemList inst).toFinset)
    (h2 : Item.core i₂ c₂ u₂ ∈ (itemList inst).toFinset)
    (hgeq : g (Item.core i₁ c₁ u₁) = g (Item.core i₂ c₂ u₂)) :
    i₁ = i₂ ∧ c₁ = c₂ ∧ u₁ = u₂ := by
  obtain ⟨r, b, cp, hF, -⟩ := core_group_members_of_decomp hgroup h1
  obtain ⟨rfl, rfl, rfl⟩ : i₂ = i₁ ∧ c₂ = c₁ ∧ u₂ = u₁ := by
    simpa using (hF ▸ Finset.mem_filter.mpr ⟨h2, hgeq.symm⟩ : Item.core i₂ c₂ u₂ ∈
      ({Item.core i₁ c₁ u₁, Item.link i₁ r, Item.vertex u₁ b cp} : Finset Item))
  exact ⟨rfl, rfl, rfl⟩

private theorem triple_sync_of_group_decomp {inst : ThreeDMInstance}
    (hv : validThreeDMCheck inst = true) {g : Item → Fin (3 * inst.triples.length)}
    (hgroup : GoodDecomp inst g) (i : ℕ) (hi : i < inst.triples.length)
    (hreal0 : g (Item.core i 0 (inst.triples[i]'hi).w) =
      g (Item.vertex (inst.triples[i]'hi).w true 0)) (c : Fin 3) :
    g (Item.core i c (c.val * inst.size + coordProj c (inst.triples[i]'hi))) =
      g (Item.vertex (c.val * inst.size + coordProj c (inst.triples[i]'hi)) true 0) := by
  obtain ⟨_, _, hbounds, -⟩ := (validThreeDMCheck_iff inst).mp hv
  set q := inst.size
  set t := inst.triples[i]'hi
  have htb := hbounds t (List.getElem_mem hi)
  have hK (c' : Fin 3) : Item.core i c' (c'.val * q + coordProj c' t) ∈ (itemList inst).toFinset :=
    List.mem_toFinset.mpr (core_mem_itemList_iff.mpr ⟨hi, by rw [List.getD_eq_getElem _ _ hi]⟩)
  have hK0 : Item.core i 0 t.w ∈ (itemList inst).toFinset := by simpa [coordProj] using hK 0
  have hK1 : Item.core i 1 (q + t.x) ∈ (itemList inst).toFinset := by simpa [coordProj] using hK 1
  have hK2 : Item.core i 2 (2 * q + t.y) ∈ (itemList inst).toFinset := by
    simpa [coordProj] using hK 2
  obtain ⟨r0, b0, cp0, hF0, hgl0, -, -, hd0⟩ := core_group_members_of_decomp hgroup hK0
  obtain ⟨r1, b1, cp1, -, hgl1, hV1, hgV1, hd1⟩ := core_group_members_of_decomp hgroup hK1
  obtain ⟨r2, b2, cp2, -, hgl2, hV2, hgV2, hd2⟩ := core_group_members_of_decomp hgroup hK2
  have hb0 : b0 = true := by
    have hV0 : Item.vertex t.w true 0 ∈ (itemList inst).toFinset := List.mem_toFinset.mpr
      (by simpa using (vertex_mem_itemList_iff (c := 0) htb.1).mpr (Or.inl ⟨rfl, rfl⟩))
    exact (by simpa using (hF0 ▸ Finset.mem_filter.mpr ⟨hV0, hreal0.symm⟩ : Item.vertex t.w true 0 ∈
      ({Item.core i 0 t.w, Item.link i r0, Item.vertex t.w b0 cp0} : Finset Item)) :
      true = b0 ∧ 0 = cp0).1.symm
  simp only [show (0 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte,
    show t.w < 2 * inst.size by omega, show q + t.x < 2 * inst.size by omega,
    show ¬(2 * q + t.y < 2 * inst.size) by omega] at hd0 hd1 hd2
  obtain ⟨hb01, hb12⟩ := r_cycle_sync
    (fun h => absurd
      (core_uniq_of_decomp hgroup hK0 hK1 (by rw [← hgl0, ← hgl1, h])).2.1 (by decide))
    (fun h => absurd
      (core_uniq_of_decomp hgroup hK0 hK2 (by rw [← hgl0, ← hgl2, h])).2.1 (by decide))
    (fun h => absurd
      (core_uniq_of_decomp hgroup hK1 hK2 (by rw [← hgl1, ← hgl2, h])).2.1 (by decide))
    hd0 hd1 hd2
  obtain ⟨rfl, rfl⟩ : b1 = true ∧ b2 = true :=
    ⟨hb01.symm.trans hb0, hb12.symm.trans (hb01.symm.trans hb0)⟩
  have hcp0 {c' : Fin 3} {v cp : ℕ} (hvlt : v < q)
      (hV : Item.vertex (c'.val * q + v) true cp ∈ (itemList inst).toFinset) : cp = 0 := by
    simpa using (vertex_mem_itemList_iff hvlt).mp (List.mem_toFinset.mp hV)
  rw [hcp0 (c' := 1) (cp := cp1) htb.2.1
    (by simpa only [Fin.val_one, one_mul, q] using hV1)] at hgV1
  rw [hcp0 (c' := 2) (cp := cp2) htb.2.2 hV2] at hgV2
  rcases c with ⟨_ | _ | _ | _, _⟩
  exacts [by simpa [coordProj] using hreal0, by simpa [coordProj] using hgV1.symm,
    by simpa [coordProj] using hgV2.symm, by omega]

private theorem group_decomp_of_isThreePartition {inst : ThreeDMInstance}
    (hv : validThreeDMCheck inst = true)
    (hvalid' : ThreePartitionInstance.Valid
      ⟨(itemList inst).map (itemVal inst.size inst.triples.length),
        3 * inst.triples.length, gadgetTarget inst.size inst.triples.length⟩)
    {g : Item → Fin (3 * inst.triples.length)}
    (hg : ∀ j : Fin (3 * inst.triples.length),
      ((itemList inst).toFinset.filter fun x => g x = j).sum
        (itemVal inst.size inst.triples.length) = gadgetTarget inst.size inst.triples.length) :
    GoodDecomp inst g := fun j => by
  obtain ⟨hq, hk, -, -⟩ := (validThreeDMCheck_iff inst).mp hv
  obtain ⟨a, b, c, hab, hac, hbc, hF⟩ := Finset.card_eq_three.mp <|
    card_eq_three_of_sum_bounds (by simp only [gadgetTarget]; omega) (hg j) fun x hx =>
      hvalid'.bounds _ (List.mem_map_of_mem (List.mem_toFinset.mp (Finset.mem_filter.mp hx).1))
  have hV (y : Item) (hy : y ∈ ({a, b, c} : Finset Item)) :=
    itemValid_of_mem_itemList hv (List.mem_toFinset.mp (Finset.mem_filter.mp (hF ▸ hy)).1)
  obtain ⟨i, coord, u, r, isReal, copy, hset, hd0⟩ :=
    triple_match_of_sum_eq hq hk (hV a (by simp)) (hV b (by simp)) (hV c (by simp)) (by
      simpa only [hF, Finset.sum_insert (show a ∉ ({b, c} : Finset Item) by simp [hab, hac]),
        Finset.sum_insert (Finset.notMem_singleton.mpr hbc), Finset.sum_singleton,
        Nat.add_assoc] using hg j)
  exact ⟨i, coord, u, r, isReal, copy, hF.trans hset, hd0⟩

private theorem exists_matched_triple_of_fst {inst : ThreeDMInstance}
    {g : Item → Fin (3 * inst.triples.length)} (hgroup : GoodDecomp inst g)
    (w : ℕ) (hw : w < inst.size) :
    ∃ i : ℕ, ∃ hi : i < inst.triples.length,
      (inst.triples[i]'hi).w = w ∧ g (Item.core i 0 w) = g (Item.vertex w true 0) := by
  have hVw : Item.vertex w true 0 ∈ (itemList inst).toFinset := List.mem_toFinset.mpr
    (by simpa using (vertex_mem_itemList_iff (c := 0) hw).mpr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨i, c, u, r, b, cp, hF, -⟩ := hgroup (g (Item.vertex w true 0))
  obtain ⟨rfl, -, -⟩ : w = u ∧ true = b ∧ 0 = cp := by
    simpa using (hF ▸ Finset.mem_filter.mpr ⟨hVw, rfl⟩ :
      Item.vertex w true 0 ∈ ({Item.core i c u, Item.link i r, Item.vertex u b cp} : Finset Item))
  have hK := Finset.mem_filter.mp (hF.symm ▸ Finset.mem_insert_self _ _)
  obtain ⟨hi, hget⟩ := core_mem_itemList_iff.mp (List.mem_toFinset.mp hK.1)
  have hc0 : c = 0 := Fin.ext <| by
    by_contra h
    have : 1 ≤ c.val := Nat.pos_of_ne_zero h
    nlinarith
  subst hc0
  simp only [Fin.val_zero, Nat.zero_mul, Nat.zero_add, coordProj,
    List.getD_eq_getElem _ _ hi] at hget
  exact ⟨i, hi, hget.symm, hK.2⟩

private theorem mem_ThreeDM_of_gadget {inst : ThreeDMInstance}
    (hv : validThreeDMCheck inst = true)
    (hpart : ⟨gadgetNumbers inst, 3 * inst.triples.length,
      gadgetTarget inst.size inst.triples.length⟩ ∈ ThreePartition) :
    inst ∈ ThreeDM := by
  classical
  obtain ⟨hq, hk, hbounds, -⟩ := (validThreeDMCheck_iff inst).mp hv
  set q := inst.size
  set k := inst.triples.length
  obtain ⟨hvalid', assign, hassign''⟩ := show (⟨(itemList inst).map (itemVal q k), 3 * k,
      gadgetTarget q k⟩ : ThreePartitionInstance) ∈ ThreePartition by
    rwa [← gadgetNumbers_eq_map_itemList inst]
  let g : Item → Fin (3 * k) := fun x =>
    if hx : x ∈ itemList inst then
      assign ⟨(itemList inst).idxOf x, by simpa using List.idxOf_lt_length_of_mem hx⟩
    else ⟨0, by omega⟩
  have hgroup := group_decomp_of_isThreePartition hv hvalid' fun j => by
    rw [← sum_filter_itemList_eq g j]
    convert hassign'' j using 2
    ext i
    simp [g, List.getElem_mem, (nodup_itemList inst).idxOf_getElem]
  have hexW := exists_matched_triple_of_fst hgroup
  let idx (w : Fin q) : ℕ := (hexW w.val w.isLt).choose
  have hlt (w : Fin q) : idx w < k := (hexW w.val w.isLt).choose_spec.choose
  have hspec (w : Fin q) : (inst.triples[idx w]'(hlt w)).w = w.val ∧
      g (Item.core (idx w) 0 w.val) = g (Item.vertex w.val true 0) :=
    (hexW w.val w.isLt).choose_spec.choose_spec
  let M := (List.finRange q).map fun w => inst.triples[idx w]'(hlt w)
  have hsub : ∀ t ∈ M, t ∈ inst.triples := fun _ ht =>
    (List.mem_map.mp ht).elim fun _ ⟨_, h⟩ => h ▸ List.getElem_mem _
  have hnd (c : Fin 3) : (M.map (coordProj c)).Nodup := by
    rw [List.map_map]
    refine (List.nodup_finRange q).map_on fun w₁ _ w₂ _ heq => ?_
    dsimp only [Function.comp_def] at heq
    have hK (w : Fin q) :
        Item.core (idx w) c (c.val * q + coordProj c (inst.triples[idx w]'(hlt w))) ∈
          (itemList inst).toFinset :=
      List.mem_toFinset.mpr
        (core_mem_itemList_iff.mpr ⟨hlt w, by rw [List.getD_eq_getElem _ _ (hlt w)]⟩)
    have hsync (w : Fin q) := triple_sync_of_group_decomp hv hgroup _ (hlt w)
      (by simpa only [(hspec w).1] using (hspec w).2) c
    have hidx_eq := (core_uniq_of_decomp hgroup (hK w₁) (hK w₂)
      (by rw [hsync w₁, hsync w₂, heq])).1
    have h1 := (hspec w₁).1
    simp only [hidx_eq] at h1
    exact Fin.ext (h1.symm.trans (hspec w₂).1)
  exact ⟨hbounds, M, isThreeDM_iff_nodup.mpr ⟨List.Nodup.of_map _ (hnd 0), hsub, by simp [M, q],
    hnd 0, hnd 1, hnd 2, fun t ht => hbounds t (hsub t ht)⟩⟩

/-! ### Forward direction: 3DM implies 3-Partition -/

/-- Group assignment for the forward direction: core item `(i, c)` goes to group `3 * i + c`,
link items match `r = c` on selected triples and cycle `(c + 1) % 3` on unselected triples, and
real/dummy vertex copies pair with their unique selected or indexed unselected triple. -/
private def forwardAssign (q k : ℕ) (hq : 0 < q) (hk : 0 < k) (selIdx : Finset ℕ)
    (realIdx : Fin 3 → ℕ → ℕ) (dummy : Fin 3 → ℕ → List ℕ) : Item → Fin (3 * k)
  | .core i c _ =>
    if _ : i < k then ⟨3 * i + c.val, by have hc := c.isLt; omega⟩ else ⟨0, by omega⟩
  | .link i r =>
    if _ : i < k then
      if i ∈ selIdx then ⟨3 * i + r.val, by have hr := r.isLt; omega⟩
      else ⟨3 * i + (r.val + 2) % 3, by omega⟩
    else ⟨0, by omega⟩
  | .vertex u isReal copy =>
    if hu : u < 3 * q then
      let c : Fin 3 := ⟨u / q, div_lt_three hq hu⟩
      let i := if isReal then realIdx c (u % q) else (dummy c (u % q)).getD copy 0
      if _ : i < k then ⟨3 * i + c.val, by have hc := c.isLt; omega⟩ else ⟨0, by omega⟩
    else ⟨0, by omega⟩

private theorem length_itemList {inst : ThreeDMInstance} (hv : validThreeDMCheck inst = true) :
    (itemList inst).length = 9 * inst.triples.length := by
  obtain ⟨_, _, hbounds, hcnt⟩ := (validThreeDMCheck_iff inst).mp hv
  have hV (c : Fin 3) : (vertexBlockItems inst c).length = inst.triples.length := by
    rw [vertexBlockItems, List.length_flatMap,
      List.map_congr_left (g := fun v => (inst.triples.map (coordProj c)).count v) fun v hv => by
        have := hcnt c v (List.mem_range.mp hv)
        simp only [List.length_cons, List.length_map, List.length_range, List.count_eq_countP,
          List.countP_map, Function.comp_def]
        rw [← coordCount]
        omega,
      List.sum_map_range_eq_sum_range,
      ← Finset.sum_subset (s₁ := (inst.triples.map (coordProj c)).toFinset) (fun v hv => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hbounds t ht
          rcases c with ⟨_ | _ | _ | _, _⟩ <;> simp [coordProj] <;> omega)
        (fun _ _ hv => List.count_eq_zero.mpr (by simpa using hv)),
      List.sum_toFinset_count_eq_length, List.length_map]
  simp only [itemList, coreItems, linkItems, List.length_append, List.length_flatMap, hV,
    List.length_cons, List.length_nil, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul]
  omega

/-- Sum of the three matched items assigned to group `(i, c)` equals `gadgetTarget q k`. -/
private theorem forwardAssign_triple_sum {q k i v : ℕ} (hk : i < k) (hv : v < q) (c : Fin 3)
    (sel : Bool) (copy : ℕ) :
    let u_c := c.val * q + v
    let r_c : Fin 3 := if sel then c else ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    (({Item.core i c u_c, Item.link i r_c, Item.vertex u_c sel copy} : Finset Item)).sum
      (itemVal q k) = gadgetTarget q k := by
  intro u_c r_c
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [itemVal, gadgetTarget, u_c, r_c]
  have hsubk : i * gadgetBase2 q + (k - 1 - i) * gadgetBase2 q = (k - 1) * gadgetBase2 q := by
    rw [← Nat.add_mul, Nat.add_comm, Nat.sub_add_cancel (by omega)]
  have hsubu : (3 * q - 1 - (c.val * q + v)) * gadgetBase1 +
      (c.val * q + v) * gadgetBase1 = (3 * q - 1) * gadgetBase1 := by
    have hc := c.isLt
    have hlt : c.val * q + v < 3 * q := by nlinarith
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
  have hdigits : (if c = 1 then 7 else 8) +
      (if sel = true then c else ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩).val +
      (if c.val * q + v < 2 * q then (if sel = true then 2 else 1)
       else (if sel = true then 0 else 2)) = 10 := by
    rcases c with ⟨_ | _ | _ | _, hc⟩ <;> cases sel <;> grind
  linarith

private theorem exists_unique_selIdx_coord {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (hM : IsThreeDM inst M) (c : Fin 3) (v : ℕ) (hvlt : v < inst.size) :
    let selIdx : Finset ℕ := (M.map fun t => inst.triples.idxOf t).toFinset
    ∃! i, i ∈ selIdx ∧ coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) = v := by
  have hperm : (M.map (coordProj c)).Perm (List.range inst.size) := by
    rcases c with ⟨_ | _ | _ | _, hc⟩
    exacts [hM.perm_w, hM.perm_x, hM.perm_y, by omega]
  obtain ⟨t, htM, hft⟩ := List.mem_map.mp (hperm.symm.subset (List.mem_range.mpr hvlt))
  have hti := List.idxOf_lt_length_of_mem (hM.subset_triples t htM)
  refine ⟨inst.triples.idxOf t, ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, htM, rfl⟩),
    by rw [List.getD_eq_getElem _ _ hti, List.getElem_idxOf hti, hft]⟩, fun i ⟨hi_sel, hfi⟩ => ?_⟩
  obtain ⟨t', ht'M, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi_sel)
  have hti' := List.idxOf_lt_length_of_mem (hM.subset_triples t' ht'M)
  rw [List.getD_eq_getElem _ _ hti', List.getElem_idxOf hti'] at hfi
  rw [List.inj_on_of_nodup_map (hperm.nodup_iff.mpr List.nodup_range) ht'M htM (hfi.trans hft.symm)]

private theorem dummy_list_length {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (hM : IsThreeDM inst M) (c : Fin 3) (v : ℕ) (hvlt : v < inst.size) :
    let selIdx : Finset ℕ := (M.map fun t => inst.triples.idxOf t).toFinset
    ((List.range inst.triples.length).filter fun i =>
      decide (i ∉ selIdx ∧ coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) = v)).length =
      coordCount inst.triples c v - 1 := by
  intro selIdx
  obtain ⟨r, ⟨hr_sel, hr_v⟩, hr_uniq⟩ := exists_unique_selIdx_coord hM c v hvlt
  have hr_lt : r < inst.triples.length :=
    let ⟨t, ht, htr⟩ := List.mem_map.mp (List.mem_toFinset.mp hr_sel)
    htr ▸ List.idxOf_lt_length_of_mem (hM.subset_triples t ht)
  let allV := (List.range inst.triples.length).filter fun i =>
    coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) == v
  let dList := (List.range inst.triples.length).filter fun i =>
    decide (i ∉ selIdx ∧ coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) = v)
  have hall_len : allV.length = coordCount inst.triples c v :=
    (List.length_filter_range_getD inst.triples ⟨0, 0, 0⟩ fun t => coordProj c t == v).trans
      List.countP_eq_length_filter.symm
  have hset : allV.toFinset = insert r dList.toFinset := by
    ext i
    simp only [allV, dList, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
      decide_eq_true_eq, Finset.mem_insert]
    exact ⟨fun ⟨hi, hfi⟩ =>
        if his : i ∈ selIdx then Or.inl (hr_uniq i ⟨his, hfi⟩) else Or.inr ⟨hi, his, hfi⟩,
      fun h => h.elim (fun he => he ▸ ⟨hr_lt, hr_v⟩) fun ⟨hi, _, hfi⟩ => ⟨hi, hfi⟩⟩
  have hcard := congrArg Finset.card hset
  change r ∈ selIdx at hr_sel
  rw [Finset.card_insert_of_notMem (by simp [dList, hr_sel]),
    List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_card_of_nodup (List.nodup_range.filter _)] at hcard
  dsimp only [allV, dList] at hall_len hcard
  omega

private theorem forwardAssign_vertex_eq_of_mem {inst : ThreeDMInstance} {M : List ThreeDMTriple}
    (hM : IsThreeDM inst M) {hq : 0 < inst.size} {hk : 0 < inst.triples.length}
    {i : ℕ} (hi : i < inst.triples.length) {c : Fin 3}
    (hvlt : coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) < inst.size) :
    let selIdx : Finset ℕ := (M.map fun t => inst.triples.idxOf t).toFinset
    let realIdx (c' : Fin 3) (v' : ℕ) : ℕ :=
      if h : v' < inst.size then (exists_unique_selIdx_coord hM c' v' h).choose else 0
    let dummy (c' : Fin 3) (v' : ℕ) : List ℕ := (List.range inst.triples.length).filter fun k =>
      decide (k ∉ selIdx ∧ coordProj c' (inst.triples.getD k ⟨0, 0, 0⟩) = v')
    let v := coordProj c (inst.triples.getD i ⟨0, 0, 0⟩)
    let u_c := c.val * inst.size + v
    let copy_c := if i ∈ selIdx then 0 else (dummy c v).idxOf i
    Item.vertex u_c (decide (i ∈ selIdx)) copy_c ∈ itemList inst ∧
    forwardAssign inst.size inst.triples.length hq hk selIdx realIdx dummy
      (Item.vertex u_c (decide (i ∈ selIdx)) copy_c) = ⟨3 * i + c.val, by omega⟩ := by
  intro selIdx realIdx dummy v u_c copy_c
  have hvlt' : v < inst.size := hvlt
  have hu_lt : u_c < 3 * inst.size := by
    have := c.isLt
    dsimp only [u_c]
    nlinarith
  have hpair : Item.vertex u_c (decide (i ∈ selIdx)) copy_c ∈ itemList inst ∧
      (if decide (i ∈ selIdx) = true then realIdx c v else (dummy c v).getD copy_c 0) = i := by
    by_cases his : i ∈ selIdx
    · exact ⟨(vertex_mem_itemList_iff (c := c) hvlt).mpr
          (Or.inl ⟨by simp [his], by simp [copy_c, his]⟩),
        by simpa only [his, decide_true, ↓reduceIte, realIdx, hvlt', ↓reduceDIte] using
          ((exists_unique_selIdx_coord hM c v hvlt).choose_spec.2 i ⟨his, rfl⟩).symm⟩
    · have hidx := List.idxOf_lt_length_of_mem (l := dummy c v) (a := i) <|
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true ⟨his, rfl⟩⟩
      exact ⟨(vertex_mem_itemList_iff (c := c) hvlt).mpr (Or.inr ⟨by simp [his], by
          simpa only [copy_c, his, ↓reduceIte] using (dummy_list_length hM c v hvlt) ▸ hidx⟩),
        by simp only [copy_c, his, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.getD_eq_getElem _ _ hidx, List.getElem_idxOf hidx]⟩
  refine ⟨hpair.1, Fin.ext ?_⟩
  simp only [forwardAssign, hu_lt, ↓reduceDIte, u_c, mod_block hq hvlt', div_block hq hvlt',
    hpair.2, hi]

private theorem mem_gadget_of_ThreeDM {inst : ThreeDMInstance}
    (hv : validThreeDMCheck inst = true) (h3dm : inst ∈ ThreeDM) :
    ⟨gadgetNumbers inst, 3 * inst.triples.length,
      gadgetTarget inst.size inst.triples.length⟩ ∈ ThreePartition := by
  classical
  obtain ⟨hq, hk, hbounds, -⟩ := (validThreeDMCheck_iff inst).mp hv
  obtain ⟨-, M, hM⟩ := h3dm
  rw [gadgetNumbers_eq_map_itemList]
  set q := inst.size
  set k := inst.triples.length
  let selIdx : Finset ℕ := (M.map fun t => inst.triples.idxOf t).toFinset
  let realIdx c v := if h : v < q then (exists_unique_selIdx_coord hM c v h).choose else 0
  let dummy c v := (List.range k).filter fun i =>
    decide (i ∉ selIdx ∧ coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) = v)
  let g := forwardAssign q k hq hk selIdx realIdx dummy
  let F (j : Fin (3 * k)) : Finset Item :=
    let c : Fin 3 := ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩
    let v := coordProj c (inst.triples.getD (j.val / 3) ⟨0, 0, 0⟩)
    {Item.core (j.val / 3) c (c.val * q + v),
      Item.link (j.val / 3)
        (if j.val / 3 ∈ selIdx then c else ⟨(c.val + 1) % 3, Nat.mod_lt _ (by decide)⟩),
      Item.vertex (c.val * q + v) (decide (j.val / 3 ∈ selIdx))
        (if j.val / 3 ∈ selIdx then 0 else (dummy c v).idxOf (j.val / 3))}
  have hvlt {i} (hi : i < k) (c : Fin 3) : coordProj c (inst.triples.getD i ⟨0, 0, 0⟩) < q := by
    rw [List.getD_eq_getElem _ _ hi]
    have htb := hbounds _ (List.getElem_mem hi)
    rcases c with ⟨_ | _ | _ | _, _⟩
    exacts [htb.1, htb.2.1, htb.2.2, by omega]
  have hF_sub (j : Fin (3 * k)) : F j ⊆ (itemList inst).toFinset.filter fun x => g x = j :=
    fun x hx => by
      have hi : j.val / 3 < k := by omega
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, List.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact ⟨core_mem_itemList_iff.mpr ⟨hi, rfl⟩,
          Fin.ext (by simp only [g, forwardAssign, hi, ↓reduceDIte]; omega)⟩
      · refine ⟨link_mem_itemList_iff.mpr hi, Fin.ext ?_⟩
        simp only [g, forwardAssign, hi, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      · exact (forwardAssign_vertex_eq_of_mem hM (hq := hq) (hk := hk) hi
            (hvlt hi ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩)).imp_right
          (Eq.trans · (Fin.ext (Nat.div_add_mod j.val 3)))
  have hsum_card : ∑ j : Fin (3 * k), (F j).card =
      ∑ j : Fin (3 * k), ((itemList inst).toFinset.filter fun x => g x = j).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      List.toFinset_card_of_nodup (nodup_itemList inst), length_itemList hv]
    simp [F]
    ring
  have hfiber (j : Fin (3 * k)) :
      ((itemList inst).toFinset.filter fun x => g x = j).sum (itemVal q k) = gadgetTarget q k := by
    rw [← Finset.eq_of_subset_of_card_le (hF_sub j) <|
      ((Finset.sum_eq_sum_iff_of_le fun j' _ => Finset.card_le_card (hF_sub j')).mp
        hsum_card j (Finset.mem_univ j)).ge]
    simpa only [F, decide_eq_true_eq] using forwardAssign_triple_sum (q := q) (by omega)
      (hvlt (by omega) _) ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ (decide (j.val / 3 ∈ selIdx)) _
  refine ⟨ThreePartitionInstance.Valid.mk (show 0 < 3 * k by omega)
    (by simp only [List.length_map, length_itemList hv, k]; omega)
    (by rw [← List.sum_toFinset _ (nodup_itemList inst), ← Finset.sum_fiberwise _ g,
        Finset.sum_congr rfl fun j _ => hfiber j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul])
    (fun _ hs => (List.mem_map.mp hs).elim fun _ ⟨hx, h⟩ =>
      h ▸ itemVal_bounds_of_itemValid hq hk (itemValid_of_mem_itemList hv hx)),
    fun i => g ((itemList inst)[i.val]'(by simpa using i.isLt)),
    fun j => (sum_filter_itemList_eq g j).trans (hfiber j)⟩

/-! ### Fixed edge-case instances and full reduction correctness -/

private theorem yesInstance_mem : yesInstance ∈ ThreePartition :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, fun _ => ⟨0, by decide⟩,
    show ∀ j : Fin yesInstance.numGroups, _ by decide⟩

private theorem noInstance_notMem : noInstance ∉ ThreePartition := by
  have hge : ∀ i : Fin noInstance.numbers.length, 5 ≤ noInstance.numbers[i] := by decide
  rintro ⟨hvalid, assign, hassign⟩
  let i5 : Fin noInstance.numbers.length := ⟨5, by decide⟩
  set F := Finset.univ.filter fun i => assign i = assign i5
  have h5 : i5 ∈ F := by simp [F]
  have hsum_split : 8 + ∑ i ∈ F.erase i5, noInstance.numbers[i] = 17 :=
    (Finset.add_sum_erase F (fun i => noInstance.numbers[i]) h5).trans (hassign (assign i5))
  have hrest_ge : ∑ _i ∈ F.erase i5, (5 : ℕ) ≤ ∑ i ∈ F.erase i5, noInstance.numbers[i] :=
    Finset.sum_le_sum fun i _ => hge i
  rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h5,
    fiber_card_eq_three hvalid hassign (assign i5)] at hrest_ge
  omega

/-- **Correctness of the strong NP-hardness reduction from `ThreeDM` to `ThreePartition`.** -/
theorem toThreePartition_mem_iff (inst : ThreeDMInstance) :
    toThreePartition inst ∈ ThreePartition ↔ inst ∈ ThreeDM := by
  unfold toThreePartition
  split_ifs with hzero hv
  · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hzero
    exact iff_of_true yesInstance_mem ⟨by simp [hzero.2], [],
      by simp [hzero.2], by simp [hzero.1], by simp [hzero.1], by simp [hzero.1]⟩
  · exact ⟨mem_ThreeDM_of_gadget hv, mem_gadget_of_ThreeDM hv⟩
  · refine iff_of_false noInstance_notMem fun ⟨hbounds, M, hM⟩ => ?_
    have hpos : 0 < inst.size := by_contra fun h0 => hzero <| by
      simp [show inst.size = 0 by omega,
        List.eq_nil_iff_forall_not_mem.mpr fun t ht => absurd (hbounds t ht).1 (by omega)]
    obtain ⟨t₀, ht₀⟩ := List.exists_mem_of_length_pos (hM.length_eq.symm ▸ hpos)
    refine hv ((validThreeDMCheck_iff inst).mpr
      ⟨hpos, List.length_pos_of_mem (hM.subset_triples t₀ ht₀), hbounds, fun c u hu => ?_⟩)
    have hperm : (M.map (coordProj c)).Perm (List.range inst.size) := by
      rcases c with ⟨_ | _ | _ | _, _⟩
      exacts [hM.perm_w, hM.perm_x, hM.perm_y, by omega]
    obtain ⟨t, htM, htc⟩ := List.mem_map.mp (hperm.symm.subset (List.mem_range.mpr hu))
    exact List.countP_pos_iff.mpr ⟨t, hM.subset_triples t htM, by simp [htc]⟩

end ThreePartition

/-- `ThreePartition` belongs to NP under binary encoding. -/
theorem ThreePartition_mem_NP : ThreePartition ∈ NP encThreePartition := by
  refine mem_NP_of_check (p := 2 * Polynomial.X ^ 2 + Polynomial.X)
    (Decoder.list Decoder.unary) ThreePartition.computableInPolyTime_check ?_ ?_
  · intro inst g hcheck
    obtain ⟨hvalid, hglen, hglt, hgroups⟩ := (ThreePartition.check_iff inst g).mp hcheck
    refine ⟨hvalid, fun i => ⟨g[i.val]'(by omega), hglt _ (List.getElem_mem _)⟩, fun j =>
      (Finset.sum_congr (Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        rw [List.getD_eq_getElem g 0 (by omega)]) fun _ _ => rfl).trans (hgroups j)⟩
  · intro inst ⟨hvalid, assign, hassign⟩
    let g := List.ofFn fun i : Fin inst.numbers.length => (assign i).val
    refine ⟨g, (ThreePartition.check_iff inst g).mpr ⟨hvalid, by simp [g],
      fun j hj => (List.mem_ofFn.mp hj).elim fun i hi => hi ▸ (assign i).isLt,
      fun j => (Finset.sum_congr (Finset.ext fun i => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        rw [List.getD_eq_getElem g 0 (by simp [g])]
        simp [g]) fun _ _ => rfl).trans (hassign j)⟩, ?_⟩
    have hle_len : inst.numbers.length ≤ (encThreePartition inst).length :=
      (length_le_length_encList encNat inst.numbers).trans
        (encThreePartition_numbers_length_le inst)
    have hlen_enc : (encList encUnary g).length ≤
        inst.numbers.length * (2 * inst.numbers.length + 1) := by
      rw [length_encList]
      simpa [g, List.length_map, List.length_ofFn] using
        List.sum_le_length_nsmul (g.map fun a => 2 * (encUnary a).length + 1)
          (2 * inst.numbers.length + 1) fun a ha => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
            have := (assign i).isLt
            have := hvalid.length_eq
            simp only [encUnary_apply, List.length_replicate]
            omega
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.eval_X]
    nlinarith

private theorem polyTimeReducible_ThreePartition_unary_binary :
    PolyTimeReducible encThreePartitionUnary encThreePartition ThreePartition ThreePartition :=
  ⟨id, ThreePartition.computableInPolyTime_id_unary_to_binary, fun _ => Iff.rfl⟩

/-- `ThreePartition` belongs to NP under unary encoding. -/
theorem ThreePartition_mem_NP_unary : ThreePartition ∈ NP encThreePartitionUnary :=
  polyTimeReducible_ThreePartition_unary_binary.mem_NP ThreePartition_mem_NP

/-- `ThreeDM` reduces to `ThreePartition` in polynomial time under unary encodings. -/
theorem polyTimeReducible_ThreeDM_ThreePartition_unary :
    PolyTimeReducible encThreeDM encThreePartitionUnary ThreeDM ThreePartition :=
  ⟨ThreePartition.toThreePartition, ThreePartition.computableInPolyTime_toThreePartition_unary,
    fun inst => (ThreePartition.toThreePartition_mem_iff inst).symm⟩

/-- **3-Partition is strongly NP-hard** (NP-hard under unary encoding) [GareyJohnson1975]
[GareyJohnson1979]. -/
theorem ThreePartition_npHard_unary : NPHard encThreePartitionUnary ThreePartition :=
  ThreeDM_npHard.trans polyTimeReducible_ThreeDM_ThreePartition_unary

/-- **3-Partition is strongly NP-complete** (NP-complete under unary encoding)
[GareyJohnson1975] [GareyJohnson1979]. -/
theorem ThreePartition_npComplete_unary : NPComplete encThreePartitionUnary ThreePartition :=
  ⟨ThreePartition_mem_NP_unary, ThreePartition_npHard_unary⟩

/-- `ThreePartition` is NP-hard under binary encoding [GareyJohnson1979]. -/
theorem ThreePartition_npHard : NPHard encThreePartition ThreePartition :=
  ThreePartition_npHard_unary.trans polyTimeReducible_ThreePartition_unary_binary

/-- **3-Partition is NP-complete** under binary encoding [GareyJohnson1979]. -/
theorem ThreePartition_npComplete : NPComplete encThreePartition ThreePartition :=
  ⟨ThreePartition_mem_NP, ThreePartition_npHard⟩

end Cslib.Complexity
