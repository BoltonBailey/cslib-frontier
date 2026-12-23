/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.BitGate
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
public import CslibFrontier.Foundations.GroupTheory.Perm.Table
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.FinFlip
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.PermutationTable
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Executable looping colors for single-target gates

The looping split of a word permutation uses two matchings on the words. One flips the target
bit. The other pulls that flip back through the permutation. `bitGateFlipTable` generates the
target-bit flip in little-endian index order. `bitGateLoopingTable` constructs the two matchings'
composite from the permutation and flip tables, using a list search for the inverse lookup.
Two successive flips stay in one color class. Bounded orbit scans choose the least indexed
member of the two classes. A word's color records whether its class contains that member.

`bitGateSplitTables` uses the coloring to tabulate the input and output gates and their
middle permutation. This is the single-target step of a switch constructor for #8457.

## Main results

* `Cslib.bitGateFlipTable_spec`: the table entries agree with the indexed target-bit flip.
* `Cslib.computableInPolyTime_bitGateFlipTable`: native construction of the flip table.
* `Cslib.bitGateLoopingTable_spec`: the constructed table encodes the two successive flips.
* `Cslib.computableInPolyTime_bitGateLoopingTable`: native construction of the even-step table.
* `Cslib.bitGateLoopingColor_ne`: the computed colors differ across both matchings.
* `Cslib.computableInPolyTime_bitGateLoopingColor`: the bounded table scans take native
  polynomial time in the binary entries and query indices, including malformed inputs.
* `Cslib.bitGateSplitTables_spec`: the three tables implement the looping split.
* `Cslib.computableInPolyTime_bitGateSplitTables`: native construction of the three tables.

## References

* [V. E. Beneš, *Optimal rearrangeable multistage connecting networks*][Benes1964].
* [A. Waksman, *A permutation network*][Waksman1968].
-/

public section

namespace Cslib

open Cslib.PermutationTable
open Turing.MultiTapeTM

/-- Tabulate exclusive-or with the target-bit mask on the first `count` indices. The least
significant bit has index zero. -/
@[expose] def bitGateFlipTable (count target : ℕ) : List ℕ :=
  let mask := 2 ^ target
  (List.range count).map (· ^^^ mask)

/-- The XOR table has the requested length and sends each covered little-endian word index
to the index of the word after the target-bit flip. -/
theorem bitGateFlipTable_spec {n : ℕ} (i : Fin n) (count : ℕ) :
    let index (w : Fin n → ZMod 2) := BitString.equivFin n (fun j => BitString.bitEquiv (w j))
    (bitGateFlipTable count i.val).length = count ∧
      ∀ w, (index w).val < count →
        (bitGateFlipTable count i.val).getD (index w).val 0 = (index (flipBit i w)).val := by
  dsimp only
  refine ⟨by simp [bitGateFlipTable], fun w hw => ?_⟩
  let x := BitString.equivFin n (fun j => BitString.bitEquiv (w j))
  let z : Fin (2 ^ n) := BitString.finFlip x i
  rw [bitGateFlipTable, List.getD_eq_getElem _ _ (by simpa using hw)]
  simp only [List.getElem_map, List.getElem_range]
  change z.val = (BitString.equivFin n (fun j => BitString.bitEquiv (flipBit i w j))).val
  apply congrArg Fin.val
  apply (BitString.equivFin n).symm.injective
  rw [Equiv.symm_apply_apply]
  funext j
  rw [BitString.equivFin_symm_apply]
  change ((BitString.equivFin n (fun k => BitString.bitEquiv (w k))).val ^^^
    2 ^ i.val).testBit j.val = BitString.bitEquiv (flipBit i w j)
  rw [Nat.testBit_xor, Nat.testBit_two_pow, BitString.testBit_equivFin]
  by_cases hji : j = i
  · subst j
    rw [flipBit_apply_self, map_add, show BitString.bitEquiv (1 : ZMod 2) = true from rfl]
    simp only [Bool.add_eq_xor, decide_true]
  · have hval : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    simp [hval, flipBit_apply_of_ne hji]

/-- A unary count followed by a unary bit index suffices to construct the binary flip table
in native polynomial time. The binary mask is computed once and captured by the map. -/
theorem computableInPolyTime_bitGateFlipTable :
    ComputableInPolyTime (fun p : ℕ × ℕ => bitGateFlipTable p.1 p.2)
      (encProd encUnary encUnary) (encList encNat) := by
  open ComputableInPolyTime in
  have hmap : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map (· ^^^ p.2))
      (encProd encUnary encNat) (encList encNat) :=
    mapWithInput (encA := encNat) (f := fun (p : ℕ × ℕ) j => j ^^^ p.2)
      (range_binary.comp (by polytime))
      (binary_xor' (by polytime) (by polytime))
  exact hmap.comp (encIn := encProd encUnary encUnary)
    (g := fun p : ℕ × ℕ => (p.1, 2 ^ p.2)) (by polytime)

/-- Tabulate the flip followed by its pullback along the given permutation. Forward lookups
default to zero and the inverse search returns the permutation table length on a miss. -/
@[expose] def bitGateLoopingTable (perm flip : List ℕ) : List ℕ :=
  (List.range perm.length).map fun j => perm.idxOf (flip.getD (perm.getD (flip.getD j 0) 0) 0)

private theorem idxOf_eq_index_symm {α : Type*} {N : ℕ} (π : Equiv.Perm α)
    (idx : α ≃ Fin N) (perm : List ℕ) (hlen : perm.length = N)
    (hperm : ∀ w, perm.getD (idx w).val 0 = (idx (π w)).val) (w : α) :
    perm.idxOf (idx w).val = (idx (π.symm w)).val := by
  let word : Fin perm.length ≃ α := (finCongr hlen).trans idx.symm
  have hget (j : Fin perm.length) : perm[j.val] = (idx (π (word j))).val := by
    have hindex : (idx (word j)).val = j.val := by
      simp [word]
    simpa only [hindex, List.getD_eq_getElem _ _ j.isLt] using hperm (word j)
  have hnodup : perm.Nodup := List.nodup_iff_injective_getElem.mpr fun j k h =>
    word.injective (π.injective (idx.injective (Fin.ext ((hget j).symm.trans (h.trans (hget k))))))
  have hj : (idx (π.symm w)).val < perm.length := hlen.symm ▸ (idx (π.symm w)).isLt
  have he := hperm (π.symm w)
  rw [π.apply_symm_apply, List.getD_eq_getElem _ _ hj] at he
  rw [← he, hnodup.idxOf_getElem _ hj]

/-- If the supplied tables implement the indexed permutation and target-bit flip, the generated
table implements the flip followed by the pulled-back flip. Its length is the number of words. -/
theorem bitGateLoopingTable_spec {n N : ℕ} (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (idx : (Fin n → ZMod 2) ≃ Fin N) (perm flip : List ℕ) (hlen : perm.length = N)
    (hperm : ∀ w, perm.getD (idx w).val 0 = (idx (π w)).val)
    (hflip : ∀ w, flip.getD (idx w).val 0 = (idx (flipBit i w)).val) :
    (bitGateLoopingTable perm flip).length = N ∧
      ∀ w, (bitGateLoopingTable perm flip).getD (idx w).val 0 =
        (idx (π.symm (flipBit i (π (flipBit i w))))).val := by
  unfold bitGateLoopingTable
  refine ⟨by simpa using hlen, fun w => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hlen])]
  simp only [List.getElem_map, List.getElem_range, hflip, hperm,
    idxOf_eq_index_symm π idx perm hlen hperm]

/-- Building the even-step table is native polynomial-time in the two framed lists of binary
entries. The map's clock is the permutation table's length, including on malformed tables. -/
theorem computableInPolyTime_bitGateLoopingTable :
    ComputableInPolyTime (fun p : List ℕ × List ℕ => bitGateLoopingTable p.1 p.2)
      (encProd (encList encNat) (encList encNat)) (encList encNat) := by
  let enc := encProd (encList encNat) (encList encNat)
  have hindices : ComputableInPolyTime (fun p : List ℕ × List ℕ => List.range p.1.length)
      enc (encList encNat) := ComputableInPolyTime.range_binary.comp (by polytime [enc])
  have hp : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.1)
      (encProd enc encNat) (encList encNat) := by polytime [enc]
  have hf : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.1.2)
      (encProd enc encNat) (encList encNat) := by polytime [enc]
  have hstart : ComputableInPolyTime (fun p : (List ℕ × List ℕ) × ℕ => p.2)
      (encProd enc encNat) encNat := by polytime [enc]
  open ComputableInPolyTime in
  exact mapWithInput (f := fun p j => p.1.idxOf (p.2.getD (p.1.getD (p.2.getD j 0) 0) 0))
    hindices (unary_to_binary.comp (idxOfWithInput hp
      (listGetD_binary 0 hf (listGetD_binary 0 hp (listGetD_binary 0 hf hstart)))))

/-- Given an even-step table and two start indices, return whether the first start reaches the
least table index reached from either start. Both scans use the length of the table as their clock.
Search failure uses index zero, so this is total on raw tables and indices. -/
@[expose] def bitGateLoopingColor (table : List ℕ) (start partner : ℕ) : Bool :=
  let first := (List.range table.length).find? fun j =>
    orbitBool table.length table start j || orbitBool table.length table partner j
  orbitBool table.length table start (first.getD 0)

private theorem bitGateLoopingColor_ne_of_sameCycle {α : Type*} {N : ℕ}
    (p : Equiv.Perm α) (idx : α ≃ Fin N) (table : List ℕ) (hlen : table.length = N)
    (ht : ∀ a, table.getD (idx a).val 0 = (idx (p a)).val)
    {x y u v : α} (hx : p.SameCycle x v) (hy : p.SameCycle y u) (hxy : ¬p.SameCycle x y) :
    bitGateLoopingColor table (idx x).val (idx y).val ≠
      bitGateLoopingColor table (idx u).val (idx v).val := by
  let := Fintype.ofEquiv (Fin N) idx.symm
  have hc : Fintype.card α = table.length := (Fintype.card_congr idx).trans (by simp [hlen])
  let visit (a : α) := orbitBool table.length table (idx a).val
  have hvisit (a b : α) : visit a (idx b).val = true ↔ p.SameCycle a b := by
    simpa only [hc, Function.comp_apply, visit] using orbitBool_eq_true_iff p
      (Fin.val_injective.comp idx.injective) table ht a b
  have hindex (r : ℕ) (hr : r < table.length) : ∃ a : α, (idx a).val = r :=
    ⟨idx.symm ⟨r, hlen ▸ hr⟩, congrArg Fin.val (idx.apply_symm_apply _)⟩
  have hsame {a b} (h : p.SameCycle a b) {r} (hr : r < table.length) : visit a r = visit b r := by
    obtain ⟨q, rfl⟩ := hindex r hr
    rw [Bool.eq_iff_iff, hvisit, hvisit]
    exact ⟨h.symm.trans, h.trans⟩
  let pick (a b : α) := (List.range table.length).find? fun r => visit a r || visit b r
  have hswap : pick x y = pick u v := List.find?_congr rfl fun r hr => by
    rw [hsame hx (List.mem_range.mp hr), hsame hy (List.mem_range.mp hr), Bool.or_comm]
  have hm : (idx x).val ∈ List.range table.length := List.mem_range.mpr (hlen.symm ▸ (idx x).isLt)
  cases he : pick x y with
  | none =>
    have hmiss := List.find?_eq_none.mp he _ hm
    rw [(hvisit x x).mpr .rfl, Bool.true_or] at hmiss
    exact False.elim (hmiss rfl)
  | some r =>
    have hr := List.mem_range.mp (List.mem_of_find?_eq_some he)
    have hpick := List.find?_some he
    simp only [Bool.or_eq_true] at hpick
    intro heq
    change visit x ((pick x y).getD 0) = visit u ((pick u v).getD 0) at heq
    rw [← hswap, he, Option.getD_some, ← hsame hy hr] at heq
    have hboth : ¬(visit x r = true ∧ visit y r = true) := by
      obtain ⟨q, rfl⟩ := hindex r hr
      rintro ⟨hqx, hqy⟩
      exact hxy (((hvisit x q).mp hqx).trans ((hvisit y q).mp hqy).symm)
    rcases hpick with h | h
    · exact hboth ⟨h, heq ▸ h⟩
    · exact hboth ⟨heq.symm ▸ h, h⟩

/-- The table of the target-bit flip followed by the pulled-back flip gives a looping coloring.
The same computed function differs on each input pair and on each pulled-back output pair,
as required by the single-target gate split. -/
theorem bitGateLoopingColor_ne {n N : ℕ} (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (idx : (Fin n → ZMod 2) ≃ Fin N) (table : List ℕ) (hlen : table.length = N)
    (ht : ∀ w, table.getD (idx w).val 0 = (idx (π.symm (flipBit i (π (flipBit i w))))).val) :
    let c w := bitGateLoopingColor table (idx w).val (idx (flipBit i w)).val
    (∀ w, c (flipBit i w) ≠ c w) ∧ (∀ w, c (π.symm (flipBit i (π w))) ≠ c w) := by
  have ha : Function.Involutive (flipBit i) := bitGate_bitGate (h := fun _ => 1) (fun _ => rfl)
  let a := ha.toPerm (flipBit i)
  let b := π.trans (a.trans π.symm)
  let p : Equiv.Perm (Fin n → ZMod 2) := b * a
  have hb (w) : b (b w) = w := by
    change π.symm (flipBit i (π (π.symm (flipBit i (π w))))) = w
    rw [π.apply_symm_apply, ha _, π.symm_apply_apply]
  have hpa (w) : p (a w) = b w := congrArg b (ha w)
  have hpb (w) : p (a (b w)) = w := (hpa (b w)).trans (hb w)
  obtain ⟨c, hIn, hOut⟩ := exists_looping_coloring π i
  have hstep : c ∘ p = c := funext fun w =>
    (by decide : ∀ x y z : ZMod 2, x ≠ y → y ≠ z → x = z) _ _ _ (hOut (a w)) (hIn w)
  have hdisj (w) : ¬p.SameCycle w (a w) := by
    intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    apply hIn w
    change c (a w) = c w
    rw [← hk, Equiv.Perm.coe_pow]
    exact congrFun (Function.iterate_invariant hstep k) w
  constructor
  · intro w
    have hs : p.SameCycle w (a (a w)) := (ha w).symm.sameCycle p
    exact (bitGateLoopingColor_ne_of_sameCycle p idx table hlen ht hs .rfl (hdisj w)).symm
  · intro w
    have hs : p.SameCycle w (a (b w)) := by
      simpa only [hpb] using (Equiv.Perm.SameCycle.refl p (a (b w))).apply_left
    have ht' : p.SameCycle (a w) (b w) := by
      simpa only [hpa] using (Equiv.Perm.SameCycle.refl p (a w)).apply_right
    exact (bitGateLoopingColor_ne_of_sameCycle p idx table hlen ht hs ht' (hdisj w)).symm

attribute [local fun_prop] orbitBool_polyTime

/-- The search clock is the encoded table's length. Each scan has a native polynomial cost
in the framed table of binary indices and the two binary start indices. -/
theorem computableInPolyTime_bitGateLoopingColor :
    ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => bitGateLoopingColor x.1 x.2.1 x.2.2)
      (encProd (encList encNat) (encProd encNat encNat)) encBool := by
  let enc := encProd (encList encNat) (encProd encNat encNat)
  have hlist : ComputableInPolyTime (fun x : List ℕ × (ℕ × ℕ) => List.range x.1.length)
      enc (encList encNat) := ComputableInPolyTime.range_binary.comp (by polytime [enc])
  let query (x : List ℕ × (ℕ × ℕ)) (j : ℕ) :=
    orbitBool x.1.length x.1 x.2.1 j || orbitBool x.1.length x.1 x.2.2 j
  have hquery : ComputableInPolyTime (fun x : (List ℕ × (ℕ × ℕ)) × ℕ => query x.1 x.2)
      (encProd enc encNat) encBool := by polytime [enc, query]
  unfold bitGateLoopingColor
  exact orbitBool_polyTime (by polytime) (by polytime) (by polytime)
    ((ComputableInPolyTime.findWithInput (test := query) hlist hquery).optionGetDWithInput
      (ComputableInPolyTime.const 0))

/-- The three tables in application order for a single-target gate split. -/
structure BitGateSplitTables where
  /-- The single-target gate before the middle permutation. -/
  before : List ℕ
  /-- The permutation that preserves the target bit. -/
  middle : List ℕ
  /-- The single-target gate after the middle permutation. -/
  after : List ℕ

/-- Three lists of binary word indices, in application order, with the first two lists framed. -/
enc_structure encBitGateSplitTables : BitGateSplitTables where
  before : (encList encNat),
  middle : (encList encNat),
  after : (encList encNat)

/-- Construct the single-target split tables from a permutation table and a target bit index.
Each outer gate sets the target bit to the looping color, using the preimage for the output
gate. The middle table composes the input gate, the permutation, and the output gate. -/
@[expose] def bitGateSplitTables (perm : List ℕ) (target : ℕ) : BitGateSplitTables :=
  let flip := bitGateFlipTable perm.length target
  let orbit := bitGateLoopingTable perm flip
  let before := (List.range perm.length).map fun j => row flip orbit target j j
  let after := (List.range perm.length).map fun j =>
    row flip orbit target j (perm.idxOf j)
  ⟨before, before.map (fun j => after.getD (perm.getD j 0) 0), after⟩
where
  /-- Set the target bit of `word` to the color of `origin`, using the precomputed tables. -/
  row (flip orbit : List ℕ) (target word origin : ℕ) : ℕ :=
    if word.testBit target = bitGateLoopingColor orbit origin (flip.getD origin 0) then word
    else flip.getD word 0

/-- Each table in a split has the input table's length, even for an arbitrary input list. -/
theorem length_bitGateSplitTables (perm : List ℕ) (target : ℕ) :
    let split := bitGateSplitTables perm target
    split.before.length = perm.length ∧ split.middle.length = perm.length ∧
      split.after.length = perm.length := by
  simp [bitGateSplitTables]

/-- Split entries fit in `width` bits when the table length and target fit that width.
This holds for arbitrary values in the input table. -/
theorem bitGateSplitTables_lt_two_pow (perm : List ℕ) {target width : ℕ}
    (hlen : perm.length ≤ 2 ^ width) (htarget : target < width) :
    let split := bitGateSplitTables perm target
    ∀ table ∈ [split.before, split.middle, split.after], ∀ j ∈ table, j < 2 ^ width := by
  let flip := bitGateFlipTable perm.length target
  let orbit := bitGateLoopingTable perm flip
  have hflip (k : ℕ) : flip.getD k 0 < 2 ^ width := by
    rcases List.getD_mem_or flip k 0 with hk | hk
    · obtain ⟨i, hi, heq⟩ := List.mem_map.mp hk
      rw [← heq]
      exact Nat.xor_lt_two_pow ((List.mem_range.mp hi).trans_le hlen)
        (Nat.pow_lt_pow_right Nat.one_lt_two htarget)
    · rw [hk]
      positivity
  have houter (origin : ℕ → ℕ) {j : ℕ}
      (hj : j ∈ (List.range perm.length).map
        (fun k => bitGateSplitTables.row flip orbit target k (origin k))) :
      j < 2 ^ width := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    unfold bitGateSplitTables.row
    split
    · exact (List.mem_range.mp hk).trans_le hlen
    · exact hflip k
  dsimp only [bitGateSplitTables]
  intro table htable j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at htable
  rcases htable with rfl | rfl | rfl
  · exact houter id hj
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
    rcases List.getD_mem_or _ (perm.getD k 0) 0 with hi | hi
    · exact houter perm.idxOf hi
    · rw [hi]
      positivity
  · exact houter perm.idxOf hj

private theorem bitGateSplitRow_polyTime {α : Type} {enc : α ↪ List Bool}
    {flip orbit : α → List ℕ} {target word origin : α → ℕ}
    (hf : ComputableInPolyTime flip enc (encList encNat))
    (ho : ComputableInPolyTime orbit enc (encList encNat))
    (ht : ComputableInPolyTime target enc encUnary)
    (hw : ComputableInPolyTime word enc encNat)
    (hj : ComputableInPolyTime origin enc encNat) :
    ComputableInPolyTime
      (fun x => bitGateSplitTables.row (flip x) (orbit x) (target x) (word x) (origin x))
      enc encNat := by
  have hc : ComputableInPolyTime
      (fun x => bitGateLoopingColor (orbit x) (origin x) ((flip x).getD (origin x) 0))
      enc encBool := computableInPolyTime_bitGateLoopingColor.comp
    (ho.prod (hj.prod (ComputableInPolyTime.listGetD_binary 0 hf hj)))
  have hnext := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hf hw
  polytime [bitGateSplitTables.row]

/-- Valid input tables produce two single-target gates and a middle permutation that keeps
the target bit and each bit kept by the input permutation. All three tables have the input
length and represent these maps at every little-endian word index. -/
theorem bitGateSplitTables_spec {n : ℕ} (π : Equiv.Perm (Fin n → ZMod 2)) (i : Fin n)
    (perm : List ℕ) (hlen : perm.length = 2 ^ n) :
    let idx := BitString.zmodEquivFin n
    (∀ w, perm.getD (idx w).val 0 = (idx (π w)).val) →
      ∃ A B C : (Fin n → ZMod 2) → Fin n → ZMod 2,
        IsBitGate i A ∧ IsBitGate i C ∧ Function.Bijective B ∧ (∀ w, B w i = w i) ∧
        (∀ j, (∀ w, π w j = w j) → ∀ w, B w j = w j) ∧ (∀ w, π w = A (B (C w))) ∧
        let tables := bitGateSplitTables perm i.val
        tables.before.length = perm.length ∧ tables.middle.length = perm.length ∧
          tables.after.length = perm.length ∧
          ∀ w, tables.before.getD (idx w).val 0 = (idx (C w)).val ∧
            tables.middle.getD (idx w).val 0 = (idx (B w)).val ∧
            tables.after.getD (idx w).val 0 = (idx (A w)).val := by
  intro idx hperm
  let flip := bitGateFlipTable perm.length i.val
  let orbit := bitGateLoopingTable perm flip
  have hbound (w) : (idx w).val < perm.length := hlen.symm ▸ (idx w).isLt
  have hflip (w) : flip.getD (idx w).val 0 = (idx (flipBit i w)).val :=
    (bitGateFlipTable_spec i perm.length).2 w (hbound w)
  have horbit := bitGateLoopingTable_spec π i idx perm flip hlen hperm hflip
  have hcolor := bitGateLoopingColor_ne π i idx orbit horbit.1 horbit.2
  let c w := BitString.bitEquiv.symm (bitGateLoopingColor orbit (idx w).val (idx (flipBit i w)).val)
  let C := bitGate i (fun w => w i + c w)
  let A := bitGate i (fun w => w i + c (π.symm w))
  let B := fun w => A (π (C w))
  have hrow (w origin) : bitGateSplitTables.row flip orbit i.val (idx w).val (idx origin).val =
      (idx (Function.update w i (c origin))).val := by
    have hbit := BitString.testBit_equivFin (fun j => BitString.bitEquiv (w j)) i
    have hc : BitString.bitEquiv (c origin) =
        bitGateLoopingColor orbit (idx origin).val (idx (flipBit i origin)).val :=
      BitString.bitEquiv.apply_symm_apply _
    unfold bitGateSplitTables.row
    rw [show (idx w).val.testBit i.val = BitString.bitEquiv (w i) from hbit, hflip origin, ← hc]
    by_cases he : c origin = w i
    · simp [he, Function.update_eq_self]
    · have hne : BitString.bitEquiv (w i) ≠ BitString.bitEquiv (c origin) :=
        fun h => he (BitString.bitEquiv.injective h.symm)
      rw [ite_eq_right hne, hflip, ZMod.eq_add_one_of_ne he]
      rfl
  let before := (List.range perm.length).map fun j => bitGateSplitTables.row flip orbit i.val j j
  let after := (List.range perm.length).map fun j =>
    bitGateSplitTables.row flip orbit i.val j (perm.idxOf j)
  have hbefore (w) : before.getD (idx w).val 0 = (idx (C w)).val := by
    dsimp only [before]
    rw [List.getD_eq_getElem _ _ (by simpa using hbound w)]
    simp only [List.getElem_map, List.getElem_range, hrow, C, bitGate_eq_update_self_add]
  have hafter (w) : after.getD (idx w).val 0 = (idx (A w)).val := by
    dsimp only [after]
    rw [List.getD_eq_getElem _ _ (by simpa using hbound w)]
    simp only [List.getElem_map, List.getElem_range, idxOf_eq_index_symm π idx perm hlen hperm,
      hrow, A, bitGate_eq_update_self_add]
  have hsplit := bitGate_split_of_looping_coloring π i c
    (fun w he => hcolor.1 w (BitString.bitEquiv.symm.injective he))
    (fun w he => hcolor.2 w (BitString.bitEquiv.symm.injective he))
  obtain ⟨hA, hC, hB, hkeep, hkept, hcompose⟩ := hsplit
  obtain ⟨hlenC, hlenB, hlenA⟩ := length_bitGateSplitTables perm i.val
  refine ⟨A, B, C, hA, hC, hB, hkeep, hkept, hcompose, hlenC, hlenB, hlenA,
    fun w => ⟨hbefore w, ?_, hafter w⟩⟩
  change (before.map fun j => after.getD (perm.getD j 0) 0).getD (idx w).val 0 = (idx (B w)).val
  have hw : (idx w).val < before.length := by simpa [before] using hbound w
  rw [List.getD_eq_getElem _ _ (by simpa using hw), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hw, hbefore, hperm, hafter]

/-- The split constructor runs in native polynomial time in the framed list of binary entries
and the unary target. Row traversals capture the flip and orbit tables, and the middle
traversal captures the two outer tables. -/
theorem computableInPolyTime_bitGateSplitTables :
    ComputableInPolyTime (fun p : List ℕ × ℕ => bitGateSplitTables p.1 p.2)
      (encProd (encList encNat) encUnary) encBitGateSplitTables := by
  open ComputableInPolyTime in
  let encWords := encList encNat
  let encInput := encProd encWords encUnary
  let encContext := encProd encInput (encProd encWords encWords)
  let encRow := encProd encContext encNat
  have hflip := computableInPolyTime_bitGateFlipTable.comp (encIn := encInput)
    (g := fun p : List ℕ × ℕ => (p.1.length, p.2)) (by polytime [encInput, encWords])
  have hperm : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1) encInput encWords :=
    fst encWords encUnary
  have hinput := fst encInput encWords
  have hflipTable := snd encInput encWords
  have horbit := computableInPolyTime_bitGateLoopingTable.comp ((hperm.comp hinput).prod hflipTable)
  have hcontext :=
    (hinput.prod (hflipTable.prod horbit)).comp ((id' (encIn := encInput)).prod hflip)
  have hindices : ComputableInPolyTime (fun p => List.range p.1.1.length)
      encContext encWords := range_binary.comp (by polytime [encContext, encInput, encWords])
  have hf : ComputableInPolyTime (fun p => p.1.2.1) encRow encWords :=
    by polytime [encRow, encContext, encInput, encWords]
  have ho : ComputableInPolyTime (fun p => p.1.2.2) encRow encWords :=
    by polytime [encRow, encContext, encInput, encWords]
  have ht : ComputableInPolyTime (fun p => p.1.1.2) encRow encUnary :=
    by polytime [encRow, encContext, encInput, encWords]
  have hj := snd encContext encNat
  have hinv : ComputableInPolyTime (fun p => p.1.1.1.idxOf p.2) encRow encNat :=
    unary_to_binary.comp (idxOfWithInput (by polytime [encRow, encContext, encInput, encWords]) hj)
  have hbefore := mapWithInput (f := fun p j => bitGateSplitTables.row p.2.1 p.2.2 p.1.2 j j)
    hindices (bitGateSplitRow_polyTime hf ho ht hj hj)
  have hafter := mapWithInput
    (f := fun p j => bitGateSplitTables.row p.2.1 p.2.2 p.1.2 j (p.1.1.idxOf j))
    hindices (bitGateSplitRow_polyTime hf ho ht hj hinv)
  let encTables := encProd encWords (encProd encWords encWords)
  have htables := snd encWords (encProd encWords encWords)
  have hrowTables := fst encTables encNat
  have hmiddle : ComputableInPolyTime (fun p => p.2.1.map fun j => p.2.2.getD (p.1.getD j 0) 0)
      encTables encWords :=
    mapWithInput (f := fun p j => p.2.2.getD (p.1.getD j 0) 0) htables.fst'
      (listGetD_binary 0 (htables.snd'.comp hrowTables)
        (listGetD_binary 0 ((fst encWords (encProd encWords encWords)).comp hrowTables)
          (snd encTables encNat)))
  have hpack := encBitGateSplitTables_mk_polyTime htables.fst' hmiddle htables.snd'
  exact (hpack.comp ((hperm.comp (fst encInput (encProd encWords encWords))).prod
    (hbefore.prod hafter))).comp hcontext

end Cslib
