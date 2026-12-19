/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Points
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.PolyTime.BinaryField
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

import CslibFrontier.Computability.Complexity.Classes.BPP.BinaryFieldDecoding.Internal
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Foundations.Data.Code.SelfCorrection -- shake: keep
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Executable Lagrange Self-Correction over `BinaryField w`

Implements executable majority-of-lines Lagrange self-correction (`Cslib.Complexity.bfSelfCorrect`)
over `Cslib.BinaryField w`, proves simultaneous exponential failure amplification across the entire
domain `(BinaryField w)^m` (`Cslib.Complexity.two_pow_mul_card_filter_bfSelfCorrect_ne_le`), and
certifies uniform polynomial-time computability
(`Cslib.Complexity.computableInPolyTime_bfSelfCorrect`).

## Main definitions

* `Cslib.Complexity.bfSelfCorrect`: executable majority-of-lines Lagrange self-corrector.

## Main results

* `Cslib.Complexity.two_pow_mul_card_filter_bfSelfCorrect_ne_le`: simultaneous self-correction
  over all points with exponentially small failure probability.
* `Cslib.Complexity.computableInPolyTime_bfSelfCorrect`: uniform polynomial-time certificate.

## References

* [R. Impagliazzo, A. Wigderson, *Randomness vs. Time: De-randomization under a Uniform
  Assumption*][ImpagliazzoWigderson2001]
* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
-/

public section

open Turing Turing.MultiTapeTM Finset

namespace Cslib.Complexity

open Cslib Cslib.BitString Cslib.BinaryField Cslib.HardnessEncoding Cslib.Code
open BinaryFieldDecoding.Internal

local notation "𝔅" => BinaryField.basis

/-- Canonical `d + 1` distinct nonzero coordinate nodes of `BinaryField w`. -/
private def bfNonzeroNodes (w d : ℕ) : List (List Bool) :=
  ((BitString.enumList w).filter fun x => !bfIsZero w x).take (d + 1)

/-- Executable Lagrange interpolation along a single direction `dir` through `pt` using nodes
`nodes`. -/
private def bfLagrangeDecode (tab : List (List (List Bool))) (w m : ℕ)
    (nodes : List (List Bool)) (evalG : List (List Bool) → List Bool)
    (pt dir : List (List Bool)) : List Bool :=
  BitString.listXor w (nodes.map fun ν =>
    let wt := lagrangeVal tab w nodes ν (bfZero w)
    let val := evalG ((List.range m).map fun i =>
      bfAdd w (pt.getD i []) (fieldMul tab ν (dir.getD i [])))
    fieldMul tab wt val)

/-- Strict majority element of a list of `w`-bit words, or `bfZero w` if none occurs strictly more
than half the time. -/
private def bfMajority (w : ℕ) (vals : List (List Bool)) : List Bool :=
  (vals.find? fun u => decide (vals.length / 2 < vals.count u)).getD (bfZero w)

/-- **Executable majority-of-lines Lagrange self-corrector over `BinaryField w`**. -/
def bfSelfCorrect (tab : List (List (List Bool))) (w m d : ℕ)
    (evalG : List (List Bool) → List Bool) (dirs : List (List (List Bool)))
    (pt : List (List Bool)) : List Bool :=
  let nodes := bfNonzeroNodes w d
  bfMajority w (dirs.map fun dir => bfLagrangeDecode tab w m nodes evalG pt dir)

private theorem count_add_count_le_length {α : Type*} [BEq α] [LawfulBEq α]
    {u y : α} (hne : u ≠ y) (l : List α) : l.count u + l.count y ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq]
    split_ifs <;> simp_all <;> omega

private theorem bfMajority_eq_of_strict_majority {w : ℕ} {vals : List (List Bool)} {y : List Bool}
    (h : vals.length / 2 < vals.count y) : bfMajority w vals = y := by
  have hy : y ∈ vals := List.count_pos_iff.1 (by omega)
  have hsome : (vals.find? fun u => decide (vals.length / 2 < vals.count u)).isSome :=
    List.find?_isSome.2 ⟨y, hy, decide_eq_true h⟩
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 hsome
  have hu_gt : vals.length / 2 < vals.count u :=
    of_decide_eq_true (List.find?_some (p := fun z => decide (vals.length / 2 < vals.count z)) hu)
  have hu_eq : u = y := by
    by_contra hne
    have hsum := count_add_count_le_length hne vals
    omega
  simp only [bfMajority, hu, Option.getD_some, hu_eq]

private theorem fieldOfBits_bfLagrangeDecode {w m d : ℕ} (hw : 2 ≤ w) (hd : d + 2 ≤ 2 ^ w)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys) :
    let hw0 : w ≠ 0 := by omega
    ∃ ν : Fin (d + 1) ↪ BinaryField w, (∀ i, ν i ≠ 0) ∧
      ∀ x v : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x) (pointToLists hw0 v)) =
        Code.lagrangeDecode ν (fun y => fieldOfBits (𝔅 hw0) (evalG (pointToLists hw0 y))) x v := by
  classical
  have hw0 : w ≠ 0 := by omega
  set nodes := bfNonzeroNodes w d with hnodes_def
  have hlen_filt : ((BitString.enumList w).filter fun u => !bfIsZero w u).length = 2 ^ w - 1 := by
    rw [← List.countP_eq_length_filter, BitString.countP_enumList,
      show (Finset.univ.filter fun u : BitString w => (!bfIsZero w (List.ofFn u)) = true) =
        Finset.univ.erase (0 : BitString w) from Finset.ext fun u => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
            not_bfIsZero_eq_true_iff hw0, fieldOfBits_ofFn hw0,
            map_ne_zero_iff _ (BinaryField.equivBits hw0).symm.injective],
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, BitString.card]
  have hnodes_len : nodes.length = d + 1 := by
    rw [hnodes_def, bfNonzeroNodes, List.length_take, hlen_filt, min_eq_left (by omega)]
  have hnodes_nodup : nodes.Nodup := ((BitString.nodup_enumList w).filter _).take
  have hnodes_sub : ∀ u ∈ nodes, u.length = w ∧ fieldOfBits (𝔅 hw0) u ≠ 0 := fun u hu => by
    have hm := List.mem_filter.1 (List.mem_of_mem_take hu)
    exact ⟨BitString.mem_enumList.1 hm.1, (not_bfIsZero_eq_true_iff hw0 u).1 hm.2⟩
  let vEmb : Fin (d + 1) ↪ List Bool :=
    ⟨fun i => nodes[i.val]'(hnodes_len.symm ▸ i.isLt),
      fun _ _ hij => Fin.ext ((List.Nodup.getElem_inj_iff hnodes_nodup).1 hij)⟩
  have hv_map : (List.finRange (d + 1)).map vEmb = nodes :=
    List.ext_getElem (by simp [hnodes_len]) fun _ _ _ => by
      simp only [List.getElem_map, List.getElem_finRange, vEmb]
      rfl
  let ν : Fin (d + 1) ↪ BinaryField w :=
    ⟨fun i => fieldOfBits (𝔅 hw0) (vEmb i), fun i j hij =>
      vEmb.injective ((fieldOfBits_eq_iff_of_length (𝔅 hw0)
        (hnodes_sub _ (List.getElem_mem _)).1 (hnodes_sub _ (List.getElem_mem _)).1).1 hij)⟩
  refine ⟨ν, fun i => (hnodes_sub _ (List.getElem_mem (hnodes_len.symm ▸ i.isLt))).2,
    fun x v => ?_⟩
  rw [bfLagrangeDecode, fieldOfBits_listXor, List.map_map, ← Fin.sum_univ_getElem,
    Code.lagrangeDecode]
  refine Finset.sum_equiv (finCongr (by simp [hnodes_len])) (fun _ => by simp) fun i _ => ?_
  set i' : Fin (d + 1) := finCongr (by simp [hnodes_len]) i
  simp only [List.getElem_map, Function.comp_apply,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw0)]
  congr 1
  · have hlag := fieldOfBits_lagrangeVal_of_nodes hw (isMulTable_fieldTable hw0) vEmb
      (List.finRange (d + 1)) (List.nodup_finRange (d + 1)) i' (bfZero w)
    rw [hv_map, List.toFinset_finRange, fieldOfBits_bfZero hw0] at hlag
    exact hlag
  · congr 1
    refine hevalG_ext _ _ (funext fun k => ?_)
    have hxk := congrFun (listsToPoint_pointToLists hw0 x) k
    have hvk := congrFun (listsToPoint_pointToLists hw0 v) k
    rw [listsToPoint_pointToLists hw0]
    simp only [listsToPoint, List.getD_map_range _ [] k.isLt, fieldOfBits_bfAdd hw0,
      fieldOfBits_fieldMul (isMulTable_fieldTable hw0), Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ν] at hxk hvk ⊢
    rw [hxk, hvk]
    rfl

private theorem bfLagrangeDecode_bitsToPoint_eq {w m d : ℕ} (hw0 : w ≠ 0)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m hw0 xs = listsToPoint m hw0 ys → evalG xs = evalG ys)
    (x : Fin m → BinaryField w) (u : BitString (m * w)) :
    let ptEquiv : BitString (m * w) ≃ (Fin m → BinaryField w) :=
      (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
    bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (pointToLists hw0 (ptEquiv u)) := by
  intro ptEquiv
  have hbits_to_pt (k : Fin m) :
      fieldOfBits (𝔅 hw0) ((bitsToPoint w m (List.ofFn u)).getD k []) = ptEquiv u k := by
    simp only [bitsToPoint, List.getD_map_range _ [] k.isLt, BitString.listBlock_ofFn,
      fieldOfBits_ofFn hw0, ptEquiv, BitString.pointEquiv_symm_apply]
    rfl
  refine congrArg (BitString.listXor w) (List.map_congr_left fun _ _ =>
    congrArg (fieldMul (fieldTable w) _) (hevalG_ext _ _ (funext fun k => ?_)))
  have h2 := congrFun (listsToPoint_pointToLists hw0 (ptEquiv u)) k
  simp only [listsToPoint, List.getD_map_range _ [] k.isLt, fieldOfBits_bfAdd hw0,
    fieldOfBits_fieldMul (isMulTable_fieldTable hw0), hbits_to_pt] at h2 ⊢
  rw [h2]

private theorem two_pow_mul_card_filter_bfSelfCorrect_ne_pt_le {w m d e : ℕ} (hw0 : w ≠ 0)
    (evalG : List (List Bool) → List Bool) (x : Fin m → BinaryField w) (px : BinaryField w)
    (hgood : 2 * 2 ^ (m * w) ≤ 3 * #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 px)}) :
    let R := 2 * (6 * (m * w + e + 4))
    2 ^ (m * w + e + 4) * #{r : BitString (R * (m * w)) |
      fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
        ((List.range R).map fun j =>
          bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
        (pointToLists hw0 x)) ≠ px} ≤
      2 ^ (R * (m * w)) := by
  classical
  set R_half := 6 * (m * w + e + 4)
  set R := 2 * R_half
  let dirs (r : BitString (R * (m * w))) := (List.range R).map fun j =>
    bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j)
  have hmaj := BitString.two_pow_mul_card_filter_card_filter_block_le (m := m * w)
    (e := m * w + e + 4) (R := R_half) rfl _ hgood
  refine (Nat.mul_le_mul_left _ (Finset.card_le_card fun r hr => ?_)).trans hmaj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  by_contra hgt
  push Not at hgt
  apply hr
  have hcount_gt :
      ((dirs r).map (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x))).length / 2 <
      ((dirs r).map (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
          (pointToLists hw0 x))).count (List.ofFn (BinaryField.equivBits hw0 px)) := by
    rw [List.length_map, List.length_map, List.length_range, List.map_map,
      List.count_eq_countP, List.countP_map, List.countP_range_eq_card_filter,
      show R / 2 = R_half by omega]
    convert hgt using 2
    refine Finset.filter_congr fun j _ => ?_
    simp only [Function.comp_apply, beq_iff_eq, BitString.listBlock_ofFn]
  unfold bfSelfCorrect
  rw [bfMajority_eq_of_strict_majority (w := w) hcount_gt, fieldOfBits_ofFn hw0,
    AddEquiv.symm_apply_apply]

/-- **Exponentially reliable self-correction over ALL points of `(BinaryField w)^m`**:
if `evalG` disagrees with a degree-`d` Reed–Muller codeword `p` on at most `1 / (3 * (d + 1))` of
the domain (`3 * (d + 1) * Δ ≤ 2 ^ (m * w)`), then choosing `R = 2 * (6 * (m * w + e + 4))`
independent random directions (`(R * (m * w))` random bits) makes `bfSelfCorrect` equal `p` at
**every** point `x ∈ (BinaryField w)^m` simultaneously except on at most a `2 ^ (-(e + 4))`
fraction of direction tuples. -/
theorem two_pow_mul_card_filter_bfSelfCorrect_ne_le {w m d e : ℕ} (hw : 2 ≤ w) (hd : d + 2 ≤ 2 ^ w)
    {p : (Fin m → BinaryField w) → BinaryField w} (hp : p ∈ reedMuller (BinaryField w) m d)
    (evalG : List (List Bool) → List Bool)
    (hevalG_ext : ∀ xs ys, listsToPoint m (by omega : w ≠ 0) xs = listsToPoint m (by omega) ys →
      evalG xs = evalG ys)
    (herr : 3 * ((d + 1) * #{y : Fin m → BinaryField w |
      fieldOfBits (𝔅 (by omega : w ≠ 0)) (evalG (pointToLists (by omega) y)) ≠ p y}) ≤
      2 ^ (m * w)) :
    let hw0 : w ≠ 0 := by omega
    let R := 2 * (6 * (m * w + e + 4))
    2 ^ (e + 4) * #{r : BitString (R * (m * w)) |
      ∃ x : Fin m → BinaryField w,
        fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG
          ((List.range R).map fun j =>
            bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j))
          (pointToLists hw0 x)) ≠ p x} ≤
      2 ^ (R * (m * w)) := by
  classical
  have hw0 : w ≠ 0 := by omega
  set R := 2 * (6 * (m * w + e + 4))
  obtain ⟨ν, hν, hlag⟩ := fieldOfBits_bfLagrangeDecode hw hd evalG hevalG_ext
  let ptEquiv : BitString (m * w) ≃ (Fin m → BinaryField w) :=
    (BitString.pointEquiv (BinaryField.equivBits hw0).toEquiv).symm
  let dirs (r : BitString (R * (m * w))) := (List.range R).map fun j =>
    bitsToPoint w m (BitString.listBlock (m * w) (List.ofFn r) j)
  have hgood (x : Fin m → BinaryField w) : 2 * 2 ^ (m * w) ≤ 3 * #{u : BitString (m * w) |
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 (p x))} := by
    let good (u : BitString (m * w)) : Prop :=
      bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
        (pointToLists hw0 x) (bitsToPoint w m (List.ofFn u)) =
        List.ofFn (BinaryField.equivBits hw0 (p x))
    have hbij : #{u : BitString (m * w) | ¬good u} ≤
        #{v : Fin m → BinaryField w |
          fieldOfBits (𝔅 hw0) (bfLagrangeDecode (fieldTable w) w m (bfNonzeroNodes w d) evalG
            (pointToLists hw0 x) (pointToLists hw0 v)) ≠ p x} := by
      refine Finset.card_le_card_of_injOn ptEquiv (fun u hu => ?_) ptEquiv.injective.injOn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, good] at hu ⊢
      intro hEq
      exact hu ((bfLagrangeDecode_bitsToPoint_eq hw0 evalG hevalG_ext x u).trans
        (hEq ▸ (fieldBits_fieldOfBits_of_length (𝔅 hw0) (BitString.length_listXor w _)).symm))
    have hbad_u := hbij.trans
      (by simpa only [hlag x] using Code.card_lagrangeDecode_ne_le ν hν hp _ x)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun u => good u)
    rw [Finset.card_univ, BitString.card] at hsplit
    change 2 * 2 ^ (m * w) ≤ 3 * #{u : BitString (m * w) | good u}
    omega
  let Bad (r : BitString (R * (m * w))) (u : BitString (m * w)) : Prop :=
    fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG (dirs r)
      (pointToLists hw0 (ptEquiv u))) ≠ p (ptEquiv u)
  have hunion := BitString.two_pow_mul_card_filter_exists_le (Bad := Bad) fun u =>
    two_pow_mul_card_filter_bfSelfCorrect_ne_pt_le hw0 evalG (ptEquiv u) (p (ptEquiv u))
      (hgood (ptEquiv u))
  have heq : #{r : BitString (R * (m * w)) | ∃ x : Fin m → BinaryField w,
      fieldOfBits (𝔅 hw0) (bfSelfCorrect (fieldTable w) w m d evalG (dirs r)
        (pointToLists hw0 x)) ≠ p x} = #{r | ∃ u, Bad r u} :=
    congrArg Finset.card (Finset.filter_congr fun r _ =>
      ⟨fun ⟨x, hx⟩ => ⟨ptEquiv.symm x, by simpa only [Bad, Equiv.apply_symm_apply] using hx⟩,
        fun ⟨u, hu⟩ => ⟨ptEquiv u, hu⟩⟩)
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos (m * w))
  calc 2 ^ (m * w) * (2 ^ (e + 4) * _) = 2 ^ (m * w + e + 4) * #{r | ∃ u, Bad r u} := by
        rw [heq, ← mul_assoc, ← pow_add, Nat.add_assoc]
    _ ≤ 2 ^ (m * w) * 2 ^ (R * (m * w)) := hunion

section PolyTime

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

private theorem computableInPolyTime_bfLagrangeDecode {tab : α → List (List (List Bool))}
    {w m : α → ℕ} {nodes : α → List (List Bool)} {evalG : α → List (List Bool) → List Bool}
    {pt dir : α → List (List Bool)}
    (_ : ComputableInPolyTime tab input encTable) (_ : ComputableInPolyTime w input encUnary)
    (_ : ComputableInPolyTime m input encUnary)
    (_ : ComputableInPolyTime nodes input (encList encBits))
    (_ : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (_ : ComputableInPolyTime pt input (encList encBits))
    (_ : ComputableInPolyTime dir input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfLagrangeDecode (tab x) (w x) (m x) (nodes x) (evalG x) (pt x) (dir x))
      input encBits := by
  polytime [bfLagrangeDecode]

/-- **Executable Lagrange self-correction is polynomial-time**, uniformly in any oracle `evalG`
certified jointly with the input, when `2 ^ w` is polynomially bounded. -/
theorem computableInPolyTime_bfSelfCorrect {tab : α → List (List (List Bool))}
    {w m d : α → ℕ} {evalG : α → List (List Bool) → List Bool}
    {dirs : α → List (List (List Bool))} {pt : α → List (List Bool)}
    (htab : ComputableInPolyTime tab input encTable)
    (hw : ComputableInPolyTime w input encUnary)
    (h2w : PolyBounded (fun x => (input x).length) (fun x => 2 ^ w x))
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hevalG : ComputableInPolyTime (fun p : α × List (List Bool) => evalG p.1 p.2)
      (encInputPoint input) encBits)
    (hdirs : ComputableInPolyTime dirs input encTable)
    (hpt : ComputableInPolyTime pt input (encList encBits)) :
    ComputableInPolyTime
      (fun x => bfSelfCorrect (tab x) (w x) (m x) (d x) (evalG x) (dirs x) (pt x))
      input encBits := by
  unfold bfSelfCorrect
  have _ := bitsEnumList_of_polyBounded hw h2w
  have hnodes : ComputableInPolyTime (fun x => bfNonzeroNodes (w x) (d x)) input
      (encList encBits) := by polytime [bfNonzeroNodes]
  have hvals : ComputableInPolyTime (fun x => (dirs x).map fun dir =>
      bfLagrangeDecode (tab x) (w x) (m x) (bfNonzeroNodes (w x) (d x)) (evalG x) (pt x) dir)
      input (encList encBits) :=
    mapWithInput hdirs (computableInPolyTime_bfLagrangeDecode (by polytime) (by polytime)
      (by polytime) (hnodes.comp (fst _ _))
      (hevalG.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))) (by polytime) (by polytime))
  exact (fun {vals : α → List (List Bool)}
      (_ : ComputableInPolyTime vals input (encList encBits)) =>
    (by polytime [bfMajority] : ComputableInPolyTime (fun x => bfMajority (w x) (vals x))
      input encBits)) hvals

end PolyTime

end Cslib.Complexity
