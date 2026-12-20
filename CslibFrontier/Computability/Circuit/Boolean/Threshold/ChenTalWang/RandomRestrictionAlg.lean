/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.MatrixBoundary
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.StructureLemmas
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.CombinatorialLists
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.OptionList
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxCore
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.RangeFold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intermediate random-restriction and column-classification steps for LTFs (after Chen–Tal–Wang)

This module provides **intermediate algorithmic random-restriction, split-half `#SAT`, and
column-classification steps** toward `#16252`, modeled after
[Chen, Tal, Wang, Sections 3–4, Lemmas 3.9 & 4.1, Theorem 4.4][ChenTalWang2026] on native
`Turing.MultiTapeTM` (with `findGoodPartition` built atop this module in `FindPartition.lean`);
these are internal pipeline helpers, not standalone registered cited endpoints:

1. **Canonical coordinate splitting and hardwiring**: `compIndices`, `splitIndexEquiv`,
   `mergeAssign`, `reindexHardwireLTFCode`, `minLTFOnComp`, and `maxLTFOnComp` split `Fin n` into a
   live coordinate subset `I` and its complement `compIndices n I`, certifying exact agreement with
   `WeightedThreshold.ForcedToConst`.
2. **Split-half exact `THR-#SAT` (`thrSharpSAT`, after Lemma 3.9)**: split-half exact `#SAT` for an
   `IntLTFCode` on `m` inputs via LSB radix sort (`BigO.RadixSort`) and a single streaming fold
   (`BigO.StreamFoldFinal`), running in `O(2 ^ ((m + 1) / 2) · poly(m, W))` native `MultiTapeTM`
   time and space.
3. **Uniform `k`-subset random-restriction bound (`exists_good_kSubset_totalNonForced_le`, after
   Lemma 4.1)**: specializes Kane–Williams's gate random restriction lemma
   (`WeightedThreshold.sum_card_not_forcedToConst_ltfEval_le`) to uniform `k`-subsets
   `sublistsOfLen k (List.range n)`, bounding the minimum total non-forced count across
   `gs : List IntLTFCode` by `2 ^ (n - k) · |gs| · (4 k / √n)`.
4. **Column classification (`classifyAllColumns`, after Theorem 4.4)**: outputs the exact partial
   assignment `List (Option Bool)` for all `2 ^ (n - k)` columns `z ∈ allMasks (n - k)` in
   `BitString.equivFin` order, running in `O(2 ^ (n - k) · poly(n, |gs|, W))` native `MultiTapeTM`
   time and space, together with the Markov bad-column bound `countP_badColumns_le`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.compIndices`, `.splitIndexEquiv`, `.mergeAssign`,
  `.reindexHardwireLTFCode`, `.minLTFOnComp`, `.maxLTFOnComp`
* `Cslib.Circuits.Boolean.ChenTalWang.thrSharpSAT`
* `Cslib.Circuits.Boolean.ChenTalWang.classifyAllColumns`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.thrSharpSAT_eq_thrCount`,
  `.computableInO_thrSharpSAT_box`
* `Cslib.Circuits.Boolean.ChenTalWang.exists_good_kSubset_totalNonForced_le`
* `Cslib.Circuits.Boolean.ChenTalWang.agrees_ofOptionList_classifyColumn`,
  `.countP_badColumns_le`, `.computableInO_classifyAllColumns_box`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Sections 3–4, Lemmas 3.9 & 4.1, Theorem 4.4][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Cslib.Circuits.Boolean.WeightedThreshold Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. Canonical coordinate partition, hardwiring, and min/max forcing LTFs -/

/-- Complement indices `[0, …, n - 1] \ I` in ascending order. -/
@[expose] def compIndices (n : ℕ) (I : List ℕ) : List ℕ :=
  (List.range n).filter fun j => !I.contains j

@[simp, scoped grind =]
theorem mem_compIndices_iff {n j : ℕ} {I : List ℕ} :
    j ∈ compIndices n I ↔ j < n ∧ j ∉ I := by
  simp [compIndices]

private theorem nodup_compIndices (n : ℕ) (I : List ℕ) : (compIndices n I).Nodup :=
  List.nodup_range.filter _

/-- For a duplicate-free subset `I` of `[0, …, n - 1]`, `(compIndices n I).length = n - I.length`
and `I.length + (compIndices n I).length = n`. -/
theorem length_compIndices {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n) :
    (compIndices n I).length = n - I.length ∧ I.length + (compIndices n I).length = n := by
  have hcard : (I ++ compIndices n I).length = n := by
    have hnd_app : (I ++ compIndices n I).Nodup :=
      List.nodup_append.mpr ⟨hnd, nodup_compIndices n I, fun a ha b hb hab => by
        subst hab; exact (mem_compIndices_iff.mp hb).2 ha⟩
    have hset : (I ++ compIndices n I).toFinset = (List.range n).toFinset := by
      ext j; simp only [List.mem_toFinset, List.mem_append, mem_compIndices_iff, List.mem_range]
      constructor
      · rintro (hj | ⟨hj, _⟩)
        · exact hlt j hj
        · exact hj
      · intro hj; exact if hI : j ∈ I then Or.inl hI else Or.inr ⟨hj, hI⟩
    rw [← List.toFinset_card_of_nodup hnd_app, hset,
      List.toFinset_card_of_nodup List.nodup_range, List.length_range]
  rw [List.length_append] at hcard
  omega

private theorem splitIndexEquiv_bijective {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) :
    Function.Bijective (Sum.elim
      (fun a : Fin I.length => (⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩ : Fin n))
      (fun b : Fin (compIndices n I).length =>
        (⟨(compIndices n I)[b.val],
          (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩ : Fin n))) := by
  have hinj : Function.Injective (Sum.elim
      (fun a : Fin I.length => (⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩ : Fin n))
      (fun b : Fin (compIndices n I).length =>
        (⟨(compIndices n I)[b.val],
          (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩ : Fin n))) := by
    rintro (a₁ | b₁) (a₂ | b₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (List.nodup_iff_injective_getElem.mp hnd h)
    · exact ((mem_compIndices_iff.mp (List.getElem_mem b₂.isLt)).2
        (h ▸ List.getElem_mem a₁.isLt)).elim
    · exact ((mem_compIndices_iff.mp (List.getElem_mem b₁.isLt)).2
        (h.symm ▸ List.getElem_mem a₂.isLt)).elim
    · exact congrArg Sum.inr (List.nodup_iff_injective_getElem.mp (nodup_compIndices n I) h)
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by
    simp only [Fintype.card_sum, Fintype.card_fin]; exact (length_compIndices hnd hlt).2⟩

/-- Canonical bijection `Fin I.length ⊕ Fin (compIndices n I).length ≃ Fin n` placing live
coordinates `I` in the left summand and complement coordinates `compIndices n I` in the right. -/
noncomputable def splitIndexEquiv (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) : Fin I.length ⊕ Fin (compIndices n I).length ≃ Fin n :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩)
      (fun b => ⟨(compIndices n I)[b.val],
        (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩))
    (splitIndexEquiv_bijective hnd hlt)

/-- Left summand coordinate formula for `splitIndexEquiv`. -/
@[simp]
theorem splitIndexEquiv_inl (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (a : Fin I.length) :
    splitIndexEquiv n I hnd hlt (Sum.inl a) = ⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩ := by
  simp [splitIndexEquiv]

/-- Right summand coordinate formula for `splitIndexEquiv`. -/
@[simp]
theorem splitIndexEquiv_inr (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (b : Fin (compIndices n I).length) :
    splitIndexEquiv n I hnd hlt (Sum.inr b) =
      ⟨(compIndices n I)[b.val], (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩ := by
  simp [splitIndexEquiv]

/-- Merge a live assignment `y` on `I` and a fixed assignment `z` on `compIndices n I` into a full
input `Fin n → Bool`. -/
@[expose] noncomputable def mergeAssign (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) : Fin n → Bool :=
  Sum.elim y z ∘ (splitIndexEquiv n I hnd hlt).symm

/-- `mergeAssign` reads `y a` on live coordinate `I[a.val]`. -/
@[simp]
theorem mergeAssign_live (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool)
    (a : Fin I.length) :
    mergeAssign n I hnd hlt y z ⟨I[a.val], hlt _ (List.getElem_mem a.isLt)⟩ = y a := by
  rw [← splitIndexEquiv_inl n I hnd hlt a, mergeAssign, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl]

/-- `mergeAssign` reads `z b` on complement coordinate `(compIndices n I)[b.val]`. -/
@[simp]
theorem mergeAssign_comp (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool)
    (b : Fin (compIndices n I).length) :
    mergeAssign n I hnd hlt y z
      ⟨(compIndices n I)[b.val], (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).1⟩ = z b := by
  rw [← splitIndexEquiv_inr n I hnd hlt b, mergeAssign, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inr]

/-- Equivalence between split assignments `(y, z)` and full inputs `Fin n → Bool`. -/
@[expose] noncomputable def mergeAssignEquiv (n : ℕ) (I : List ℕ) (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) :
    (Fin I.length → Bool) × (Fin (compIndices n I).length → Bool) ≃ (Fin n → Bool) :=
  (Equiv.sumArrowEquivProdArrow (Fin I.length) (Fin (compIndices n I).length) Bool).symm.trans
    (Equiv.arrowCongr (splitIndexEquiv n I hnd hlt) (Equiv.refl Bool))

@[simp]
theorem mergeAssignEquiv_apply (n : ℕ) (I : List ℕ) (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    mergeAssignEquiv n I hnd hlt (y, z) = mergeAssign n I hnd hlt y z := rfl

/-- The `Finset (Fin n)` of live coordinates listed in `I`. -/
@[expose] def liveFinset (n : ℕ) (I : List ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val ∈ I

@[simp, scoped grind =]
theorem mem_liveFinset {n : ℕ} {I : List ℕ} {i : Fin n} : i ∈ liveFinset n I ↔ i.val ∈ I := by
  simp [liveFinset]

private theorem restrictUpdate_liveFinset_mergeAssign {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (y0 y1 : Fin I.length → Bool)
    (z z1 : Fin (compIndices n I).length → Bool) :
    restrictUpdate (liveFinset n I) (mergeAssign n I hnd hlt y0 z)
      (mergeAssign n I hnd hlt y1 z1) = mergeAssign n I hnd hlt y1 z := by
  funext i
  obtain ⟨u, rfl⟩ := (splitIndexEquiv n I hnd hlt).surjective i
  cases u with
  | inl a => simp [restrictUpdate]
  | inr b => simp [restrictUpdate, (mem_compIndices_iff.mp (List.getElem_mem b.isLt)).2]

/-- Hardwire the live coordinates `I` of `L : IntLTFCode` to bits `y : List Bool` and reindex the
remaining weights onto `compIndices n I`. -/
@[expose] def reindexHardwireLTFCode (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (y : List Bool) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - ((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum }

@[simp, scoped grind =]
theorem weights_length_reindexHardwireLTFCode (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (y : List Bool) :
    (reindexHardwireLTFCode n I L y).weights.length = (compIndices n I).length := by
  simp [reindexHardwireLTFCode]

private theorem sum_weights_mergeAssign {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (y : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    (∑ i : Fin n, if mergeAssign n I hnd hlt y z i then L.weights.getD i.val 0 else 0) =
      (∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0) +
      (∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0) := by
  rw [← Equiv.sum_comp (splitIndexEquiv n I hnd hlt), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mergeAssign, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [mergeAssign, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl

private theorem margin_reindexHardwireLTFCode {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (y : List Bool)
    (z : Fin (compIndices n I).length → Bool) :
    (∑ b : Fin (compIndices n I).length,
        if z b then (reindexHardwireLTFCode n I L y).weights.getD b.val 0 else 0) -
      (reindexHardwireLTFCode n I L y).threshold =
      (∑ i : Fin n, if mergeAssign n I hnd hlt (fun a => y.getD a.val false) z i then
        L.weights.getD i.val 0 else 0) - L.threshold := by
  have hsum_y : ((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum =
      ∑ a : Fin I.length, if y.getD a.val false then L.weights.getD I[a.val] 0 else 0 := by
    rw [List.sum_map_range_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun a _ => by simp [List.getD_eq_getElem?_getD, a.isLt]
  have hsum_z : (∑ b : Fin (compIndices n I).length,
      if z b then (reindexHardwireLTFCode n I L y).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
    Finset.sum_congr rfl fun b _ => by
      simp [reindexHardwireLTFCode, List.getD_eq_getElem?_getD, b.isLt]
  rw [hsum_z, sum_weights_mergeAssign hnd hlt]
  simp only [reindexHardwireLTFCode, hsum_y]
  ring

/-- Exact evaluation of `reindexHardwireLTFCode` as an `ETHR` gate on `compIndices n I`. -/
theorem evalIntETHRCode_reindexHardwireLTFCode {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (y : List Bool)
    (z : Fin (compIndices n I).length → Bool) :
    evalIntETHRCode (compIndices n I).length (reindexHardwireLTFCode n I L y) z =
      evalIntETHRCode n L (mergeAssign n I hnd hlt (fun a => y.getD a.val false) z) := by
  have hm := margin_reindexHardwireLTFCode hnd hlt L y z
  rw [evalIntETHRCode, evalIntETHRCode, decide_eq_decide]
  omega

/-- Bit-width bound on `reindexHardwireLTFCode`. -/
theorem ltfBits_reindexHardwireLTFCode_le {n : ℕ} {I : List ℕ} (L : IntLTFCode)
    (y : List Bool) (hI : I.length ≤ n) :
    ltfBits (reindexHardwireLTFCode n I L y) ≤ ltfBits L + (n + 1).size + 2 := by
  have hw_le : ∀ w : ℤ, w ∈ L.weights → w.natAbs < 2 ^ ltfBits L := fun w hw => by
    have h1 : w.natAbs.size + 1 ≤ ltfBits L :=
      (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) hw).trans (le_max_right _ _)
    exact (Nat.lt_size_self w.natAbs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hget_le : ∀ j : ℕ, (L.weights.getD j 0).natAbs ≤ 2 ^ ltfBits L := fun j => by
    by_cases hj : j < L.weights.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      exact (hw_le _ (List.getElem_mem hj)).le
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
      exact Nat.zero_le _
  have hthr_le : L.threshold.natAbs ≤ 2 ^ ltfBits L :=
    (Nat.lt_size_self L.threshold.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide) (by unfold ltfBits; omega))
  have hsum_abs : (((List.range I.length).map fun pos =>
      if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum).natAbs ≤
      I.length * 2 ^ ltfBits L := by
    refine (List.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le _).trans ?_
    rw [List.map_map]
    calc _ ≤ ((List.range I.length).map fun _ => 2 ^ ltfBits L).sum :=
          List.sum_le_sum fun pos _ => by
            dsimp only [Function.comp_def]; split_ifs
            · exact hget_le _
            · exact Nat.zero_le _
      _ = I.length * 2 ^ ltfBits L := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hthr_new : (reindexHardwireLTFCode n I L y).threshold.natAbs.size + 1 ≤
      ltfBits L + (n + 1).size + 2 := by
    have habs : (reindexHardwireLTFCode n I L y).threshold.natAbs ≤
        (n + 1) * 2 ^ ltfBits L := by
      unfold reindexHardwireLTFCode
      have htri := Int.natAbs_sub_le L.threshold
        (((List.range I.length).map fun pos =>
          if y.getD pos false then L.weights.getD (I.getD pos 0) 0 else 0).sum)
      have hmul : I.length * 2 ^ ltfBits L ≤ n * 2 ^ ltfBits L :=
        Nat.mul_le_mul_right _ hI
      nlinarith
    have hsz : (reindexHardwireLTFCode n I L y).threshold.natAbs.size ≤
        (n + 1).size + ltfBits L := Nat.size_le.mpr (lt_of_le_of_lt habs (by
      rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _)))
    omega
  refine max_le hthr_new (listMax_le fun w hw => ?_)
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
  by_cases hj : j < L.weights.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    have h1 : L.weights[j].natAbs.size + 1 ≤ ltfBits L :=
      (le_listMax (f := fun z : ℤ => z.natAbs.size + 1) (List.getElem_mem hj)).trans
        (le_max_right _ _)
    omega
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]; simp

/-- Complement LTF accepting iff `L` is forced to `true` across all completions on `I`. -/
@[expose] def minLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - (I.map fun i => min (L.weights.getD i 0) 0).sum }

/-- Complement LTF accepting iff `L` is NOT forced to `false` (i.e. some completion on `I` makes
`L` accept). -/
@[expose] def maxLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) : IntLTFCode :=
  { weights := (compIndices n I).map fun j => L.weights.getD j 0
    threshold := L.threshold - (I.map fun i => max (L.weights.getD i 0) 0).sum }

@[simp, scoped grind =]
theorem weights_length_minLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    (minLTFOnComp n I L).weights.length = (compIndices n I).length := by
  simp [minLTFOnComp]

@[simp, scoped grind =]
theorem weights_length_maxLTFOnComp (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    (maxLTFOnComp n I L).weights.length = (compIndices n I).length := by
  simp [maxLTFOnComp]

private theorem sum_compWeights_eq {n : ℕ} {I : List ℕ} (L : IntLTFCode)
    (z : Fin (compIndices n I).length → Bool) (t : ℤ) :
    (∑ b : Fin (compIndices n I).length,
        if z b then ({ weights := (compIndices n I).map fun j => L.weights.getD j 0
                       threshold := t } : IntLTFCode).weights.getD b.val 0 else 0) =
      ∑ b : Fin (compIndices n I).length,
        if z b then L.weights.getD (compIndices n I)[b.val] 0 else 0 :=
  Finset.sum_congr rfl fun b _ => by simp [List.getD_eq_getElem?_getD, b.isLt]

private theorem list_map_sum_eq_fin {I : List ℕ} (f : ℕ → ℤ) :
    (I.map f).sum = ∑ a : Fin I.length, f I[a.val] := by
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i hi _ => by simp

private theorem eval_minLTFOnComp_iff_forall {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (z : Fin (compIndices n I).length → Bool) :
    evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true ↔
      ∀ y : Fin I.length → Bool, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = true := by
  rw [evalIntLTFCode, decide_eq_true_eq, minLTFOnComp, sum_compWeights_eq]
  simp only [evalIntLTFCode, decide_eq_true_eq, list_map_sum_eq_fin,
    sum_weights_mergeAssign hnd hlt]
  constructor
  · intro h y
    have hle : (∑ a : Fin I.length, min (L.weights.getD I[a.val] 0) 0) ≤
        ∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0 :=
      Finset.sum_le_sum fun a _ => by cases y a <;> simp
    omega
  · intro hall
    have hspec := hall fun a => decide (L.weights.getD I[a.val] 0 < 0)
    have heq : (∑ a : Fin I.length, if decide (L.weights.getD I[a.val] 0 < 0) then
        L.weights.getD I[a.val] 0 else 0) =
        ∑ a : Fin I.length, min (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_congr rfl fun a _ => by
        by_cases h : L.weights.getD I[a.val] 0 < 0 <;> simp only [h, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    omega

private theorem eval_maxLTFOnComp_iff_exists {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) (z : Fin (compIndices n I).length → Bool) :
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ↔
      ∃ y : Fin I.length → Bool, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = true := by
  rw [evalIntLTFCode, decide_eq_true_eq, maxLTFOnComp, sum_compWeights_eq]
  simp only [evalIntLTFCode, decide_eq_true_eq, list_map_sum_eq_fin,
    sum_weights_mergeAssign hnd hlt]
  constructor
  · intro h
    refine ⟨fun a => decide (0 < L.weights.getD I[a.val] 0), ?_⟩
    have heq : (∑ a : Fin I.length, if decide (0 < L.weights.getD I[a.val] 0) then
        L.weights.getD I[a.val] 0 else 0) =
        ∑ a : Fin I.length, max (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_congr rfl fun a _ => by
        by_cases h : 0 < L.weights.getD I[a.val] 0 <;> simp only [h, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte] <;> omega
    dsimp only; omega
  · rintro ⟨y, hy⟩
    have hle : (∑ a : Fin I.length, if y a then L.weights.getD I[a.val] 0 else 0) ≤
        ∑ a : Fin I.length, max (L.weights.getD I[a.val] 0) 0 :=
      Finset.sum_le_sum fun a _ => by cases y a <;> simp
    omega

private theorem eval_minLTFOnComp_imp_max (n : ℕ) (I : List ℕ) (L : IntLTFCode)
    (z : Fin (compIndices n I).length → Bool)
    (h : evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true) :
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true := by
  rw [evalIntLTFCode, decide_eq_true_eq] at h ⊢
  dsimp only [minLTFOnComp, maxLTFOnComp] at h ⊢
  have hle : (I.map fun i => min (L.weights.getD i 0) 0).sum ≤
      (I.map fun i => max (L.weights.getD i 0) 0).sum :=
    List.sum_le_sum fun i _ => by omega
  omega

private theorem not_forcedToConst_iff {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) (y0 : Fin I.length → Bool) (z : Fin (compIndices n I).length → Bool) :
    ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) (mergeAssign n I hnd hlt y0 z) ↔
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
      evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false := by
  have hall_eq (c : Bool) : (∀ u, evalIntLTFCode n L
      (restrictUpdate (liveFinset n I) (mergeAssign n I hnd hlt y0 z) u) = c) ↔
      ∀ y, evalIntLTFCode n L (mergeAssign n I hnd hlt y z) = c :=
    ⟨fun h y => by
       simpa [restrictUpdate_liveFinset_mergeAssign hnd hlt] using h (mergeAssign n I hnd hlt y z),
     fun h u => by
       obtain ⟨⟨y1, _⟩, rfl⟩ := (mergeAssignEquiv n I hnd hlt).surjective u
       simpa [mergeAssignEquiv_apply, restrictUpdate_liveFinset_mergeAssign hnd hlt] using h y1⟩
  rw [ForcedToConst, Bool.exists_bool, hall_eq false, hall_eq true, not_or,
    ← Bool.not_eq_true, eval_minLTFOnComp_iff_forall hnd hlt,
    eval_maxLTFOnComp_iff_exists hnd hlt]
  push Not
  simp

/-- Both `minLTFOnComp` and `maxLTFOnComp` preserve the total `L¹` weight-plus-threshold bound
`ltfAbsSum n L`. -/
theorem ltfAbsSum_minMaxLTFOnComp_le {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (L : IntLTFCode) :
    ltfAbsSum (compIndices n I).length (minLTFOnComp n I L) ≤ ltfAbsSum n L ∧
    ltfAbsSum (compIndices n I).length (maxLTFOnComp n I L) ≤ ltfAbsSum n L := by
  have hpart : (I.map fun i => (L.weights.getD i 0).natAbs).sum +
      ((compIndices n I).map fun j => (L.weights.getD j 0).natAbs).sum =
      ((List.range n).map fun i => (L.weights.getD i 0).natAbs).sum := by
    rw [← List.sum_append, ← List.map_append]
    have hperm : (I ++ compIndices n I).Perm (List.range n) := by
      refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun j => ?_
      · exact List.nodup_append.mpr ⟨hnd, nodup_compIndices n I, fun a ha b hb hab => by
          subst hab; exact (mem_compIndices_iff.mp hb).2 ha⟩
      · simp only [List.mem_append, mem_compIndices_iff, List.mem_range]
        exact ⟨fun h => h.elim (hlt j) And.left, fun hj =>
          if hI : j ∈ I then Or.inl hI else Or.inr ⟨hj, hI⟩⟩
    exact (hperm.map _).sum_eq
  have hsum_comp : ((List.range (compIndices n I).length).map fun k =>
      (((compIndices n I).map fun j => L.weights.getD j 0).getD k 0).natAbs).sum =
      ((compIndices n I).map fun j => (L.weights.getD j 0).natAbs).sum := by
    congr 1
    exact List.ext_getElem (by simp) fun k hk _ => by
      simp [List.getD_eq_getElem?_getD, show k < (compIndices n I).length by simpa using hk]
  have habs_map (f : ℤ → ℤ) (hf : ∀ z, (f z).natAbs ≤ z.natAbs) (xs : List ℕ) :
      ((xs.map fun i => f (L.weights.getD i 0)).sum).natAbs ≤
        (xs.map fun i => (L.weights.getD i 0).natAbs).sum := by
    induction xs with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf _) ih)
  have hmin := habs_map (fun z => min z 0) (fun z => by omega) I
  have hmax := habs_map (fun z => max z 0) (fun z => by omega) I
  constructor
  · unfold ltfAbsSum minLTFOnComp; dsimp only; rw [hsum_comp]
    have htri := Int.natAbs_sub_le L.threshold (I.map fun i => min (L.weights.getD i 0) 0).sum
    omega
  · unfold ltfAbsSum maxLTFOnComp; dsimp only; rw [hsum_comp]
    have htri := Int.natAbs_sub_le L.threshold (I.map fun i => max (L.weights.getD i 0) 0).sum
    omega

/-- Binary-tape encoding for an ambient input arity in unary (`encUnary`) paired via `encProd` with
a length-prefixed binary coordinate-subset list (`encList encNat`, each index in standard binary
`encNat`). -/
abbrev encCoordSubset : (ℕ × List ℕ) ↪ List Bool :=
  encProd encUnary (encList encNat)

/-- Polynomial-time computability of `compIndices`. -/
@[fun_prop]
theorem computableInPolyTime_compIndices :
    ComputableInPolyTime (fun p : ℕ × List ℕ => compIndices p.1 p.2)
      encCoordSubset (encList encNat) := by
  let encP := encProd encUnary (encList encNat)
  have hrange : ComputableInPolyTime (fun p : ℕ × List ℕ => List.range p.1) encP (encList encNat) :=
    ComputableInPolyTime.range_binary' (ComputableInPolyTime.fst _ _)
  have htest : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ => !q.1.2.contains q.2)
      (encProd encP encNat) encBool :=
    bool_not.comp (ComputableInPolyTime.contains (by polytime) (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.filterWithInput hrange htest

private theorem computableInPolyTime_weightGetD {α : Type} {encA : α ↪ List Bool}
    {g : α → IntLTFCode} (hg : ComputableInPolyTime g encA encIntLTFCode) :
    ComputableInPolyTime (fun q : α × ℕ => (g q.1).weights.getD q.2 0)
      (encProd encA encNat) encIntBin := by
  have _ := hg
  simpa only [List.getD_eq_getElem?_getD] using
    optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
      (by polytime : ComputableInPolyTime (fun q : α × ℕ => (g q.1).weights)
        (encProd encA encNat) (encList encIntBin))
      (ComputableInPolyTime.snd encA encNat)) (const (encOut := encIntBin) (0 : ℤ))

private theorem computableInPolyTime_compWeights {γ : Type} {encIn : γ ↪ List Bool}
    {sub : γ → ℕ × List ℕ} {g : γ → IntLTFCode}
    (hsub : ComputableInPolyTime sub encIn encCoordSubset)
    (hg : ComputableInPolyTime g encIn encIntLTFCode) :
    ComputableInPolyTime
      (fun p => (compIndices (sub p).1 (sub p).2).map fun j => (g p).weights.getD j 0)
      encIn (encList encIntBin) :=
  ComputableInPolyTime.mapWithInput (computableInPolyTime_compIndices.comp hsub)
    (computableInPolyTime_weightGetD hg)

/-- Polynomial-time computability of `reindexHardwireLTFCode`. -/
@[fun_prop]
theorem computableInPolyTime_reindexHardwireLTFCode :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (IntLTFCode × List Bool) =>
        reindexHardwireLTFCode p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd encCoordSubset (encProd encIntLTFCode encBits))
      encIntLTFCode := by
  let P := (ℕ × List ℕ) × (IntLTFCode × List Bool)
  let encP := encProd (encProd encUnary (encList encNat)) (encProd encIntLTFCode encBits)
  have hgetW := computableInPolyTime_weightGetD (encA := encP) (g := fun p : P => p.2.1)
    (by polytime)
  have hwts := computableInPolyTime_compWeights (encIn := encP)
    (ComputableInPolyTime.fst _ _) (by polytime : ComputableInPolyTime (fun p : P => p.2.1) _ _)
  have hrangeI : ComputableInPolyTime (fun p : P => List.range p.1.2.length)
      encP (encList encUnary) :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp (by polytime))
  have hbit : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD q.2 false)
      (encProd encP encUnary) encBool :=
    bitsGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) false
  have hwI : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.weights.getD (q.1.1.2.getD q.2 0) 0)
      (encProd encP encUnary) encIntBin :=
    hgetW.comp ((ComputableInPolyTime.fst _ _).prod
      (ComputableInPolyTime.listGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) 0))
  have hsum : ComputableInPolyTime (fun p : P => ((List.range p.1.2.length).map fun pos =>
      if p.2.2.getD pos false then p.2.1.weights.getD (p.1.2.getD pos 0) 0 else 0).sum)
      encP encIntBin :=
    intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP) hrangeI
      (ComputableInPolyTime.ite hbit hwI (const (encOut := encIntBin) (0 : ℤ))))
  have _ := hwts
  have _ := hsum
  unfold reindexHardwireLTFCode
  polytime

private theorem computableInPolyTime_minMaxLTFOnComp (isMax : Bool) :
    ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × IntLTFCode =>
        if isMax then maxLTFOnComp p.1.1 p.1.2 p.2 else minLTFOnComp p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encNat)) encIntLTFCode) encIntLTFCode := by
  let P := (ℕ × List ℕ) × IntLTFCode
  let encP := encProd (encProd encUnary (encList encNat)) encIntLTFCode
  have hgetW := computableInPolyTime_weightGetD (encA := encP) (g := fun p : P => p.2)
    (by polytime)
  have hwts := computableInPolyTime_compWeights (encIn := encP)
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)
  have hterm : ComputableInPolyTime
      (fun q : P × ℕ =>
        if isMax then max (q.1.2.weights.getD q.2 0) 0 else min (q.1.2.weights.getD q.2 0) 0)
      (encProd encP encNat) encIntBin := by
    cases isMax
    · exact (ComputableInPolyTime.ite (intBin_le' hgetW (const (0 : ℤ))) hgetW
        (const (0 : ℤ))).of_enc_eq fun q => congrArg encIntBin (by
          by_cases h : q.1.2.weights.getD q.2 0 ≤ 0 <;>
            simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)
    · exact (ComputableInPolyTime.ite (intBin_le' (const (0 : ℤ)) hgetW) hgetW
        (const (0 : ℤ))).of_enc_eq fun q => congrArg encIntBin (by
          by_cases h : 0 ≤ q.1.2.weights.getD q.2 0 <;>
            simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega)
  have hsum := intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP)
    (f := fun (p : P) (i : ℕ) =>
      if isMax then max (p.2.weights.getD i 0) 0 else min (p.2.weights.getD i 0) 0)
    (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encNat)) hterm)
  have hthr := intBin_sub.comp ((by polytime : ComputableInPolyTime
    (fun p : P => p.2.threshold) encP encIntBin).prod hsum)
  exact (hwts.prod hthr).of_enc_eq fun p => by cases isMax <;> rfl

/-- Polynomial-time computability of `minLTFOnComp`. -/
@[fun_prop]
theorem computableInPolyTime_minLTFOnComp :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × IntLTFCode => minLTFOnComp p.1.1 p.1.2 p.2)
      (encProd encCoordSubset encIntLTFCode) encIntLTFCode :=
  computableInPolyTime_minMaxLTFOnComp false

/-- Polynomial-time computability of `maxLTFOnComp`. -/
@[fun_prop]
theorem computableInPolyTime_maxLTFOnComp :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × IntLTFCode => maxLTFOnComp p.1.1 p.1.2 p.2)
      (encProd encCoordSubset encIntLTFCode) encIntLTFCode :=
  computableInPolyTime_minMaxLTFOnComp true

/-! ### 2. Lemma 3.9: Split-half exact `THR-#SAT` via LSB radix sort -/

/-- Weighted sum of `L` over slice `[off, off + len)` evaluated on bit-list `bs`. -/
@[expose] def ltfSliceSum (off len : ℕ) (L : IntLTFCode) (bs : List Bool) : ℤ :=
  ((List.range len).map fun j =>
    if bs.getD j false then L.weights.getD (off + j) 0 else 0).sum

/-- Exact number of accepting inputs of `L : IntLTFCode` on `Fin m → Bool`. -/
@[expose] def thrCount (m : ℕ) (L : IntLTFCode) : ℕ :=
  #{x : Fin m → Bool | evalIntLTFCode m L x = true}

private theorem natAbs_ltfSliceSum_le {m off len : ℕ} (hlen : off + len ≤ m) (L : IntLTFCode)
    (bs : List Bool) :
    (ltfSliceSum off len L bs).natAbs ≤
      ((List.range m).map fun i => (L.weights.getD i 0).natAbs).sum := by
  refine (List.le_sum_of_subadditive Int.natAbs Int.natAbs_zero.le Int.natAbs_add_le _).trans ?_
  rw [List.map_map, List.sum_map_range_eq_sum_range, List.sum_map_range_eq_sum_range]
  have hle : (∑ j ∈ Finset.range len,
      (if bs.getD j false then L.weights.getD (off + j) 0 else 0).natAbs) ≤
      ∑ j ∈ Finset.range len, (L.weights.getD (off + j) 0).natAbs :=
    Finset.sum_le_sum fun j _ => by split_ifs <;> simp
  refine hle.trans ?_
  have hmap : (∑ j ∈ Finset.range len, (L.weights.getD (off + j) 0).natAbs) =
      ∑ i ∈ (Finset.range len).map ⟨(off + ·), add_right_injective off⟩,
        (L.weights.getD i 0).natAbs :=
    (Finset.sum_map (Finset.range len) ⟨(off + ·), add_right_injective off⟩
      (fun i => (L.weights.getD i 0).natAbs)).symm
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_range.mpr
        (by simp only [Function.Embedding.coeFn_mk]; have := Finset.mem_range.mp hj; omega))
    (fun _ _ _ => Nat.zero_le _)

/-- Shifted non-negative half-sum keys for split-half `THR-#SAT` (`valA`, `valB ∈ [0, 2M]`). -/
@[expose] def thrValA (m M : ℕ) (L : IntLTFCode) (u : List Bool) : ℕ :=
  (ltfSliceSum 0 (m / 2) L u + (M : ℤ)).toNat

/-- Upper-half threshold query key `(L.threshold - sumB(v) + M).toNat`. -/
@[expose] def thrValB (m M : ℕ) (L : IntLTFCode) (v : List Bool) : ℕ :=
  (L.threshold - ltfSliceSum (m / 2) (m - m / 2) L v + (M : ℤ)).toNat

/-- Range and inequality equivalence for `thrValA` and `thrValB` when `ltfAbsSum m L ≤ M`. -/
theorem thrValAB_spec {m M : ℕ} {L : IntLTFCode} (hM : ltfAbsSum m L ≤ M) (u v : List Bool) :
    thrValA m M L u ≤ 2 * M ∧ thrValB m M L v ≤ 2 * M ∧
    (thrValB m M L v ≤ thrValA m M L u ↔
      L.threshold ≤ ltfSliceSum 0 (m / 2) L u + ltfSliceSum (m / 2) (m - m / 2) L v) := by
  have ha := natAbs_ltfSliceSum_le (m := m) (off := 0) (len := m / 2) (by omega) L u
  have hb := natAbs_ltfSliceSum_le (m := m) (off := m / 2) (len := m - m / 2) (by omega) L v
  unfold ltfAbsSum at hM
  have ha_z : |ltfSliceSum 0 (m / 2) L u| ≤ (M : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (ha.trans (by omega))
  have hb_z : |L.threshold - ltfSliceSum (m / 2) (m - m / 2) L v| ≤ (M : ℤ) := by
    have htri := Int.natAbs_sub_le L.threshold (ltfSliceSum (m / 2) (m - m / 2) L v)
    rw [← Int.natCast_natAbs]; exact_mod_cast (htri.trans (by omega))
  rw [abs_le] at ha_z hb_z
  unfold thrValA thrValB
  refine ⟨by omega, by omega, by omega⟩

/-- Express `thrCount m L` as the double count over `allMasks (m / 2)` and `allMasks (m - m / 2)`.
-/
theorem thrCount_eq_sum_masks {m M : ℕ} {L : IntLTFCode} (hM : ltfAbsSum m L ≤ M) :
    thrCount m L =
      ((allMasks (m / 2)).map fun u =>
        (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)).sum := by
  let m₁ := m / 2; let m₂ := m - m / 2
  let e : (Fin (2 ^ m₁) × Fin (2 ^ m₂)) ≃ (Fin m → Bool) :=
    ((BitString.equivFin m₁).symm.prodCongr (BitString.equivFin m₂).symm).trans
      ((Equiv.sumArrowEquivProdArrow (Fin m₁) (Fin m₂) Bool).symm.trans
        (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega : m₁ + m₂ = m)))
          (Equiv.refl Bool)))
  have hev : ∀ (a : Fin (2 ^ m₁)) (b : Fin (2 ^ m₂)),
      evalIntLTFCode m L (e (a, b)) =
        decide (thrValB m M L (lowBits m₂ b.val) ≤ thrValA m M L (lowBits m₁ a.val)) := by
    intro a b
    rw [evalIntLTFCode, decide_eq_decide, (thrValAB_spec hM _ _).2.2]
    have hsum : (∑ i : Fin m, if e (a, b) i then L.weights.getD i.val 0 else 0) =
        ltfSliceSum 0 m₁ L (lowBits m₁ a.val) + ltfSliceSum m₁ m₂ L (lowBits m₂ b.val) := by
      rw [← Equiv.sum_comp (finSumFinEquiv.trans (finCongr (by omega : m₁ + m₂ = m))),
        Fintype.sum_sum_type]
      unfold ltfSliceSum
      rw [List.sum_map_range_eq_sum_range, List.sum_map_range_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
      · simp [e, lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, i.isLt]
      · simp [e, lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, i.isLt]
    rw [hsum]
  rw [thrCount, ← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeEquiv e.symm
    (q := fun p : Fin (2 ^ m₁) × Fin (2 ^ m₂) =>
      decide (thrValB m M L (lowBits m₂ p.2.val) ≤ thrValA m M L (lowBits m₁ p.1.val)) = true)
    fun x => by
      have := hev (e.symm x).1 (e.symm x).2
      simp only [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [this]), Fintype.card_subtype]
  have hprod : #{p : Fin (2 ^ m₁) × Fin (2 ^ m₂) |
      decide (thrValB m M L (lowBits m₂ p.2.val) ≤ thrValA m M L (lowBits m₁ p.1.val)) = true} =
      ∑ a : Fin (2 ^ m₁), #{b : Fin (2 ^ m₂) |
        decide (thrValB m M L (lowBits m₂ b.val) ≤ thrValA m M L (lowBits m₁ a.val)) = true} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [hprod, allMasks_eq (m / 2), List.map_map, List.sum_map_range_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [Function.comp_def]
  rw [allMasks_eq, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun b _ => b.val) (fun b hb => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp_def]
    exact ⟨b.isLt, hb⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun j hj => by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
      exact ⟨⟨j, hj.1⟩, by simpa using hj.2, rfl⟩)

/-- Pure counting lemma for ascending bucket scan over `t ∈ [0, 2M]`: given counts `cB t` of
`B`-records and `cA t` of `A`-records at value `t`, accumulating `seenB += cB t` then
`total += cA t * seenB` yields `(∑_{t ≤ 2M} cB t, ∑_{u} countP (valB ≤ valA u))`. -/
theorem foldl_bucket_scan (m M : ℕ) (L : IntLTFCode) (T : ℕ) :
    (List.range T).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
      let sb := st.1 + ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = t))
      (sb, st.2 + ((allMasks (m / 2)).countP fun u => decide (thrValA m M L u = t)) * sb)) (0, 0) =
    ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T),
      ((allMasks (m / 2)).map fun u =>
        if thrValA m M L u < T then
          (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
        else 0).sum) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    dsimp only
    have hB : ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T)) +
        ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = T)) =
        (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T + 1) := by
      clear ih
      induction allMasks (m - m / 2) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.countP_cons]
        by_cases h1 : thrValB m M L v < T <;> by_cases h2 : thrValB m M L v = T
        · omega
        · have h3 : thrValB m M L v < T + 1 := by omega
          simp only [h1, h2, h3, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
        · rw [h2]
          simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte, decide_true,
            Nat.lt_succ_self]
          omega
        · have h3 : ¬ thrValB m M L v < T + 1 := by omega
          simp only [h1, h2, h3, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
    refine Prod.ext hB ?_
    rw [hB]
    set S := (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v < T + 1)
    have hstep : ∀ (xs : List (List Bool)),
        (xs.map fun u => if thrValA m M L u < T then
            (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
          else 0).sum + (xs.countP fun u => decide (thrValA m M L u = T)) * S =
        (xs.map fun u => if thrValA m M L u < T + 1 then
            (allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v ≤ thrValA m M L u)
          else 0).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons u us ihu =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq]
        by_cases h1 : thrValA m M L u < T
        · have h2 : thrValA m M L u ≠ T := by omega
          have h3 : thrValA m M L u < T + 1 := by omega
          simp only [h1, h2, h3, ↓reduceIte, add_zero]; omega
        · by_cases h2 : thrValA m M L u = T
          · have hS : ((allMasks (m - m / 2)).countP fun v =>
                decide (thrValB m M L v ≤ thrValA m M L u)) = S := by
              rw [h2]
              exact List.countP_congr fun v _ => by simp only [decide_eq_true_eq]; omega
            rw [hS]
            simp only [h2, lt_irrefl, Nat.lt_succ_self, ↓reduceIte]
            rw [Nat.add_mul, Nat.one_mul]; omega
          · have h3 : ¬ thrValA m M L u < T + 1 := by omega
            simp only [h1, h2, h3, ↓reduceIte, add_zero, zero_add]; exact ihu
    exact hstep (allMasks (m / 2))

private def thrSplitRecs (m M bVal : ℕ) (L : IntLTFCode) : List (List Bool × Bool) :=
  ((allMasks (m - m / 2)).map fun v => (lowBits bVal (2 * thrValB m M L v), false)) ++
  ((allMasks (m / 2)).map fun u => (lowBits bVal (2 * thrValA m M L u + 1), true))

private def thrSharpSATStep (s : ℕ × ℕ) (r : List Bool × Bool) : ℕ × ℕ :=
  if r.2 then (s.1, s.2 + s.1) else (s.1 + 1, s.2)

/-- Intermediate split-half `#SAT` helper (after [ChenTalWang2026], Lemma 3.9): exact `#SAT` for a
single `IntLTFCode` on `m` inputs via split-half LSB radix sort and a single scan. -/
def thrSharpSAT (m : ℕ) (L : IntLTFCode) : ℕ :=
  let M := ltfAbsSum m L
  let bVal := (4 * M + 2).size
  ((radixSortLSB bVal (thrSplitRecs m M bVal L)).foldl thrSharpSATStep (0, 0)).2

private theorem foldl_thrSharpSATStep_const {α : Type*} (b : Bool) (l : List (α × Bool))
    (hb : ∀ r ∈ l, r.2 = b) (s : ℕ × ℕ) :
    l.foldl (fun st r => if r.2 then (st.1, st.2 + st.1) else (st.1 + 1, st.2)) s =
      if b then (s.1, s.2 + l.length * s.1) else (s.1 + l.length, s.2) := by
  induction l generalizing s with
  | nil => cases b <;> simp
  | cons r rs ih =>
    have hr : r.2 = b := hb r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.2 = b := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, hr, List.length_cons]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [ih hrs]
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      exact ⟨by omega, trivial⟩
    · rw [ih hrs]
      simp only [↓reduceIte, Prod.mk.injEq]
      exact ⟨trivial, by nlinarith⟩

/-- Exactness of `thrSharpSAT` (a step of Lemma 3.9): `thrSharpSAT m L = thrCount m L`. -/
theorem thrSharpSAT_eq_thrCount (m : ℕ) (L : IntLTFCode) :
    thrSharpSAT m L = thrCount m L := by
  let M := ltfAbsSum m L
  let bVal := (4 * M + 2).size
  have hpow : 4 * M + 2 < 2 ^ bVal := Nat.lt_size_self (4 * M + 2)
  have htrunc : radixSortLSB bVal (thrSplitRecs m M bVal L) =
      (List.range (2 * (2 * M + 1))).flatMap fun k =>
        (thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == k := by
    rw [radixSortLSB_eq]
    refine flatMap_range_drop_tail (by omega) _ fun k hk _ =>
      List.filter_eq_nil_iff.mpr fun r hr => ?_
    simp only [thrSplitRecs, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨v, _, rfl⟩ | ⟨u, _, rfl⟩
    · have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
      rw [evalBits_lowBits _ _ (by omega)]
      simp [show 2 * thrValB m M L v ≠ k by omega]
    · have hu := (thrValAB_spec (M := M) le_rfl u []).1
      rw [evalBits_lowBits _ _ (by omega)]
      simp [show 2 * thrValA m M L u + 1 ≠ k by omega]
  have hfold : ((radixSortLSB bVal (thrSplitRecs m M bVal L)).foldl thrSharpSATStep (0, 0)) =
      (List.range (2 * M + 1)).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
        let sb := st.1 + ((allMasks (m - m / 2)).countP fun v => decide (thrValB m M L v = t))
        (sb, st.2 + ((allMasks (m / 2)).countP fun u => decide (thrValA m M L u = t)) * sb))
        (0, 0) := by
    rw [htrunc, Cslib.ForMathlib.List.foldl_range_two_mul]
    have hcongr : ∀ (l : List ℕ) (f₁ f₂ : (ℕ × ℕ) → ℕ → ℕ × ℕ) (init : ℕ × ℕ),
        (∀ s t, t ∈ l → f₁ s t = f₂ s t) → l.foldl f₁ init = l.foldl f₂ init := by
      intro l f₁ f₂
      induction l with
      | nil => intro _ _; rfl
      | cons a t ih =>
        intro init h
        simp only [List.foldl_cons, h init a (List.mem_cons_self ..)]
        exact ih _ fun s x hx => h s x (List.mem_cons_of_mem _ hx)
    refine hcongr _ _ _ (0, 0) fun s t ht => ?_
    have ht_lt : t < 2 * M + 1 := List.mem_range.mp ht
    rw [List.foldl_append]
    have hfe : ((thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == 2 * t) =
        ((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).map
          fun v => (lowBits bVal (2 * thrValB m M L v), false) := by
      simp only [thrSplitRecs, List.filter_append, List.filter_map, Function.comp_def]
      have hnil : ((allMasks (m / 2)).filter fun u =>
          evalBits bVal (lowBits bVal (2 * thrValA m M L u + 1)) == 2 * t) = [] :=
        List.filter_eq_nil_iff.mpr fun u _ => by
          have hu := (thrValAB_spec (M := M) le_rfl u []).1
          rw [evalBits_lowBits _ _ (by omega)]
          simp [show 2 * thrValA m M L u + 1 ≠ 2 * t by omega]
      rw [hnil, List.map_nil, List.append_nil]
      congr 1
      refine List.filter_congr fun v _ => ?_
      have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
      rw [evalBits_lowBits _ _ (by omega), Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      omega
    have hfo : ((thrSplitRecs m M bVal L).filter fun r => evalBits bVal r.1 == 2 * t + 1) =
        ((allMasks (m / 2)).filter fun u => decide (thrValA m M L u = t)).map
          fun u => (lowBits bVal (2 * thrValA m M L u + 1), true) := by
      simp only [thrSplitRecs, List.filter_append, List.filter_map, Function.comp_def]
      have hnil : ((allMasks (m - m / 2)).filter fun v =>
          evalBits bVal (lowBits bVal (2 * thrValB m M L v)) == 2 * t + 1) = [] :=
        List.filter_eq_nil_iff.mpr fun v _ => by
          have hv := (thrValAB_spec (M := M) le_rfl [] v).2.1
          rw [evalBits_lowBits _ _ (by omega)]
          simp [show 2 * thrValB m M L v ≠ 2 * t + 1 by omega]
      rw [hnil, List.map_nil, List.nil_append]
      congr 1
      refine List.filter_congr fun u _ => ?_
      have hu := (thrValAB_spec (M := M) le_rfl u []).1
      rw [evalBits_lowBits _ _ (by omega), Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      omega
    rw [hfe, hfo]
    unfold thrSharpSATStep
    have hc1 := foldl_thrSharpSATStep_const false
      (((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).map
        fun v => (lowBits bVal (2 * thrValB m M L v), false))
      (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl) s
    have hc2 := foldl_thrSharpSATStep_const true
      (((allMasks (m / 2)).filter fun u => decide (thrValA m M L u = t)).map
        fun u => (lowBits bVal (2 * thrValA m M L u + 1), true))
      (fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; rfl)
      (s.1 + ((allMasks (m - m / 2)).filter fun v => decide (thrValB m M L v = t)).length, s.2)
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_map] at hc1 hc2
    rw [hc1, hc2, List.countP_eq_length_filter, List.countP_eq_length_filter]
  unfold thrSharpSAT
  dsimp only [M, bVal] at hfold ⊢
  rw [hfold, foldl_bucket_scan m M L (2 * M + 1), thrCount_eq_sum_masks (M := M) le_rfl]
  dsimp only
  congr 1
  refine List.map_congr_left fun u _ => ?_
  have hu := (thrValAB_spec (M := M) le_rfl u []).1
  simp [show thrValA m M L u < 2 * M + 1 by omega]

/-- Polynomial-time computability of `ltfSliceSum`. -/
@[fun_prop]
theorem computableInPolyTime_ltfSliceSum :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (IntLTFCode × List Bool) => ltfSliceSum p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)) encIntBin := by
  let P := (ℕ × ℕ) × (IntLTFCode × List Bool)
  let encP := encProd (encProd encNat encUnary) (encProd encIntLTFCode encBits)
  have hrange : ComputableInPolyTime (fun p : P => List.range p.1.2) encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (by polytime)
  have hbit : ComputableInPolyTime (fun q : P × ℕ => q.1.2.2.getD q.2 false)
      (encProd encP encUnary) encBool :=
    bitsGetDWithInput (by polytime) (ComputableInPolyTime.snd _ _) false
  have hidx : ComputableInPolyTime (fun q : P × ℕ => q.1.1.1 + q.2)
      (encProd encP encUnary) encNat :=
    binary_add.comp ((by polytime : ComputableInPolyTime (fun q : P × ℕ => q.1.1.1)
      (encProd encP encUnary) encNat).prod (unary_to_binary.comp (ComputableInPolyTime.snd _ _)))
  have hgetW : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.weights.getD (q.1.1.1 + q.2) 0)
      (encProd encP encUnary) encIntBin := by
    simpa only [List.getD_eq_getElem?_getD] using
      optionGetDWithInput (listGetElem?_binary_with (encA := encIntBin)
        (by polytime) hidx) (const (encOut := encIntBin) (0 : ℤ))
  have hterm := ComputableInPolyTime.ite hbit hgetW (const (encOut := encIntBin) (0 : ℤ))
  exact intBin_sum.comp (ComputableInPolyTime.mapWithInput (encIn := encP) hrange hterm)

@[local fun_prop]
private theorem computableInPolyTime_thrSplitRec (isA : Bool) :
    ComputableInPolyTime
      (fun q : (ℕ × IntLTFCode) × List Bool =>
        if isA then
          (lowBits (4 * ltfAbsSum q.1.1 q.1.2 + 2).size
            (2 * thrValA q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2 + 1), true)
        else
          (lowBits (4 * ltfAbsSum q.1.1 q.1.2 + 2).size
            (2 * thrValB q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2), false))
      (encProd (encProd encUnary encIntLTFCode) encBits) (encProd encBits encBool) := by
  let encIn := encProd encUnary encIntLTFCode
  have hM : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => ltfAbsSum q.1.1 q.1.2)
      (encProd encIn encBits) encNat :=
    computableInPolyTime_ltfAbsSum.comp (ComputableInPolyTime.fst _ _)
  have hb_u : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
      (4 * ltfAbsSum q.1.1 q.1.2 + 2).size) (encProd encIn encBits) encUnary :=
    binary_size.comp (by
      have _ := hM
      polytime : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        4 * ltfAbsSum q.1.1 q.1.2 + 2) (encProd encIn encBits) encNat)
  have hM_z : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
      (ltfAbsSum q.1.1 q.1.2 : ℤ)) (encProd encIn encBits) encIntBin :=
    intBin_natCast.comp hM
  have hL : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.2)
      (encProd encIn encBits) encIntLTFCode := by polytime
  have hbs : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.2)
      (encProd encIn encBits) encBits := ComputableInPolyTime.snd encIn encBits
  have hm_u : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1)
      (encProd encIn encBits) encUnary := by polytime
  cases isA
  · have hsumB : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        ltfSliceSum (q.1.1 / 2) (q.1.1 - q.1.1 / 2) q.1.2 q.2) (encProd encIn encBits) encIntBin :=
      computableInPolyTime_ltfSliceSum.comp (by
        have h1 : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1 / 2)
            (encProd encIn encBits) encNat :=
          unary_to_binary.comp ((unary_div_const 2).comp hm_u)
        have h2 : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool => q.1.1 - q.1.1 / 2)
            (encProd encIn encBits) encUnary := by
          have _ := (unary_div_const 2).comp hm_u
          polytime
        exact (h1.prod h2).prod (hL.prod hbs))
    have hvalB : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        2 * thrValB q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2) (encProd encIn encBits) encNat := by
      have _ := hsumB
      have _ := hM_z
      unfold thrValB
      polytime
    exact ((bitsLow hb_u hvalB).prod (const false)).of_enc_eq fun _ => rfl
  · have hsumA : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        ltfSliceSum 0 (q.1.1 / 2) q.1.2 q.2) (encProd encIn encBits) encIntBin :=
      computableInPolyTime_ltfSliceSum.comp
        (((const (0 : ℕ)).prod ((unary_div_const 2).comp hm_u)).prod (hL.prod hbs))
    have hvalA : ComputableInPolyTime (fun q : (ℕ × IntLTFCode) × List Bool =>
        2 * thrValA q.1.1 (ltfAbsSum q.1.1 q.1.2) q.1.2 q.2 + 1)
        (encProd encIn encBits) encNat :=
      binary_add' (binary_mul' (const 2) (intBin_toNat.comp (intBin_add' hsumA hM_z))) (const 1)
    exact ((bitsLow hb_u hvalA).prod (const true)).of_enc_eq fun _ => rfl

private theorem thrSharpSATStep_foldl_bound (l : List (List Bool × Bool)) :
    (l.foldl thrSharpSATStep (0, 0)).1 ≤ l.length ∧
    (l.foldl thrSharpSATStep (0, 0)).2 ≤ l.length * l.length := by
  have hgen : ∀ (xs : List (List Bool × Bool)) (s : ℕ × ℕ),
      (xs.foldl thrSharpSATStep s).1 ≤ s.1 + xs.length ∧
      (xs.foldl thrSharpSATStep s).2 ≤ s.2 + xs.length * (s.1 + xs.length) := fun xs => by
    induction xs with
    | nil => intro s; simp
    | cons _ rs ih =>
      intro s; simp only [List.foldl_cons, List.length_cons, thrSharpSATStep]
      split_ifs <;> [have ⟨_, _⟩ := ih (s.1, s.2 + s.1); have ⟨_, _⟩ := ih (s.1 + 1, s.2)] <;>
        exact ⟨by omega, by nlinarith⟩
  simpa using hgen l (0, 0)

private theorem length_thrSplitRecs_le (m : ℕ) (L : IntLTFCode) :
    (thrSplitRecs m (ltfAbsSum m L) (4 * ltfAbsSum m L + 2).size L).length ≤
      2 * 2 ^ ((m + 1) / 2) := by
  simp only [thrSplitRecs, List.length_append, List.length_map, length_allMasks]
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m - m / 2 ≤ (m + 1) / 2 by omega)
  have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show m / 2 ≤ (m + 1) / 2 by omega)
  omega

private theorem thrSharpSAT_prefix_enc_le (m : ℕ) (L : IntLTFCode) (j : ℕ) :
    (encProd encNat encNat (((radixSortLSB (4 * ltfAbsSum m L + 2).size
      (thrSplitRecs m (ltfAbsSum m L) (4 * ltfAbsSum m L + 2).size L)).take j).foldl
        thrSharpSATStep (0, 0))).length ≤ 40 * (m + 1) := by
  have hlen_t : ((radixSortLSB (4 * ltfAbsSum m L + 2).size
      (thrSplitRecs m (ltfAbsSum m L) (4 * ltfAbsSum m L + 2).size L)).take j).length ≤
      2 ^ ((m + 1) / 2 + 1) :=
    (List.length_take_le' j _).trans <| by
      rw [(perm_radixSortLSB _ _).length_eq, pow_succ']
      exact length_thrSplitRecs_le m L
  obtain ⟨h1, h2⟩ := thrSharpSATStep_foldl_bound ((radixSortLSB _ _).take j)
  have h1' := Nat.size_le.mpr (lt_of_le_of_lt (h1.trans hlen_t)
    (Nat.pow_lt_pow_right (by decide) (by omega : (m + 1) / 2 + 1 < m + 3)))
  have h2' := Nat.size_le.mpr (lt_of_le_of_lt (h2.trans (Nat.mul_le_mul hlen_t hlen_t))
    (by rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by omega : _ < 2 * m + 6)))
  enc_len [length_encNat_eq_size]

@[local fun_prop]
private theorem computableInPolyTime_thrSharpSATStep :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × (List Bool × Bool) => thrSharpSATStep q.1 q.2)
      (encProd (encProd encNat encNat) (encProd encBits encBool)) (encProd encNat encNat) := by
  unfold thrSharpSATStep; polytime

private theorem fst_le_encThrSharpSAT (p : ℕ × IntLTFCode) :
    p.1 ≤ (encProd encUnary encIntLTFCode p).length + 1 := by
  enc_len

private theorem computableInO_thrSplitRecs_box :
    ∃ d, ComputableInOWithOutput
      (fun p : ℕ × IntLTFCode =>
        thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2)
      (encProd encUnary encIntLTFCode) (encList (encProd encBits encBool))
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d)
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d) := by
  let encIn := encProd encUnary encIntLTFCode
  let B (d : ℕ) (p : ℕ × IntLTFCode) :=
    linearPolyBox (encIn p).length (2 ^ ((p.1 + 1) / 2)) ((encIn p).length + 1) d
  have hEncW : (fun p : ℕ × IntLTFCode => (encIn p).length) ≼ fun p => (encIn p).length + 1 :=
    BigOLe.of_le fun _ => Nat.le_succ _
  have hid_box : ComputableInOWithOutput (fun p : ℕ × IntLTFCode => p) encIn encIn (B 1) (B 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  have mkHalf (isA : Bool) (f : ℕ → ℕ) (hf : ∀ m, f m ≤ (m + 1) / 2)
      (hf_pt : ComputableInPolyTime (fun p : ℕ × IntLTFCode => f p.1) encIn encNat) :
      ∃ d, ComputableInOWithOutput (fun p : ℕ × IntLTFCode => (allMasks (f p.1)).map fun bs =>
        if isA then (lowBits (4 * ltfAbsSum p.1 p.2 + 2).size
            (2 * thrValA p.1 (ltfAbsSum p.1 p.2) p.2 bs + 1), true)
        else (lowBits (4 * ltfAbsSum p.1 p.2 + 2).size
            (2 * thrValB p.1 (ltfAbsSum p.1 p.2) p.2 bs), false))
        encIn (encList (encProd encBits encBool)) (B d) (B d) := by
    obtain ⟨_, hfn⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length)
      (N := fun p => 2 ^ ((p.1 + 1) / 2)) hf_pt hEncW
    obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hfn
      (BigOLe.of_le fun p => Nat.pow_le_pow_right (by decide) (hf p.1))
      (BigOLe.of_le fun p => ((hf p.1).trans (by omega)).trans (fst_le_encThrSharpSAT p))
    exact computableInO_streamMapWith_box hid_box hmasks (computableInPolyTime_thrSplitRec isA)
      hEncW (BigOLe.of_le fun p => by
        rw [length_allMasks]; exact Nat.pow_le_pow_right (by decide) (hf p.1))
      ⟨1, fun p bs hbs => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp (allMasks_eq _ ▸ hbs)
        have := fst_le_encThrSharpSAT p; have := hf p.1
        rw [encBits_apply, length_lowBits]; dsimp only [encIn]; omega⟩
  have hm1_u : ComputableInPolyTime (fun p : ℕ × IntLTFCode => p.1 / 2) encIn encUnary :=
    (unary_div_const 2).comp (by polytime)
  obtain ⟨_, hB_box⟩ := mkHalf false (fun m => m - m / 2) (fun _ => by omega)
    (unary_to_binary.comp (unary_sub.comp
      ((by polytime : ComputableInPolyTime Prod.fst encIn encUnary).prod hm1_u)))
  obtain ⟨_, hA_box⟩ := mkHalf true (fun m => m / 2) (fun _ => by omega)
    (unary_to_binary.comp hm1_u)
  exact ⟨_, (computableInO_append_box hB_box hA_box).of_enc_eq fun p =>
    congrArg (encList (encProd encBits encBool)) (by simp [thrSplitRecs])⟩

/-- Native `MultiTapeTM` `linearPolyBox` complexity certificate for `thrSharpSAT` (a step of
Lemma 3.9) in `O(2 ^ ((m + 1) / 2) · poly(m, W))` time and space. -/
theorem computableInO_thrSharpSAT_box :
    ∃ d, ComputableInOWithOutput (fun p : ℕ × IntLTFCode => thrSharpSAT p.1 p.2)
      (encProd encUnary encIntLTFCode) encNat
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d)
      (fun p => linearPolyBox (encProd encUnary encIntLTFCode p).length
        (2 ^ ((p.1 + 1) / 2)) ((encProd encUnary encIntLTFCode p).length + 1) d) := by
  let encIn := encProd encUnary encIntLTFCode
  let N : ℕ × IntLTFCode → ℕ := fun p => 2 ^ ((p.1 + 1) / 2)
  let W : ℕ × IntLTFCode → ℕ := fun p => (encIn p).length + 1
  have hM_sz (p : ℕ × IntLTFCode) : (4 * ltfAbsSum p.1 p.2 + 2).size ≤ 2 * W p + 4 := by
    have hlt := ltfAbsSum_lt_two_pow_enc p.1 [p.2] List.mem_cons_self
    have hlen_l : (encArityIntLTFList (p.1, [p.2])).length ≤ 2 * W p := by
      enc_len [W, encIn, encArityIntLTFList]
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlen_l
    exact Nat.size_le.mpr (by rw [pow_add]; omega)
  obtain ⟨_, hbVal_b⟩ := computableInO_of_polyTime_box (E := fun p => (encIn p).length) (N := N)
    (unary_to_binary.comp (binary_size.comp (by polytime : ComputableInPolyTime
      (fun p : ℕ × IntLTFCode => 4 * ltfAbsSum p.1 p.2 + 2) encIn encNat)))
    (BigOLe.of_le fun _ => Nat.le_succ _)
  obtain ⟨_, hrecs_box⟩ := computableInO_thrSplitRecs_box
  have hrecs_len : (fun p : ℕ × IntLTFCode =>
      (thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2).length) ≼ N :=
    ⟨2, fun p => (length_thrSplitRecs_le p.1 p.2).trans (by dsimp only [N]; omega)⟩
  have hrecs_mem (p : ℕ × IntLTFCode) {r}
      (hr : r ∈ thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2) :
      (encProd encBits encBool r).length ≤ 12 * (W p + 1) := by
    have := hM_sz p
    rcases List.mem_append.mp hr with hr | hr <;>
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr <;> enc_len [length_lowBits]
  obtain ⟨_, _, hsort⟩ := computableInO_radixSortLSB_box hbVal_b (hrecs_box.of_enc_eq fun _ => rfl)
    (BigOLe.refl _) ⟨6, fun p => by have := hM_sz p; dsimp only [Function.comp_def, W] at *; omega⟩
    hrecs_len ⟨12, fun p _ hr => hrecs_mem p hr⟩
  have hpref (p : ℕ × IntLTFCode) (j : ℕ) := (thrSharpSAT_prefix_enc_le p.1 p.2 j).trans
    (Nat.mul_le_mul_left 40 (Nat.add_le_add_right (fst_le_encThrSharpSAT p) 1))
  obtain ⟨_, hfold_box⟩ := computableInO_listFoldl_box
    (computableInO_const_box (encIn := encIn) (encA := encProd encNat encNat) (N := N) (W := W)
      0 (0, 0)) hsort computableInPolyTime_thrSharpSATStep
    (by simpa only [(perm_radixSortLSB _ _).length_eq] using hrecs_len)
    ⟨12, fun p _ hr => hrecs_mem p ((perm_radixSortLSB _ _).mem_iff.mp hr)⟩
    ⟨40, fun p j _ => hpref p j⟩
  obtain ⟨d, hres⟩ := computableInO_comp_polyTime_box hfold_box (ComputableInPolyTime.snd _ _)
    ⟨40, fun p => by
      dsimp only [Function.comp_def, W]
      simpa only [List.take_length] using hpref p (radixSortLSB (4 * ltfAbsSum p.1 p.2 + 2).size
        (thrSplitRecs p.1 (ltfAbsSum p.1 p.2) (4 * ltfAbsSum p.1 p.2 + 2).size p.2)).length⟩
  exact ⟨d, hres.of_enc_eq fun _ => rfl⟩

/-! ### 3. Lemma 4.1: Uniform `k`-subset random restriction bound -/

/-- Number of complement inputs `z ∈ {0, 1}^{n - |I|}` on which `L` is NOT forced to a constant. -/
@[expose] def nonForcedCount (n : ℕ) (I : List ℕ) (L : IntLTFCode) : ℕ :=
  thrCount (compIndices n I).length (maxLTFOnComp n I L) -
  thrCount (compIndices n I).length (minLTFOnComp n I L)

/-- Total non-forced column count summed across a list of LTF gates `gs`. -/
@[expose] def totalNonForcedCount (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) : ℕ :=
  (gs.map fun L => nonForcedCount n I L).sum

/-- `thrCount (minLTFOnComp) ≤ thrCount (maxLTFOnComp)`. -/
theorem thrCount_minLTFOnComp_le_max (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    thrCount (compIndices n I).length (minLTFOnComp n I L) ≤
      thrCount (compIndices n I).length (maxLTFOnComp n I L) :=
  Finset.card_le_card fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    eval_minLTFOnComp_imp_max n I L z (Finset.mem_filter.mp hz).2⟩

private theorem nonForcedCount_eq_card (n : ℕ) (I : List ℕ) (L : IntLTFCode) :
    nonForcedCount n I L =
      #{z : Fin (compIndices n I).length → Bool |
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
        evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false} := by
  let A := Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true
  let B := Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
    evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = true
  have hsub : B ⊆ A := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    eval_minLTFOnComp_imp_max n I L z (Finset.mem_filter.mp hz).2⟩
  have hsdiff : A \ B = Finset.univ.filter fun z : Fin (compIndices n I).length → Bool =>
      evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
      evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false := by
    ext z; simp [A, B]
  rw [nonForcedCount, thrCount, thrCount, ← Finset.card_sdiff_of_subset hsub, hsdiff]

private theorem card_not_forcedToConst_eq_two_pow_mul {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (L : IntLTFCode) :
    #{x : Fin n → Bool | ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) x} =
      2 ^ I.length * nonForcedCount n I L := by
  classical
  let P (z : Fin (compIndices n I).length → Bool) : Prop :=
    evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L) z = true ∧
    evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L) z = false
  rw [nonForcedCount_eq_card, ← Fintype.card_subtype,
    show Fintype.card {x // ¬ ForcedToConst (evalIntLTFCode n L) (liveFinset n I) x} =
      #((Finset.univ : Finset (Fin I.length → Bool)) ×ˢ (Finset.univ.filter P)) from by
      rw [show (Finset.univ : Finset (Fin I.length → Bool)) ×ˢ (Finset.univ.filter P) =
          Finset.univ.filter fun p : (Fin I.length → Bool) × _ => P p.2 by ext ⟨_, _⟩; simp,
        ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv (mergeAssignEquiv n I hnd hlt).symm fun x => by
        obtain ⟨⟨y, z⟩, rfl⟩ := (mergeAssignEquiv n I hnd hlt).surjective x
        rw [Equiv.symm_apply_apply]; exact not_forcedToConst_iff hnd hlt L y z),
    Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private theorem evalIntLTFCode_eq_ltfEval (n : ℕ) (L : IntLTFCode) (x : Fin n → Bool) :
    evalIntLTFCode n L x =
      ltfEval (fun i : Fin n => (L.weights.getD i.val 0 : ℝ)) (L.threshold : ℝ) x := by
  rw [ltfEval_intCast, intLtfEval, evalIntLTFCode, decide_eq_decide]
  exact iff_of_eq (congrArg (L.threshold ≤ ·)
    (Finset.sum_congr rfl fun i _ => by cases x i <;> simp))

private theorem card_kSubsets_eq_choose (n k : ℕ) :
    Fintype.card {S : Finset (Fin n) // S.card = k} = n.choose k := by
  rw [Fintype.card_subtype, show (Finset.univ.filter fun S : Finset (Fin n) => S.card = k) =
    (Finset.univ : Finset (Fin n)).powersetCard k by ext S; simp,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_kSubsets_mem_eq {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (i : Fin n) :
    (#{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} : ℝ) =
      ((k : ℝ) / (n : ℝ)) * (Fintype.card {S : Finset (Fin n) // S.card = k} : ℝ) := by
  rw [card_kSubsets_eq_choose]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h0 : (Finset.univ.filter fun ω : {S : Finset (Fin n) // S.card = 0} => i ∈ ω.val) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun ⟨S, hS⟩ _ => by simp [Finset.card_eq_zero.mp hS]
    simp [h0]
  · have hbij : #{ω : {S : Finset (Fin n) // S.card = k} | i ∈ ω.val} =
        #(((Finset.univ : Finset (Fin n)).erase i).powersetCard (k - 1)) :=
      Finset.card_bij (fun ω _ => ω.val.erase i)
        (fun ω hω => Finset.mem_powersetCard.mpr
          ⟨Finset.erase_subset_erase i (Finset.subset_univ _),
           by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hω).2, ω.property]⟩)
        (fun _ h₁ _ h₂ h => Subtype.ext <| by
          rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
            ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
        (fun T hT =>
          have ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
          have hnot : i ∉ T := fun hi => (Finset.mem_erase.mp (hsub hi)).1 rfl
          ⟨⟨insert i T, by rw [Finset.card_insert_of_notMem hnot, hcard]; omega⟩,
            by simp, Finset.erase_insert hnot⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm]
    match n, k, hn, hkpos with
    | n' + 1, k' + 1, _, _ =>
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.add_one_mul_choose_eq n' k' :
        (n' + 1) * n'.choose k' = (k' + 1) * (n' + 1).choose (k' + 1))

/-- Every `I ∈ sublistsOfLen k (List.range n)` is duplicate-free, length `k`, with entries `< n`.
-/
theorem sublistsOfLen_range_props {n k : ℕ} {I : List ℕ} (hI : I ∈ sublistsOfLen k (List.range n)) :
    I.length = k ∧ I.Nodup ∧ ∀ i ∈ I, i < n := by
  obtain ⟨hlen, hmem⟩ := mem_sublistsOfLen_spec hI
  exact ⟨hlen, (nodup_sublistsOfLen_toFinset List.nodup_range).1 I hI,
    fun i hi => List.mem_range.mp (hmem i hi)⟩

/-- Single-LTF uniform `k`-subset random-restriction bound (a step of Lemma 4.1): summing
`nonForcedCount n I L` over all `k`-subsets of `List.range n` is at most
`(n.choose k) · 2 ^ (n - k) · (4 k / √n)`. -/
theorem sum_nonForcedCount_sublistsOfLen_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (L : IntLTFCode) :
    ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  classical
  let Ω := {S : Finset (Fin n) // S.card = k}
  let a : Fin n → ℝ := fun i => (L.weights.getD i.val 0 : ℝ)
  have hnd_map := (nodup_sublistsOfLen_toFinset (k := k) (xs := List.range n) List.nodup_range).2
  have hnd_sub := hnd_map.of_map _
  let fΩ : {I : List ℕ // I ∈ (sublistsOfLen k (List.range n)).toFinset} → Ω := fun I =>
    ⟨liveFinset n I.val, by
      obtain ⟨hlen, hnd, hlt⟩ := sublistsOfLen_range_props (List.mem_toFinset.mp I.property)
      exact (Finset.card_bij (fun x _ => x.val) (fun _ hx => by simp_all [liveFinset])
        (fun _ _ _ _ h => Fin.ext h) (fun j hj => ⟨⟨j, hlt j (List.mem_toFinset.mp hj)⟩,
          by simpa [liveFinset] using List.mem_toFinset.mp hj, rfl⟩)).trans
        ((List.toFinset_card_of_nodup hnd).trans hlen)⟩
  have hfΩ_bij : Function.Bijective fΩ := (Fintype.bijective_iff_injective_and_card fΩ).mpr
    ⟨fun I₁ I₂ h => Subtype.ext ((List.nodup_map_iff_inj_on hnd_sub).mp hnd_map _
        (List.mem_toFinset.mp I₁.property) _ (List.mem_toFinset.mp I₂.property) <| by
      ext j; simp only [List.mem_toFinset]
      by_cases hj : j < n
      · simpa [fΩ, liveFinset] using congrArg (fun ω : Ω => (⟨j, hj⟩ : Fin n) ∈ ω.val) h
      · exact iff_of_false
          (fun h1 => hj ((sublistsOfLen_range_props (List.mem_toFinset.mp I₁.property)).2.2 j h1))
          (fun h2 => hj ((sublistsOfLen_range_props (List.mem_toFinset.mp I₂.property)).2.2 j h2))),
     by rw [Fintype.card_coe, List.toFinset_card_of_nodup hnd_sub, length_sublistsOfLen,
       List.length_range, card_kSubsets_eq_choose]⟩
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
  rw [show (2 : ℝ) ^ k *
        ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum =
      ∑ ω : Ω, (#{w : Fin n → Bool | ¬ ForcedToConst (ltfEval a (L.threshold : ℝ)) ω.val w} : ℝ) by
    rw [← List.sum_toFinset _ hnd_sub, Finset.mul_sum, ← Finset.sum_coe_sort,
      ← Equiv.sum_comp (Equiv.ofBijective fΩ hfΩ_bij)]
    refine Finset.sum_congr rfl fun I _ => ?_
    obtain ⟨hlen, hnd, hlt⟩ := sublistsOfLen_range_props (List.mem_toFinset.mp I.property)
    have hev : ltfEval a (L.threshold : ℝ) = evalIntLTFCode n L :=
      funext fun x => (evalIntLTFCode_eq_ltfEval n L x).symm
    simp [fΩ, hev, card_not_forcedToConst_eq_two_pow_mul hnd hlt, hlen]]
  calc _ ≤ (Fintype.card Ω : ℝ) * (2 : ℝ) ^ Fintype.card (Fin n) *
          (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt #(ltfSupport a)) :=
        sum_card_not_forcedToConst_ltfEval_le a (L.threshold : ℝ) Subtype.val
          (p := (k : ℝ) / (n : ℝ)) (fun i _ => (card_kSubsets_mem_eq hn hk i).le)
    _ ≤ (n.choose k : ℝ) * (2 : ℝ) ^ n * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
        rw [card_kSubsets_eq_choose, Fintype.card_fin]; gcongr
        exact_mod_cast (Finset.card_le_univ (ltfSupport a)).trans_eq (Fintype.card_fin n)
    _ = _ := by
        rw [show (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_of_le hk]]; ring

private theorem sum_totalNonForcedCount_sublistsOfLen_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) * (gs.length : ℝ) *
        (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  have hswap :
      ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum =
      (gs.map fun L =>
        ((sublistsOfLen k (List.range n)).map fun I => (nonForcedCount n I L : ℝ)).sum).sum := by
    induction gs with
    | nil => simp [totalNonForcedCount]
    | cons L rest ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      clear ih
      induction sublistsOfLen k (List.range n) with
      | nil => simp
      | cons I Is ihI =>
        simp only [List.map_cons, List.sum_cons, totalNonForcedCount, Nat.cast_add] at ihI ⊢
        linarith
  rw [hswap]
  calc _ ≤ (gs.map fun _ => (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) *
          (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)).sum :=
        List.sum_le_sum fun L _ => sum_nonForcedCount_sublistsOfLen_le hn hk L
    _ = _ := by rw [List.map_const', List.sum_replicate, nsmul_eq_mul]; ring

/-- Existence of a good `k`-subset (a step of Lemma 4.1): there exists
`I ∈ sublistsOfLen k (List.range n)` with
`totalNonForcedCount n I gs ≤ 2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem exists_good_kSubset_totalNonForced_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    ∃ I ∈ sublistsOfLen k (List.range n),
      (totalNonForcedCount n I gs : ℝ) ≤
        (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  by_contra hall
  push Not at hall
  have hlen : (sublistsOfLen k (List.range n)).length = n.choose k := by
    rw [length_sublistsOfLen, List.length_range]
  have hpos : 0 < n.choose k := Nat.choose_pos hk
  have hlt : (n.choose k : ℝ) *
      ((2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n)) <
      ((sublistsOfLen k (List.range n)).map fun I => (totalNonForcedCount n I gs : ℝ)).sum := by
    have h1 : ∀ (l : List (List ℕ)) (c : ℝ), l ≠ [] →
        (∀ I ∈ l, c < (totalNonForcedCount n I gs : ℝ)) →
        (l.length : ℝ) * c < (l.map fun I => (totalNonForcedCount n I gs : ℝ)).sum := by
      intro l c hne hlt'
      induction l with
      | nil => exact (hne rfl).elim
      | cons I Is ih =>
        cases Is with
        | nil => simpa using hlt' I (List.mem_cons_self ..)
        | cons I2 Is2 =>
          have hhead := hlt' I (List.mem_cons_self ..)
          have htail := ih (by simp) fun J hJ => hlt' J (List.mem_cons_of_mem _ hJ)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons,
            List.sum_cons] at htail ⊢
          linarith
    have hne : sublistsOfLen k (List.range n) ≠ [] := fun h => by
      rw [h, List.length_nil] at hlen; omega
    simpa only [hlen] using h1 _ _ hne hall
  have hle := sum_totalNonForcedCount_sublistsOfLen_le hn hk gs
  linarith

/-! ### 4. Theorem 4.4 (`classifyAllColumns`) -/

private theorem evalIntLTFCodeBits_eq_of_length_le {m : ℕ} {L : IntLTFCode}
    (hL : L.weights.length ≤ m) (z : List Bool) :
    SymAnd.ThrEval.evalIntLTFCodeBits z L =
      evalIntLTFCode m L (fun i : Fin m => z.getD i.val false) := by
  dsimp only [SymAnd.ThrEval.evalIntLTFCodeBits, evalIntLTFCode]
  congr 1; apply propext
  suffices h : ((L.weights.zip z).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin m, if z.getD i.val false then L.weights.getD i.val 0 else 0 by rw [h]
  rw [← List.sum_range_getD_eq_sum_map (L.weights.zip z) (0, false), List.length_zip,
    Fin.sum_univ_eq_sum_range (fun i => if z.getD i false = true then L.weights.getD i 0 else 0)]
  have hsub : Finset.range (min L.weights.length z.length) ⊆ Finset.range m :=
    Finset.range_mono ((Nat.min_le_left _ _).trans hL)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hw : i < L.weights.length := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
    have hz : i < z.length := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
    simp [List.getD_eq_getElem?_getD, hw, hz]
  · intro i hi hni
    rw [Finset.mem_range] at hi hni
    by_cases hw : i < L.weights.length
    · have hz : z.length ≤ i := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hz]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hw)]

/-- Classify a single LTF `L` at column `z`: `some true` (forced 1), `some false` (forced 0), or
`none` (live/unforced). -/
@[expose] def classifyGate (n : ℕ) (I : List ℕ) (L : IntLTFCode) (z : List Bool) : Option Bool :=
  if SymAnd.ThrEval.evalIntLTFCodeBits z (minLTFOnComp n I L) then some true
  else if SymAnd.ThrEval.evalIntLTFCodeBits z (maxLTFOnComp n I L) then none
  else some false

/-- Classify all bottom gates `gs` at column `z`. -/
@[expose] def classifyColumn (n : ℕ) (I : List ℕ) (gs : List IntLTFCode)
    (z : List Bool) : List (Option Bool) :=
  gs.map fun L => classifyGate n I L z

/-- Intermediate column-classification helper (after [ChenTalWang2026], Theorem 4.4): list of
partial assignments across all `2 ^ (n - I.length)` columns in `BitString.equivFin (n - I.length)`
order. -/
@[expose] def classifyAllColumns (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) :
    List (List (Option Bool)) :=
  (allMasks (n - I.length)).map fun z => classifyColumn n I gs z

@[simp, scoped grind =]
theorem length_classifyColumn (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) (z : List Bool) :
    (classifyColumn n I gs z).length = gs.length := by
  simp [classifyColumn]

@[simp, scoped grind =]
theorem length_classifyAllColumns (n : ℕ) (I : List ℕ) (gs : List IntLTFCode) :
    (classifyAllColumns n I gs).length = 2 ^ (n - I.length) := by
  simp [classifyAllColumns, length_allMasks]

/-- Every completion `y` on live coordinates `I` produces a bottom-gate evaluation vector agreeing
with `PartialAssignment.ofOptionList (classifyColumn n I gs z)`. -/
theorem agrees_ofOptionList_classifyColumn {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (gs : List IntLTFCode) (z : List Bool) (y : Fin I.length → Bool) :
    let m := (compIndices n I).length
    let zFn : Fin m → Bool := fun b => z.getD b.val false
    (PartialAssignment.ofOptionList (m := gs.length) (classifyColumn n I gs z)).Agrees
      (fun j : Fin gs.length => evalIntLTFCode n gs[j.val] (mergeAssign n I hnd hlt y zFn)) := by
  intro m zFn j b hjb
  have hget : PartialAssignment.ofOptionList (m := gs.length) (classifyColumn n I gs z) j =
      classifyGate n I gs[j.val] z := by
    simp [PartialAssignment.ofOptionList, classifyColumn, List.getD_eq_getElem?_getD, j.isLt]
  rw [hget] at hjb
  dsimp only [classifyGate] at hjb
  rw [evalIntLTFCodeBits_eq_of_length_le (weights_length_minLTFOnComp n I gs[j.val]).le,
    evalIntLTFCodeBits_eq_of_length_le (weights_length_maxLTFOnComp n I gs[j.val]).le] at hjb
  split_ifs at hjb with hmin hmax
  · cases hjb
    exact (eval_minLTFOnComp_iff_forall hnd hlt gs[j.val] zFn).mp hmin y
  · cases hjb
    have hnot := mt (eval_maxLTFOnComp_iff_exists hnd hlt gs[j.val] zFn).mpr hmax
    push Not at hnot
    exact Bool.eq_false_iff.mpr (hnot y)

private theorem card_free_ofOptionList_classifyColumn {n : ℕ} {I : List ℕ}
    (gs : List IntLTFCode) (z : List Bool) :
    #(PartialAssignment.ofOptionList (m := gs.length) (classifyColumn n I gs z)).free =
      gs.countP fun L =>
        evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
          (fun b => z.getD b.val false) &&
        !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
          (fun b => z.getD b.val false) := by
  conv_rhs => rw [← List.ofFn_getElem (xs := gs), List.countP_ofFn]
  rw [PartialAssignment.free, Finset.card_filter, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hget : PartialAssignment.ofOptionList (m := gs.length) (classifyColumn n I gs z) j =
      classifyGate n I gs[j.val] z := by
    simp [PartialAssignment.ofOptionList, classifyColumn, List.getD_eq_getElem?_getD, j.isLt]
  rw [hget]
  simp only [classifyGate,
    evalIntLTFCodeBits_eq_of_length_le (weights_length_minLTFOnComp n I gs[j.val]).le,
    evalIntLTFCodeBits_eq_of_length_le (weights_length_maxLTFOnComp n I gs[j.val]).le]
  cases evalIntLTFCode (compIndices n I).length (minLTFOnComp n I gs[j.val])
      (fun b => z.getD b.val false) <;>
    cases evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I gs[j.val])
      (fun b => z.getD b.val false) <;> simp

private theorem sum_card_free_classifyAllColumns_eq {n : ℕ} {I : List ℕ} (hnd : I.Nodup)
    (hlt : ∀ i ∈ I, i < n) (gs : List IntLTFCode) :
    ((classifyAllColumns n I gs).map fun ρ =>
        #(PartialAssignment.ofOptionList (m := gs.length) ρ).free).sum =
      totalNonForcedCount n I gs := by
  have hm : n - I.length = (compIndices n I).length := (length_compIndices hnd hlt).1.symm
  rw [classifyAllColumns, List.map_map, hm,
    show ((allMasks (compIndices n I).length).map
        ((fun ρ => #(PartialAssignment.ofOptionList (m := gs.length) ρ).free) ∘
          classifyColumn n I gs)) =
      (allMasks (compIndices n I).length).map fun z =>
        gs.countP fun L =>
          evalIntLTFCode (compIndices n I).length (maxLTFOnComp n I L)
            (fun b => z.getD b.val false) &&
          !evalIntLTFCode (compIndices n I).length (minLTFOnComp n I L)
            (fun b => z.getD b.val false) by
      exact List.map_congr_left fun z _ => card_free_ofOptionList_classifyColumn gs z]
  have hswap (zs : List (List Bool)) (ls : List IntLTFCode) (p : List Bool → IntLTFCode → Bool) :
      (zs.map fun z => ls.countP (p z)).sum = (ls.map fun L => zs.countP fun z => p z L).sum := by
    induction ls with
    | nil => simp
    | cons a t ihl =>
      simp only [List.map_cons, List.sum_cons, ← ihl]
      clear ihl
      induction zs with
      | nil => simp
      | cons z _ ihz =>
        rw [List.map_cons, List.sum_cons, List.countP_cons, List.map_cons, List.sum_cons,
          List.countP_cons, ihz]
        cases p z a <;> simp <;> omega
  rw [hswap, totalNonForcedCount]
  congr 1
  refine List.map_congr_left fun L _ => ?_
  rw [nonForcedCount_eq_card, allMasks_eq,
    show (List.range (2 ^ (compIndices n I).length)).map (lowBits (compIndices n I).length) =
      List.ofFn (fun k : Fin (2 ^ (compIndices n I).length) =>
        lowBits (compIndices n I).length k.val) by
      refine List.ext_getElem (by simp) fun i hi _ => by simp,
    List.countP_ofFn, Finset.card_filter, Finset.card_filter,
    ← Equiv.sum_comp (BitString.equivFin (compIndices n I).length).symm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfn : (fun b : Fin (compIndices n I).length =>
      (lowBits (compIndices n I).length k.val).getD b.val false) =
      (BitString.equivFin (compIndices n I).length).symm k :=
    funext fun b => by simp [lowBits_eq_ofFn_equivFin_symm, List.getD_eq_getElem?_getD, b.isLt]
  rw [hfn]
  simp [Bool.and_eq_true]

/-- Markov bad-column bound for `classifyAllColumns`: the number of columns with strictly more than
`T` free gates times `(T + 1)` is at most `totalNonForcedCount n I gs`. -/
theorem countP_badColumns_le {n : ℕ} {I : List ℕ} (hnd : I.Nodup) (hlt : ∀ i ∈ I, i < n)
    (gs : List IntLTFCode) (T : ℕ) :
    ((classifyAllColumns n I gs).countP fun ρ =>
        decide (T < #(PartialAssignment.ofOptionList (m := gs.length) ρ).free)) * (T + 1) ≤
      totalNonForcedCount n I gs := by
  rw [← sum_card_free_classifyAllColumns_eq hnd hlt gs]
  have hmarkov : ∀ (l : List (List (Option Bool))) (f : List (Option Bool) → ℕ),
      (l.countP fun ρ => decide (T < f ρ)) * (T + 1) ≤ (l.map f).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, decide_eq_true_eq]
      split_ifs with h <;> nlinarith
  exact hmarkov _ _

@[local fun_prop]
private theorem computableInPolyTime_classifyColumn :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List IntLTFCode) × List Bool =>
        classifyColumn p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encCoordSubset (encList encIntLTFCode)) encBits)
      (encList (encSilentOption encBool)) := by
  let P := ((ℕ × List ℕ) × List IntLTFCode) × List Bool
  let encP := encProd (encProd (encProd encUnary (encList encNat)) (encList encIntLTFCode)) encBits
  have hbound (isMax : Bool) : ComputableInPolyTime
      (fun q : P × IntLTFCode =>
        SymAnd.ThrEval.evalIntLTFCodeBits q.1.2
          (if isMax then maxLTFOnComp q.1.1.1.1 q.1.1.1.2 q.2
           else minLTFOnComp q.1.1.1.1 q.1.1.1.2 q.2))
      (encProd encP encIntLTFCode) encBool :=
    SymAnd.ThrEval.polyTime_evalIntLTFCodeBits.comp
      ((by polytime : ComputableInPolyTime (fun q : P × IntLTFCode => q.1.2)
          (encProd encP encIntLTFCode) encBits).prod
        ((computableInPolyTime_minMaxLTFOnComp isMax).comp (by polytime : ComputableInPolyTime
          (fun q : P × IntLTFCode => ((q.1.1.1.1, q.1.1.1.2), q.2))
          (encProd encP encIntLTFCode) (encProd encCoordSubset encIntLTFCode))))
  have hgate : ComputableInPolyTime
      (fun q : P × IntLTFCode => classifyGate q.1.1.1.1 q.1.1.1.2 q.2 q.1.2)
      (encProd encP encIntLTFCode) (encSilentOption encBool) :=
    ((of_finite (encIn := encProd encBool encBool) (encOut := encSilentOption encBool)
      fun b : Bool × Bool => if b.1 then some true else if b.2 then none else some false).comp
      ((hbound false).prod (hbound true))).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput (encIn := encP)
    (by polytime : ComputableInPolyTime (fun p : P => p.1.2) encP (encList encIntLTFCode)) hgate

/-- Native `MultiTapeTM` `linearPolyBox` complexity certificate for `classifyAllColumns` (a step of
Theorem 4.4) in `O(2 ^ (n - I.length) · poly(encLen))` time and space. -/
theorem computableInO_classifyAllColumns_box :
    ∃ d, ComputableInOWithOutput
      (fun p : (ℕ × List ℕ) × List IntLTFCode => classifyAllColumns p.1.1 p.1.2 p.2)
      (encProd encCoordSubset (encList encIntLTFCode))
      (encList (encList (encSilentOption encBool)))
      (fun p => linearPolyBox
        (encProd encCoordSubset (encList encIntLTFCode) p).length
        (2 ^ (p.1.1 - p.1.2.length))
        ((encProd encCoordSubset (encList encIntLTFCode) p).length + 1) d)
      (fun p => linearPolyBox
        (encProd encCoordSubset (encList encIntLTFCode) p).length
        (2 ^ (p.1.1 - p.1.2.length))
        ((encProd encCoordSubset (encList encIntLTFCode) p).length + 1)
        d) := by
  let P := (ℕ × List ℕ) × List IntLTFCode
  let encIn := encProd (encProd encUnary (encList encNat)) (encList encIntLTFCode)
  let N : P → ℕ := fun p => 2 ^ (p.1.1 - p.1.2.length)
  let W : P → ℕ := fun p => (encIn p).length + 1
  have hn_le_W : ∀ p : P, p.1.1 ≤ W p := fun p => by enc_len [W, encIn]
  have hEncW : (fun p : P => (encIn p).length) ≼ W := BigOLe.of_le fun _ => Nat.le_succ _
  have hm_pt : ComputableInPolyTime (fun p : P => p.1.1 - p.1.2.length) encIn encNat :=
    (unary_to_binary.comp (by
      have _ : ComputableInPolyTime (fun p : P => p.1.2.length) encIn encUnary :=
        (ComputableInPolyTime.length_list encNat).comp (by polytime)
      polytime : ComputableInPolyTime (fun p : P => p.1.1 - p.1.2.length)
        encIn encUnary)).of_enc_eq fun _ => rfl
  obtain ⟨_, hmp⟩ := computableInO_of_polyTime_box
    (E := fun p => (encIn p).length) (N := N) hm_pt hEncW
  obtain ⟨_, hmasks⟩ := computableInO_allMasks_box hmp (BigOLe.refl N)
    (BigOLe.of_le fun p => (Nat.sub_le _ _).trans (hn_le_W p))
  have hid_box : ComputableInOWithOutput (fun p : P => p) encIn encIn
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1)
      (fun p => linearPolyBox (encIn p).length (N p) (W p) 1) :=
    ComputableInOWithOutput.id'.weaken BigOLe.linearPolyBox_base BigOLe.linearPolyBox_base
  exact computableInO_streamMapWith_box hid_box hmasks
    computableInPolyTime_classifyColumn hEncW
    (BigOLe.of_le fun p => by rw [length_allMasks])
    ⟨1, fun p bs hbs => by
      rw [allMasks_eq, List.mem_map] at hbs
      obtain ⟨_, _, rfl⟩ := hbs
      rw [encBits_apply, length_lowBits]
      have := hn_le_W p; omega⟩

/-- Checked concrete witnesses for `thrSharpSAT` and `classifyAllColumns`. -/
private example :
    thrSharpSAT 2 ⟨[1, 1], 1⟩ = 3 ∧
    classifyAllColumns 2 [0] [⟨[1, 1], 1⟩] = [[none], [some true]] := by
  decide

end Cslib.Circuits.Boolean.ChenTalWang
