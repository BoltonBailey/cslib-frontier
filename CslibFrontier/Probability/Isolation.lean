/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The isolation lemma

Give every element `i` of a finite universe `U` a weight `val (w i)`, where the labels `w i` are
chosen independently and uniformly from a finite set `W` and `val` is injective, and give a set the
sum of the weights of its elements. The *isolation lemma* of Mulmuley, Vazirani and Vazirani says
that a nonempty family `F` of subsets of `U` then has a unique set of minimum weight, except with
probability at most `|U| / |W|` (`Cslib.Probability.dens_minWeightSets_card_ne_one_le`)
[Mulmuley, Vazirani and Vazirani][MulmuleyVaziraniVazirani1987]. With weights `1, …, N` for
`N ≥ 2 |U|` the minimum is unique with probability at least `1 / 2`
(`Cslib.Probability.half_le_dens_minWeightSets_card_eq_one`). The family is arbitrary: it need
not be given explicitly, and it may be exponentially large.

The proof follows Mulmuley, Vazirani and Vazirani. If two sets have minimum weight, some element
`i` lies in one and not in the other, so `i` is *ambiguous*: some minimum-weight set contains it
and some does not. Fixing the labels of all other elements, at most one label of `i` makes it
ambiguous, since changing the weight of `i` shifts the weights of exactly the sets containing `i`.
A union bound over the elements finishes the proof. Only cancellation of addition is used, so the
weights may be natural numbers.

## Main definitions

* `Cslib.Probability.setWeight`: the weight of a set.
* `Cslib.Probability.minWeightSets`: the sets of minimum weight in a family.
* `Cslib.Probability.Ambiguous`: an element in some but not all sets of minimum weight.

## Main results

* `Cslib.Probability.dens_minWeightSets_card_ne_one_le`: **the isolation lemma**.
* `Cslib.Probability.one_sub_le_dens_minWeightSets_card_eq_one`: the same bound for success.
* `Cslib.Probability.val_eq_of_ambiguous`: at most one label makes an element ambiguous.
* `Cslib.Probability.half_le_dens_minWeightSets_card_eq_one`: weights `1, …, N`, `N ≥ 2 |U|`.

## References

* [K. Mulmuley, U. V. Vazirani, V. V. Vazirani, *Matching is as easy as matrix
  inversion*][MulmuleyVaziraniVazirani1987]
-/

@[expose] public section

namespace Cslib.Probability

open Finset

variable {U W G : Type*} [AddCommMonoid G] [LinearOrder G]

/-- The weight of a set: the sum of the values `val (w i)` of the labels of its elements. -/
def setWeight (val : W → G) (w : U → W) (S : Finset U) : G := ∑ i ∈ S, val (w i)

/-- The sets of minimum weight in the family `F`. -/
def minWeightSets (val : W → G) (w : U → W) (F : Finset (Finset U)) : Finset (Finset U) :=
  F.filter fun S => ∀ T ∈ F, setWeight val w S ≤ setWeight val w T

/-- `S` is a set of minimum weight in `F` exactly when `S ∈ F` and no set of `F` has smaller
weight. -/
theorem mem_minWeightSets {val : W → G} {w : U → W} {F : Finset (Finset U)}
    {S : Finset U} :
    S ∈ minWeightSets val w F ↔ S ∈ F ∧ ∀ T ∈ F, setWeight val w S ≤ setWeight val w T :=
  mem_filter

/-- A nonempty finite family has a set of minimum weight. -/
theorem minWeightSets_nonempty (val : W → G) (w : U → W) {F : Finset (Finset U)}
    (hF : F.Nonempty) : (minWeightSets val w F).Nonempty :=
  (F.exists_min_image (setWeight val w) hF).imp fun _ h => mem_minWeightSets.2 h

/-- An element is *ambiguous* when some set of minimum weight contains it and some does not. -/
def Ambiguous (val : W → G) (w : U → W) (F : Finset (Finset U)) (i : U) : Prop :=
  (∃ S ∈ minWeightSets val w F, i ∈ S) ∧ ∃ T ∈ minWeightSets val w F, i ∉ T

/-- Two sets of minimum weight make an element of their symmetric difference ambiguous. -/
private theorem exists_ambiguous_of_card_ne_one (val : W → G) (w : U → W)
    {F : Finset (Finset U)} (hF : F.Nonempty) (h : (minWeightSets val w F).card ≠ 1) :
    ∃ i, Ambiguous val w F i := by
  obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.1 <|
    lt_of_le_of_ne (card_pos.2 (minWeightSets_nonempty val w hF)) h.symm
  by_contra! hno
  exact hST <| ext fun i =>
    ⟨fun hi => by_contra fun hi' => hno i ⟨⟨S, hS, hi⟩, T, hT, hi'⟩,
     fun hi => by_contra fun hi' => hno i ⟨⟨T, hT, hi⟩, S, hS, hi'⟩⟩

omit [LinearOrder G] in
/-- Labels that differ only at `i` give the same weight to the sets without `i`. -/
theorem setWeight_eq_of_notMem {val : W → G} {w w' : U → W} {i : U}
    (hw : ∀ j, j ≠ i → w j = w' j) {S : Finset U} (hi : i ∉ S) :
    setWeight val w S = setWeight val w' S :=
  sum_congr rfl fun j hj => by rw [hw j (ne_of_mem_of_not_mem hj hi)]

omit [LinearOrder G] in
/-- Labels that differ only at `i` shift the weights of the sets with `i` by the same amount. -/
theorem setWeight_add_eq_of_mem {val : W → G} {w w' : U → W} {i : U}
    (hw : ∀ j, j ≠ i → w j = w' j) {S : Finset U} (hi : i ∈ S) :
    setWeight val w S + val (w' i) = setWeight val w' S + val (w i) := by
  classical
  rw [setWeight, setWeight, ← add_sum_erase _ _ hi, ← add_sum_erase _ _ hi,
    show ∑ j ∈ S.erase i, val (w j) = ∑ j ∈ S.erase i, val (w' j) from
      setWeight_eq_of_notMem hw (notMem_erase i S)]
  ac_rfl

variable [IsOrderedCancelAddMonoid G]

/-- One half of `val_eq_of_ambiguous`: if labels differing only at `i` have sets of minimum weight
`S ∋ i` for `w` and `T ∌ i` for `w'`, then `val (w i) ≤ val (w' i)`. -/
private theorem val_le_of_mem_of_notMem {val : W → G} {w w' : U → W} {F : Finset (Finset U)}
    {i : U} (hw : ∀ j, j ≠ i → w j = w' j) {S T : Finset U} (hS : S ∈ minWeightSets val w F)
    (hiS : i ∈ S) (hT : T ∈ minWeightSets val w' F) (hiT : i ∉ T) :
    val (w i) ≤ val (w' i) := by
  rw [mem_minWeightSets] at hS hT
  exact le_of_add_le_add_left <| (add_le_add_left
    ((hS.2 _ hT.1).trans ((setWeight_eq_of_notMem hw hiT).trans_le (hT.2 _ hS.1))) _).trans_eq
    (setWeight_add_eq_of_mem hw hiS).symm

/-- **At most one label makes an element ambiguous**, once the other labels are fixed: both
labels give the sets containing `i` the minimum weight of the sets without `i`. -/
theorem val_eq_of_ambiguous {val : W → G} {w w' : U → W} {F : Finset (Finset U)} {i : U}
    (hw : ∀ j, j ≠ i → w j = w' j) (h : Ambiguous val w F i) (h' : Ambiguous val w' F i) :
    val (w i) = val (w' i) := by
  rcases h, h' with ⟨⟨⟨S, hS, hiS⟩, T, hT, hiT⟩, ⟨S', hS', hiS'⟩, T', hT', hiT'⟩
  exact le_antisymm (val_le_of_mem_of_notMem hw hS hiS hT' hiT')
    (val_le_of_mem_of_notMem (fun j hj => (hw j hj).symm) hS' hiS' hT hiT)

variable [Fintype U] [DecidableEq U] [Fintype W] {val : W → G}

open Classical in
/-- Each element is ambiguous for at most a `1 / |W|` fraction of the labellings: relabelling
`i` is injective on the ambiguous labellings. -/
private theorem card_ambiguous_mul_le (hval : Function.Injective val) (F : Finset (Finset U))
    (i : U) :
    (univ.filter fun w : U → W => Ambiguous val w F i).card * Fintype.card W ≤
      Fintype.card (U → W) := by
  rw [← Fintype.card_subtype, ← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun ⟨⟨w, _⟩, x⟩ => Function.update w i x) ?_
  rintro ⟨⟨w, hw⟩, x⟩ ⟨⟨w', hw'⟩, x'⟩ heq
  have hne : ∀ j, j ≠ i → w j = w' j := fun j hj => by
    simpa [Function.update_of_ne hj] using congrFun heq j
  exact Prod.ext (Subtype.ext <| funext fun j =>
    if hj : j = i then hj.symm ▸ hval (val_eq_of_ambiguous hne hw hw') else hne j hj)
    (by simpa using congrFun heq i)

open Classical in
/-- **The isolation lemma** [Mulmuley, Vazirani and Vazirani][MulmuleyVaziraniVazirani1987]:
for every nonempty family `F` of subsets of `U`, and labels `w i` drawn uniformly and
independently from `W` with injective values `val`, the probability that `F` has more than one
set of minimum weight is at most `|U| / |W|`. -/
theorem dens_minWeightSets_card_ne_one_le [Nonempty W] (hval : Function.Injective val)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    dens (univ.filter fun w : U → W => (minWeightSets val w F).card ≠ 1) ≤
      Fintype.card U / Fintype.card W := by
  rw [dens, div_le_div_iff₀ (by simp [Fintype.card_pos]) (by simp [Fintype.card_pos])]
  have hsub : (univ.filter fun w : U → W => (minWeightSets val w F).card ≠ 1) ⊆
      univ.biUnion fun i => univ.filter fun w => Ambiguous val w F i := fun w hw =>
    let ⟨i, hi⟩ := exists_ambiguous_of_card_ne_one val w hF (mem_filter.1 hw).2
    mem_biUnion.2 ⟨i, mem_univ _, mem_filter.2 ⟨mem_univ _, hi⟩⟩
  exact_mod_cast (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_biUnion_le)).trans <|
    (Finset.sum_mul ..).trans_le <|
      (sum_le_sum fun i _ => card_ambiguous_mul_le hval F i).trans_eq (by simp)

open Classical in
/-- **The isolation lemma**, for success: a nonempty family has a unique set of minimum weight with
probability at least `1 - |U| / |W|`. -/
theorem one_sub_le_dens_minWeightSets_card_eq_one [Nonempty W] (hval : Function.Injective val)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 - (Fintype.card U / Fintype.card W : ℚ≥0) ≤
      dens (univ.filter fun w : U → W => (minWeightSets val w F).card = 1) := by
  rw [tsub_le_iff_right, ← (dens_filter_add_dens_filter_not_eq_dens
    (s := (univ : Finset (U → W))) fun w => (minWeightSets val w F).card = 1).trans dens_univ]
  exact add_le_add_right (dens_minWeightSets_card_ne_one_le hval hF) _

open Classical in
/-- **Mulmuley, Vazirani and Vazirani**: with weights drawn uniformly and independently from
`1, …, N` for some `N ≥ 2 |U|`, a nonempty family has a unique set of minimum weight with
probability at least `1 / 2`. -/
theorem half_le_dens_minWeightSets_card_eq_one {N : ℕ} [NeZero N] (hN : 2 * Fintype.card U ≤ N)
    {F : Finset (Finset U)} (hF : F.Nonempty) :
    1 / 2 ≤ dens (univ.filter fun w : U → Fin N =>
      (minWeightSets (fun x => x.val + 1) w F).card = 1) := by
  refine le_trans ?_ (one_sub_le_dens_minWeightSets_card_eq_one
    (val := fun x : Fin N => x.val + 1) (fun _ _ h => Fin.ext (Nat.succ.inj h)) hF)
  rw [Fintype.card_fin, eq_tsub_of_add_eq (add_halves (1 : ℚ≥0))]
  exact tsub_le_tsub_left ((div_le_div_iff₀ (by exact_mod_cast NeZero.pos N) (by norm_num)).2
    (by exact_mod_cast (by omega : Fintype.card U * 2 ≤ 1 * N))) 1

end Cslib.Probability
