/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Data.Finset.Card
import CslibFrontier.Algorithms.Lean.Matroid.Intersection
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Edmonds' matroid union, partitioning, and base-packing theorems

Given a finite family of matroids `M : ι → Matroid α`, a set `I : Set α` is **union-independent**
(`Cslib.Algorithms.Lean.Matroid.IsUnionIndep`) when `I = ⋃ i, f i` for sets `f i` independent in
`M i`. On finite subsets (and everywhere when the ground sets `(M i).E` are finite), this
predicate forms the finitary matroid `Cslib.Algorithms.Lean.Matroid.matroidUnion M`.

The proofs reduce matroid union to Edmonds' matroid intersection theorem
(`CslibFrontier.Algorithms.Lean.Matroid.Intersection`) between the disjoint sum `Matroid.sum' M`
and the unit-capacity partition matroid `unitPartitionMatroid Prod.snd` on `ι × α`:

* **Finite augmentation** (`IsUnionIndep.exists_insert`) follows from shortest augmenting walks in
  the exchange digraph of `(Matroid.sum' M, unitPartitionMatroid Prod.snd)`, where every `M₂`-arc
  preserving injectivity on non-sink vertices keeps the second projection fixed.
* **Edmonds' matroid union min–max theorem** (`exists_isUnionIndep_card_eq`,
  `matroidUnion_eRk_eq_iInf`, `iSup_encard_isUnionIndep_eq_iInf`) follows from
  `exists_commonIndep_card_eq_eRk_add_eRk` by projecting any separator `U ⊆ Finset.univ ×ˢ S`
  down to `T := {x ∈ S | ∀ i, (i, x) ∈ U}`.
* **Edmonds–Fulkerson matroid partitioning theorem** (`exists_partition_indep_iff`,
  `exists_partition_indep_const_iff`) and **Edmonds' disjoint bases theorem**
  (`exists_disjoint_isBase_iff`) follow directly.

## Main definitions

* `Cslib.Algorithms.Lean.Matroid.IsUnionIndep`: union-independent sets `⋃ i, f i` with
  `(M i).Indep (f i)`.
* `Cslib.Algorithms.Lean.Matroid.matroidUnion`: the finitary matroid union on `⋃ i, (M i).E`.

## Main results

* `Cslib.Algorithms.Lean.Matroid.IsUnionIndep.encard_le_encard_sdiff_add_sum_eRk`: weak duality
  for matroid union.
* `Cslib.Algorithms.Lean.Matroid.exists_isUnionIndep_card_eq`,
  `Cslib.Algorithms.Lean.Matroid.matroidUnion_eRk_eq_iInf`,
  `Cslib.Algorithms.Lean.Matroid.iSup_encard_isUnionIndep_eq_iInf`: **Edmonds' matroid union
  min–max theorem** in witness, rank, and `ℕ∞` supremum/infimum forms.
* `Cslib.Algorithms.Lean.Matroid.exists_partition_indep_iff`,
  `Cslib.Algorithms.Lean.Matroid.exists_partition_indep_const_iff`: **Edmonds–Fulkerson matroid
  partitioning theorem**.
* `Cslib.Algorithms.Lean.Matroid.exists_disjoint_isBase_iff`: **Edmonds' base-packing theorem**
  characterizing when a finite matroid has `k` pairwise disjoint bases.

## References

* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003] (matroid
  union, partitioning, and base packing; exact chapter and page locator not verified against a
  primary PDF).
* [A. Schrijver, *A Course in Combinatorial Optimization*][Schrijver2017], Chapter 10, §10.5,
  Exercises 10.27 (pp. 188-189, matroid union), 10.28 (p. 189, partitioning), and 10.31 (p. 190,
  base packing).
-/

public section

namespace Cslib.Algorithms.Lean.Matroid

open Set Finset

section UnionIndep

variable {ι α : Type*}

/-- `I : Set α` is union-independent for `M : ι → Matroid α` when it equals `⋃ i, f i` for
subsets `f i` independent in `M i`. -/
@[expose] def IsUnionIndep (M : ι → Matroid α) (I : Set α) : Prop :=
  ∃ f : ι → Set α, (∀ i, (M i).Indep (f i)) ∧ I = ⋃ i, f i

/-- The empty set is union-independent for any family of matroids. -/
@[simp] theorem isUnionIndep_empty (M : ι → Matroid α) : IsUnionIndep M ∅ :=
  ⟨fun _ => ∅, fun i => (M i).empty_indep, by simp⟩

/-- Union-independence is downward closed under inclusion. -/
theorem IsUnionIndep.subset {M : ι → Matroid α} {I J : Set α}
    (hJ : IsUnionIndep M J) (hIJ : I ⊆ J) : IsUnionIndep M I := by
  obtain ⟨f, hf, rfl⟩ := hJ
  refine ⟨fun i => I ∩ f i, fun i => (hf i).subset Set.inter_subset_right, ?_⟩
  rw [← Set.inter_iUnion, Set.inter_eq_self_of_subset_left hIJ]

/-- Every union-independent set lies inside the union of the ground sets `(M i).E`. -/
theorem IsUnionIndep.subset_ground {M : ι → Matroid α} {I : Set α}
    (hI : IsUnionIndep M I) : I ⊆ ⋃ i, (M i).E := by
  obtain ⟨f, hf, rfl⟩ := hI
  exact Set.iUnion_mono fun i => (hf i).subset_ground

/-- **Weak duality for matroid union**: any union-independent subset `I ⊆ X` satisfies
`I.encard ≤ (X \ T).encard + ∑ i, (M i).eRk T` for every `T : Set α`. -/
theorem IsUnionIndep.encard_le_encard_sdiff_add_sum_eRk [Fintype ι] {M : ι → Matroid α}
    {X I : Set α} (hI : IsUnionIndep M I) (hIX : I ⊆ X) (T : Set α) :
    I.encard ≤ (X \ T).encard + ∑ i : ι, (M i).eRk T := by
  obtain ⟨f, hf, rfl⟩ := hI
  calc (⋃ i, f i).encard
      = (((⋃ i, f i) \ T) ∪ ⋃ i, f i ∩ T).encard := by
        rw [← Set.iUnion_inter, Set.sdiff_union_inter]
    _ ≤ ((⋃ i, f i) \ T).encard + (⋃ i, f i ∩ T).encard := Set.encard_union_le _ _
    _ ≤ (X \ T).encard + ∑ i : ι, (M i).eRk T :=
        add_le_add (Set.encard_mono (Set.sdiff_subset_sdiff_left hIX))
          ((Set.encard_iUnion_le_of_fintype _).trans <| Finset.sum_le_sum fun i _ =>
            ((hf i).subset Set.inter_subset_left).encard_le_eRk_of_subset Set.inter_subset_right)

end UnionIndep

section ReductionHelpers

variable {ι α : Type*}

/-- A finite set `I : Finset α` is union-independent for `M` iff it is the `Prod.snd`-image of
a common independent set `K` of `Matroid.sum' M` and `unitPartitionMatroid Prod.snd`. -/
private theorem isUnionIndep_iff_exists_commonIndep [DecidableEq α]
    (M : ι → Matroid α) (I : Finset α) :
    IsUnionIndep M (I : Set α) ↔ ∃ K : Finset (ι × α), K.image Prod.snd = I ∧
      IsCommonIndep (Matroid.sum' M) (unitPartitionMatroid Prod.snd) K := by
  classical
  refine ⟨fun ⟨f, hf, hI⟩ => ?_, fun ⟨K, hKI, hsum, _⟩ =>
    ⟨fun i => Prod.mk i ⁻¹' (K : Set (ι × α)), Matroid.sum'_indep_iff.1 hsum,
      Set.ext fun _ => by simp [← hKI]⟩⟩
  choose g hg using fun x : {x // x ∈ I} => Set.mem_iUnion.1 (hI ▸ Finset.mem_coe.2 x.property)
  exact ⟨I.attach.image fun x => (g x, x.val), by simp [Finset.image_image, Function.comp_def],
    Matroid.sum'_indep_iff.2 fun i => (hf i).subset fun x hx => by
      obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
      exact (Prod.mk.inj hy).1 ▸ (Prod.mk.inj hy).2 ▸ hg y,
    unitPartitionMatroid_indep_iff.2 fun _ hx₁ _ hx₂ h => by
      obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.1 hx₁
      obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.1 hx₂
      exact congrArg (fun y => (g y, y.val)) (Subtype.ext h)⟩

/-- Rank of any set in `Matroid.sum' M` is the sum of the ranks of its coordinate fibers. -/
private theorem sum'_eRk [Fintype ι] (M : ι → Matroid α) (X : Set (ι × α)) :
    (Matroid.sum' M).eRk X = ∑ i : ι, (M i).eRk (Prod.mk i ⁻¹' X) := by
  obtain ⟨J, hJ⟩ := (Matroid.sum' M).exists_isBasis (X ∩ (Matroid.sum' M).E)
  rw [← (Matroid.sum' M).eRk_inter_ground, hJ.eRk_eq_encard,
    show J = ⋃ i : ι, Prod.mk i '' (Prod.mk i ⁻¹' J) from Set.ext fun ⟨_, _⟩ => by simp,
    Set.encard_iUnion_of_finite fun _ _ h =>
      Set.disjoint_image_image fun _ _ _ _ heq => h (congrArg Prod.fst heq),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(Prod.mk_right_injective i).encard_image, ← (M i).eRk_inter_ground,
    ← show Prod.mk i ⁻¹' (X ∩ (Matroid.sum' M).E) = (Prod.mk i ⁻¹' X) ∩ (M i).E from
      Set.ext fun _ => by simp,
    (Matroid.sum'_isBasis_iff.1 hJ i).eRk_eq_encard]

/-- **Edmonds' matroid union theorem** (witness form; [Schrijver2017]; [Schrijver2003]): for a
finite family `M : ι → Matroid α` and a finite set `S : Finset α`, some union-independent subset
`I ⊆ S` and subset `T ⊆ S` attain equality in weak duality:
`(I.card : ℕ∞) = (S \ T).card + ∑ i : ι, (M i).eRk ↑T`. -/
theorem exists_isUnionIndep_card_eq [Fintype ι] [DecidableEq α] (M : ι → Matroid α)
    (S : Finset α) :
    ∃ I T : Finset α, I ⊆ S ∧ T ⊆ S ∧ IsUnionIndep M (I : Set α) ∧
      (I.card : ℕ∞) = ((S \ T).card : ℕ∞) + ∑ i : ι, (M i).eRk (T : Set α) := by
  classical
  obtain ⟨K, U, -, hmax, heq⟩ := exists_commonIndep_card_eq_eRk_add_eRk (Matroid.sum' M)
    (unitPartitionMatroid Prod.snd) (Finset.univ ×ˢ S)
  let T : Finset α := S.filter fun x => ∀ i : ι, (i, x) ∈ U
  have hIS : K.image Prod.snd ⊆ S :=
    Finset.image_subset_iff.2 fun y hy => (Finset.mem_product.1 (hmax.1 hy)).2
  have hI : IsUnionIndep M ((K.image Prod.snd : Finset α) : Set α) :=
    (isUnionIndep_iff_exists_commonIndep M _).2 ⟨K, rfl, hmax.2.1⟩
  refine ⟨K.image Prod.snd, T, hIS, Finset.filter_subset _ S, hI, le_antisymm
    (by simpa only [← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard] using
      hI.encard_le_encard_sdiff_add_sum_eRk (Finset.coe_subset.2 hIS) (T : Set α)) ?_⟩
  rw [Finset.card_image_of_injOn (unitPartitionMatroid_indep_iff.1 hmax.2.1.2), heq,
    unitPartitionMatroid_eRk, ← Finset.coe_image,
    show ((Finset.univ ×ˢ S) \ U).image Prod.snd = S \ T from Finset.ext fun x => by
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_product, Finset.mem_univ,
        true_and, T, Finset.mem_filter, not_and, not_forall, Prod.exists]
      grind,
    Set.encard_coe_eq_coe_finsetCard, add_comm, sum'_eRk]
  exact add_le_add (Finset.sum_le_sum fun i _ =>
    (M i).eRk_mono fun x hx => (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2 i) le_rfl

/-- Finite augmentation for `IsUnionIndep` via `exists_isUnionIndep_card_eq` and submodularity of
the rank sum `f T = |I \ T| + ∑ i, (M i).eRk ↑T`. -/
private theorem isUnionIndep_exists_insert [Finite ι] [DecidableEq α]
    (M : ι → Matroid α) {I J : Finset α}
    (hI : IsUnionIndep M (I : Set α)) (hJ : IsUnionIndep M (J : Set α)) (hlt : I.card < J.card) :
    ∃ e ∈ J, e ∉ I ∧ IsUnionIndep M ((insert e I : Finset α) : Set α) := by
  classical
  have := Fintype.ofFinite ι
  let f (T : Finset α) : ℕ∞ := ((I \ T).card : ℕ∞) + ∑ i : ι, (M i).eRk (T : Set α)
  have hge (T : Finset α) : (I.card : ℕ∞) ≤ f T := by
    simpa [f, ← Finset.coe_sdiff] using
      hI.encard_le_encard_sdiff_add_sum_eRk Set.Subset.rfl (T : Set α)
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_max_image
    ((I ∪ J).powerset.filter fun T => f T ≤ I.card) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.empty_subset _), by simp [f]⟩⟩
  obtain ⟨hT₀_sub, hT₀_le⟩ := Finset.mem_filter.1 hT₀_mem
  obtain ⟨e, heJT₀, heI⟩ := Finset.not_subset.1 fun (hsub : J \ T₀ ⊆ I) => (not_le.2 hlt) <|
    Nat.cast_le.1 <| (show (J.card : ℕ∞) ≤ ((J \ T₀).card : ℕ∞) + ∑ i : ι, (M i).eRk (T₀ : Set α) by
      simpa [← Finset.coe_sdiff] using
        hJ.encard_le_encard_sdiff_add_sum_eRk Set.Subset.rfl (T₀ : Set α)).trans <|
    (add_le_add (Nat.cast_le.2 (Finset.card_le_card
      (Finset.subset_sdiff.2 ⟨hsub, disjoint_sdiff_self_left⟩))) le_rfl).trans hT₀_le
  obtain ⟨heJ, heT₀⟩ := Finset.mem_sdiff.1 heJT₀
  refine ⟨e, heJ, heI, by_contra fun hnot => ?_⟩
  obtain ⟨I', T₁, hI'S, hT₁S, hI', heq⟩ := exists_isUnionIndep_card_eq M (insert e I)
  have hI'le : I'.card ≤ I.card := Nat.lt_add_one_iff.1 <| Finset.card_insert_of_notMem heI ▸
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hI'S, fun h => hnot (h ▸ hI')⟩)
  have hle_sdiff : (insert e I \ T₁).card ≤ (I \ T₁).card := Nat.cast_le.1 <|
    (ENat.add_le_add_iff_right fun h => by simp [h] at heq).1 <|
      (heq ▸ Nat.cast_le.2 hI'le).trans (hge T₁)
  have heT₁ : e ∈ T₁ := by_contra fun h => by
    rw [Finset.insert_sdiff_of_notMem _ h,
      Finset.card_insert_of_notMem fun h' => heI (Finset.mem_sdiff.1 h').1] at hle_sdiff
    omega
  have hT₁_le : f T₁ ≤ I.card := by
    simpa only [f, ← Finset.insert_sdiff_of_mem I heT₁, ← heq, Nat.cast_le] using hI'le
  have hunion_le : f (T₀ ∪ T₁) ≤ I.card := (ENat.add_le_add_iff_left (ENat.natCast_ne_top _)).1 <|
    (add_le_add (hge (T₀ ∩ T₁)) le_rfl).trans <| (show f (T₀ ∩ T₁) + f (T₀ ∪ T₁) ≤ f T₀ + f T₁ by
      simp only [f]
      rw [add_add_add_comm, add_add_add_comm ((I \ T₀).card : ℕ∞), ← Nat.cast_add, ← Nat.cast_add,
        Finset.sdiff_inter_distrib_right, Finset.sdiff_union_distrib,
        Finset.card_union_add_card_inter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ => by
        simpa only [Finset.coe_inter, Finset.coe_union] using
          (M i).eRk_inter_add_eRk_union_le (T₀ : Set α) (T₁ : Set α))).trans
      (add_le_add hT₀_le hT₁_le)
  exact (not_le.2 <| Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.2
    ⟨Finset.subset_union_left (s₁ := T₀) (s₂ := T₁),
      fun h => heT₀ (h ▸ Finset.mem_union_right _ heT₁)⟩)
    (hT₀_max (T₀ ∪ T₁) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.union_subset
      (Finset.mem_powerset.1 hT₀_sub) (hT₁S.trans (Finset.insert_subset
        (Finset.mem_union_right _ heJ) Finset.subset_union_left))), hunion_le⟩))

end ReductionHelpers

section MatroidUnion

variable {ι α : Type*} [Finite ι]

/-- The finitary **matroid union** of a finite family `M : ι → Matroid α` on ground set
`⋃ i, (M i).E`, whose independent sets are those whose finite subsets are `IsUnionIndep M`. On all
finite subsets (and everywhere when all `M i` have finite ground sets), independence in
`matroidUnion M` coincides with `IsUnionIndep M`. -/
noncomputable def matroidUnion (M : ι → Matroid α) : Matroid α :=
  letI := Classical.decEq α
  (IndepMatroid.ofFinset (⋃ i, (M i).E) (fun I : Finset α => IsUnionIndep M (I : Set α))
    (by simp)
    (fun I J hJ hIJ => hJ.subset (Finset.coe_subset.2 hIJ))
    (fun I J hI hJ hlt => isUnionIndep_exists_insert M hI hJ hlt)
    (fun I hI => hI.subset_ground)).matroid

/-- The ground set of `matroidUnion M` is `⋃ i, (M i).E`. -/
@[simp] theorem matroidUnion_ground (M : ι → Matroid α) :
    (matroidUnion M).E = ⋃ i, (M i).E := by
  classical
  dsimp only [matroidUnion]
  rw [IndepMatroid.matroid_E, IndepMatroid.ofFinset_E]

/-- On finite sets `I : Set α`, independence in `matroidUnion M` coincides with
`IsUnionIndep M I`. -/
theorem matroidUnion_indep_iff_of_finite (M : ι → Matroid α) {I : Set α} (hI : I.Finite) :
    (matroidUnion M).Indep I ↔ IsUnionIndep M I := by
  classical
  dsimp only [matroidUnion]
  rw [IndepMatroid.matroid_Indep, IndepMatroid.ofFinset_indep']
  exact ⟨fun h => by simpa only [hI.coe_toFinset] using h hI.toFinset (by simp),
    fun h _ => h.subset⟩

/-- When every `M i` is a finite matroid, `(matroidUnion M).Indep I ↔ IsUnionIndep M I` holds for
all sets `I : Set α`. -/
theorem matroidUnion_indep_iff (M : ι → Matroid α) [∀ i, (M i).Finite] {I : Set α} :
    (matroidUnion M).Indep I ↔ IsUnionIndep M I := by
  have hE : (⋃ i, (M i).E).Finite := Set.finite_iUnion fun i => (M i).ground_finite
  exact ⟨fun h => (matroidUnion_indep_iff_of_finite M (hE.subset h.subset_ground)).1 h,
    fun h => (matroidUnion_indep_iff_of_finite M (hE.subset h.subset_ground)).2 h⟩

end MatroidUnion

section MinMaxAndPartitioning

variable {ι α : Type*} [Fintype ι]

/-- **Edmonds' matroid union rank theorem** ([Schrijver2017]; [Schrijver2003]): for any finite
family `M : ι → Matroid α` and finite set `X : Set α`, the rank `(matroidUnion M).eRk X` equals
`⨅ T ⊆ X, (X \ T).encard + ∑ i, (M i).eRk T`. -/
theorem matroidUnion_eRk_eq_iInf (M : ι → Matroid α) {X : Set α} (hX : X.Finite) :
    (matroidUnion M).eRk X =
      ⨅ (T : Set α) (_ : T ⊆ X), (X \ T).encard + ∑ i : ι, (M i).eRk T := by
  classical
  refine le_antisymm (Matroid.eRk_le_iff.2 fun I hIX hI => le_iInf₂ fun T _ =>
    ((matroidUnion_indep_iff_of_finite M (hX.subset hIX)).1 hI).encard_le_encard_sdiff_add_sum_eRk
      hIX T) ?_
  obtain ⟨I, T, hIS, hTS, hI, heq⟩ := exists_isUnionIndep_card_eq M hX.toFinset
  refine (iInf₂_le (T : Set α) (hX.coe_toFinset ▸ Finset.coe_subset.2 hTS)).trans ?_
  rw [← hX.coe_toFinset, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard, ← heq,
    ← Set.encard_coe_eq_coe_finsetCard]
  exact ((matroidUnion_indep_iff_of_finite M I.finite_toSet).2 hI).encard_le_eRk_of_subset
    (Finset.coe_subset.2 hIS)

/-- **Edmonds' matroid union min–max theorem** (sup–inf form; [Schrijver2017]; [Schrijver2003]):
for any finite family `M : ι → Matroid α` and finite set `X : Set α`, the maximum cardinality of a
union-independent subset of `X` equals `⨅ T ⊆ X, (X \ T).encard + ∑ i, (M i).eRk T`. -/
theorem iSup_encard_isUnionIndep_eq_iInf (M : ι → Matroid α) {X : Set α} (hX : X.Finite) :
    ⨆ (I : Set α) (_ : I ⊆ X ∧ IsUnionIndep M I), I.encard =
      ⨅ (T : Set α) (_ : T ⊆ X), (X \ T).encard + ∑ i : ι, (M i).eRk T := by
  refine le_antisymm (iSup₂_le fun I hI => le_iInf₂ fun T _ =>
    hI.2.encard_le_encard_sdiff_add_sum_eRk hI.1 T) ?_
  rw [← matroidUnion_eRk_eq_iInf M hX]
  obtain ⟨I, hIX⟩ := (matroidUnion M).exists_isBasis' X
  rw [hIX.eRk_eq_encard]
  exact le_iSup₂ (f := fun (I : Set α) (_ : I ⊆ X ∧ IsUnionIndep M I) => I.encard) I
    ⟨hIX.subset, (matroidUnion_indep_iff_of_finite M (hX.subset hIX.subset)).1 hIX.indep⟩

/-- Lift a union-independent `Finset α` to a pairwise disjoint partition into independent
`Finset`s. -/
private theorem exists_partition_of_isUnionIndep [DecidableEq α] {M : ι → Matroid α}
    {S : Finset α} (hS : IsUnionIndep M (S : Set α)) :
    ∃ P : ι → Finset α, (∀ i, (M i).Indep (P i : Set α)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ Finset.univ.biUnion P = S := by
  classical
  obtain ⟨K, rfl, hK⟩ := (isUnionIndep_iff_exists_commonIndep M S).1 hS
  exact ⟨fun i => (K.filter (·.1 = i)).image Prod.snd,
    fun i => (Matroid.sum'_indep_iff.1 hK.1 i).subset fun _ hx => by
      obtain ⟨⟨_, _⟩, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact (Finset.mem_filter.1 hp).2 ▸ (Finset.mem_filter.1 hp).1,
    fun i j hij => Finset.disjoint_left.2 fun _ hx₁ hx₂ => by
      rcases Finset.mem_image.1 hx₁ with ⟨⟨_, _⟩, h₁, rfl⟩
      rcases Finset.mem_image.1 hx₂ with ⟨⟨_, _⟩, h₂, h12⟩
      exact hij ((Finset.mem_filter.1 h₁).2 ▸ (Finset.mem_filter.1 h₂).2 ▸ congrArg Prod.fst
        (unitPartitionMatroid_indep_iff.1 hK.2 (Finset.mem_filter.1 h₁).1
          (Finset.mem_filter.1 h₂).1 h12.symm)),
    Finset.ext fun _ => by simp⟩

/-- **Edmonds–Fulkerson matroid partitioning theorem** ([Schrijver2017]; [Schrijver2003]): a
finite set `S : Finset α` can be partitioned into pairwise disjoint sets `P i` with
`(M i).Indep (P i : Set α)` if and only if `(T.card : ℕ∞) ≤ ∑ i : ι, (M i).eRk ↑T` for every
`T ⊆ S`. -/
theorem exists_partition_indep_iff [DecidableEq α] (M : ι → Matroid α) (S : Finset α) :
    (∃ P : ι → Finset α, (∀ i, (M i).Indep (P i : Set α)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ Finset.univ.biUnion P = S) ↔
      ∀ T ⊆ S, (T.card : ℕ∞) ≤ ∑ i : ι, (M i).eRk (T : Set α) := by
  refine ⟨fun ⟨P, hP, _, hU⟩ T hTS => by
    simpa using (IsUnionIndep.subset ⟨fun i => (P i : Set α), hP, by simp [← hU]⟩
      (Finset.coe_subset.2 hTS)).encard_le_encard_sdiff_add_sum_eRk Set.Subset.rfl (T : Set α),
    fun hcond => by
      obtain ⟨I, T, hIS, hTS, hI, heq⟩ := exists_isUnionIndep_card_eq M S
      have hcard : (S.card : ℕ∞) ≤ I.card := by
        rw [heq, ← Finset.card_sdiff_add_card_eq_card hTS, Nat.cast_add]
        exact add_le_add le_rfl (hcond T hTS)
      exact exists_partition_of_isUnionIndep
        (Finset.eq_of_subset_of_card_le hIS (Nat.cast_le.1 hcard) ▸ hI)⟩

/-- **Edmonds' matroid covering / partitioning theorem** ([Schrijver2017]; [Schrijver2003]): a
finite set `S : Finset α` can be partitioned into `k` pairwise disjoint `M`-independent subsets if
and only if `(T.card : ℕ∞) ≤ k * M.eRk ↑T` for every `T ⊆ S`. -/
theorem exists_partition_indep_const_iff [DecidableEq α]
    (M : Matroid α) (k : ℕ) (S : Finset α) :
    (∃ P : Fin k → Finset α, (∀ i, M.Indep (P i : Set α)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ Finset.univ.biUnion P = S) ↔
      ∀ T ⊆ S, (T.card : ℕ∞) ≤ (k : ℕ∞) * M.eRk (T : Set α) := by
  simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
    exists_partition_indep_iff (fun _ : Fin k => M) S

/-- **Edmonds' disjoint bases (base-packing) theorem** ([Schrijver2017]; [Schrijver2003]): a finite
matroid `M : Matroid α` (`hE : M.E.Finite`) admits `k` pairwise disjoint bases if and only if
`k * M.eRank ≤ (M.E \ T).encard + k * M.eRk T` for every `T ⊆ M.E`. -/
theorem exists_disjoint_isBase_iff (M : Matroid α) (hE : M.E.Finite) (k : ℕ) :
    (∃ B : Fin k → Set α, (∀ i, M.IsBase (B i)) ∧ Pairwise (Function.onFun Disjoint B)) ↔
      ∀ T ⊆ M.E, (k : ℕ∞) * M.eRank ≤ (M.E \ T).encard + (k : ℕ∞) * M.eRk T := by
  classical
  have : M.Finite := ⟨hE⟩
  constructor
  · rintro ⟨B, hB, hd⟩ T _
    simpa only [Set.encard_iUnion_of_finite hd, finsum_eq_sum_of_fintype,
      (hB _).encard_eq_eRank, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
      IsUnionIndep.encard_le_encard_sdiff_add_sum_eRk ⟨B, fun i => (hB i).indep, rfl⟩
        (Set.iUnion_subset fun i => (hB i).subset_ground) T
  · intro hcond
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1
      (M.eRank_ne_top_iff.2 (Matroid.rankFinite_of_finite M))
    obtain ⟨I, T, -, hTE, hI, heq⟩ :=
      exists_isUnionIndep_card_eq (fun _ : Fin k => M) hE.toFinset
    obtain ⟨P, hP, hd, rfl⟩ := exists_partition_of_isUnionIndep hI
    have hk : k * r ≤ ∑ i, (P i).card := by
      have h := hcond T (hE.coe_toFinset ▸ Finset.coe_subset.2 hTE)
      rw [← hE.coe_toFinset, ← Finset.coe_sdiff, Set.encard_coe_eq_coe_finsetCard, ← hr] at h
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        Finset.card_biUnion fun _ _ _ _ h => hd h] at heq
      exact_mod_cast h.trans_eq heq.symm
    have hle (i : Fin k) : (P i).card ≤ r := by simpa [← hr] using (hP i).encard_le_eRank
    exact ⟨fun i => (P i : Set α), fun i => (hP i).isBase_of_eRk_ge (Finset.finite_toSet _)
      (by rw [(hP i).eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard,
        (Finset.sum_eq_sum_iff_of_le fun j _ => hle j).1 (le_antisymm
          (Finset.sum_le_sum fun j _ => hle j) (by simpa using hk)) i (Finset.mem_univ i), hr]),
      fun _ _ h => Finset.disjoint_coe.2 (hd h)⟩

end MinMaxAndPartitioning

end Cslib.Algorithms.Lean.Matroid

end
