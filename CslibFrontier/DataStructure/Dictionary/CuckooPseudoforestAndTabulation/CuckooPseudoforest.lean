/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators

/-!
# Capacitated `(d, b)`-Cuckoo Hypergraph and `(2, 1)`-Cuckoo Pseudoforest Equivalences

Zero-`Real`, computable finite combinatorial characterizations for cuckoo hashing:

1. **Capacitated `(d, b)`-cuckoo hypergraphs** ([Hakimi1965], [FotakisPaghSandersSpirakis2005],
   [DietzfelbingerWeidling2007]): exact 3-way equivalence between load-`≤ b` placement, key-side
   Hall expansion, and bucket-side Hakimi density (`isCapacitatedPlaceable_tfae`).
2. **`(2, 1)`-cuckoo multigraphs** ([PaghRodler2004]): exact 4-way equivalence between cuckoo
   placeability, key-side Hall expansion, bucket-side induced-edge density, and the computable
   connected-component pseudoforest condition (`isCuckooPlaceable_iff_pseudoforest`), together with
   the dynamic single-key insertion dichotomy (`isCuckooPlaceable_insert_iff`) and bipartite
   two-table specialization (`twoTableCuckoo_iff_card_le_add`).

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCapacitatedPlaceable`,
  `SatisfiesKeyHall`, `SatisfiesBucketDensity`: `(d, b)`-cuckoo placement, key-side Hall expansion,
  and bucket-side Hakimi density predicates.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsCuckooPlaceable`,
  `cuckooStep`, `cuckooComponent`, `inducedEdgeCount`, `IsCuckooPseudoforest`:
  `(2, 1)`-cuckoo multigraph placement and computable connected-component pseudoforest predicate.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.CuckooPlaceableEquiv`: named 4-way
  characterization structure for `(2, 1)`-cuckoo multigraphs.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCapacitatedPlaceable_tfae`: exact 3-way
  Hall–Hakimi equivalence for capacitated `(d, b)`-cuckoo hashing.
* Cslib.DataStructure.Dictionary.CuckooAndTabulation:
  `card_cuckooComponent_le_inducedEdgeCount_add_one` — every connected component `C` satisfies
  `|C| ≤ |E[C]| + 1`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCuckooPlaceable_iff_pseudoforest`: exact
  4-way `(2, 1)`-cuckoo pseudoforest characterization.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isCuckooPlaceable_insert_iff`: dynamic
  single-key insertion dichotomy in terms of component saturation.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.twoTableCuckoo_iff_card_le_add`: bipartite
  two-table cuckoo specialization.

## Implementation notes

* Capacitated `(d, b)`-placement is reduced to Mathlib's finite Hall marriage theorem by expanding
  each bucket `v : V` into `b` distinct slots `V × Fin b` and assigning keys per bucket via
  `Finset.equivFin`.
* Connected components of the `(2, 1)`-cuckoo multigraph are computed constructively by iterating
  `cuckooStep` `Fintype.card V` times (`cuckooComponent`), while `inducedEdgeCount` counts keys in
  `K` with full multiplicity so self-loops and parallel edges are faithfully accounted for.
* The monotone potential `|E[S]| - |S|` under `cuckooStep` drives both the component tree/unicyclic
  bound (`card_cuckooComponent_le_inducedEdgeCount_add_one`) and the reduction from arbitrary vertex
  subsets `U` to connected components in `isCuckooPlaceable_iff_pseudoforest` and
  `isCuckooPlaceable_insert_iff`.

## References

* [Hakimi1965]
* [PaghRodler2004]
* [FotakisPaghSandersSpirakis2005]
* [DietzfelbingerWeidling2007]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-! ### 1. Capacitated `(d, b)`-Cuckoo Hall–Hakimi Equivalence -/

section Capacitated

variable {K V : Type*} [DecidableEq V]

/-- Key-side Hall expansion for capacity `b`: every key subset `T` satisfies
`T.card ≤ b * (T.biUnion choices).card`. -/
@[expose] def SatisfiesKeyHall (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ T : Finset K, T.card ≤ b * (T.biUnion choices).card

variable [Fintype K]

/-- Valid load-`≤ b` placement assigning each key `x : K` to one of `choices x` so every bucket
`v : V` receives at most `b` keys. -/
@[expose] def IsCapacitatedPlaceable (b : ℕ) (choices : K → Finset V) : Prop :=
  ∃ place : K → V,
    (∀ x : K, place x ∈ choices x) ∧
    ∀ v : V, (Finset.univ.filter fun x : K => place x = v).card ≤ b

/-- Bucket-side Hakimi density for capacity `b`: every bucket subset `U` wholly contains the choice
set of at most `b * U.card` keys. -/
@[expose] def SatisfiesBucketDensity (b : ℕ) (choices : K → Finset V) : Prop :=
  ∀ U : Finset V, (Finset.univ.filter fun x : K => choices x ⊆ U).card ≤ b * U.card

/-- **Exact 3-Way `(d, b)`-Cuckoo Hypergraph Placement Characterization** ([Hakimi1965],
[FotakisPaghSandersSpirakis2005], [DietzfelbingerWeidling2007]): load-`≤ b` placement, key-side
Hall expansion, and bucket-side Hakimi density are pairwise equivalent for all `b : ℕ`. -/
theorem isCapacitatedPlaceable_tfae (b : ℕ) (choices : K → Finset V) :
    (IsCapacitatedPlaceable b choices ↔ SatisfiesKeyHall b choices) ∧
    (SatisfiesKeyHall b choices ↔ SatisfiesBucketDensity b choices) := by
  classical
  let slots : K → Finset (V × Fin b) := fun x => choices x ×ˢ Finset.univ
  have hhall : SatisfiesKeyHall b choices ↔
      ∃ f : K → V × Fin b, Function.Injective f ∧ ∀ x, f x ∈ slots x := by
    rw [← Finset.all_card_le_biUnion_card_iff_existsInjective' slots]
    refine forall_congr' fun T => ?_
    rw [show T.biUnion slots = T.biUnion choices ×ˢ (Finset.univ : Finset (Fin b)) by
      ext ⟨v, j⟩
      simp [slots], Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  refine ⟨?_, fun hhall U => (hhall _).trans <| Nat.mul_le_mul_left b <|
      Finset.card_le_card (Finset.biUnion_subset.mpr fun _ hx => (Finset.mem_filter.mp hx).2),
    fun hdens T => (Finset.card_le_card fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.subset_biUnion_of_mem choices hx⟩).trans
      (hdens _)⟩
  rw [hhall]
  refine ⟨fun ⟨place, hmem, hcap⟩ => ?_, fun ⟨f, hinj, hmem⟩ =>
    ⟨fun x => (f x).1, fun x => (Finset.mem_product.mp (hmem x)).1, fun v => by
      simpa using Finset.card_le_card_of_injOn (fun x => (f x).2) (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => hinj (Prod.ext (by simp_all) h))⟩⟩
  have haux : ∀ {v₁ v₂ : V} (x y : K) (hx : x ∈ Finset.univ.filter (place · = v₁))
      (hy : y ∈ Finset.univ.filter (place · = v₂)),
      v₁ = v₂ → (Finset.equivFin _ ⟨x, hx⟩).val = (Finset.equivFin _ ⟨y, hy⟩).val → x = y := by
    rintro _ _ x y hx hy rfl h
    exact congrArg Subtype.val ((Finset.equivFin _).injective (Fin.ext h))
  exact ⟨fun x => (place x, Fin.castLE (hcap _) ((Finset.univ.filter (place · = place x)).equivFin
      ⟨x, by simp⟩)),
    fun x y hxy => haux x y _ _ (congrArg Prod.fst hxy) (congrArg (Fin.val ∘ Prod.snd) hxy),
    fun x => by simpa [slots] using hmem x⟩

end Capacitated

/-! ### 2. `(2, 1)`-Cuckoo Multigraph Connected Components and Pseudoforests -/

/-- Standard `2`-choice `1`-slot cuckoo placeability under endpoint maps `h₀ h₁ : K → V` (allowing
self-loops and parallel edges). -/
@[expose] def IsCuckooPlaceable {K V : Type*} (h₀ h₁ : K → V) : Prop :=
  ∃ place : K → V, (∀ x : K, place x = h₀ x ∨ place x = h₁ x) ∧ Function.Injective place

/-- Symmetric edge adjacency of the cuckoo multigraph generated by `h₀ h₁ : K → V`. -/
private def CuckooAdj {K V : Type*} (h₀ h₁ : K → V) (u v : V) : Prop :=
  ∃ x : K, (h₀ x = u ∧ h₁ x = v) ∨ (h₀ x = v ∧ h₁ x = u)

section CuckooComponents

variable {K V : Type*} [Fintype K] [DecidableEq V]

/-- Computable one-step edge-neighborhood expansion of `S` in the cuckoo multigraph `(h₀, h₁)`. -/
@[expose] def cuckooStep (h₀ h₁ : K → V) (S : Finset V) : Finset V :=
  S ∪ Finset.univ.biUnion fun x : K =>
    if h₀ x ∈ S ∨ h₁ x ∈ S then {h₀ x, h₁ x} else ∅

/-- Computable connected-component vertex set of `v : V` in the cuckoo multigraph `(h₀, h₁)`. -/
@[expose] def cuckooComponent [Fintype V] (h₀ h₁ : K → V) (v : V) : Finset V :=
  (cuckooStep h₀ h₁)^[Fintype.card V] {v}

/-- Number of cuckoo edges (keys in `K`, counted with multiplicity including self-loops and
parallel edges) completely contained inside `U : Finset V`. -/
@[expose] def inducedEdgeCount (h₀ h₁ : K → V) (U : Finset V) : ℕ :=
  (Finset.univ.filter fun x : K => h₀ x ∈ U ∧ h₁ x ∈ U).card

/-- A cuckoo multigraph `(h₀, h₁)` is a pseudoforest when every connected component spans at most
as many edges (with multiplicity) as vertices. -/
@[expose] def IsCuckooPseudoforest [Fintype V] (h₀ h₁ : K → V) : Prop :=
  ∀ v : V, inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) ≤ (cuckooComponent h₀ h₁ v).card

/-- Four-way equivalence characterizing `(2, 1)`-cuckoo placeability of `(h₀, h₁)` via key-side
Hall expansion, bucket-side edge density, and the component pseudoforest condition. -/
structure CuckooPlaceableEquiv [Fintype V] (h₀ h₁ : K → V) : Prop where
  /-- Placeability is equivalent to key-side Hall expansion. -/
  iff_keyHall :
    IsCuckooPlaceable h₀ h₁ ↔ ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card
  /-- Placeability is equivalent to bucket-side induced-edge density. -/
  iff_bucketDensity :
    IsCuckooPlaceable h₀ h₁ ↔ ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card
  /-- Placeability is equivalent to every connected component being a pseudoforest. -/
  iff_pseudoforest :
    IsCuckooPlaceable h₀ h₁ ↔ IsCuckooPseudoforest h₀ h₁

section StepLemmas

variable (h₀ h₁ : K → V)

private theorem mem_cuckooStep_iff (S : Finset V) (w : V) :
    w ∈ cuckooStep h₀ h₁ S ↔ w ∈ S ∨ ∃ u ∈ S, CuckooAdj h₀ h₁ u w := by
  simp only [cuckooStep, CuckooAdj, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and, apply_ite (w ∈ ·), Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
  grind

private theorem subset_cuckooStep_iter (S : Finset V) :
    ∀ n : ℕ, S ⊆ (cuckooStep h₀ h₁)^[n] S
  | 0 => Finset.Subset.rfl
  | n + 1 => (subset_cuckooStep_iter S n).trans
      (Function.iterate_succ_apply' _ _ _ ▸ Finset.subset_union_left)

private theorem cuckooStep_iter_card_stabilizes [Fintype V] (S : Finset V) :
    cuckooStep h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] S) =
      (cuckooStep h₀ h₁)^[Fintype.card V] S := by
  by_contra hne
  have hgrow : ∀ k ≤ Fintype.card V + 1, k ≤ ((cuckooStep h₀ h₁)^[k] S).card := fun k => by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk
      refine Nat.succ_le_of_lt ((ih (by omega)).trans_lt <| Finset.card_lt_card <|
        Finset.ssubset_iff_subset_ne.mpr ⟨Function.iterate_succ_apply' _ _ _ ▸
          Finset.subset_union_left, fun heq => hne ?_⟩)
      rw [Function.iterate_succ_apply'] at heq
      have hfix := Function.iterate_fixed heq.symm (Fintype.card V - k)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at hfix
      rw [hfix, ← heq]
  exact absurd (hgrow (Fintype.card V + 1) le_rfl)
    (not_le.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))

private theorem mem_cuckooStep_iter_card_iff [Fintype V] (S : Finset V) (w : V) :
    w ∈ (cuckooStep h₀ h₁)^[Fintype.card V] S ↔
      ∃ u ∈ S, Relation.ReflTransGen (CuckooAdj h₀ h₁) u w :=
  ⟨by
    suffices ∀ n w, w ∈ (cuckooStep h₀ h₁)^[n] S →
        ∃ u ∈ S, Relation.ReflTransGen (CuckooAdj h₀ h₁) u w from this _ w
    intro n
    induction n with
    | zero => exact fun w hw => ⟨w, hw, .refl⟩
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply', mem_cuckooStep_iff] at hw
      exact hw.elim (ih w) fun ⟨z, hz, hadj⟩ =>
        match ih z hz with | ⟨u, hu, hr⟩ => ⟨u, hu, hr.tail hadj⟩,
   by
    rintro ⟨u, huS, hreach⟩
    induction hreach with
    | refl => exact subset_cuckooStep_iter h₀ h₁ S _ huS
    | tail _ hadj ih =>
      rw [← cuckooStep_iter_card_stabilizes h₀ h₁ S, mem_cuckooStep_iff]
      exact Or.inr ⟨_, ih, hadj⟩⟩

private theorem mem_cuckooComponent_iff [Fintype V] (v w : V) :
    w ∈ cuckooComponent h₀ h₁ v ↔ Relation.ReflTransGen (CuckooAdj h₀ h₁) v w := by
  simp [cuckooComponent, mem_cuckooStep_iter_card_iff]

private theorem inducedEdgeCount_add_iter_card_le (S : Finset V) (n : ℕ) :
    inducedEdgeCount h₀ h₁ S + ((cuckooStep h₀ h₁)^[n] S).card ≤
      inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[n] S) + S.card := by
  induction n with
  | zero => simp
  | succ n ih =>
    classical
    rw [Function.iterate_succ_apply']
    let A := (cuckooStep h₀ h₁)^[n] S
    let A' := cuckooStep h₀ h₁ A
    let E := Finset.univ.filter fun x : K => h₀ x ∈ A ∧ h₁ x ∈ A
    let E' := Finset.univ.filter fun x : K => h₀ x ∈ A' ∧ h₁ x ∈ A'
    have hSsub : A ⊆ A' := Finset.subset_union_left
    have hEsub : E ⊆ E' := fun _ hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hSsub (Finset.mem_filter.mp hx).2.1, hSsub (Finset.mem_filter.mp hx).2.2⟩
    have hcover : A' \ A ⊆ (E' \ E).image fun x => if h₀ x ∈ A then h₁ x else h₀ x := fun w hw => by
      simp only [A', E', E, cuckooStep, Finset.mem_sdiff, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_univ, true_and, apply_ite (w ∈ ·), Finset.mem_insert,
        Finset.mem_singleton, Finset.notMem_empty, Finset.mem_image, Finset.mem_filter] at hw ⊢
      obtain ⟨h | ⟨x, hx⟩, hwA⟩ := hw
      · exact (hwA h).elim
      · split_ifs at hx with hinc
        refine ⟨x, ⟨⟨Or.inr ⟨x, ?_⟩, Or.inr ⟨x, ?_⟩⟩, by grind⟩, by grind⟩ <;> simp [hinc]
    have hstep : E.card + A'.card ≤ E'.card + A.card := by finset_card
    change inducedEdgeCount h₀ h₁ S + A'.card ≤ E'.card + S.card
    change inducedEdgeCount h₀ h₁ S + A.card ≤ E.card + S.card at ih
    omega

/-- Every connected component `C` satisfies `|C| ≤ |E[C]| + 1`, so each component of a cuckoo
pseudoforest is either a tree (`|E[C]| + 1 = |C|`) or unicyclic (`|E[C]| = |C|`). -/
theorem card_cuckooComponent_le_inducedEdgeCount_add_one [Fintype V] (v : V) :
    (cuckooComponent h₀ h₁ v).card ≤
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) + 1 := by
  have h := inducedEdgeCount_add_iter_card_le h₀ h₁ {v} (Fintype.card V)
  simp only [Finset.card_singleton] at h
  exact (Nat.le_add_left _ _).trans h

private theorem card_and_edgeCount_closure [Fintype V] (U : Finset V) :
    ((cuckooStep h₀ h₁)^[Fintype.card V] U).card =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), C.card ∧
    inducedEdgeCount h₀ h₁ ((cuckooStep h₀ h₁)^[Fintype.card V] U) =
      ∑ C ∈ U.image (cuckooComponent h₀ h₁), inducedEdgeCount h₀ h₁ C := by
  classical
  let comps := U.image (cuckooComponent h₀ h₁)
  have hsymm : ∀ {u v : V}, Relation.ReflTransGen (CuckooAdj h₀ h₁) u v →
      Relation.ReflTransGen (CuckooAdj h₀ h₁) v u :=
    fun h => h.rec .refl fun _ hadj ih => .head (hadj.imp fun _ => Or.symm) ih
  have hdisj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    rintro _ hC₁ _ hC₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hC₂
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ => hne <| Finset.ext fun z => by
      simp only [id_eq, mem_cuckooComponent_iff h₀ h₁] at hw₁ hw₂ ⊢
      exact ⟨(hw₂.trans (hsymm hw₁)).trans, (hw₁.trans (hsymm hw₂)).trans⟩
  have hcl : (cuckooStep h₀ h₁)^[Fintype.card V] U = comps.biUnion id := by
    ext w
    simp only [comps, mem_cuckooStep_iter_card_iff, Finset.mem_biUnion, Finset.mem_image, id_eq]
    grind [mem_cuckooComponent_iff h₀ h₁]
  let E : Finset V → Finset K := fun A => Finset.univ.filter fun x : K => h₀ x ∈ A ∧ h₁ x ∈ A
  have hEeq : E ((cuckooStep h₀ h₁)^[Fintype.card V] U) = comps.biUnion E := by
    ext x
    have hadj : CuckooAdj h₀ h₁ (h₀ x) (h₁ x) := ⟨x, Or.inl ⟨rfl, rfl⟩⟩
    simp only [E, hcl, comps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image, id_eq]
    grind [mem_cuckooComponent_iff h₀ h₁]
  exact ⟨(congrArg Finset.card hcl).trans (Finset.card_biUnion hdisj),
    (congrArg Finset.card hEeq).trans (Finset.card_biUnion fun C₁ hC₁ C₂ hC₂ hne =>
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ =>
        Finset.disjoint_left.mp (hdisj hC₁ hC₂ hne) (Finset.mem_filter.mp hx₁).2.1
          (Finset.mem_filter.mp hx₂).2.1)⟩

/-- **Exact 4-Way Cuckoo Multigraph Pseudoforest Theorem:** `IsCuckooPlaceable h₀ h₁` holds iff
key-side Hall holds iff every `U` has `|E[U]| ≤ |U|` iff `(h₀, h₁)` is a pseudoforest. -/
theorem isCuckooPlaceable_iff_pseudoforest [Fintype V] :
    CuckooPlaceableEquiv h₀ h₁ := by
  classical
  let choices : K → Finset V := fun x => {h₀ x, h₁ x}
  have hcap : IsCuckooPlaceable h₀ h₁ ↔ IsCapacitatedPlaceable 1 choices :=
    ⟨fun ⟨p, hm, hi⟩ => ⟨p, fun x => by simpa [choices] using hm x, fun v =>
        Finset.card_le_one.mpr fun x hx y hy => hi (by simp_all)⟩,
      fun ⟨p, hm, hc⟩ => ⟨p, fun x => by simpa [choices] using hm x, fun x y hxy =>
        Finset.card_le_one.mp (hc (p x)) x (by simp) y (by simp [hxy])⟩⟩
  have htfae := isCapacitatedPlaceable_tfae 1 choices
  have hkey : SatisfiesKeyHall 1 choices ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀ ∪ T.image h₁).card :=
    forall_congr' fun T => by
      rw [show T.biUnion choices = T.image h₀ ∪ T.image h₁ by
        ext v
        simp only [choices, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_union, Finset.mem_image]
        grind, Nat.one_mul]
  have h2 : IsCuckooPlaceable h₀ h₁ ↔ ∀ U : Finset V, inducedEdgeCount h₀ h₁ U ≤ U.card :=
    hcap.trans (htfae.1.trans (htfae.2.trans (by
      simp [SatisfiesBucketDensity, inducedEdgeCount, choices, Finset.insert_subset_iff])))
  refine ⟨hcap.trans (htfae.1.trans hkey), h2, h2.trans ⟨fun hU v => hU _, fun hp U => ?_⟩⟩
  have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
  obtain ⟨hVcard, hEcard⟩ := card_and_edgeCount_closure h₀ h₁ U
  have hsum := Finset.sum_le_sum (s := U.image (cuckooComponent h₀ h₁))
    (f := inducedEdgeCount h₀ h₁) (g := Finset.card) fun C hC =>
      match Finset.mem_image.mp hC with | ⟨u, _, hu⟩ => hu ▸ hp u
  omega

end StepLemmas

/-- **Exact Dynamic Cuckoo Insertion Dichotomy:** inserting one fresh key with endpoints `(u, v)`
into a placeable cuckoo multigraph preserves placeability iff at least one of the components of `u`
and `v` is strictly unsaturated (`|E[C]| < |C|`). -/
theorem isCuckooPlaceable_insert_iff [Fintype V]
    {h₀ h₁ : K → V} (hplace : IsCuckooPlaceable h₀ h₁) (u v : V) :
    IsCuckooPlaceable (fun o : Option K => o.elim u h₀) (fun o : Option K => o.elim v h₁) ↔
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ u) < (cuckooComponent h₀ h₁ u).card ∨
      inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ v) < (cuckooComponent h₀ h₁ v).card := by
  classical
  have hdens := (isCuckooPlaceable_iff_pseudoforest h₀ h₁).iff_bucketDensity.mp hplace
  have hedge_ins : ∀ U : Finset V,
      inducedEdgeCount (fun o : Option K => o.elim u h₀) (fun o : Option K => o.elim v h₁) U =
        inducedEdgeCount h₀ h₁ U + if u ∈ U ∧ v ∈ U then 1 else 0 := fun U => by
    simp only [inducedEdgeCount, Finset.card_filter, Fintype.sum_option, Option.elim_none,
      Option.elim_some]
    exact Nat.add_comm _ _
  rw [(isCuckooPlaceable_iff_pseudoforest _ _).iff_bucketDensity]
  refine ⟨fun hU => ?_, fun hlt U => ?_⟩
  · have hsub := subset_cuckooStep_iter h₀ h₁ ({u, v} : Finset V) (Fintype.card V)
    have hW := hU ((cuckooStep h₀ h₁)^[Fintype.card V] {u, v})
    rw [hedge_ins, ite_eq_left ⟨hsub (by simp), hsub (by simp)⟩] at hW
    obtain ⟨hVcard, hEcard⟩ := card_and_edgeCount_closure h₀ h₁ {u, v}
    obtain ⟨C, hC, hClt⟩ := Finset.exists_lt_of_sum_lt (show
      ∑ C ∈ ({u, v} : Finset V).image (cuckooComponent h₀ h₁), inducedEdgeCount h₀ h₁ C <
        ∑ C ∈ ({u, v} : Finset V).image (cuckooComponent h₀ h₁), C.card by omega)
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hC
    grind
  · rw [hedge_ins]
    split_ifs with huv
    · have hmono := inducedEdgeCount_add_iter_card_le h₀ h₁ U (Fintype.card V)
      obtain ⟨hVcard, hEcard⟩ := card_and_edgeCount_closure h₀ h₁ U
      obtain ⟨w, hwU, hltw⟩ : ∃ w ∈ U,
          inducedEdgeCount h₀ h₁ (cuckooComponent h₀ h₁ w) < (cuckooComponent h₀ h₁ w).card :=
        hlt.elim (fun h => ⟨u, huv.1, h⟩) (fun h => ⟨v, huv.2, h⟩)
      have hstrict := Finset.sum_lt_sum (s := U.image (cuckooComponent h₀ h₁))
        (f := inducedEdgeCount h₀ h₁) (g := Finset.card) (fun C _ => hdens C)
        ⟨_, Finset.mem_image_of_mem _ hwU, hltw⟩
      omega
    · simpa using hdens U

end CuckooComponents

/-- **Bipartite Two-Table Specialization** ([PaghRodler2004]): two-table cuckoo placement holds iff
`∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card`. -/
theorem twoTableCuckoo_iff_card_le_add {K : Type*}
    {m₀ m₁ : ℕ} (h₀ : K → Fin m₀) (h₁ : K → Fin m₁) :
    IsCuckooPlaceable (fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (fun x : K => Sum.inr (h₁ x)) ↔
      ∀ T : Finset K, T.card ≤ (T.image h₀).card + (T.image h₁).card := by
  by_cases hfin : Finite K
  · have : Fintype K := Fintype.ofFinite K
    rw [(isCuckooPlaceable_iff_pseudoforest _ _).iff_keyHall]
    refine forall_congr' fun T => ?_
    have hdisj : Disjoint (T.image fun x : K => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁))
        (T.image fun x : K => Sum.inr (h₁ x)) :=
      Finset.disjoint_left.mpr fun _ h0 h1 => by
        simp only [Finset.mem_image] at h0 h1
        grind
    rw [Finset.card_union_of_disjoint hdisj,
      show (T.image fun x => (Sum.inl (h₀ x) : Fin m₀ ⊕ Fin m₁)) = (T.image h₀).image Sum.inl from
        Finset.image_image.symm,
      show (T.image fun x => (Sum.inr (h₁ x) : Fin m₀ ⊕ Fin m₁)) = (T.image h₁).image Sum.inr from
        Finset.image_image.symm,
      Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_image_of_injective _ Sum.inr_injective]
  · refine ⟨fun ⟨place, _, hinj⟩ => (hfin (.of_injective place hinj)).elim, fun hhall => ?_⟩
    have : Infinite K := not_finite_iff_infinite.mp hfin
    let T : Finset K := (Finset.range (m₀ + m₁ + 1)).map (Infinite.natEmbedding K)
    have hT := hhall T
    have hTcard : T.card = m₀ + m₁ + 1 := by simp [T]
    have h0 : (T.image h₀).card ≤ m₀ := by simpa using Finset.card_le_univ (T.image h₀)
    have h1 : (T.image h₁).card ≤ m₁ := by simpa using Finset.card_le_univ (T.image h₁)
    omega

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
