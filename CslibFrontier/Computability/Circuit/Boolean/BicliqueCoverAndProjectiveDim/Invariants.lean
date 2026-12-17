/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.Slice
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Combinatorics.RectangleFreeMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
import CslibFrontier.Tactic.FinIndex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Extremal Matrix Invariants: Biclique Covers, Star Covers, and Projective Dimension

This module defines pure extremal-graph and linear-algebraic complexity measures on finite Boolean
matrices together with their core Zarankiewicz rectangle/co-biclique bounds, general counting
upper bounds, and the bipartite truth-table bridge to Boolean functions and languages.

## Main definitions

* `Cslib.maxRowWeight`, `Cslib.maxColWeight`: maximum row and column `true`-weights of a finite
  Boolean matrix.
* `Cslib.IsBicliqueCover`, `Cslib.bicliqueCoverNumber`: monochromatic biclique covers and the
  biclique cover number `bc(A)` [Jukna2012].
* `Cslib.CoBicliqueClause`, `Cslib.IsBipartiteStarCover`, `Cslib.bipartiteStarCoverCost`:
  two-level union-of-intersections co-biclique / star covers and cost `sc₂(A)`
  [PudlakRodlSavicky1988], [Jukna2006].
* `Cslib.IsBipartiteProjRep`, `Cslib.bipartiteProjDim`: Pudlák–Rödl subspace-intersection
  representations and bipartite projective dimension `pd_K(A)` over a division ring `K`
  [PudlakRodl1992].
* `Cslib.Circuits.Boolean.splitMatrix`, `Cslib.Circuits.Boolean.languageOfBipartiteFamily`:
  bipartite truth-table matrix of a Boolean function and all-length language of a bipartite matrix
  family.

## Main results

* `Cslib.card_mul_le_max_deg_of_allTrue`: elementary `K_{s+1,t+1}`-free degree bound for a single
  monochromatic rectangle.
* `Cslib.boolMatrixWeight_le_three_pow_cobiclique_of_bipartiteFree` and
  `Cslib.boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree`: the `3 ^ d` degree-aware and
  `2 ^ d` global-cardinality co-biclique atom-partition bounds [PudlakRodlSavicky1988],
  [Jukna2012].
* `Cslib.two_pow_sq_le_of_forall_bipartiteStarCoverCost_le`: general counting inequality for
  two-level star covers [PudlakRodlSavicky1988].
* `Cslib.two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le`: general counting inequality for
  `ZMod 2` projective dimension [PudlakRodl1992].

## Implementation notes

* The three minimization invariants (`bicliqueCoverNumber`, `bipartiteStarCoverCost`,
  `bipartiteProjDim`) are defined via `Nat.find` on a row-finite matrix `[Finite U]` (witnessed by
  row stars or coordinate subspaces), with paired `_le_of_...` and `exists_...` interface lemmas so
  callers never unfold `Nat.find`.
* `two_pow_sq_le_of_forall_bipartiteStarCoverCost_le` encodes a two-level star cover as a flat
  sequence of `StarCodeEntry N` instructions decoded through a named `StarDecodeState`, keeping all
  encoding details private and avoiding nested tuple projections.
* `two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le` factors out dimension monotonicity of
  projective representations (`exists_isBipartiteProjRep_of_le`) and finite-dimensional spanning
  tuples (`exists_span_range_eq`) over any division ring `K`.

## References

* [S. Jukna, *On graph complexity*][Jukna2006]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [P. Pudlák, V. Rödl, *A combinatorial approach to complexity*][PudlakRodl1992]
* [P. Pudlák, V. Rödl, P. Savický, *Graph complexity*][PudlakRodlSavicky1988]
-/

public section

namespace Cslib

open Finset

/-! ### Section 1: Monochromatic biclique covers and co-biclique atom bounds -/

section BicliqueCovers

variable {U V : Type*}

/-- Maximum number of `true` entries in any row of a finite Boolean matrix `A`. -/
@[expose] def maxRowWeight [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun u : U => #(univ.filter fun v : V => A u v = true)

/-- Maximum number of `true` entries in any column of a finite Boolean matrix `A`. -/
@[expose] def maxColWeight [Fintype U] [Fintype V] (A : Matrix U V Bool) : ℕ :=
  univ.sup fun v : V => #(univ.filter fun u : U => A u v = true)

/-- A family of `k` combinatorial rectangles `X i × Y i` forms a *monochromatic biclique cover* of
`A : Matrix U V Bool` when every rectangle lies in `A⁻¹(true)` and their union covers all `true`
entries of `A` [Jukna2012]. -/
structure IsBicliqueCover (A : Matrix U V Bool) {k : ℕ}
    (X : Fin k → Set U) (Y : Fin k → Set V) : Prop where
  /-- Every rectangle `X i × Y i` lies inside `A⁻¹(true)`. -/
  monochromatic : ∀ i u v, u ∈ X i → v ∈ Y i → A u v = true
  /-- Every `true` entry of `A` belongs to some rectangle `X i × Y i`. -/
  covers : ∀ u v, A u v = true → ∃ i, u ∈ X i ∧ v ∈ Y i

private theorem isBicliqueCover_rowStars [Fintype U] (A : Matrix U V Bool) :
    IsBicliqueCover A
      (fun i : Fin (Fintype.card U) => {(Fintype.equivFin U).symm i})
      (fun i : Fin (Fintype.card U) => {v : V | A ((Fintype.equivFin U).symm i) v = true}) where
  monochromatic i u v hu hv := by
    rw [Set.mem_singleton_iff.mp hu]
    exact hv
  covers u v huv := by
    refine ⟨Fintype.equivFin U u, ?_, ?_⟩
    · simp only [Set.mem_singleton_iff, Equiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using huv

private theorem exists_isBicliqueCover [Finite U] (A : Matrix U V Bool) :
    ∃ k : ℕ, ∃ (X : Fin k → Set U) (Y : Fin k → Set V), IsBicliqueCover A X Y := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, _, _, isBicliqueCover_rowStars A⟩

/-- The *biclique cover number* `bc(A)` of a row-finite Boolean matrix `A`: the minimum `k : ℕ`
admitting a monochromatic biclique cover of `A` by `k` rectangles [Jukna2012]. -/
noncomputable def bicliqueCoverNumber [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBicliqueCover A)

private theorem isBicliqueCover_colStars [Fintype V] (A : Matrix U V Bool) :
    IsBicliqueCover A
      (fun j : Fin (Fintype.card V) => {u : U | A u ((Fintype.equivFin V).symm j) = true})
      (fun j : Fin (Fintype.card V) => {(Fintype.equivFin V).symm j}) where
  monochromatic j u v hu hv := by
    rw [Set.mem_singleton_iff.mp hv]
    exact hu
  covers u v huv := by
    refine ⟨Fintype.equivFin V v, ?_, ?_⟩
    · simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using huv
    · simp only [Set.mem_singleton_iff, Equiv.symm_apply_apply]

/-- Any monochromatic biclique cover of `A` of size `k` bounds `bicliqueCoverNumber A ≤ k`. -/
theorem bicliqueCoverNumber_le_of_isBicliqueCover [Finite U]
    {A : Matrix U V Bool} {k : ℕ} {X : Fin k → Set U} {Y : Fin k → Set V}
    (hcov : IsBicliqueCover A X Y) : bicliqueCoverNumber A ≤ k :=
  open scoped Classical in
  Nat.find_min' (exists_isBicliqueCover A) ⟨X, Y, hcov⟩

/-- `bicliqueCoverNumber A` is attained by a monochromatic biclique cover of `A`. -/
theorem exists_isBicliqueCover_bicliqueCoverNumber [Finite U] (A : Matrix U V Bool) :
    ∃ (X : Fin (bicliqueCoverNumber A) → Set U) (Y : Fin (bicliqueCoverNumber A) → Set V),
      IsBicliqueCover A X Y :=
  open scoped Classical in
  Nat.find_spec (exists_isBicliqueCover A)

/-- Every `U × V` Boolean matrix is covered by at most `min (Fintype.card U) (Fintype.card V)`
row or column stars. -/
theorem bicliqueCoverNumber_le_min_card [Fintype U] [Fintype V] (A : Matrix U V Bool) :
    bicliqueCoverNumber A ≤ min (Fintype.card U) (Fintype.card V) :=
  le_min (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_rowStars A))
    (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_colStars A))

/-- Core Zarankiewicz bound on a single monochromatic rectangle `X ×ˢ Y` in a `K_{s+1,t+1}`-free
Boolean matrix `A`. -/
theorem card_mul_le_max_deg_of_allTrue [Fintype U] [Fintype V]
    (A : Matrix U V Bool) {s t : ℕ}
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true))
    (X : Finset U) (Y : Finset V) (hrect : ∀ u ∈ X, ∀ v ∈ Y, A u v = true) :
    #X * #Y ≤ max (s * maxRowWeight A) (t * maxColWeight A) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  rcases Y.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · simp
  by_cases hXs : #X < s + 1
  · -- Small left side (`#X ≤ s`): bound `#Y` by the row weight of `u₀`.
    have hXle : #X ≤ s := Nat.le_of_lt_succ hXs
    have hYsub : Y ⊆ univ.filter fun v : V => A u₀ v = true :=
      fun v hv => mem_filter.mpr ⟨mem_univ v, hrect u₀ hu₀ v hv⟩
    have hYle : #Y ≤ maxRowWeight A :=
      (card_le_card hYsub).trans
        (le_sup (f := fun u : U => #(univ.filter fun v : V => A u v = true)) (mem_univ u₀))
    exact (Nat.mul_le_mul hXle hYle).trans (le_max_left _ _)
  · -- Large left side (`s + 1 ≤ #X`): `K_{s+1,t+1}`-freeness forces `#Y ≤ t`; bound `#X` by `v₀`.
    have hYt : #Y < t + 1 := by
      by_contra hYge
      obtain ⟨I, hIX, hIs⟩ := exists_subset_card_eq (Nat.not_lt.mp hXs)
      obtain ⟨J, hJY, hJt⟩ := exists_subset_card_eq (Nat.not_lt.mp hYge)
      exact hfree I J hIs hJt fun u hu v hv => hrect u (hIX hu) v (hJY hv)
    have hYle : #Y ≤ t := Nat.le_of_lt_succ hYt
    have hXsub : X ⊆ univ.filter fun u : U => A u v₀ = true :=
      fun u hu => mem_filter.mpr ⟨mem_univ u, hrect u hu v₀ hv₀⟩
    have hXle : #X ≤ maxColWeight A :=
      (card_le_card hXsub).trans
        (le_sup (f := fun v : V => #(univ.filter fun u : U => A u v = true)) (mem_univ v₀))
    calc #X * #Y ≤ maxColWeight A * t := Nat.mul_le_mul hXle hYle
      _ = t * maxColWeight A := mul_comm _ _
      _ ≤ max (s * maxRowWeight A) (t * maxColWeight A) := le_max_right _ _

private lemma card_biUnion_filter_card_le {W : Type*} [DecidableEq W] {d : ℕ}
    (part : (Fin d → Bool) → Finset W) (r : ℕ) :
    #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part) ≤ 2 ^ d * r := by
  calc #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part)
      ≤ ∑ a ∈ univ.filter (fun a : Fin d → Bool => #(part a) ≤ r), #(part a) := card_biUnion_le
    _ ≤ ∑ _a ∈ univ.filter (fun a : Fin d → Bool => #(part a) ≤ r), r :=
        sum_le_sum fun a ha => (mem_filter.mp ha).2
    _ = #(univ.filter fun a : Fin d → Bool => #(part a) ≤ r) * r := by
        rw [sum_const, smul_eq_mul]
    _ ≤ Fintype.card (Fin d → Bool) * r := Nat.mul_le_mul_right r (card_le_univ _)
    _ = 2 ^ d * r := by simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Number of coordinatewise-disjoint pairs of `d`-bit Boolean vectors equals `3 ^ d`. -/
private lemma card_disjointBoolFunPairs (d : ℕ) :
    #(univ.filter fun p : (Fin d → Bool) × (Fin d → Bool) =>
      ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)) = 3 ^ d := by
  have hcard3 : Fintype.card (Fin d → Fin 3) = 3 ^ d := by
    simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← hcard3, ← card_univ]
  refine card_bij
    (fun p _ i => if p.1 i then (0 : Fin 3) else if p.2 i then 1 else 2)
    (fun _ _ => mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hd₁ := (mem_filter.mp hp₁).2
      have hd₂ := (mem_filter.mp hp₂).2
      have hpair : ∀ i : Fin d, p₁.1 i = p₂.1 i ∧ p₁.2 i = p₂.2 i := fun i => by
        have hi : (if p₁.1 i then (0 : Fin 3) else if p₁.2 i then 1 else 2) =
            (if p₂.1 i then 0 else if p₂.2 i then 1 else 2) := congrFun heq i
        have h1 := hd₁ i
        have h2 := hd₂ i
        cases ha1 : p₁.1 i <;> cases hb1 : p₁.2 i <;>
          cases ha2 : p₂.1 i <;> cases hb2 : p₂.2 i
        all_goals simp only [ha1, hb1, ha2, hb2, and_self, not_true_eq_false] at h1 h2 hi
        all_goals first | contradiction | exact ⟨rfl, rfl⟩
      exact Prod.ext (funext fun i => (hpair i).1) (funext fun i => (hpair i).2))
    (fun f _ => by
      refine ⟨(fun i => decide (f i = 0), fun i => decide (f i = 1)), ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_univ _, fun i ⟨h0, h1⟩ => ?_⟩
        rw [decide_eq_true_eq] at h0 h1
        rw [h0] at h1
        exact absurd h1 (by decide)
      · ext i
        have hi : (f i).val = 0 ∨ (f i).val = 1 ∨ (f i).val = 2 := by omega
        rcases hi with h | h | h
        · have hf : f i = 0 := Fin.ext h
          simp [hf]
        · have hf : f i = 1 := Fin.ext h
          simp [hf]
        · have hf : f i = 2 := Fin.ext h
          simp [hf])

/-- Pad a `k`-rectangle biclique cover (`k ≤ d`) of `H.map (!·)` into `d` disjointness constraints
characterizing `H u v = true`. -/
private theorem exists_cobiclique_constraints_of_le [Finite U]
    (H : Matrix U V Bool) {d : ℕ} (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d) :
    ∃ (X : Fin d → Set U) (Y : Fin d → Set V),
      ∀ u v, H u v = true ↔ ∀ i : Fin d, ¬ (u ∈ X i ∧ v ∈ Y i) := by
  obtain ⟨X₀, Y₀, hcov₀⟩ := exists_isBicliqueCover_bicliqueCoverNumber (H.map (!·))
  let k := bicliqueCoverNumber (H.map (!·))
  refine ⟨fun i => if h : i.val < k then X₀ ⟨i.val, h⟩ else ∅,
    fun i => if h : i.val < k then Y₀ ⟨i.val, h⟩ else ∅, fun u v => ?_⟩
  constructor
  · rintro hH i ⟨hu, hv⟩
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte] at hu hv
      have hc := hcov₀.monochromatic ⟨i.val, hi⟩ u v hu hv
      simp only [Matrix.map_apply, hH, Bool.not_true, Bool.false_eq_true] at hc
    · simp only [hi, ↓reduceDIte, Set.mem_empty_iff_false] at hu
  · intro hno
    cases hH : H u v with
    | true => rfl
    | false =>
      have hc : (H.map (!·)) u v = true := by simp [hH]
      obtain ⟨i₀, hu₀, hv₀⟩ := hcov₀.covers u v hc
      have hi₀d : i₀.val < d := i₀.isLt.trans_le hbc
      refine False.elim (hno ⟨i₀.val, hi₀d⟩ ⟨?_, ?_⟩)
      · dsimp only
        rw [dite_eq_left i₀.isLt]
        exact hu₀
      · dsimp only
        rw [dite_eq_left i₀.isLt]
        exact hv₀

/-- Boolean-atom signatures from a co-biclique cover of `H ≤ A`: every `true` entry of `H` maps to
a coordinatewise-disjoint pair of `d`-bit vectors, and every disjoint pair yields an all-`true`
rectangle in `A`. -/
private theorem exists_cobiclique_atom_signatures [Finite U]
    (A H : Matrix U V Bool) {d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d) :
    ∃ (atomU : U → Fin d → Bool) (atomV : V → Fin d → Bool),
      (∀ u v, H u v = true → ∀ i : Fin d, ¬ (atomU u i = true ∧ atomV v i = true)) ∧
      (∀ a b : Fin d → Bool, (∀ i : Fin d, ¬ (a i = true ∧ b i = true)) →
        ∀ u v, atomU u = a → atomV v = b → A u v = true) := by
  classical
  obtain ⟨X, Y, hH_iff⟩ := exists_cobiclique_constraints_of_le H hbc
  refine ⟨fun u i => decide (u ∈ X i), fun v i => decide (v ∈ Y i), ?_, ?_⟩
  · intro u v hH i ⟨ha, hb⟩
    exact (hH_iff u v).mp hH i ⟨of_decide_eq_true ha, of_decide_eq_true hb⟩
  · intro a b hdisj u v hau hbv
    refine hHA u v ((hH_iff u v).mpr fun i ⟨hux, hvy⟩ => hdisj i ⟨?_, ?_⟩)
    · rw [← hau]
      exact decide_eq_true hux
    · rw [← hbv]
      exact decide_eq_true hvy

/-- Degree-aware `3 ^ d` co-biclique atom-partition bound for `K_{s+1,t+1}`-free matrices
[PudlakRodlSavicky1988], [Jukna2012]. -/
theorem boolMatrixWeight_le_three_pow_cobiclique_of_bipartiteFree
    [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤
      3 ^ d * max (s * maxRowWeight A) (t * maxColWeight A) := by
  classical
  obtain ⟨atomU, atomV, hdisj_of_H, hA_of_disj⟩ := exists_cobiclique_atom_signatures A H hHA hbc
  let partU : (Fin d → Bool) → Finset U := fun a => univ.filter fun u => atomU u = a
  let partV : (Fin d → Bool) → Finset V := fun b => univ.filter fun v => atomV v = b
  let validPairs : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    univ.filter fun p => ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)
  have hcover : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
      validPairs.biUnion fun p => partU p.1 ×ˢ partV p.2 := by
    rintro ⟨u, v⟩ hp
    refine mem_biUnion.mpr
      ⟨(atomU u, atomV v), mem_filter.mpr ⟨mem_univ _, hdisj_of_H u v (mem_filter.mp hp).2⟩, ?_⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ u, rfl⟩, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩
  calc boolMatrixWeight H
      ≤ #(validPairs.biUnion fun p => partU p.1 ×ˢ partV p.2) := card_le_card hcover
    _ ≤ ∑ p ∈ validPairs, #(partU p.1 ×ˢ partV p.2) := card_biUnion_le
    _ = ∑ p ∈ validPairs, #(partU p.1) * #(partV p.2) :=
        sum_congr rfl fun _ _ => card_product _ _
    _ ≤ ∑ _p ∈ validPairs, max (s * maxRowWeight A) (t * maxColWeight A) :=
        sum_le_sum fun p hp =>
          card_mul_le_max_deg_of_allTrue A hfree (partU p.1) (partV p.2)
            fun u hu v hv => hA_of_disj p.1 p.2 (mem_filter.mp hp).2 u v
              (mem_filter.mp hu).2 (mem_filter.mp hv).2
    _ = 3 ^ d * max (s * maxRowWeight A) (t * maxColWeight A) := by
        rw [sum_const, card_disjointBoolFunPairs d, smul_eq_mul]

/-- Global-cardinality `2 ^ d` co-biclique atom-partition bound for `K_{s+1,t+1}`-free matrices
[PudlakRodlSavicky1988], [Jukna2012]. -/
theorem boolMatrixWeight_le_two_pow_cobiclique_of_bipartiteFree
    [Fintype U] [Fintype V] (A H : Matrix U V Bool) {s t d : ℕ}
    (hHA : ∀ u v, H u v = true → A u v = true)
    (hbc : bicliqueCoverNumber (H.map (!·)) ≤ d)
    (hfree : ∀ (I : Finset U) (J : Finset V), #I = s + 1 → #J = t + 1 →
      ¬ (∀ u ∈ I, ∀ v ∈ J, A u v = true)) :
    boolMatrixWeight H ≤
      2 ^ d * (s * Fintype.card V + t * Fintype.card U) := by
  classical
  obtain ⟨atomU, atomV, hdisj_of_H, hA_of_disj⟩ := exists_cobiclique_atom_signatures A H hHA hbc
  let partU : (Fin d → Bool) → Finset U := fun a => univ.filter fun u => atomU u = a
  let partV : (Fin d → Bool) → Finset V := fun b => univ.filter fun v => atomV v = b
  let smallU : Finset U :=
    (univ.filter fun a : Fin d → Bool => #(partU a) ≤ s).biUnion partU
  let smallV : Finset V :=
    (univ.filter fun b : Fin d → Bool => #(partV b) ≤ t).biUnion partV
  have hcover : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
      (smallU ×ˢ univ) ∪ (univ ×ˢ smallV) := by
    rintro ⟨u, v⟩ hp
    have hdisj := hdisj_of_H u v (mem_filter.mp hp).2
    by_cases hUs : #(partU (atomU u)) < s + 1
    · refine mem_union_left _ (mem_product.mpr ⟨mem_biUnion.mpr ⟨atomU u,
        mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ hUs⟩,
        mem_filter.mpr ⟨mem_univ u, rfl⟩⟩, mem_univ v⟩)
    · have hVt : #(partV (atomV v)) < t + 1 := by
        by_contra hVge
        obtain ⟨I, hIU, hIs⟩ := exists_subset_card_eq (Nat.not_lt.mp hUs)
        obtain ⟨J, hJV, hJt⟩ := exists_subset_card_eq (Nat.not_lt.mp hVge)
        exact hfree I J hIs hJt fun u' hu' v' hv' =>
          hA_of_disj _ _ hdisj u' v' (mem_filter.mp (hIU hu')).2 (mem_filter.mp (hJV hv')).2
      exact mem_union_right _ (mem_product.mpr ⟨mem_univ u, mem_biUnion.mpr ⟨atomV v,
        mem_filter.mpr ⟨mem_univ _, Nat.le_of_lt_succ hVt⟩,
        mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩)
  calc boolMatrixWeight H
      ≤ #((smallU ×ˢ (univ : Finset V)) ∪ ((univ : Finset U) ×ˢ smallV)) := card_le_card hcover
    _ ≤ #(smallU ×ˢ (univ : Finset V)) + #((univ : Finset U) ×ˢ smallV) := card_union_le _ _
    _ = #smallU * Fintype.card V + Fintype.card U * #smallV := by
        rw [card_product, card_product, card_univ, card_univ]
    _ ≤ (2 ^ d * s) * Fintype.card V + Fintype.card U * (2 ^ d * t) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (card_biUnion_filter_card_le partU s))
          (Nat.mul_le_mul_left _ (card_biUnion_filter_card_le partV t))
    _ = 2 ^ d * (s * Fintype.card V + t * Fintype.card U) := by ring

end BicliqueCovers

/-! ### Section 2: Bipartite two-level star covers and general counting bound -/

section StarCovers

variable {U V : Type*}

/-- A single *co-biclique* `(rowSet × V) ∪ (U × colSet)` on `U × V` [PudlakRodlSavicky1988],
[Jukna2006]. -/
structure CoBicliqueClause (U V : Type*) where
  /-- Covered subset of left vertices `U`. -/
  rowSet : Set U
  /-- Covered subset of right vertices `V`. -/
  colSet : Set V

/-- Two-level union-of-intersections co-biclique cover of `A : Matrix U V Bool`. -/
@[expose] def IsBipartiteStarCover (A : Matrix U V Bool)
    (terms : List (List (CoBicliqueClause U V))) : Prop :=
  ∀ u v, A u v = true ↔ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet

private theorem exists_isBipartiteStarCover [Finite U] (A : Matrix U V Bool) :
    ∃ cost : ℕ, ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧ (terms.map fun t => 1 + t.length).sum ≤ cost := by
  classical
  let _ := Fintype.ofFinite U
  let terms : List (List (CoBicliqueClause U V)) :=
    (univ : Finset U).toList.map fun u => [⟨{u}, ∅⟩, ⟨∅, {v | A u v = true}⟩]
  refine ⟨(terms.map fun t => 1 + t.length).sum, terms, fun u v => ?_, le_rfl⟩
  simp only [terms, List.mem_map, Finset.mem_toList, mem_univ, true_and]
  constructor
  · intro huv
    refine ⟨[⟨{u}, ∅⟩, ⟨∅, {v' | A u v' = true}⟩], ⟨u, rfl⟩, fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl (Set.mem_singleton u)
    · rcases List.mem_cons.mp hc' with rfl | hc''
      · exact Or.inr huv
      · nomatch hc''
  · rintro ⟨_, ⟨u', rfl⟩, hall⟩
    have h1 := hall ⟨{u'}, ∅⟩ (List.mem_cons_self ..)
    have h2 := hall ⟨∅, {v' | A u' v' = true}⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false, false_or,
      Set.mem_ofPred_eq] at h1 h2
    rwa [h1]

/-- Pure bipartite two-level co-biclique / star cover cost `sc₂(A)` on a row-finite Boolean matrix
`A` [PudlakRodlSavicky1988], [Jukna2006]: minimum of `∑_{t ∈ terms} (1 + t.length)` over all
two-level co-biclique covers `terms` of `A`. -/
noncomputable def bipartiteStarCoverCost [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteStarCover A)

/-- Any two-level co-biclique cover `terms` of `A` bounds `bipartiteStarCoverCost A`. -/
theorem bipartiteStarCoverCost_le_of_isBipartiteStarCover [Finite U]
    {A : Matrix U V Bool} {terms : List (List (CoBicliqueClause U V))}
    (hcov : IsBipartiteStarCover A terms) :
    bipartiteStarCoverCost A ≤ (terms.map fun t => 1 + t.length).sum :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteStarCover A) ⟨terms, hcov, le_rfl⟩

/-- `bipartiteStarCoverCost A` is attained by a two-level co-biclique cover of `A`. -/
theorem exists_isBipartiteStarCover_bipartiteStarCoverCost [Finite U] (A : Matrix U V Bool) :
    ∃ terms : List (List (CoBicliqueClause U V)),
      IsBipartiteStarCover A terms ∧
      (terms.map fun t => 1 + t.length).sum ≤ bipartiteStarCoverCost A :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteStarCover A)

section StarCoverCounting

/-- Running state of the sequential co-biclique star-cover decoder: `acc` records whether a prior
term accepted `(u, v)`, `inTerm` records whether a term is open, and `cur` tracks whether every
clause read so far in the open term covers `(u, v)`. -/
private structure StarDecodeState where
  acc : Bool
  inTerm : Bool
  cur : Bool

/-- Whether the decoder state accepts `(u, v)` once the instruction stream ends. -/
private def StarDecodeState.accept (st : StarDecodeState) : Bool :=
  st.acc || (st.inTerm && st.cur)

/-- One instruction in a flat star-cover encoding: either a term delimiter (`isNewTerm = true`) or
a single co-biclique clause `(rowSet, colSet)` (`isNewTerm = false`). -/
private structure StarCodeEntry (N : ℕ) where
  rowSet : Finset (Fin N)
  colSet : Finset (Fin N)
  isNewTerm : Bool

private def starCodeEntryEquiv (N : ℕ) :
    StarCodeEntry N ≃ Finset (Fin N) × Finset (Fin N) × Bool where
  toFun e := (e.rowSet, e.colSet, e.isNewTerm)
  invFun := fun (r, c, b) => ⟨r, c, b⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def starDecodeStep {N : ℕ} (u v : Fin N) (st : StarDecodeState)
    (inst : StarCodeEntry N) : StarDecodeState :=
  if inst.isNewTerm then
    ⟨st.accept, true, true⟩
  else
    ⟨st.acc, st.inTerm, st.cur && decide (u ∈ inst.rowSet ∨ v ∈ inst.colSet)⟩

private noncomputable def starEncodeClause {N : ℕ}
    (c : CoBicliqueClause (Fin N) (Fin N)) : StarCodeEntry N :=
  open scoped Classical in
  ⟨univ.filter (· ∈ c.rowSet), univ.filter (· ∈ c.colSet), false⟩

private noncomputable def starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) : List (StarCodeEntry N) :=
  terms.flatMap fun t => ⟨∅, ∅, true⟩ :: t.map starEncodeClause

private theorem length_starEncodeTerms {N : ℕ}
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    (starEncodeTerms terms).length = (terms.map fun t => 1 + t.length).sum := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    simp only [starEncodeTerms, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    simp only [List.length_map, List.map_cons, List.sum_cons] at ih ⊢
    omega

open scoped Classical in
private theorem foldl_starDecode_clauseList {N : ℕ} (u v : Fin N) (acc : Bool)
    (t : List (CoBicliqueClause (Fin N) (Fin N))) (cur : Bool) :
    (t.map starEncodeClause).foldl (starDecodeStep u v) ⟨acc, true, cur⟩ =
      ⟨acc, true, cur && decide (∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet)⟩ := by
  induction t generalizing cur with
  | nil =>
    simp [List.map_nil]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, starDecodeStep, starEncodeClause,
      Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_filter, mem_univ, true_and,
      List.mem_cons, forall_eq_or_imp]
    tauto

open scoped Classical in
private theorem eval_foldl_starEncodeTerms_iff {N : ℕ} (u v : Fin N)
    (terms : List (List (CoBicliqueClause (Fin N) (Fin N)))) :
    ((starEncodeTerms terms).foldl (starDecodeStep u v) ⟨false, false, false⟩).accept = true ↔
      ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet := by
  suffices hgen : ∀ (st : StarDecodeState),
      ((starEncodeTerms terms).foldl (starDecodeStep u v) st).accept = true ↔
        (st.accept = true ∨ ∃ t ∈ terms, ∀ c ∈ t, u ∈ c.rowSet ∨ v ∈ c.colSet) by
    simpa [StarDecodeState.accept] using hgen ⟨false, false, false⟩
  induction terms with
  | nil =>
    intro st
    simp [starEncodeTerms]
  | cons t ts ih =>
    intro st
    simp only [starEncodeTerms, List.flatMap_cons, List.foldl_append, List.foldl_cons] at ih ⊢
    have hstep0 : starDecodeStep u v st ⟨∅, ∅, true⟩ = ⟨st.accept, true, true⟩ := rfl
    rw [hstep0, foldl_starDecode_clauseList, ih]
    simp only [StarDecodeState.accept, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons, exists_eq_or_imp]
    tauto

private theorem foldl_starDecode_replicate_noop {N : ℕ} (u v : Fin N) (k : ℕ)
    (st : StarDecodeState) :
    (List.replicate k (⟨univ, univ, false⟩ : StarCodeEntry N)).foldl (starDecodeStep u v) st =
      st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hstep : starDecodeStep u v st ⟨univ, univ, false⟩ = st := by
      cases st
      simp [starDecodeStep]
    rw [hstep, ih]

end StarCoverCounting

/-- General counting inequality for two-level star covers [PudlakRodlSavicky1988]: if every
`N × N` Boolean matrix has `bipartiteStarCoverCost A ≤ C`, then
`2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C)`. -/
theorem two_pow_sq_le_of_forall_bipartiteStarCoverCost_le {N C : ℕ}
    (hC : ∀ A : Matrix (Fin N) (Fin N) Bool, bipartiteStarCoverCost A ≤ C) :
    2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C) := by
  classical
  -- Every matrix of star-cover cost `≤ C` is decoded from a length-`C` `StarCodeEntry N` vector.
  let _ : Fintype (StarCodeEntry N) := Fintype.ofEquiv _ (starCodeEntryEquiv N).symm
  let Code := Fin C → StarCodeEntry N
  let decode : Code → Matrix (Fin N) (Fin N) Bool := fun code =>
    Matrix.of fun u v =>
      ((List.ofFn code).foldl (starDecodeStep u v) ⟨false, false, false⟩).accept
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨terms, hcov, hlen⟩ := exists_isBipartiteStarCover_bipartiteStarCoverCost A
    let raw := starEncodeTerms terms
    have hleC : raw.length ≤ C := by
      dsimp only [raw]
      rw [length_starEncodeTerms]
      exact hlen.trans (hC A)
    let padded : Code := fun i =>
      if h : i.val < raw.length then raw[i.val] else ⟨univ, univ, false⟩
    refine ⟨padded, ?_⟩
    ext u v
    have hlist : List.ofFn padded =
        raw ++ List.replicate (C - raw.length) ⟨univ, univ, false⟩ := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_append, List.length_replicate]
        omega
      · intro i hi1 hi2
        rw [List.getElem_ofFn]
        by_cases hi : i < raw.length
        · simp only [padded, hi, ↓reduceDIte, List.getElem_append_left hi]
        · have hge : raw.length ≤ i := Nat.not_lt.mp hi
          simp only [padded, hi, ↓reduceDIte, List.getElem_append_right hge,
            List.getElem_replicate]
    rw [Bool.eq_iff_iff]
    simp only [decode, Matrix.of_apply, hlist, List.foldl_append,
      foldl_starDecode_replicate_noop, raw]
    exact (eval_foldl_starEncodeTerms_iff u v terms).trans (hcov u v).symm
  have hcard_le := Fintype.card_le_of_surjective decode hsurj
  have hcard_entry : Fintype.card (StarCodeEntry N) = 2 ^ (2 * N + 1) := by
    rw [Fintype.card_congr (starCodeEntryEquiv N)]
    simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]
    rw [← mul_assoc, ← pow_add, ← pow_succ, two_mul]
  have hcard_code : Fintype.card Code = 2 ^ ((2 * N + 1) * C) := by
    simp only [Code, Fintype.card_fun, Fintype.card_fin, hcard_entry, ← pow_mul]
  have hcard_mat : Fintype.card (Matrix (Fin N) (Fin N) Bool) = 2 ^ (N * N) := by
    change Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  rwa [hcard_code, hcard_mat] at hcard_le

end StarCovers

/-! ### Section 3: Pudlák–Rödl bipartite projective dimension -/

section ProjectiveDim

variable {U V : Type*}

/-- Subspace-intersection representation of `A : Matrix U V Bool` in `K ^ d` [PudlakRodl1992]:
`A u v = true` iff `L u ⊓ R v ≠ ⊥`. -/
@[expose] def IsBipartiteProjRep (K : Type*) [DivisionRing K]
    (A : Matrix U V Bool) (d : ℕ)
    (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)) : Prop :=
  ∀ u v, A u v = true ↔ L u ⊓ R v ≠ ⊥

private theorem exists_projRep_card_left (K : Type*) [DivisionRing K]
    [Fintype U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (Fintype.card U) → K))
      (R : V → Submodule K (Fin (Fintype.card U) → K)),
      IsBipartiteProjRep K A (Fintype.card U) L R := by
  classical
  let e : U ≃ Fin (Fintype.card U) := Fintype.equivFin U
  let L : U → Submodule K (Fin (Fintype.card U) → K) :=
    fun u => Submodule.span K {Pi.single (e u) (1 : K)}
  let R : V → Submodule K (Fin (Fintype.card U) → K) :=
    fun v =>
      { carrier := {w | ∀ u : U, A u v = false → w (e u) = 0}
        add_mem' := fun ha hb u hu => by simp [ha u hu, hb u hu]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun c _ hx u hu => by simp [hx u hu] }
  refine ⟨L, R, fun u v => ?_⟩
  constructor
  · intro huv hbot
    let x : Fin (Fintype.card U) → K := Pi.single (e u) (1 : K)
    have hxL : x ∈ L u := Submodule.subset_span (Set.mem_singleton x)
    have hxR : x ∈ R v := fun u' hu' => by
      have hne : e u' ≠ e u := fun h => by
        rw [e.injective h, huv] at hu'
        cases hu'
      simp only [x, Pi.single_eq_of_ne hne]
    have hx0 : x = 0 := (Submodule.mem_bot K).mp (hbot ▸ ⟨hxL, hxR⟩)
    have h10 : (1 : K) = 0 := by simpa [x] using congrFun hx0 (e u)
    exact one_ne_zero h10
  · intro hne
    obtain ⟨z, hz, hzne⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz.1
    cases huv : A u v with
    | true => rfl
    | false =>
      have hc0 : c = 0 := by
        have hz0 : (c • Pi.single (e u) (1 : K)) (e u) = 0 := hz.2 u huv
        simpa using hz0
      exact False.elim (hzne (by simp [hc0]))

private theorem exists_isBipartiteProjRep (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) :
    ∃ d : ℕ, ∃ (L : U → Submodule K (Fin d → K)) (R : V → Submodule K (Fin d → K)),
      IsBipartiteProjRep K A d L R := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, exists_projRep_card_left K A⟩

/-- **Pudlák–Rödl bipartite projective dimension** `pd_K(A)` of a row-finite Boolean matrix `A` over
a division ring `K` [PudlakRodl1992]: the minimum ambient dimension `d` admitting subspaces
`L : U → Submodule K (Fin d → K)` and `R : V → Submodule K (Fin d → K)` with
`A u v = true ↔ L u ⊓ R v ≠ ⊥`. -/
noncomputable def bipartiteProjDim (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBipartiteProjRep K A)

private theorem exists_projRep_card_right (K : Type*) [DivisionRing K]
    [Fintype V] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (Fintype.card V) → K))
      (R : V → Submodule K (Fin (Fintype.card V) → K)),
      IsBipartiteProjRep K A (Fintype.card V) L R := by
  obtain ⟨R', L', hrep⟩ := exists_projRep_card_left K A.transpose
  refine ⟨L', R', fun u v => ?_⟩
  rw [← Matrix.transpose_apply A v u, hrep v u, inf_comm]

/-- Any subspace-intersection representation of `A` in `K ^ d` bounds `bipartiteProjDim K A ≤ d`. -/
theorem bipartiteProjDim_le_of_isBipartiteProjRep {K : Type*} [DivisionRing K]
    [Finite U] {A : Matrix U V Bool} {d : ℕ}
    {L : U → Submodule K (Fin d → K)} {R : V → Submodule K (Fin d → K)}
    (hrep : IsBipartiteProjRep K A d L R) : bipartiteProjDim K A ≤ d :=
  open scoped Classical in
  Nat.find_min' (exists_isBipartiteProjRep K A) ⟨L, R, hrep⟩

/-- `bipartiteProjDim K A` is attained by a subspace-intersection representation of `A`. -/
theorem exists_isBipartiteProjRep_bipartiteProjDim (K : Type*) [DivisionRing K]
    [Finite U] (A : Matrix U V Bool) :
    ∃ (L : U → Submodule K (Fin (bipartiteProjDim K A) → K))
      (R : V → Submodule K (Fin (bipartiteProjDim K A) → K)),
      IsBipartiteProjRep K A (bipartiteProjDim K A) L R :=
  open scoped Classical in
  Nat.find_spec (exists_isBipartiteProjRep K A)

/-- Trivial coordinate-subspace ceiling: over every division ring `K`,
`bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V)`. -/
theorem bipartiteProjDim_le_min_card (K : Type*) [DivisionRing K]
    [Fintype U] [Fintype V] (A : Matrix U V Bool) :
    bipartiteProjDim K A ≤ min (Fintype.card U) (Fintype.card V) := by
  obtain ⟨L₁, R₁, h₁⟩ := exists_projRep_card_left K A
  obtain ⟨L₂, R₂, h₂⟩ := exists_projRep_card_right K A
  exact le_min (bipartiteProjDim_le_of_isBipartiteProjRep h₁)
    (bipartiteProjDim_le_of_isBipartiteProjRep h₂)

/-- Every subspace of `K ^ D` over a division ring `K` is spanned by a `D`-tuple of vectors. -/
private theorem exists_span_range_eq (K : Type*) [DivisionRing K] {D : ℕ}
    (S : Submodule K (Fin D → K)) :
    ∃ b : Fin D → Fin D → K, S = Submodule.span K (Set.range b) := by
  set r := Module.finrank K S
  have hr : r ≤ D := (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun K)
  let B := Module.finBasis K S
  let b : Fin D → Fin D → K := fun i =>
    if h : i.val < r then (B ⟨i.val, h⟩).val else 0
  refine ⟨b, le_antisymm ?_ ?_⟩
  · intro x hx
    have hrepr := B.sum_repr ⟨x, hx⟩
    have hxval : x = ∑ j : Fin r, B.repr ⟨x, hx⟩ j • (B j).val := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hrepr).symm
    rw [hxval]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hjb : (B j).val = b ⟨j.val, j.isLt.trans_le hr⟩ := by simp [b, j.isLt]
    rw [hjb]
    exact Submodule.subset_span ⟨⟨j.val, j.isLt.trans_le hr⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only [b]
    split_ifs with h
    · exact (B ⟨i.val, h⟩).property
    · exact S.zero_mem

/-- Monotonicity of projective representations in ambient dimension: any `d`-dimensional
representation embeds into `K ^ D` whenever `d ≤ D`. -/
private theorem exists_isBipartiteProjRep_of_le (K : Type*) [DivisionRing K]
    {A : Matrix U V Bool} {d D : ℕ} (hdD : d ≤ D)
    {L₀ : U → Submodule K (Fin d → K)} {R₀ : V → Submodule K (Fin d → K)}
    (hrep₀ : IsBipartiteProjRep K A d L₀ R₀) :
    ∃ (L : U → Submodule K (Fin D → K)) (R : V → Submodule K (Fin D → K)),
      IsBipartiteProjRep K A D L R := by
  let ι : (Fin d → K) →ₗ[K] (Fin D → K) :=
    { toFun := fun w i => if h : i.val < d then w ⟨i.val, h⟩ else 0
      map_add' := fun x y => by
        ext i
        by_cases h : i.val < d <;> simp [h]
      map_smul' := fun c x => by
        ext i
        by_cases h : i.val < d <;> simp [h] }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    ext j
    simpa only [ι, LinearMap.coe_mk, AddHom.coe_mk, j.isLt, ↓reduceDIte] using
      congrFun hxy ⟨j.val, j.isLt.trans_le hdD⟩
  refine ⟨fun u => (L₀ u).map ι, fun v => (R₀ v).map ι, fun u v => ?_⟩
  rw [hrep₀ u v, ← Submodule.map_inf ι hι_inj]
  constructor
  · intro hne hbot
    obtain ⟨z, hz, hzne⟩ := (Submodule.ne_bot_iff _).mp hne
    have hmem : ι z ∈ (⊥ : Submodule K (Fin D → K)) := hbot ▸ Submodule.mem_map_of_mem hz
    have hz0 : z = 0 := hι_inj (((Submodule.mem_bot _).mp hmem).trans (map_zero ι).symm)
    exact hzne hz0
  · intro hmap_ne h0
    rw [h0, Submodule.map_bot] at hmap_ne
    exact hmap_ne rfl

/-- General counting inequality for `bipartiteProjDim` over `ZMod 2` [PudlakRodl1992]: if every
`N × N` Boolean matrix has `bipartiteProjDim (ZMod 2) A ≤ D`, then
`2 ^ (N * N) ≤ 2 ^ (2 * N * (D * D))`. -/
theorem two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le {N D : ℕ}
    (hD : ∀ A : Matrix (Fin N) (Fin N) Bool, bipartiteProjDim (ZMod 2) A ≤ D) :
    2 ^ (N * N) ≤ 2 ^ (2 * N * (D * D)) := by
  classical
  let Gen := (Fin N → Fin D → Fin D → ZMod 2) × (Fin N → Fin D → Fin D → ZMod 2)
  let decode : Gen → Matrix (Fin N) (Fin N) Bool := fun g =>
    Matrix.of fun u v =>
      decide (Submodule.span (ZMod 2) (Set.range (g.1 u)) ⊓
              Submodule.span (ZMod 2) (Set.range (g.2 v)) ≠ ⊥)
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨L₀, R₀, hrep₀⟩ := exists_isBipartiteProjRep_bipartiteProjDim (ZMod 2) A
    obtain ⟨L, R, hrep⟩ := exists_isBipartiteProjRep_of_le (ZMod 2) (hD A) hrep₀
    choose bL hbL using fun u => exists_span_range_eq (ZMod 2) (L u)
    choose bR hbR using fun v => exists_span_range_eq (ZMod 2) (R v)
    refine ⟨(bL, bR), ?_⟩
    ext u v
    rw [Bool.eq_iff_iff]
    simp only [decode, Matrix.of_apply, ← hbL u, ← hbR v, decide_eq_true_eq]
    exact (hrep u v).symm
  have hcard_le := Fintype.card_le_of_surjective decode hsurj
  have hz2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hcard_gen : Fintype.card Gen = 2 ^ (2 * N * (D * D)) := by
    simp only [Gen, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hz2]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  have hcard_mat : Fintype.card (Matrix (Fin N) (Fin N) Bool) = 2 ^ (N * N) := by
    change Fintype.card (Fin N → Fin N → Bool) = 2 ^ (N * N)
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, ← pow_mul]
  rwa [hcard_gen, hcard_mat] at hcard_le

end ProjectiveDim

end Cslib

/-! ### Section 4: Bipartite truth-table matrices and languages -/

namespace Cslib.Circuits.Boolean

/-- Bipartite `2^{m₁} × 2^{m₂}` truth-table matrix of `f : BooleanFunction (m₁ + m₂)` under the
canonical split `Fin.append u v`. -/
@[expose] def splitMatrix {m₁ m₂ : ℕ} (f : BooleanFunction (m₁ + m₂)) :
    Matrix (BitString m₁) (BitString m₂) Bool :=
  Matrix.of fun u v => f (Fin.append u v)

/-- All-length language `L_G : Language Bool` associated to a family of `2^m × 2^m` Boolean
matrices `G m`, evaluating `G (n / 2)` on the first `n / 2` bits and next `n / 2` bits of an `n`-bit
word (projecting odd slices onto `G (n / 2)` by ignoring the trailing bit). -/
@[expose] def languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) : Language Bool :=
  Language.ofSlices fun n x =>
    G (n / 2) (fun i => x ⟨i.val, by omega⟩) (fun j => x ⟨n / 2 + j.val, by omega⟩)

/-- Congruence helper for evaluating a dependent family `G` across an index equality `m' = m`. -/
theorem bipartiteFamily_congr
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool)
    {m' m : ℕ} (hm : m' = m) {u' v' : BitString m'} {u v : BitString m}
    (hu : ∀ i : Fin m, u' (Fin.cast hm.symm i) = u i)
    (hv : ∀ j : Fin m, v' (Fin.cast hm.symm j) = v j) :
    G m' u' v' = G m u v := by
  subst hm
  congr 1
  · exact funext hu
  · exact funext hv

/-- On even input lengths `2 * m`, the slice of `languageOfBipartiteFamily G` recovers `G m` via
`Fin.append u v`. -/
theorem slice_two_mul_languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) (m : ℕ) (u v : BitString m) :
    (languageOfBipartiteFamily G).slice (2 * m)
      (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k)) = G m u v := by
  rw [languageOfBipartiteFamily, Language.slice_ofSlices]
  have hdiv : (2 * m) / 2 = m := by omega
  refine bipartiteFamily_congr G hdiv (fun i => ?_) (fun j => ?_)
  · have hidx : Fin.cast (Nat.two_mul m)
        ⟨(Fin.cast hdiv.symm i).val, by omega⟩ = Fin.castAdd m i :=
      Fin.ext rfl
    simpa only [hidx] using Fin.append_left u v i
  · have hidx : Fin.cast (Nat.two_mul m)
        ⟨(2 * m) / 2 + (Fin.cast hdiv.symm j).val, by omega⟩ = Fin.natAdd m j := by
      fin_index
    simpa only [hidx] using Fin.append_right u v j

end Cslib.Circuits.Boolean
