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
  sequence of `Option (Finset (Fin N) × Finset (Fin N))` instructions decoded through
  `splitStarCode`, keeping all encoding details private.
* `two_pow_sq_le_of_forall_bipartiteProjDim_zmodTwo_le` embeds minimal projective representations
  into `ZMod 2 ^ D` and encodes each subspace by a `D`-tuple of spanning vectors.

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
  monochromatic _ _ _ hu hv := (Set.mem_singleton_iff.mp hu).symm ▸ hv
  covers u v huv := ⟨Fintype.equivFin U u, by simp, by simpa using huv⟩

private theorem exists_isBicliqueCover [Finite U] (A : Matrix U V Bool) :
    ∃ k : ℕ, ∃ (X : Fin k → Set U) (Y : Fin k → Set V), IsBicliqueCover A X Y := by
  let _ := Fintype.ofFinite U
  exact ⟨Fintype.card U, _, _, isBicliqueCover_rowStars A⟩

/-- The *biclique cover number* `bc(A)` of a row-finite Boolean matrix `A`: the minimum `k : ℕ`
admitting a monochromatic biclique cover of `A` by `k` rectangles [Jukna2012]. -/
noncomputable def bicliqueCoverNumber [Finite U] (A : Matrix U V Bool) : ℕ :=
  open scoped Classical in
  Nat.find (exists_isBicliqueCover A)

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
    bicliqueCoverNumber A ≤ min (Fintype.card U) (Fintype.card V) := by
  have hT := isBicliqueCover_rowStars A.transpose
  exact le_min (bicliqueCoverNumber_le_of_isBicliqueCover (isBicliqueCover_rowStars A))
    (bicliqueCoverNumber_le_of_isBicliqueCover
      ⟨fun i u v hu hv => hT.monochromatic i v u hv hu,
        fun u v h => (hT.covers v u h).imp fun _ ⟨hv, hu⟩ => ⟨hu, hv⟩⟩)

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
  have hor : #X ≤ s ∨ #Y ≤ t := by
    by_contra! h
    obtain ⟨I, hIX, hIs⟩ := exists_subset_card_eq h.1
    obtain ⟨J, hJY, hJt⟩ := exists_subset_card_eq h.2
    exact hfree I J hIs hJt fun u hu v hv => hrect u (hIX hu) v (hJY hv)
  rcases hor with hX | hY
  · exact le_max_of_le_left <| Nat.mul_le_mul hX <|
      (card_le_card fun v hv => mem_filter.mpr ⟨mem_univ v, hrect u₀ hu₀ v hv⟩).trans
        (le_sup (f := fun u : U => #(univ.filter fun v : V => A u v = true)) (mem_univ u₀))
  · rw [mul_comm]
    exact le_max_of_le_right <| Nat.mul_le_mul hY <|
      (card_le_card fun u hu => mem_filter.mpr ⟨mem_univ u, hrect u hu v₀ hv₀⟩).trans
        (le_sup (f := fun v : V => #(univ.filter fun u : U => A u v = true)) (mem_univ v₀))

private lemma card_biUnion_filter_card_le {W : Type*} [DecidableEq W] {d : ℕ}
    (part : (Fin d → Bool) → Finset W) (r : ℕ) :
    #((univ.filter fun a : Fin d → Bool => #(part a) ≤ r).biUnion part) ≤ 2 ^ d * r :=
  (card_biUnion_le.trans <| sum_le_sum fun _ ha => (mem_filter.mp ha).2).trans <| by
    simpa [smul_eq_mul] using Nat.mul_le_mul_right r
      (card_le_univ (univ.filter fun a : Fin d → Bool => #(part a) ≤ r))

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
  obtain ⟨X₀, Y₀, hcov₀⟩ := exists_isBicliqueCover_bicliqueCoverNumber (H.map (!·))
  refine ⟨fun u i => if h : i.val < _ then decide (u ∈ X₀ ⟨i.val, h⟩) else false,
    fun v i => if h : i.val < _ then decide (v ∈ Y₀ ⟨i.val, h⟩) else false, ?_, ?_⟩
  · rintro u v hH i ⟨hu, hv⟩
    dsimp only at hu hv
    split_ifs at hu hv with hi
    have := hcov₀.monochromatic ⟨i.val, hi⟩ u v (of_decide_eq_true hu) (of_decide_eq_true hv)
    simp [hH] at this
  · rintro a b hdisj u v rfl rfl
    apply hHA
    cases hH : H u v
    · obtain ⟨i, hu, hv⟩ := hcov₀.covers u v (by simp [hH])
      exact absurd ⟨by simp [i.isLt, hu], by simp [i.isLt, hv]⟩ (hdisj ⟨i.val, i.isLt.trans_le hbc⟩)
    · rfl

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
  let partU a := univ.filter fun u => atomU u = a
  let partV b := univ.filter fun v => atomV v = b
  let validPairs : Finset ((Fin d → Bool) × (Fin d → Bool)) :=
    univ.filter fun p => ∀ i : Fin d, ¬ (p.1 i = true ∧ p.2 i = true)
  have hcard : #validPairs = 3 ^ d := by
    rw [← Fintype.card_subtype, Fintype.card_congr
      (⟨fun p i => ⟨(p.val.1 i, p.val.2 i), p.property i⟩,
        fun f => ⟨(fun i => (f i).val.1, fun i => (f i).val.2), fun i => (f i).property⟩,
        fun _ => rfl, fun _ => rfl⟩ :
        _ ≃ (Fin d → {q : Bool × Bool // ¬ (q.1 = true ∧ q.2 = true)})),
      Fintype.card_fun, Fintype.card_fin]
    exact congrArg (· ^ d) (by decide)
  calc boolMatrixWeight H
      ≤ ∑ p ∈ validPairs, #(partU p.1) * #(partV p.2) :=
        ((card_le_card fun ⟨u, v⟩ hp => mem_biUnion.mpr
          ⟨(atomU u, atomV v), mem_filter.mpr ⟨mem_univ _, hdisj_of_H u v (mem_filter.mp hp).2⟩,
            by simp [partU, partV]⟩).trans card_biUnion_le).trans_eq
          (sum_congr rfl fun _ _ => card_product _ _)
    _ ≤ ∑ _p ∈ validPairs, max (s * maxRowWeight A) (t * maxColWeight A) :=
        sum_le_sum fun p hp => card_mul_le_max_deg_of_allTrue A hfree _ _ fun u hu v hv =>
          hA_of_disj _ _ (mem_filter.mp hp).2 u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
    _ = 3 ^ d * max (s * maxRowWeight A) (t * maxColWeight A) := by
        rw [sum_const, hcard, smul_eq_mul]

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
  let partU a := univ.filter fun u => atomU u = a
  let partV b := univ.filter fun v => atomV v = b
  let smallU := (univ.filter fun a => #(partU a) ≤ s).biUnion partU
  let smallV := (univ.filter fun b => #(partV b) ≤ t).biUnion partV
  have hcover : (univ.filter fun p : U × V => H p.1 p.2 = true) ⊆
      (smallU ×ˢ univ) ∪ (univ ×ˢ smallV) := by
    rintro ⟨u, v⟩ hp
    by_cases hUs : #(partU (atomU u)) ≤ s
    · exact mem_union_left _ (by simp [smallU, partU, hUs])
    · have hVt : #(partV (atomV v)) ≤ t := by
        by_contra! hVge
        obtain ⟨I, hIU, hIs⟩ := exists_subset_card_eq (Nat.lt_of_not_ge hUs)
        obtain ⟨J, hJV, hJt⟩ := exists_subset_card_eq hVge
        exact hfree I J hIs hJt fun u' hu' v' hv' =>
          hA_of_disj _ _ (hdisj_of_H u v (mem_filter.mp hp).2) u' v'
            (mem_filter.mp (hIU hu')).2 (mem_filter.mp (hJV hv')).2
      exact mem_union_right _ (by simp [smallV, partV, hVt])
  calc boolMatrixWeight H
      ≤ #(smallU ×ˢ (univ : Finset V)) + #((univ : Finset U) ×ˢ smallV) :=
        (card_le_card hcover).trans (card_union_le _ _)
    _ ≤ (2 ^ d * s) * Fintype.card V + Fintype.card U * (2 ^ d * t) := by
        simp only [card_product, card_univ]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_biUnion_filter_card_le partU s))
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
  let _ := Fintype.ofFinite U
  exact ⟨_, (univ : Finset U).toList.map fun u => [⟨{u}, ∅⟩, ⟨∅, {v | A u v = true}⟩],
    fun u v => by simp, le_rfl⟩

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

/-- Decode a flat `Option`-delimited instruction list into a list of clause lists: each `none`
terminates a term and trailing `some` entries after the last `none` are ignored. -/
private def splitStarCode {α : Type*} : List (Option α) → List (List α)
  | [] => []
  | none :: rest => [] :: splitStarCode rest
  | some c :: rest =>
    match splitStarCode rest with
    | [] => []
    | t :: ts => (c :: t) :: ts

/-- General counting inequality for two-level star covers [PudlakRodlSavicky1988]: if every
`N × N` Boolean matrix has `bipartiteStarCoverCost A ≤ C`, then
`2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C)`. -/
theorem two_pow_sq_le_of_forall_bipartiteStarCoverCost_le {N C : ℕ}
    (hC : ∀ A : Matrix (Fin N) (Fin N) Bool, bipartiteStarCoverCost A ≤ C) :
    2 ^ (N * N) ≤ 2 ^ ((2 * N + 1) * C) := by
  classical
  let Clause := Finset (Fin N) × Finset (Fin N)
  have hrep (m : ℕ) (x : Clause) : splitStarCode (List.replicate m (some x)) = [] :=
    Nat.rec rfl (fun _ ih => by simp [List.replicate_succ, splitStarCode, ih]) m
  have happ (t : List Clause) (rest : List (Option Clause)) :
      splitStarCode (t.map some ++ none :: rest) = t :: splitStarCode rest :=
    List.rec rfl (fun _ _ ih => by simp [splitStarCode, ih]) t
  have hflat (ts : List (List Clause)) (rest : List (Option Clause)) :
      splitStarCode ((ts.flatMap fun t => t.map some ++ [none]) ++ rest) =
        ts ++ splitStarCode rest :=
    List.rec rfl (fun _ _ ih => by simp [List.flatMap_cons, List.append_assoc, happ, ih]) ts
  let decode : (Fin C → Option Clause) → Matrix (Fin N) (Fin N) Bool := fun code =>
    Matrix.of fun u v =>
      decide (∃ t ∈ splitStarCode (List.ofFn code), ∀ c ∈ t, u ∈ c.1 ∨ v ∈ c.2)
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨terms, hcov, hlen⟩ := exists_isBipartiteStarCover_bipartiteStarCoverCost A
    let terms' : List (List Clause) :=
      terms.map (List.map fun c => (univ.filter (· ∈ c.rowSet), univ.filter (· ∈ c.colSet)))
    let raw : List (Option Clause) := terms'.flatMap fun t => t.map some ++ [none]
    have hraw : raw.length ≤ C := by
      simpa [raw, terms', List.length_flatMap, Function.comp_def, add_comm] using hlen.trans (hC A)
    let L : List (Option Clause) := raw ++ List.replicate (C - raw.length) (some (∅, ∅))
    have hL : L.length = C := by simpa [L] using Nat.add_sub_of_le hraw
    let code : Fin C → Option Clause := fun i => L[i.val]'(i.isLt.trans_eq hL.symm)
    have hofFn : List.ofFn code = L := List.ext_getElem (by simp [hL]) (by simp [code])
    refine ⟨code, Matrix.ext fun u v => Bool.eq_iff_iff.mpr ?_⟩
    simpa [decode, hofFn, L, raw, hflat, hrep, terms'] using (hcov u v).symm
  have hle : Fintype.card (Fin N → Fin N → Bool) ≤ Fintype.card (Fin C → Option Clause) :=
    Fintype.card_le_of_surjective decode hsurj
  simp only [Clause, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_option,
    Fintype.card_prod, Fintype.card_finset, ← pow_mul, ← pow_add, ← two_mul] at hle
  exact hle.trans <| (Nat.pow_le_pow_left
    (by linarith [Nat.one_le_two_pow (n := 2 * N), pow_succ 2 (2 * N)]) C).trans_eq
      (pow_mul ..).symm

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
  let e := Fintype.equivFin U
  refine ⟨fun u => Submodule.span K {Pi.single (e u) (1 : K)},
    fun v => Submodule.pi Set.univ fun i => if A (e.symm i) v then ⊤ else ⊥, fun u v => ?_⟩
  rw [ne_eq, Submodule.eq_bot_iff]
  constructor
  · intro huv hbot
    simpa using congrFun (hbot (Pi.single (e u) 1)
      ⟨Submodule.subset_span rfl, fun i _ => by
        rcases eq_or_ne i (e u) with rfl | h
        · simp [huv]
        · simp [h]⟩) (e u)
  · contrapose!
    rintro huv _ ⟨hzL, hzR⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzL
    simp [show c = 0 by simpa [huv] using hzR (e u) trivial]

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
  obtain ⟨R₂, L₂, h₂⟩ := exists_projRep_card_left K A.transpose
  exact le_min (bipartiteProjDim_le_of_isBipartiteProjRep h₁)
    (bipartiteProjDim_le_of_isBipartiteProjRep (L := L₂) (R := R₂) fun u v => by
      simpa [inf_comm] using h₂ v u)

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
  have hspan (S : Submodule (ZMod 2) (Fin D → ZMod 2)) :
      ∃ b : Fin D → Fin D → ZMod 2, S = Submodule.span (ZMod 2) (Set.range b) := by
    have hr : Module.finrank (ZMod 2) S ≤ D :=
      (Submodule.finrank_le S).trans_eq (Module.finrank_fin_fun (ZMod 2))
    let B := Module.finBasis (ZMod 2) S
    refine ⟨fun i => if h : i.val < _ then (B ⟨i.val, h⟩).val else 0, le_antisymm ?_ ?_⟩
    · conv_lhs => rw [← Submodule.range_subtype S, ← Submodule.map_top, ← B.span_eq,
        Submodule.map_span]
      exact Submodule.span_mono <| Set.image_subset_iff.mpr <| Set.range_subset_iff.mpr fun j =>
        ⟨⟨j.val, j.isLt.trans_le hr⟩, by simp [j.isLt]⟩
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i => by split_ifs <;> simp)
  have hsurj : Function.Surjective decode := by
    intro A
    obtain ⟨L₀, R₀, hrep₀⟩ := exists_isBipartiteProjRep_bipartiteProjDim (ZMod 2) A
    let ι : (Fin (bipartiteProjDim (ZMod 2) A) → ZMod 2) →ₗ[ZMod 2] (Fin D → ZMod 2) :=
      LinearMap.pi fun i => if h : i.val < _ then LinearMap.proj ⟨i.val, h⟩ else 0
    have hι : Function.Injective ι := fun x y h =>
      funext fun j => by simpa [ι, j.isLt] using congrFun h ⟨j.val, j.isLt.trans_le (hD A)⟩
    choose bL hbL using fun u => hspan ((L₀ u).map ι)
    choose bR hbR using fun v => hspan ((R₀ v).map ι)
    refine ⟨(bL, bR), Matrix.ext fun u v => Bool.eq_iff_iff.mpr ?_⟩
    simp only [decode, Matrix.of_apply, ← hbL u, ← hbR v, decide_eq_true_eq,
      ← Submodule.map_inf ι hι, ← Submodule.map_bot ι,
      (Submodule.map_injective_of_injective hι).ne_iff]
    exact (hrep₀ u v).symm
  have hle : Fintype.card (Fin N → Fin N → Bool) ≤ Fintype.card Gen :=
    Fintype.card_le_of_surjective decode hsurj
  simp only [Gen, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Fintype.card_bool, ← pow_mul, ← pow_add] at hle
  simpa only [show D * D * N + D * D * N = 2 * N * (D * D) by ring] using hle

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
  exact congrArg₂ (G _) (funext hu) (funext hv)

/-- On even input lengths `2 * m`, the slice of `languageOfBipartiteFamily G` recovers `G m` via
`Fin.append u v`. -/
theorem slice_two_mul_languageOfBipartiteFamily
    (G : ∀ m : ℕ, Matrix (BitString m) (BitString m) Bool) (m : ℕ) (u v : BitString m) :
    (languageOfBipartiteFamily G).slice (2 * m)
      (fun k => (Fin.append u v) (Fin.cast (Nat.two_mul m) k)) = G m u v := by
  rw [languageOfBipartiteFamily, Language.slice_ofSlices]
  refine bipartiteFamily_congr G (by omega)
    (fun i => (congrArg (Fin.append u v) (Fin.ext rfl : _ = Fin.castAdd m i)).trans
      (Fin.append_left u v i))
    fun j => (congrArg (Fin.append u v)
      (Fin.ext (congrArg (· + j.val) (Nat.mul_div_cancel_left m (by decide))) :
        _ = Fin.natAdd m j)).trans (Fin.append_right u v j)

end Cslib.Circuits.Boolean
