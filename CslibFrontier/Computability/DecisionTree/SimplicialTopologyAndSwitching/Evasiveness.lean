/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.SimplicialTopologyAndSwitching.Homology
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.NormNum

/-!
# Zero-Euler-characteristic witness and simplicial evasiveness

This module proves the simplicial evasiveness theorem: every non-Whitehead-collapsible finite
abstract simplicial complex has an evasive outside indicator (`D(f_Δ) = |ι|`), strictly extending
the Rivest–Vuillemin parity criterion [RivestVuillemin1976] to complexes whose reduced Euler
characteristic (and hence top Fourier coefficient) vanishes identically.

As an explicit witness separating the two criteria, we construct the `6`-vertex complex
`wedgeCircleSphereComplex` (`∂Δ²_{0,1,2} ∨₀ ∂Δ³_{0,3,4,5}`), verify `χ̃ = 0` and
`β̃₁ = β̃₂ = 1` over every field `K`, and deduce `D(f) = 6`.

## Main definitions

* `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex`: concrete `6`-vertex
  complex with `χ̃ = 0` and nonvanishing reduced Betti numbers (`β̃₁ = β̃₂ = 1`) over every
  field `K`.

## Main results

* `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex_reducedEulerChar`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex_fourierCoeff_univ`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex_reducedBetti_zero`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex_reducedBetti_one`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.wedgeCircleSphereComplex_reducedBetti_two`,
  `Cslib.Combinatorics.AbstractSimplicialComplex.not_whiteheadCollapsible_wedgeCircleSphereComplex`:
  topological invariants and non-collapsibility of `wedgeCircleSphereComplex`.
* `AbstractSimplicialComplex.exists_queries_eq_univ_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_not_whiteheadCollapsible`,
  `AbstractSimplicialComplex.decisionTree_complexity_eq_card_of_reducedBetti_pos`,
  `AbstractSimplicialComplex.decisionTree_complexity_wedgeCircleSphereComplex`:
  per-input evasiveness and full decision-tree complexity for non-Whitehead-collapsible complexes
  and complexes with positive reduced Betti numbers.

## Implementation notes

* The evasiveness induction on `|ι|` follows Kahn, Saks, and Sturtevant's cone-gluing collapse
  lemma (`D ∪ (v * L)` collapses onto `D` whenever `L ⊆ D` and both `D` and `L` are
  Whitehead-collapsible).
* Vertex deletion (`b = false`) and vertex link (`b = true`) at the root query `v` of a decision
  tree are unified via `vertexFaceMap` and `vertexBranchComplex` so both branches share a single
  inductive hypothesis invocation.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [R. L. Rivest, J. Vuillemin, *On recognizing graph properties from adjacency
  matrices*][RivestVuillemin1976]
-/

@[expose] public section

namespace Cslib.Combinatorics.AbstractSimplicialComplex

open Finset

/-! ### Concrete zero-Euler-characteristic witness `wedgeCircleSphereComplex` -/

/-- Concrete 6-vertex complex `∂Δ²_{0,1,2} ∨₀ ∂Δ³_{0,3,4,5}`: wedge of a hollow triangle and a
hollow tetrahedron at vertex `0` (`20` faces: `1 + 6 + 9 + 4`). Its reduced Euler characteristic
vanishes (`χ̃ = 0`, hence top Fourier coefficient `0`), while `β̃₁ = β̃₂ = 1` over every field. -/
def wedgeCircleSphereComplex : AbstractSimplicialComplex (Fin 6) where
  faces := Finset.univ.powerset.filter fun σ =>
    (σ ⊆ ({0, 1, 2} : Finset (Fin 6)) ∧ σ.card ≤ 2) ∨
      (σ ⊆ ({0, 3, 4, 5} : Finset (Fin 6)) ∧ σ.card ≤ 3)
  empty_mem := by decide
  down_closed := fun {σ τ} hτ hστ => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hτ ⊢
    rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hστ.trans h1, (Finset.card_le_card hστ).trans h2⟩
    · exact Or.inr ⟨hστ.trans h1, (Finset.card_le_card hστ).trans h2⟩

/-- `wedgeCircleSphereComplex` has reduced Euler characteristic `0`. -/
theorem wedgeCircleSphereComplex_reducedEulerChar :
    wedgeCircleSphereComplex.reducedEulerChar = 0 := by
  decide

/-- The Rivest–Vuillemin top Fourier coefficient of `wedgeCircleSphereComplex.outsideIndicator`
vanishes identically. -/
theorem wedgeCircleSphereComplex_fourierCoeff_univ :
    BitString.fourierCoeff
      (fun x => BitString.signVal (wedgeCircleSphereComplex.outsideIndicator x)) Finset.univ = 0 :=
  fourierCoeff_univ_outsideIndicator_eq_zero_of_reducedEulerChar_eq_zero
    wedgeCircleSphereComplex_reducedEulerChar

section WedgeBetti

variable (K : Type*) [Field K]

private theorem wedge_rank_0 :
    (wedgeCircleSphereComplex.boundaryMatrix K 0).rank = 1 := by
  have hk0 : (wedgeCircleSphereComplex.kFaces 0).card = 1 := by decide
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 0).rank ≤ 1 := by
    have h := Matrix.rank_le_card_height (wedgeCircleSphereComplex.boundaryMatrix K 0)
    rwa [Fintype.card_coe, hk0] at h
  have hge : 1 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 0).rank := by
    let r0 : Fin 1 → wedgeCircleSphereComplex.kFaces 0 := fun _ => ⟨∅, by decide⟩
    let c0 : Fin 1 → wedgeCircleSphereComplex.kFaces 1 := fun _ => ⟨{0}, by decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 0).submatrix r0 c0 = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply,
        Matrix.one_apply_eq, r0, c0]
      change boundarySign K ∅ (insert (0 : Fin 6) ∅) = 1
      rw [boundarySign_insert (Finset.notMem_empty 0)]
      simp
    have h1 : ((wedgeCircleSphereComplex.boundaryMatrix K 0).submatrix r0 c0).rank = 1 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h1.symm.le.trans (Matrix.rank_submatrix_le_of_finite_width _ r0 c0)
  omega

private theorem wedge_rank_1 :
    (wedgeCircleSphereComplex.boundaryMatrix K 1).rank = 5 := by
  have hk1 : (wedgeCircleSphereComplex.kFaces 1).card = 6 := by decide
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 1).rank ≤ 5 := by
    have h := wedgeCircleSphereComplex.rank_boundaryMatrix_add_succ_le K 0
    change (wedgeCircleSphereComplex.boundaryMatrix K 0).rank +
      (wedgeCircleSphereComplex.boundaryMatrix K 1).rank ≤
      (wedgeCircleSphereComplex.kFaces 1).card at h
    rw [wedge_rank_0 K, hk1] at h
    omega
  have hge : 5 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 1).rank := by
    let r : Fin 5 → wedgeCircleSphereComplex.kFaces 1 := fun i =>
      ⟨{i.succ}, by fin_cases i <;> decide⟩
    let c : Fin 5 → wedgeCircleSphereComplex.kFaces 2 := fun j =>
      ⟨{0, j.succ}, by fin_cases j <;> decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 1).submatrix r c = 1 := by
      ext i j
      simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply, r, c]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.one_apply_eq]
        have hne0 : (0 : Fin 6) ∉ ({i.succ} : Finset (Fin 6)) := by
          simp [(Fin.succ_ne_zero i).symm]
        rw [boundarySign_insert hne0, Finset.filter_eq_empty_iff.2 (fun u _ => Fin.not_lt_zero u)]
        simp
      · rw [Matrix.one_apply_ne hij]
        apply boundarySign_eq_zero_of_not_subset
        intro hsub'
        have hmem : i.succ ∈ ({0, j.succ} : Finset (Fin 6)) :=
          hsub' (Finset.mem_singleton_self i.succ)
        rcases Finset.mem_insert.1 hmem with h0 | h1
        · exact Fin.succ_ne_zero i h0
        · exact hij (Fin.succ_injective _ (Finset.mem_singleton.1 h1))
    have h5 : ((wedgeCircleSphereComplex.boundaryMatrix K 1).submatrix r c).rank = 5 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h5.symm.le.trans (Matrix.rank_submatrix_le_of_finite_width _ r c)
  omega

private theorem wedge_rank_2 :
    (wedgeCircleSphereComplex.boundaryMatrix K 2).rank = 3 := by
  have hk3 : (wedgeCircleSphereComplex.kFaces 3).card = 4 := by decide
  -- Lower bound `3 ≤ rank(∂₂)` via an explicit `3 × 3` identity submatrix.
  have hge : 3 ≤ (wedgeCircleSphereComplex.boundaryMatrix K 2).rank := by
    let r : Fin 3 → wedgeCircleSphereComplex.kFaces 2 := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨{3, 4}, by decide⟩
      | ⟨1, _⟩ => ⟨{3, 5}, by decide⟩
      | ⟨2, _⟩ => ⟨{4, 5}, by decide⟩
    let c : Fin 3 → wedgeCircleSphereComplex.kFaces 3 := fun j =>
      match j with
      | ⟨0, _⟩ => ⟨{0, 3, 4}, by decide⟩
      | ⟨1, _⟩ => ⟨{0, 3, 5}, by decide⟩
      | ⟨2, _⟩ => ⟨{0, 4, 5}, by decide⟩
    have hsub : (wedgeCircleSphereComplex.boundaryMatrix K 2).submatrix r c = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.submatrix_apply, boundaryMatrix, Matrix.of_apply, r, c] <;>
        first
        | (rw [Matrix.one_apply_ne (by decide)]
           exact boundarySign_eq_zero_of_not_subset (by decide))
        | (rw [Matrix.one_apply_eq, boundarySign_insert (by decide),
             Finset.filter_eq_empty_iff.2 (fun u _ => Fin.not_lt_zero u),
             Finset.card_empty, pow_zero])
    have h3 : ((wedgeCircleSphereComplex.boundaryMatrix K 2).submatrix r c).rank = 3 := by
      rw [hsub, Matrix.rank_one, Fintype.card_fin]
    exact h3.symm.le.trans (Matrix.rank_submatrix_le_of_finite_width _ r c)
  -- Upper bound `rank(∂₂) ≤ 3` via the nonzero 2-cycle `∂₃({0, 3, 4, 5})` in `ker ∂₂`.
  have hle : (wedgeCircleSphereComplex.boundaryMatrix K 2).rank ≤ 3 := by
    let τ₀ : Finset (Fin 6) := {0, 3, 4, 5}
    have hτ₀_card : τ₀.card = 4 := by decide
    let Δplus : AbstractSimplicialComplex (Fin 6) :=
      { faces := insert τ₀ wedgeCircleSphereComplex.faces
        empty_mem := Finset.mem_insert_of_mem wedgeCircleSphereComplex.empty_mem
        down_closed := fun {σ τ} hτ hστ => by
          rcases Finset.mem_insert.1 hτ with rfl | hτ'
          · by_cases hEq : σ = τ₀
            · exact hEq ▸ Finset.mem_insert_self _ _
            · refine Finset.mem_insert_of_mem (Finset.mem_filter.2
                ⟨Finset.mem_powerset.2 (Finset.subset_univ _), Or.inr ⟨hστ, ?_⟩⟩)
              have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hστ, hEq⟩)
              omega
          · exact Finset.mem_insert_of_mem (wedgeCircleSphereComplex.down_closed hτ' hστ) }
    have hk2 : Δplus.kFaces 2 = wedgeCircleSphereComplex.kFaces 2 := by
      simp [kFaces, Δplus, Finset.filter_insert, hτ₀_card]
    have hk3_eq : Δplus.kFaces 3 = wedgeCircleSphereComplex.kFaces 3 := by
      simp [kFaces, Δplus, Finset.filter_insert, hτ₀_card]
    have hτ₀_mem : τ₀ ∈ Δplus.kFaces 4 := mem_kFaces.2 ⟨Finset.mem_insert_self _ _, hτ₀_card⟩
    let v : wedgeCircleSphereComplex.kFaces 3 → K := fun σ => boundarySign K σ.val τ₀
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 := congrFun h0 ⟨{3, 4, 5}, by decide⟩
      exact boundarySign_ne_zero_of_sdiff_card_one (by decide) (by decide) hv0
    have hv_ker : (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin v = 0 := by
      have hmul0 := Δplus.boundaryMatrix_mul_succ_eq_zero K 2
      ext e
      have hEntry := congrFun (congrFun hmul0 ⟨e.val, hk2.superset e.property⟩) ⟨τ₀, hτ₀_mem⟩
      simp only [Matrix.mul_apply, Matrix.zero_apply, boundaryMatrix, Matrix.of_apply] at hEntry
      change ∑ σ : wedgeCircleSphereComplex.kFaces 3, boundarySign K e.val σ.val * v σ = 0
      rw [← hEntry]
      refine Finset.sum_nbij' (fun σ => ⟨σ.val, hk3_eq.superset σ.property⟩)
        (fun σ => ⟨σ.val, hk3_eq.subset σ.property⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have hker_pos : 1 ≤ Module.finrank K
        (LinearMap.ker (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin) := by
      have hspan_le : Submodule.span K ({v} : Set (wedgeCircleSphereComplex.kFaces 3 → K)) ≤
          LinearMap.ker (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin := by
        refine Submodule.span_le.2 ?_
        rintro u hu
        rw [Set.mem_singleton_iff.1 hu]
        exact hv_ker
      exact (finrank_span_singleton hv_ne).symm.le.trans (Submodule.finrank_mono hspan_le)
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (wedgeCircleSphereComplex.boundaryMatrix K 2).mulVecLin
    rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      hk3] at hrn
    omega
  omega

private theorem wedge_rank_3 :
    (wedgeCircleSphereComplex.boundaryMatrix K 3).rank = 0 := by
  have hk4 : (wedgeCircleSphereComplex.kFaces 4).card = 0 := by decide
  have hle := Matrix.rank_le_card_width (wedgeCircleSphereComplex.boundaryMatrix K 3)
  rw [Fintype.card_coe, hk4] at hle
  omega

/-- `wedgeCircleSphereComplex` has `β̃₀ = 0` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_zero :
    wedgeCircleSphereComplex.reducedBetti K 0 = 0 := by
  unfold reducedBetti
  have hk1 : (wedgeCircleSphereComplex.kFaces 1).card = 6 := by decide
  rw [hk1, wedge_rank_0 K, wedge_rank_1 K]

/-- `wedgeCircleSphereComplex` has `β̃₁ = 1` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_one :
    wedgeCircleSphereComplex.reducedBetti K 1 = 1 := by
  unfold reducedBetti
  have hk2 : (wedgeCircleSphereComplex.kFaces 2).card = 9 := by decide
  rw [hk2, wedge_rank_1 K, wedge_rank_2 K]

/-- `wedgeCircleSphereComplex` has `β̃₂ = 1` over every field `K`. -/
theorem wedgeCircleSphereComplex_reducedBetti_two :
    wedgeCircleSphereComplex.reducedBetti K 2 = 1 := by
  unfold reducedBetti
  have hk3 : (wedgeCircleSphereComplex.kFaces 3).card = 4 := by decide
  rw [hk3, wedge_rank_2 K, wedge_rank_3 K]

end WedgeBetti

/-- `wedgeCircleSphereComplex` is not Whitehead-collapsible (despite `χ̃ = 0`). -/
theorem not_whiteheadCollapsible_wedgeCircleSphereComplex :
    ¬ wedgeCircleSphereComplex.WhiteheadCollapsible :=
  not_whiteheadCollapsible_of_reducedBetti_pos ℚ <| by
    rw [wedgeCircleSphereComplex_reducedBetti_one ℚ]
    norm_num

/-! ### Simplicial evasiveness: non-collapsibility implies full decision-tree complexity -/

section Evasiveness

variable {ι : Type*} [DecidableEq ι]

private theorem whiteheadCollapsible_of_faces_eq_pair {Δ : AbstractSimplicialComplex ι} {v : ι}
    (h : Δ.faces = {∅, {v}}) : Δ.WhiteheadCollapsible := by
  have hΔ : Δ = singleVertex v := AbstractSimplicialComplex.ext h
  exact hΔ ▸ WhiteheadCollapsible.vertex v

private theorem whiteheadCollapsible_map {ι' : Type*} [DecidableEq ι']
    (f : ι' ↪ ι) {Δ : AbstractSimplicialComplex ι'} (h : Δ.WhiteheadCollapsible) :
    (Δ.map f).WhiteheadCollapsible := by
  induction h with
  | vertex v₀ =>
    refine whiteheadCollapsible_of_faces_eq_pair (v := f v₀) ?_
    ext η
    simp [singleVertex, eq_comm]
  | @collapse Δ Δ' σ τ hpair hfaces _ ih =>
    refine WhiteheadCollapsible.collapse (σ := σ.map f) (τ := τ.map f) ?_ ?_ ih
    · refine
        { mem_left := mem_map_faces.2 ⟨σ, hpair.mem_left, rfl⟩
          mem_right := mem_map_faces.2 ⟨τ, hpair.mem_right, rfl⟩
          nonempty := hpair.nonempty.map (f := f)
          ssubset := Finset.ssubset_iff_subset_ne.2
            ⟨Finset.map_subset_map.2 hpair.ssubset.subset,
              fun h => hpair.ssubset.ne (Finset.map_injective f h)⟩
          card_sdiff := ?_
          unique_coface := ?_ }
      · rw [← Finset.map_sdiff, Finset.card_map, hpair.card_sdiff]
      · intro η hη hση
        obtain ⟨η', hη', rfl⟩ := mem_map_faces.1 hη
        have hση' : σ ⊂ η' := Finset.ssubset_iff_subset_ne.2
          ⟨Finset.map_subset_map.1 hση.subset, fun h => hση.ne (congrArg (Finset.map f) h)⟩
        rw [hpair.unique_coface η' hη' hση']
    · ext η
      simp only [mem_map_faces, hfaces, Finset.mem_erase]
      constructor
      · rintro ⟨η', ⟨h1, h2, hη'⟩, rfl⟩
        exact ⟨fun h => h1 (Finset.map_injective f h),
          fun h => h2 (Finset.map_injective f h), η', hη', rfl⟩
      · rintro ⟨h1, h2, η', hη', rfl⟩
        exact ⟨η', ⟨fun h => h1 (congrArg (Finset.map f) h),
          fun h => h2 (congrArg (Finset.map f) h), hη'⟩, rfl⟩

/-- Any cone complex with apex `v` (`∀ σ ∈ Δ.faces, insert v σ ∈ Δ.faces`) is
Whitehead-collapsible. -/
private theorem whiteheadCollapsible_of_cone (v : ι) :
    ∀ n : ℕ, ∀ Δ : AbstractSimplicialComplex ι, Δ.faces.card = n →
      (∀ σ ∈ Δ.faces, insert v σ ∈ Δ.faces) → Δ.WhiteheadCollapsible := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Δ hcard hcone
    let nonV := Δ.faces.filter fun σ => v ∉ σ ∧ σ.Nonempty
    by_cases hne : nonV.Nonempty
    · -- Pick a maximum-cardinality nonempty face `σ` not containing `v`; `(σ, insert v σ)` is free.
      obtain ⟨σ, hσin, hσmax⟩ := Finset.exists_max_image nonV Finset.card hne
      obtain ⟨hσmem, hvσ, hσne⟩ := Finset.mem_filter.1 hσin
      let τ := insert v σ
      have hτmem : τ ∈ Δ.faces := hcone σ hσmem
      have hστ : σ ⊂ τ := Finset.ssubset_insert hvσ
      have hdiff1 : (τ \ σ).card = 1 := by
        simp [τ, Finset.insert_sdiff_of_notMem _ hvσ]
      have huniq : ∀ η ∈ Δ.faces, σ ⊂ η → η = τ := by
        intro η hη hση
        by_cases hvη : v ∈ η
        · let η' := η.erase v
          have hη'mem : η' ∈ Δ.faces := Δ.down_closed hη (Finset.erase_subset v η)
          have hση' : σ ⊆ η' := Finset.subset_erase.2 ⟨hση.subset, hvσ⟩
          have hη'in : η' ∈ nonV := Finset.mem_filter.2
            ⟨hη'mem, Finset.notMem_erase v η, Finset.Nonempty.mono hση' hσne⟩
          have hceq : σ = η' := Finset.eq_of_subset_of_card_le hση' (hσmax η' hη'in)
          calc η = insert v η' := (Finset.insert_erase hvη).symm
            _ = τ := congrArg (insert v) hceq.symm
        · have hηin : η ∈ nonV := Finset.mem_filter.2
            ⟨hη, hvη, Finset.Nonempty.mono hση.subset hσne⟩
          have hcle := hσmax η hηin
          have hclt := Finset.card_lt_card hση
          omega
      have hpair : Δ.IsFreeFacePair σ τ := ⟨hσmem, hτmem, hσne, hστ, hdiff1, huniq⟩
      -- Erasing `(σ, τ)` leaves a strictly smaller cone with the same apex `v`.
      let Δ' : AbstractSimplicialComplex ι :=
        { faces := (Δ.faces.erase τ).erase σ
          empty_mem := Finset.mem_erase.2 ⟨hσne.ne_empty.symm,
            Finset.mem_erase.2 ⟨(Finset.insert_nonempty v σ).ne_empty.symm, Δ.empty_mem⟩⟩
          down_closed := fun {α β} hβ hαβ => by
            obtain ⟨hβσ, hβ'⟩ := Finset.mem_erase.1 hβ
            obtain ⟨hβτ, hβmem⟩ := Finset.mem_erase.1 hβ'
            refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Δ.down_closed hβmem hαβ⟩⟩
            · rintro rfl
              exact hβτ (huniq β hβmem (Finset.ssubset_iff_subset_ne.2 ⟨hαβ, fun h => hβσ h.symm⟩))
            · rintro rfl
              exact hβτ (huniq β hβmem (Finset.ssubset_of_ssubset_of_subset hστ hαβ)) }
      have hcone' : ∀ α ∈ Δ'.faces, insert v α ∈ Δ'.faces := by
        intro α hα
        obtain ⟨hασ, hα'⟩ := Finset.mem_erase.1 hα
        obtain ⟨hατ, hαmem⟩ := Finset.mem_erase.1 hα'
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hcone α hαmem⟩⟩
        · intro heq
          exact hvσ (heq ▸ Finset.mem_insert_self v α)
        · intro heq
          by_cases hvα : v ∈ α
          · rw [Finset.insert_eq_of_mem hvα] at heq
            exact hατ heq
          · have h1 := congrArg (fun s => Finset.erase s v) heq
            rw [Finset.erase_insert hvα, Finset.erase_insert hvσ] at h1
            exact hασ h1
      have hcard' : Δ'.faces.card < n := by
        change ((Δ.faces.erase τ).erase σ).card < n
        finset_card
      exact WhiteheadCollapsible.collapse hpair rfl (ih Δ'.faces.card hcard' Δ' rfl hcone')
    · -- No nonempty face avoids `v`, so `Δ` is the single-vertex complex `{∅, {v}}`.
      refine whiteheadCollapsible_of_faces_eq_pair (v := v) ?_
      ext η
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hη
        by_cases hvη : v ∈ η
        · let η' := η.erase v
          have hη'mem : η' ∈ Δ.faces := Δ.down_closed hη (Finset.erase_subset v η)
          have hη'emp : η' = ∅ := by
            by_contra hne'
            exact hne ⟨η', Finset.mem_filter.2
              ⟨hη'mem, Finset.notMem_erase v η, Finset.ne_empty_iff_nonempty.1 hne'⟩⟩
          have hηv : η = {v} := by
            rw [← Finset.insert_erase hvη]
            change insert v η' = {v}
            rw [hη'emp]
            rfl
          exact Or.inr hηv
        · by_contra hnot
          push Not at hnot
          exact hne ⟨η, Finset.mem_filter.2 ⟨hη, hvη, hnot.1⟩⟩
      · rintro (rfl | rfl)
        · exact Δ.empty_mem
        · exact hcone ∅ Δ.empty_mem

/-- Cone-gluing collapse lemma (Kahn, Saks, and Sturtevant, 1984, Prop. 2.1): if `D` is a complex
avoiding `v` and `L` is a collapsible subcomplex of `D`, then `D ∪ (v * L)` collapses onto `D`. -/
private theorem whiteheadCollapsible_union_cone_of_collapsible
    (v : ι) (D : AbstractSimplicialComplex ι)
    (hDv : ∀ σ ∈ D.faces, v ∉ σ) (hDcol : D.WhiteheadCollapsible)
    {L : AbstractSimplicialComplex {i : ι // i ≠ v}}
    (hLsub : ∀ σ ∈ L.faces, σ.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ D.faces)
    (hLcol : L.WhiteheadCollapsible) :
    ∀ Δ : AbstractSimplicialComplex ι,
      Δ.faces = D.faces ∪
        L.faces.image (fun σ => insert v (σ.map ⟨Subtype.val, Subtype.val_injective⟩)) →
      Δ.WhiteheadCollapsible := by
  let emb : {i : ι // i ≠ v} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not_map (σ : Finset {i : ι // i ≠ v}) : v ∉ σ.map emb := fun hmem => by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hmem
    exact u.property hu
  induction hLcol with
  | vertex w =>
    intro Δ hΔfaces
    have hΔfaces' : Δ.faces = D.faces ∪ {{v}, {v, w.val}} := by
      rw [hΔfaces]
      congr 1
      ext η
      simp [singleVertex]
    have hpair : Δ.IsFreeFacePair {v} {v, w.val} := by
      refine
        { mem_left := hΔfaces' ▸ Finset.mem_union_right _ (Finset.mem_insert_self {v} _)
          mem_right := hΔfaces' ▸ Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          nonempty := Finset.singleton_nonempty v
          ssubset := ?_
          card_sdiff := ?_
          unique_coface := ?_ }
      · rw [Finset.pair_comm]
        exact Finset.ssubset_insert (Finset.notMem_singleton.2 w.property)
      · simp [Finset.pair_comm,
          Finset.insert_sdiff_of_notMem _ (Finset.notMem_singleton.2 w.property)]
      · intro η hη hvη
        rw [hΔfaces'] at hη
        rcases Finset.mem_union.1 hη with hDη | hCη
        · exact absurd (hvη.subset (Finset.mem_singleton_self v)) (hDv η hDη)
        · rcases Finset.mem_insert.1 hCη with rfl | h2
          · exact absurd rfl hvη.ne
          · exact Finset.mem_singleton.1 h2
    have hD_er : D.faces = (Δ.faces.erase {v, w.val}).erase {v} := by
      ext η
      simp only [hΔfaces', Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hη
        refine ⟨fun h => hDv η hη (h ▸ Finset.mem_singleton_self v),
          fun h => hDv η hη (h ▸ Finset.mem_insert_self v _), Or.inl hη⟩
      · rintro ⟨h1, h2, hDη | rfl | rfl⟩
        · exact hDη
        · exact absurd rfl h1
        · exact absurd rfl h2
    exact WhiteheadCollapsible.collapse hpair hD_er hDcol
  | @collapse L L' σ τ hpairL hfacesL _ ih =>
    intro Δ hΔfaces
    let σ' := insert v (σ.map emb)
    let τ' := insert v (τ.map emb)
    have hcone_inj {a b : Finset {i : ι // i ≠ v}}
        (heq : insert v (a.map emb) = insert v (b.map emb)) : a = b := by
      have h := congrArg (fun s => Finset.erase s v) heq
      rw [Finset.erase_insert (hv_not_map a), Finset.erase_insert (hv_not_map b)] at h
      exact Finset.map_injective emb h
    -- Lift the free-face pair `(σ, τ)` of `L` to `(v * σ, v * τ)` in `Δ = D ∪ (v * L)`.
    have hpairΔ : Δ.IsFreeFacePair σ' τ' := by
      refine
        { mem_left := hΔfaces ▸ Finset.mem_union_right _
            (Finset.mem_image.2 ⟨σ, hpairL.mem_left, rfl⟩)
          mem_right := hΔfaces ▸ Finset.mem_union_right _
            (Finset.mem_image.2 ⟨τ, hpairL.mem_right, rfl⟩)
          nonempty := Finset.insert_nonempty v _
          ssubset := Finset.ssubset_iff_subset_ne.2
            ⟨Finset.insert_subset_insert v (Finset.map_subset_map.2 hpairL.ssubset.subset),
              fun heq => hpairL.ssubset.ne (hcone_inj heq)⟩
          card_sdiff := ?_
          unique_coface := ?_ }
      · rw [Finset.insert_sdiff_of_mem _ (Finset.mem_insert_self v _), Finset.sdiff_insert,
          ← Finset.map_sdiff, Finset.erase_eq_of_notMem (hv_not_map _), Finset.card_map,
          hpairL.card_sdiff]
      · intro η hη hσ'η
        rw [hΔfaces] at hη
        rcases Finset.mem_union.1 hη with hDη | hCη
        · exact absurd (hσ'η.subset (Finset.mem_insert_self v _)) (hDv η hDη)
        · obtain ⟨η₀, hη₀L, rfl⟩ := Finset.mem_image.1 hCη
          have hση₀ : σ ⊂ η₀ := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun heq => hσ'η.ne (heq ▸ rfl)⟩
            have hmem : emb u ∈ insert v (η₀.map emb) :=
              hσ'η.subset (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨u, hu, rfl⟩))
            rcases Finset.mem_insert.1 hmem with heq | hmap
            · exact absurd heq u.property
            · obtain ⟨w, hw, hfw⟩ := Finset.mem_map.1 hmap
              exact emb.injective hfw ▸ hw
          rw [hpairL.unique_coface η₀ hη₀L hση₀]
    -- Form the reduced complex `Δ' = D ∪ (v * L')` and apply the induction hypothesis.
    have hL'sub : ∀ α ∈ L'.faces, α.map emb ∈ D.faces := fun α hα =>
      hLsub α (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hfacesL ▸ hα)))
    let Δ' : AbstractSimplicialComplex ι :=
      { faces := D.faces ∪ L'.faces.image (fun α => insert v (α.map emb))
        empty_mem := Finset.mem_union_left _ D.empty_mem
        down_closed := fun {α β} hβ hαβ => by
          rcases Finset.mem_union.1 hβ with hDβ | hCβ
          · exact Finset.mem_union_left _ (D.down_closed hDβ hαβ)
          · obtain ⟨β₀, hβ₀L', rfl⟩ := Finset.mem_image.1 hCβ
            by_cases hvα : v ∈ α
            · let α₀ : Finset {i : ι // i ≠ v} := β₀.filter fun u => u.val ∈ α
              have hα₀L' : α₀ ∈ L'.faces := L'.down_closed hβ₀L' (Finset.filter_subset _ _)
              have hαeq : α = insert v (α₀.map emb) := by
                ext x
                simp only [α₀, emb, mem_insert, mem_map, mem_filter, Function.Embedding.coeFn_mk]
                constructor
                · intro hx
                  by_cases hxv : x = v
                  · exact Or.inl hxv
                  · rcases Finset.mem_insert.1 (hαβ hx) with rfl | hmap
                    · exact absurd rfl hxv
                    · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hmap
                      exact Or.inr ⟨u, ⟨hu, hx⟩, rfl⟩
                · rintro (rfl | ⟨u, ⟨_, huα⟩, rfl⟩)
                  · exact hvα
                  · exact huα
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨α₀, hα₀L', hαeq.symm⟩)
            · have hαsub : α ⊆ β₀.map emb := fun x hx =>
                (Finset.mem_insert.1 (hαβ hx)).resolve_left (fun h => hvα (h ▸ hx))
              exact Finset.mem_union_left _ (D.down_closed (hL'sub β₀ hβ₀L') hαsub) }
    have hΔ'faces : Δ'.faces = (Δ.faces.erase τ').erase σ' := by
      ext η
      simp only [Δ', hΔfaces, hfacesL, Finset.mem_union, Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro (hDη | ⟨α, ⟨h1, h2, hαL⟩, rfl⟩)
        · refine ⟨fun h => hDv η hDη (h ▸ Finset.mem_insert_self v _),
            fun h => hDv η hDη (h ▸ Finset.mem_insert_self v _), Or.inl hDη⟩
        · exact ⟨fun heq => h1 (hcone_inj heq), fun heq => h2 (hcone_inj heq),
            Or.inr ⟨α, hαL, rfl⟩⟩
      · rintro ⟨h1, h2, hDη | ⟨α, hαL, rfl⟩⟩
        · exact Or.inl hDη
        · exact Or.inr ⟨α, ⟨fun heq => h1 (heq ▸ rfl), fun heq => h2 (heq ▸ rfl), hαL⟩, rfl⟩
    exact WhiteheadCollapsible.collapse hpairΔ hΔ'faces (ih hL'sub Δ' rfl)

/-- Restrict a decision tree on `ι` to `{i : ι // i ≠ v}` by fixing coordinate `v` to `b`. -/
private def restrictTreeAt (v : ι) (b : Bool) :
    Cslib.DecisionTree ι Bool → Cslib.DecisionTree {i : ι // i ≠ v} Bool
  | .leaf c => .leaf c
  | .node i t₀ t₁ =>
    if h : i = v then
      cond b (restrictTreeAt v b t₁) (restrictTreeAt v b t₀)
    else
      .node ⟨i, h⟩ (restrictTreeAt v b t₀) (restrictTreeAt v b t₁)

private def extendBit (v : ι) (b : Bool) (y : {i : ι // i ≠ v} → Bool) (i : ι) : Bool :=
  if h : i = v then b else y ⟨i, h⟩

private theorem eval_restrictTreeAt (v : ι) (b : Bool) (t : Cslib.DecisionTree ι Bool)
    (y : {i : ι // i ≠ v} → Bool) :
    (restrictTreeAt v b t).eval y = t.eval (extendBit v b y) := by
  induction t with
  | leaf c => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeAt
    split_ifs with h
    · subst h
      cases b <;> simp [extendBit, ih₀, ih₁]
    · simp only [Cslib.DecisionTree.eval_node, extendBit, h, ↓reduceDIte]
      cases y ⟨i, h⟩ <;> simp [ih₀, ih₁]

private theorem queries_restrictTreeAt_subset (v : ι) (b : Bool) (t : Cslib.DecisionTree ι Bool)
    (y : {i : ι // i ≠ v} → Bool) (u : {i : ι // i ≠ v})
    (hu : u ∈ (restrictTreeAt v b t).queries y) :
    u.val ∈ t.queries (extendBit v b y) := by
  induction t with
  | leaf c => exact absurd hu (Finset.notMem_empty u)
  | node i t₀ t₁ ih₀ ih₁ =>
    unfold restrictTreeAt at hu
    split_ifs at hu with h
    · subst h
      simp only [Cslib.DecisionTree.queries_node, extendBit, ↓reduceDIte]
      refine Finset.mem_insert_of_mem ?_
      cases b
      · exact ih₀ hu
      · exact ih₁ hu
    · simp only [Cslib.DecisionTree.queries_node, Finset.mem_insert] at hu
      simp only [Cslib.DecisionTree.queries_node, extendBit, h, ↓reduceDIte, Finset.mem_insert]
      rcases hu with rfl | hrest
      · exact Or.inl rfl
      · refine Or.inr ?_
        cases hy : y ⟨i, h⟩
        · rw [hy, Bool.cond_false] at hrest
          exact ih₀ hrest
        · rw [hy, Bool.cond_true] at hrest
          exact ih₁ hrest

/-- Map a face on `{i : ι // i ≠ v}` into `ι`, optionally inserting `v` when `b = true`. -/
private def vertexFaceMap (v : ι) (b : Bool) (A : Finset {i : ι // i ≠ v}) : Finset ι :=
  let emb : {i : ι // i ≠ v} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  if b then insert v (A.map emb) else A.map emb

/-- Deletion (`b = false`) or link (`b = true`) subcomplex of `Δ` on `{i : ι // i ≠ v}`. -/
private def vertexBranchComplex [Fintype ι] (Δ : AbstractSimplicialComplex ι) (v : ι) (b : Bool)
    (h0 : vertexFaceMap v b ∅ ∈ Δ.faces) : AbstractSimplicialComplex {i : ι // i ≠ v} where
  faces := Finset.univ.powerset.filter fun A => vertexFaceMap v b A ∈ Δ.faces
  empty_mem := by simp [h0]
  down_closed := fun {A B} hB hAB => by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hB ⊢
    cases b
    · exact Δ.down_closed hB (Finset.map_subset_map.2 hAB)
    · exact Δ.down_closed hB (Finset.insert_subset_insert v (Finset.map_subset_map.2 hAB))

private theorem mem_vertexBranchComplex_faces [Fintype ι] {Δ : AbstractSimplicialComplex ι}
    {v : ι} {b : Bool} {h0 : vertexFaceMap v b ∅ ∈ Δ.faces} {A : Finset {i : ι // i ≠ v}} :
    A ∈ (vertexBranchComplex Δ v b h0).faces ↔ vertexFaceMap v b A ∈ Δ.faces := by
  simp only [vertexBranchComplex, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and]

private theorem vertexFaceMap_false (v : ι) (A : Finset {i : ι // i ≠ v}) :
    vertexFaceMap v false A = A.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

private theorem vertexFaceMap_true (v : ι) (A : Finset {i : ι // i ≠ v}) :
    vertexFaceMap v true A = insert v (A.map ⟨Subtype.val, Subtype.val_injective⟩) := rfl

private theorem supportEquiv_extendBit [Fintype ι] (v : ι) (b : Bool)
    (y : {i : ι // i ≠ v} → Bool) :
    BitString.supportEquiv (extendBit v b y) = vertexFaceMap v b (BitString.supportEquiv y) := by
  ext i
  by_cases h : i = v
  · subst h
    cases b
    · rw [BitString.mem_supportEquiv, vertexFaceMap_false]
      simp only [extendBit, ↓reduceDIte, Bool.false_eq_true, mem_map, Function.Embedding.coeFn_mk,
        false_iff, not_exists, not_and]
      exact fun x _ => x.property
    · simp [extendBit, vertexFaceMap]
  · have hmem : i ∈ vertexFaceMap v b (BitString.supportEquiv y) ↔
        i ∈ (BitString.supportEquiv y).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      cases b <;> simp [vertexFaceMap, h]
    rw [BitString.mem_supportEquiv, hmem]
    simp only [extendBit, h, ↓reduceDIte, mem_map, BitString.mem_supportEquiv,
      Function.Embedding.coeFn_mk]
    refine ⟨fun hy => ⟨⟨i, h⟩, hy, rfl⟩, ?_⟩
    rintro ⟨⟨j, hj⟩, ha, rfl⟩
    exact ha

private theorem map_filter_val_mem_of_notMem [Fintype ι] {v : ι} {σ : Finset ι} (hvσ : v ∉ σ) :
    (Finset.univ.filter fun u : {i : ι // i ≠ v} => u.val ∈ σ).map
      ⟨Subtype.val, Subtype.val_injective⟩ = σ := by
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, hu, hux⟩ => hux ▸ hu, fun hx => ⟨⟨x, fun h => hvσ (h ▸ hx)⟩, hx, rfl⟩⟩

private theorem insert_map_filter_val_mem_of_mem [Fintype ι] {v : ι} {σ : Finset ι} (hvσ : v ∈ σ) :
    insert v ((Finset.univ.filter fun u : {i : ι // i ≠ v} => u.val ∈ σ).map
      ⟨Subtype.val, Subtype.val_injective⟩) = σ := by
  have hfilt : (Finset.univ.filter fun u : {i : ι // i ≠ v} => u.val ∈ σ) =
      Finset.univ.filter fun u : {i : ι // i ≠ v} => u.val ∈ σ.erase v := by
    ext u
    simp [Finset.mem_erase, u.property]
  rw [hfilt, map_filter_val_mem_of_notMem (Finset.notMem_erase v σ), Finset.insert_erase hvσ]

private theorem whiteheadCollapsible_of_forall_queries_ne_univ :
    ∀ n : ℕ, ∀ {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]
      (Δ : AbstractSimplicialComplex ι), Fintype.card ι = n →
      ∀ t : Cslib.DecisionTree ι Bool, t.Computes Δ.outsideIndicator →
      (∀ x, t.queries x ≠ Finset.univ) → Δ.WhiteheadCollapsible := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ hne _ hcard
    have hpos := Fintype.card_pos (α := ι)
    omega
  | succ m ih =>
    intro ι _ _ hne Δ hcard t ht hnoall
    cases t with
    | leaf b =>
      -- Since `∅ ∈ Δ.faces`, the constant output must be `false`, so `Δ` is the full simplex.
      have hb0 : b = false := by
        have h0 := ht (BitString.supportEquiv.symm ∅)
        simpa [outsideIndicator, Δ.empty_mem] using h0
      have hall : ∀ σ : Finset ι, σ ∈ Δ.faces := fun σ => by
        have hσ := ht (BitString.supportEquiv.symm σ)
        simp only [Cslib.DecisionTree.eval_leaf, hb0, outsideIndicator,
          BitString.supportEquiv.apply_symm_apply] at hσ
        by_contra hnot
        simp [hnot] at hσ
      obtain ⟨v₀⟩ := hne
      exact whiteheadCollapsible_of_cone v₀ Δ.faces.card Δ rfl (fun σ _ => hall (insert v₀ σ))
    | node v t₀ t₁ =>
      cases m with
      | zero =>
        exfalso
        apply hnoall (fun _ => false)
        apply Finset.eq_univ_of_card
        have h1 : 1 ≤ ((Cslib.DecisionTree.node v t₀ t₁).queries (fun _ => false)).card :=
          Finset.card_pos.2 ⟨v, Finset.mem_insert_self v _⟩
        have hle := Finset.card_le_univ ((Cslib.DecisionTree.node v t₀ t₁).queries (fun _ => false))
        omega
      | succ m' =>
        let ι' := {i : ι // i ≠ v}
        let emb : ι' ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hcard' : Fintype.card ι' = m' + 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
          omega
        have _ : Nonempty ι' := Fintype.card_pos_iff.1 (by omega)
        -- Both the deletion (`b = false`) and link (`b = true`) subcomplexes are collapsible by IH.
        have hbranch_col (b : Bool) (h0 : vertexFaceMap v b ∅ ∈ Δ.faces) :
            (vertexBranchComplex Δ v b h0).WhiteheadCollapsible := by
          let tb := cond b t₁ t₀
          have htb_eval (x : ι → Bool) : tb.eval x = bif b then t₁.eval x else t₀.eval x := by
            cases b <;> rfl
          have htb_q (x : ι → Bool) :
              tb.queries x = bif b then t₁.queries x else t₀.queries x := by
            cases b <;> rfl
          refine ih (vertexBranchComplex Δ v b h0) hcard' (restrictTreeAt v b tb) ?_ ?_
          · intro y
            rw [eval_restrictTreeAt, htb_eval]
            have hnode := ht (extendBit v b y)
            simp only [Cslib.DecisionTree.eval_node, extendBit, ↓reduceDIte] at hnode
            rw [hnode]
            unfold outsideIndicator
            rw [supportEquiv_extendBit]
            simp only [mem_vertexBranchComplex_faces]
          · intro y hall
            apply hnoall (extendBit v b y)
            rw [Finset.eq_univ_iff_forall]
            intro i
            rw [Cslib.DecisionTree.queries_node]
            simp only [extendBit, ↓reduceDIte, mem_insert, ← htb_q]
            by_cases hiv : i = v
            · exact Or.inl hiv
            · exact Or.inr (queries_restrictTreeAt_subset v b tb y ⟨i, hiv⟩
                (hall.symm ▸ Finset.mem_univ _))
        have hdel0 : vertexFaceMap v false ∅ ∈ Δ.faces := by
          simpa [vertexFaceMap] using Δ.empty_mem
        let del := vertexBranchComplex Δ v false hdel0
        have hdel_col : del.WhiteheadCollapsible := hbranch_col false hdel0
        -- Glue `del` and `v * lk` when `{v} ∈ Δ.faces`; otherwise `Δ = del.map emb`.
        by_cases hvface : ({v} : Finset ι) ∈ Δ.faces
        · have hlk0 : vertexFaceMap v true ∅ ∈ Δ.faces := by
            simpa [vertexFaceMap] using hvface
          let lk := vertexBranchComplex Δ v true hlk0
          have hlk_col : lk.WhiteheadCollapsible := hbranch_col true hlk0
          have hDv : ∀ σ ∈ (del.map emb).faces, v ∉ σ := fun σ hσ hvσ => by
            obtain ⟨A, _, rfl⟩ := mem_map_faces.1 hσ
            obtain ⟨u, _, hu⟩ := Finset.mem_map.1 hvσ
            exact u.property hu
          have hLsub : ∀ A ∈ lk.faces, A.map emb ∈ (del.map emb).faces := fun A hA => by
            have hA' : insert v (A.map emb) ∈ Δ.faces :=
              (mem_vertexBranchComplex_faces.1 hA)
            have hAdel : A ∈ del.faces := mem_vertexBranchComplex_faces.2
              (Δ.down_closed hA' (Finset.subset_insert v _))
            exact mem_map_faces.2 ⟨A, hAdel, rfl⟩
          have hΔeq : Δ.faces = (del.map emb).faces ∪
              lk.faces.image (fun A => insert v (A.map emb)) := by
            ext σ
            simp only [Finset.mem_union, mem_map_faces, Finset.mem_image]
            constructor
            · intro hσ
              by_cases hvσ : v ∈ σ
              · refine Or.inr ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_,
                  insert_map_filter_val_mem_of_mem hvσ⟩
                rw [mem_vertexBranchComplex_faces, vertexFaceMap_true,
                  insert_map_filter_val_mem_of_mem hvσ]
                exact hσ
              · refine Or.inl ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_,
                  map_filter_val_mem_of_notMem hvσ⟩
                rw [mem_vertexBranchComplex_faces, vertexFaceMap_false,
                  map_filter_val_mem_of_notMem hvσ]
                exact hσ
            · rintro (⟨A, hA, rfl⟩ | ⟨A, hA, rfl⟩)
              · exact mem_vertexBranchComplex_faces.1 hA
              · exact mem_vertexBranchComplex_faces.1 hA
          exact whiteheadCollapsible_union_cone_of_collapsible v (del.map emb) hDv
            (whiteheadCollapsible_map emb hdel_col) hLsub hlk_col Δ hΔeq
        · have hΔeq : Δ = del.map emb := by
            apply AbstractSimplicialComplex.ext
            ext σ
            simp only [mem_map_faces]
            constructor
            · intro hσ
              have hvσ : v ∉ σ := fun hv =>
                hvface (Δ.down_closed hσ (Finset.singleton_subset_iff.2 hv))
              refine ⟨Finset.univ.filter (fun u : ι' => u.val ∈ σ), ?_,
                map_filter_val_mem_of_notMem hvσ⟩
              rw [mem_vertexBranchComplex_faces, vertexFaceMap_false,
                map_filter_val_mem_of_notMem hvσ]
              exact hσ
            · rintro ⟨A, hA, rfl⟩
              exact mem_vertexBranchComplex_faces.1 hA
          rw [hΔeq]
          exact whiteheadCollapsible_map emb hdel_col

/-- Strong per-input evasiveness: if `Δ` is not Whitehead-collapsible, every decision tree
computing `Δ.outsideIndicator` queries all variables on some input. -/
theorem exists_queries_eq_univ_of_not_whiteheadCollapsible [Fintype ι] [Nonempty ι]
    {Δ : AbstractSimplicialComplex ι} (hnc : ¬ Δ.WhiteheadCollapsible)
    {t : Cslib.DecisionTree ι Bool} (ht : t.Computes Δ.outsideIndicator) :
    ∃ x : ι → Bool, t.queries x = Finset.univ := by
  by_contra h
  push Not at h
  exact hnc (whiteheadCollapsible_of_forall_queries_ne_univ (Fintype.card ι) Δ rfl t ht h)

/-- Any non-Whitehead-collapsible complex has full decision-tree complexity `|ι|`. -/
theorem decisionTree_complexity_eq_card_of_not_whiteheadCollapsible [Fintype ι] [Nonempty ι]
    {Δ : AbstractSimplicialComplex ι} (hnc : ¬ Δ.WhiteheadCollapsible) :
    Cslib.DecisionTree.complexity Δ.outsideIndicator = Fintype.card ι := by
  refine le_antisymm (Cslib.DecisionTree.complexity_le_card _) ?_
  obtain ⟨t, ht, hd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity Δ.outsideIndicator
  obtain ⟨x, hx⟩ := exists_queries_eq_univ_of_not_whiteheadCollapsible hnc ht
  rw [← hd, ← Finset.card_univ, ← hx]
  exact Cslib.DecisionTree.card_queries_le_depth t x

/-- Any positive reduced Betti number over any field `K` forces full decision-tree complexity. -/
theorem decisionTree_complexity_eq_card_of_reducedBetti_pos [Fintype ι] [Nonempty ι] [LinearOrder ι]
    (K : Type*) [Field K] {Δ : AbstractSimplicialComplex ι} {k : ℕ}
    (hbetti : 0 < Δ.reducedBetti K k) :
    Cslib.DecisionTree.complexity Δ.outsideIndicator = Fintype.card ι :=
  decisionTree_complexity_eq_card_of_not_whiteheadCollapsible
    (not_whiteheadCollapsible_of_reducedBetti_pos K hbetti)

/-- `wedgeCircleSphereComplex.outsideIndicator` has full decision-tree complexity `6`, despite
having vanishing reduced Euler characteristic and vanishing top Fourier coefficient. -/
theorem decisionTree_complexity_wedgeCircleSphereComplex :
    Cslib.DecisionTree.complexity wedgeCircleSphereComplex.outsideIndicator = 6 :=
  decisionTree_complexity_eq_card_of_not_whiteheadCollapsible
    not_whiteheadCollapsible_wedgeCircleSphereComplex

end Evasiveness

end Cslib.Combinatorics.AbstractSimplicialComplex
