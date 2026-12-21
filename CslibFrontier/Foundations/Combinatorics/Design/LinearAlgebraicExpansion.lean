/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Explicit Nisan–Wigderson Designs with Linear-Algebraic Expansion

This module formalizes the algebraic and combinatorial linear-algebraic design construction of
Cavalar, Fabris, Mukhopadhyay, Srinivasan, and Yehudayoff
[CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026] (`arXiv:2611.23109v1`, Nov. 2026, Def. 3.6
p. 20, Lem. 3.16 pp. 23–24, Sec. 4 pp. 24–29), building on Nisan–Wigderson polynomial-graph designs
(Nisan 1991, *Combinatorica*; [NisanWigderson1994]).

For prime `q`, `1 ≤ d < s ≤ q`, and `1 ≤ t ≤ q ^ (d - 1)`, `explicitDesignMatrix q s d t hs` is a
computable `{0, 1}`-matrix of dimensions `(q * s) × (t * ((q - 1) * s + 1) + s)` with full row
rank `q * s` that is `(designColSet q s t, s, d)`-well-behaved with distinct design columns: every
column in `C = designColSet q s t` has weight `s`, pairwise overlaps are `≤ d` (via
`Cslib.isDesign_rsDesign`), and `V = colSubspace G C` has dimension `(q - 1) * s + 1 > 0` with
`#{j ∈ C | G.col j ∈ U} / |C| ≤ dim(U) / dim(V)` for every `U ≤ V`. Instead of Gaussian
elimination, we construct explicit computable basis vectors `baseAffineMatrix` of `V` inside the
affine graphs `A` (all `q` constant lines plus the `(s - 1) * (q - 1)` nonzero-intercept lines of
slopes `1, ..., s - 1`), prove linear independence via additive characters on `ZMod q` and
Vandermonde invertibility, and shift by base-`q`-indexed `F_α`.

*Faithfulness and scope notes:* Theorem 4.1 of
[CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026] (`arXiv:2611.23109v1`) states `d < q`, but
distinct degree-`≤ d` polynomials over `ZMod q` can agree on `Fin s` when `s ≤ d`. Pairwise
disjointness of `B_α` (`shiftedAffineBasis_pairwiseDisjoint`) and column injectivity
(`explicitDesignMatrix_col_injOn`) use the sharp hypothesis `d < s` (automatic for the `d = 2`
specialization `exists_wellBehavedMatrix_quadratic`, where `s = 2 * r ≥ 4`);
`explicitDesignMatrix_isWellBehaved` already holds for all `1 ≤ d`, `1 ≤ s ≤ q`, and
`1 ≤ t ≤ q ^ (d - 1)`. This module provides the algebraic and combinatorial construction steps
(`explicitDesignMatrix_isWellBehaved`, `exists_wellBehavedMatrix_quadratic`) rather than full
uniform complexity or asymptotic headlines; formal deterministic `poly(q, s, t, d)` / `poly(m)`
TM/WordRAM runtime bounds and Lemma 3.16's asymptotic prime selection (`m = Θ(n^{3/2})`,
`s = Θ(√n)`) are deferred downstream (Part of #20319).

## Main definitions

* `Cslib.Combinatorics.Design.colSupport`, `colSubspace`, `IsWellBehavedMatrix`: Definition 3.6.
* `Cslib.Combinatorics.Design.polyGraphMatrix`, `colOnesMatrix`, `equalColSumSubspace`,
  `polyGraphSubspace`, `colShiftLinearEquiv`: polynomial-graph matrices, `V`, and column shifts.
* `Cslib.Combinatorics.Design.baseAffineMatrix`, `baseAffineBasis`, `shiftedAffineBasis`:
  computable basis vectors `B₀ ⊆ A` and `noncomputable` `Module.Basis` wrappers (proof-only).
* `Cslib.Combinatorics.Design.explicitDesignMatrix`, `designColSet`: explicit matrix `G` and `C`.

## Main results

* `Cslib.Combinatorics.Design.IsWellBehavedMatrix.col_injOn`: distinctness of `C`-indexed columns
  whenever `d < s`.
* `Cslib.Combinatorics.Design.linear_algebraic_expansion_family_of_bases`,
  `linear_algebraic_expansion_biUnion_bases`: Lemma 4.8 expansion from families/unions of bases.
* `Cslib.Combinatorics.Design.card_inter_polyGraphSupport_polyEval_le` (Lemma 4.3),
  `finrank_polyGraphSubspace` (Lemma 4.4), `span_affine_union_colOnes_eq_top` (Lemma 4.5),
  `span_affine_eq_polyGraphSubspace` (Lemma 4.6), `span_shiftedAffine_eq_polyGraphSubspace` (4.7).
* `Cslib.Combinatorics.Design.explicitDesignMatrix_isWellBehaved`,
  `explicitDesignMatrix_col_injOn`, `shiftedAffineBasis_pairwiseDisjoint`: algebraic/combinatorial
  construction step for Theorem 4.1 (Part of #20319).
* `Cslib.Combinatorics.Design.exists_wellBehavedMatrix_quadratic`: `d = 2`, even-weight
  `Fin`-indexed algebraic construction step toward Lemma 3.16 (Part of #20319).

## References

* [B. Cavalar, T. B. Fabris, P. Mukhopadhyay, S. Srinivasan, A. Yehudayoff,
  *Derandomized Sunflowers and Radical Lower Bounds*, arXiv:2611.23109v1,
  Def. 3.6, Lem. 3.16, and Sec. 4][CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026].
* N. Nisan, *Pseudorandom bits for constant depth circuits*, Combinatorica 11(1) (1991), 63–70.
* [N. Nisan, A. Wigderson, *Hardness vs Randomness*][NisanWigderson1994].
-/

public section

namespace Cslib.Combinatorics.Design

open Finset Matrix
open scoped BigOperators

/-! ### Section 1: Well-Behaved Matrices (Definition 3.6) -/

/-- Support `{i | M i j ≠ 0}` of column `j` of a real matrix `M`. -/
noncomputable def colSupport {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : κ) : Finset ι :=
  letI := Classical.decEq ℝ
  Finset.univ.filter fun i => M i j ≠ 0

/-- Membership in `colSupport M j` is characterized by nonvanishing of `M i j`. -/
@[simp, scoped grind =]
theorem mem_colSupport {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : κ) (i : ι) :
    i ∈ colSupport M j ↔ M i j ≠ 0 := by
  classical
  simp only [colSupport, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The real vector subspace of `ι → ℝ` spanned by the columns of `M` indexed by `C`. -/
@[expose] def colSubspace {ι κ : Type*} (M : Matrix ι κ ℝ) (C : Finset κ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ (M.col '' (C : Set κ))

/-- Every column indexed by `j ∈ C` belongs to `colSubspace M C`. -/
theorem col_mem_colSubspace {ι κ : Type*} (M : Matrix ι κ ℝ) {C : Finset κ} {j : κ} (hj : j ∈ C) :
    M.col j ∈ colSubspace M C :=
  Submodule.subset_span ⟨j, hj, rfl⟩

open scoped Classical in
/-- A real matrix `M` is `(C, s, d)`-well-behaved (Definition 3.6 of `arXiv:2611.23109v1`, p. 20) if
it has full row rank `|ι|`, its `C`-indexed columns are `{0, 1}`-vectors of weight `s` whose
supports pairwise intersect in at most `d` entries, and `V = colSubspace M C` is nonzero with
expansion `#{j ∈ C | M.col j ∈ U} / |C| ≤ dim(U) / dim(V)` for every `U ≤ V`. -/
structure IsWellBehavedMatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ ℝ) (C : Finset κ) (s d : ℕ) : Prop where
  /-- `M` has full row rank `|ι|`. -/
  fullRowRank : M.rank = Fintype.card ι
  /-- Every column indexed by `C` has entries in `{0, 1}`. -/
  zero_or_one : ∀ j ∈ C, ∀ i, M i j = 0 ∨ M i j = 1
  /-- Every column indexed by `C` has support cardinality `s`. -/
  card_colSupport : ∀ j ∈ C, (colSupport M j).card = s
  /-- Any two distinct columns indexed by `C` share at most `d` support indices. -/
  card_inter_colSupport_le : ∀ j₁ ∈ C, ∀ j₂ ∈ C, j₁ ≠ j₂ →
    (colSupport M j₁ ∩ colSupport M j₂).card ≤ d
  /-- The column subspace `V = colSubspace M C` is nonzero. -/
  colSubspace_ne_bot : colSubspace M C ≠ ⊥
  /-- Linear-algebraic expansion inside `V = colSubspace M C`. -/
  expansion : ∀ U : Submodule ℝ (ι → ℝ), U ≤ colSubspace M C →
    ((C.filter fun j => M.col j ∈ U).card : ℝ) / (C.card : ℝ) ≤
      (Module.finrank ℝ U : ℝ) / (Module.finrank ℝ (colSubspace M C) : ℝ)

section WellBehaved

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {M : Matrix ι κ ℝ} {C : Finset κ} {s d : ℕ}

/-- The column subspace `colSubspace M C` of a well-behaved matrix has positive dimension. -/
theorem IsWellBehavedMatrix.finrank_colSubspace_pos (hM : IsWellBehavedMatrix M C s d) :
    0 < Module.finrank ℝ (colSubspace M C) := by
  have : Nontrivial (colSubspace M C) := Submodule.nontrivial_iff_ne_bot.mpr hM.colSubspace_ne_bot
  exact Module.finrank_pos

scoped grind_pattern IsWellBehavedMatrix.finrank_colSubspace_pos => IsWellBehavedMatrix M C s d

/-- The design column set `C` of a well-behaved matrix is nonempty. -/
theorem IsWellBehavedMatrix.nonempty (hM : IsWellBehavedMatrix M C s d) : C.Nonempty := by
  by_contra h
  exact hM.colSubspace_ne_bot (by
    simp only [colSubspace, Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty,
      Set.image_empty, Submodule.span_empty])

/-- The design column set `C` of a well-behaved matrix has positive cardinality. -/
theorem IsWellBehavedMatrix.card_pos (hM : IsWellBehavedMatrix M C s d) : 0 < C.card :=
  hM.nonempty.card_pos

scoped grind_pattern IsWellBehavedMatrix.card_pos => IsWellBehavedMatrix M C s d

/-- The supports of the `C`-indexed columns of a well-behaved matrix form a `Cslib.IsDesign`. -/
theorem IsWellBehavedMatrix.isDesign_colSupport (hM : IsWellBehavedMatrix M C s d) :
    Cslib.IsDesign (fun j : C => colSupport M j.val) s d :=
  ⟨fun j => hM.card_colSupport j.val j.property, fun j₁ j₂ hne =>
    hM.card_inter_colSupport_le j₁.val j₁.property j₂.val j₂.property (hne ∘ Subtype.ext)⟩

/-- When `d < s`, the `C`-indexed columns of a `(C, s, d)`-well-behaved matrix are pairwise
distinct, since distinct columns have support cardinality `s` and pairwise intersection `≤ d`. -/
theorem IsWellBehavedMatrix.col_injOn (hM : IsWellBehavedMatrix M C s d) (hds : d < s) :
    Set.InjOn M.col (C : Set κ) := fun j₁ hj₁ j₂ hj₂ hcol => by
  by_contra hne
  have hsupp : colSupport M j₁ = colSupport M j₂ :=
    Finset.ext fun i => by simp only [mem_colSupport, ← Matrix.col_apply, hcol]
  have hle := hM.card_inter_colSupport_le j₁ hj₁ j₂ hj₂ hne
  rw [hsupp, Finset.inter_self, hM.card_colSupport j₂ hj₂] at hle
  omega

/-- Decidability-agnostic form of the linear-algebraic expansion inequality. -/
theorem IsWellBehavedMatrix.expansion_le (hM : IsWellBehavedMatrix M C s d)
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≤ colSubspace M C) [DecidablePred fun j => M.col j ∈ U] :
    ((C.filter fun j => M.col j ∈ U).card : ℝ) / (C.card : ℝ) ≤
      (Module.finrank ℝ U : ℝ) / (Module.finrank ℝ (colSubspace M C) : ℝ) := by
  convert hM.expansion U hU using 3
  exact congrArg Finset.card (Finset.ext fun _ => by simp only [Finset.mem_filter])

/-- Cleared-denominator natural-number form of the linear-algebraic expansion inequality. -/
theorem IsWellBehavedMatrix.card_filter_mem_mul_le (hM : IsWellBehavedMatrix M C s d)
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≤ colSubspace M C) [DecidablePred fun j => M.col j ∈ U] :
    (C.filter fun j => M.col j ∈ U).card * Module.finrank ℝ (colSubspace M C) ≤
      C.card * Module.finrank ℝ U := by
  have hC : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hM.card_pos
  have hV : (0 : ℝ) < (Module.finrank ℝ (colSubspace M C) : ℝ) := by
    exact_mod_cast hM.finrank_colSubspace_pos
  have hdiv := hM.expansion_le U hU
  rw [div_le_div_iff₀ hC hV, mul_comm (Module.finrank ℝ U : ℝ)] at hdiv
  exact_mod_cast hdiv

/-- Transport of `IsWellBehavedMatrix` along row and column reindexing equivalences. -/
theorem IsWellBehavedMatrix.reindex {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [DecidableEq ι']
    (hM : IsWellBehavedMatrix M C s d) (e₁ : ι ≃ ι') (e₂ : κ ≃ κ') :
    IsWellBehavedMatrix (M.reindex e₁ e₂) (C.map e₂.toEmbedding) s d := by
  classical
  let φ : (ι → ℝ) ≃ₗ[ℝ] (ι' → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ e₁.symm
  have hcol : ∀ j : κ, (M.reindex e₁ e₂).col (e₂ j) = φ (M.col j) := fun j => funext fun _ => by
    simp only [Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply, e₂.symm_apply_apply,
      φ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have hsupp : ∀ j : κ, colSupport (M.reindex e₁ e₂) (e₂ j) =
      (colSupport M j).map e₁.toEmbedding := fun j => by
    ext i'
    simp only [mem_colSupport, Matrix.reindex_apply, Matrix.submatrix_apply, e₂.symm_apply_apply,
      Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun h => ⟨e₁.symm i', h, e₁.apply_symm_apply i'⟩,
      fun ⟨_, h, h'⟩ => by simpa only [← h', e₁.symm_apply_apply] using h⟩
  have hVeq : colSubspace (M.reindex e₁ e₂) (C.map e₂.toEmbedding) =
      (colSubspace M C).map φ.toLinearMap := by
    rw [colSubspace, colSubspace, Submodule.map_span]
    refine congrArg (Submodule.span ℝ) (Set.ext fun v => ?_)
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.toEmbedding_apply,
      LinearEquiv.coe_toLinearMap, exists_exists_and_eq_and]
    exact ⟨fun ⟨j, hj, h⟩ => ⟨j, hj, h ▸ (hcol j).symm⟩, fun ⟨j, hj, h⟩ => ⟨j, hj, h ▸ hcol j⟩⟩
  refine
    { fullRowRank := by rw [Matrix.rank_reindex, hM.fullRowRank, Fintype.card_congr e₁]
      zero_or_one := fun j' hj' i' => by
        rcases Finset.mem_map.mp hj' with ⟨j, hj, rfl⟩
        simpa only [Equiv.toEmbedding_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          e₂.symm_apply_apply] using hM.zero_or_one j hj (e₁.symm i')
      card_colSupport := fun j' hj' => by
        rcases Finset.mem_map.mp hj' with ⟨j, hj, rfl⟩
        rw [Equiv.toEmbedding_apply, hsupp, Finset.card_map, hM.card_colSupport j hj]
      card_inter_colSupport_le := fun j₁' hj₁' j₂' hj₂' hne => by
        rcases Finset.mem_map.mp hj₁' with ⟨j₁, hj₁, rfl⟩
        rcases Finset.mem_map.mp hj₂' with ⟨j₂, hj₂, rfl⟩
        rw [Equiv.toEmbedding_apply, Equiv.toEmbedding_apply, hsupp, hsupp, ← Finset.map_inter,
          Finset.card_map]
        exact hM.card_inter_colSupport_le j₁ hj₁ j₂ hj₂ (fun h => hne (congrArg e₂.toEmbedding h))
      colSubspace_ne_bot := fun hbot => hM.colSubspace_ne_bot (eq_bot_iff.mpr fun v hv =>
        φ.map_eq_zero_iff.mp ((Submodule.mem_bot ℝ).mp (hbot ▸ hVeq ▸ ⟨v, hv, rfl⟩)))
      expansion := fun U hU => by
        let U₀ := U.comap φ.toLinearMap
        have hU₀ : U₀ ≤ colSubspace M C := fun v hv => by
          rcases hVeq ▸ hU hv with ⟨_, hw, hweq⟩
          exact (φ.injective hweq) ▸ hw
        have hcard : ((C.map e₂.toEmbedding).filter fun j' =>
            (M.reindex e₁ e₂).col j' ∈ U).card = (C.filter fun j => M.col j ∈ U₀).card := by
          rw [Finset.filter_map, Finset.card_map]
          exact congrArg Finset.card (Finset.filter_congr fun j _ => by
            simp only [Function.comp_apply, Equiv.toEmbedding_apply, hcol, U₀,
              Submodule.mem_comap, LinearEquiv.coe_toLinearMap])
        have hfin : Module.finrank ℝ U₀ = Module.finrank ℝ U := by
          rw [show U₀ = U.map φ.symm.toLinearMap from Submodule.comap_equiv_eq_map_symm φ U,
            LinearEquiv.finrank_map_eq]
        rw [hcard, Finset.card_map, hVeq, LinearEquiv.finrank_map_eq, ← hfin]
        exact hM.expansion_le U₀ hU₀ }

end WellBehaved

/-! ### Section 2: General Linear-Algebraic Expansion for Families of Bases (Lemma 4.8) -/

section BasisExpansion

variable {K V ι β : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype β]

/-- Any finite basis `B` of a `K`-vector space `V` has at most `dim(U)` elements in `U ≤ V`. -/
theorem card_filter_basis_mem_le (B : Module.Basis β K V) (U : Submodule K V)
    [DecidablePred (· ∈ U)] :
    (Finset.univ.filter fun i : β => B i ∈ U).card ≤ Module.finrank K U := by
  have : Module.Finite K V := Module.Finite.of_basis B
  let S : Finset β := Finset.univ.filter fun i : β => B i ∈ U
  have hli : LinearIndependent K fun i : S =>
      (⟨B i.val, (Finset.mem_filter.mp i.property).2⟩ : U) :=
    LinearIndependent.of_comp U.subtype
      (B.linearIndependent.comp (fun i : S => i.val) Subtype.val_injective)
  simpa only [Fintype.card_coe] using hli.fintype_card_le_finrank

/-- Indexed-family form of Lemma 4.8 (`arXiv:2611.23109v1`, p. 28): for any finite nonempty family
`b : ι → Module.Basis β K V` of finite bases of a nonzero space `V`, the fraction of
basis elements falling in `U ≤ V` is at most `dim(U) / dim(V)`. -/
theorem linear_algebraic_expansion_family_of_bases [Fintype ι] [Nonempty ι]
    (hV : 0 < Module.finrank K V) (b : ι → Module.Basis β K V) (U : Submodule K V)
    [DecidablePred (· ∈ U)] :
    ((Finset.univ.filter fun p : ι × β => b p.1 p.2 ∈ U).card : ℝ) /
        (Fintype.card (ι × β) : ℝ) ≤
      (Module.finrank K U : ℝ) / (Module.finrank K V : ℝ) := by
  have hβ : Fintype.card β = Module.finrank K V :=
    (Module.finrank_eq_card_basis (b (Classical.arbitrary ι))).symm
  have hcount : (Finset.univ.filter fun p : ι × β => b p.1 p.2 ∈ U).card ≤
      Fintype.card ι * Module.finrank K U := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    exact (Finset.sum_le_card_nsmul _ _ _ fun α _ => card_filter_basis_mem_le (b α) U).trans_eq
      (by rw [Finset.card_univ, smul_eq_mul])
  have hι : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hVr : (0 : ℝ) < (Module.finrank K V : ℝ) := Nat.cast_pos.mpr hV
  rw [show (Fintype.card (ι × β) : ℝ) = (Fintype.card ι : ℝ) * (Module.finrank K V : ℝ) by
      rw [Fintype.card_prod, hβ, Nat.cast_mul], div_le_div_iff₀ (mul_pos hι hVr) hVr]
  nlinarith [show ((Finset.univ.filter fun p : ι × β => b p.1 p.2 ∈ U).card : ℝ) ≤
      (Fintype.card ι : ℝ) * (Module.finrank K U : ℝ) by exact_mod_cast hcount]

/-- Disjoint-union set form of Lemma 4.8 (`arXiv:2611.23109v1`, p. 28): if `C'` is the disjoint
union over a nonempty `S : Finset ι` of the basis sets `Finset.univ.image (b α)` in `V`, then
`#C' = #S * dim(V)` and `#(C'.filter (· ∈ U)) / #C' ≤ dim(U) / dim(V)` for every `U ≤ V`. -/
theorem linear_algebraic_expansion_biUnion_bases [DecidableEq V]
    (hV : 0 < Module.finrank K V) (S : Finset ι) (hS : S.Nonempty) (b : ι → Module.Basis β K V)
    (hdisj : Set.PairwiseDisjoint (S : Set ι) fun α => Finset.univ.image (b α))
    (U : Submodule K V) [DecidablePred (· ∈ U)] :
    let C' : Finset V := S.biUnion fun α => Finset.univ.image (b α)
    C'.card = S.card * Module.finrank K V ∧
    ((C'.filter (· ∈ U)).card : ℝ) / (C'.card : ℝ) ≤
      (Module.finrank K U : ℝ) / (Module.finrank K V : ℝ) := by
  intro C'
  have hcard : C'.card = S.card * Module.finrank K V := by
    rw [Finset.card_biUnion hdisj,
      Finset.sum_congr rfl (g := fun _ => Module.finrank K V) fun α _ => by
        rw [Finset.card_image_of_injective _ (b α).injective, Finset.card_univ,
          Module.finrank_eq_card_basis (b α)],
      Finset.sum_const, smul_eq_mul]
  refine ⟨hcard, ?_⟩
  have hfilt : (C'.filter (· ∈ U)).card ≤ S.card * Module.finrank K U := by
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · exact (Finset.sum_le_card_nsmul _ _ _ fun α _ => by
        rw [Finset.filter_image, Finset.card_image_of_injective _ (b α).injective]
        exact card_filter_basis_mem_le (b α) U).trans_eq (smul_eq_mul _ _)
    · exact fun _ hα₁ _ hα₂ hne =>
        (hdisj hα₁ hα₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hSr : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hVr : (0 : ℝ) < (Module.finrank K V : ℝ) := Nat.cast_pos.mpr hV
  rw [hcard, Nat.cast_mul, div_le_div_iff₀ (mul_pos hSr hVr) hVr]
  nlinarith [show ((C'.filter (· ∈ U)).card : ℝ) ≤ (S.card : ℝ) * (Module.finrank K U : ℝ) by
    exact_mod_cast hfilt]

end BasisExpansion

/-! ### Section 3: Polynomial-Graph Matrices, Subspace `V`, and Lemmas 4.3–4.7 -/

section PolyGraph

variable {q s : ℕ}

/-- The `{0, 1}` matrix `M_f ∈ ℝ^{q × s}` representing the graph of `f : Fin s → ZMod q`
(Section 4 of `arXiv:2611.23109v1`, p. 25): `(polyGraphMatrix f) a b = 1` iff `f b = a`. -/
def polyGraphMatrix (f : Fin s → ZMod q) : Matrix (ZMod q) (Fin s) ℝ :=
  Matrix.of fun a b => if f b = a then 1 else 0

/-- Entry formula for `polyGraphMatrix`. -/
@[simp, scoped grind =]
theorem polyGraphMatrix_apply (f : Fin s → ZMod q) (a : ZMod q) (b : Fin s) :
    polyGraphMatrix f a b = if f b = a then 1 else 0 := by rfl

private theorem sum_polyGraphMatrix_col [NeZero q] (f : Fin s → ZMod q) (b : Fin s) :
    ∑ a : ZMod q, polyGraphMatrix f a b = 1 := by
  simp only [polyGraphMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The `{0, 1}` matrix `C_{b₀} ∈ ℝ^{q × s}` whose `b₀`-th column is all-ones and whose other
columns are zero (Definition 4.2 of `arXiv:2611.23109v1`, p. 24). -/
def colOnesMatrix (q : ℕ) {s : ℕ} (b₀ : Fin s) : Matrix (ZMod q) (Fin s) ℝ :=
  Matrix.of fun _ b => if b = b₀ then 1 else 0

/-- Entry formula for `colOnesMatrix`. -/
@[simp, scoped grind =]
theorem colOnesMatrix_apply (q : ℕ) {s : ℕ} (b₀ : Fin s) (a : ZMod q) (b : Fin s) :
    colOnesMatrix q b₀ a b = if b = b₀ then 1 else 0 := by rfl

private theorem sum_colOnesMatrix_col (q : ℕ) [NeZero q] {s : ℕ} (b₀ b : Fin s) :
    ∑ a : ZMod q, colOnesMatrix q b₀ a b = if b = b₀ then (q : ℝ) else 0 := by
  simp only [colOnesMatrix_apply, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  split_ifs <;> ring

/-- Computable graph support `{(f b, b) | b ∈ Fin s}` of `f : Fin s → ZMod q`. -/
def polyGraphSupport (f : Fin s → ZMod q) : Finset (ZMod q × Fin s) :=
  Finset.univ.map ⟨fun b => (f b, b), fun _ _ h => (Prod.ext_iff.mp h).2⟩

/-- Membership in `polyGraphSupport f`. -/
@[simp, scoped grind =]
theorem mem_polyGraphSupport (f : Fin s → ZMod q) (p : ZMod q × Fin s) :
    p ∈ polyGraphSupport f ↔ f p.2 = p.1 := by
  rw [polyGraphSupport, Finset.mem_map]
  exact ⟨fun ⟨_, _, h⟩ => (Prod.ext_iff.mp h).2 ▸ (Prod.ext_iff.mp h).1,
    fun h => ⟨p.2, Finset.mem_univ _, Prod.ext h rfl⟩⟩

/-- The graph support of any function `f : Fin s → ZMod q` has cardinality `s`. -/
@[simp, scoped grind =]
theorem card_polyGraphSupport (f : Fin s → ZMod q) : (polyGraphSupport f).card = s := by
  rw [polyGraphSupport, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Computable evaluation on `Fin s` of the degree-`≤ d` polynomial over `ZMod q` with
coefficients `c : Fin (d + 1) → ZMod q`. -/
@[expose] def polyEval {d : ℕ} (c : Fin (d + 1) → ZMod q) (b : Fin s) : ZMod q :=
  ∑ i : Fin (d + 1), c i * ((b : ℕ) : ZMod q) ^ (i : ℕ)

/-- **Lemma 4.3** (`arXiv:2611.23109v1`, p. 25): the graphs of two distinct degree-`≤ d` polynomials
over `ZMod q` (for prime `q` and `s ≤ q`) intersect in at most `d` points, via
`Cslib.isDesign_rsDesign`. -/
theorem card_inter_polyGraphSupport_polyEval_le {d : ℕ} [Fact q.Prime] (hsq : s ≤ q)
    {c₁ c₂ : Fin (d + 1) → ZMod q} (hne : c₁ ≠ c₂) :
    (polyGraphSupport (polyEval (q := q) (s := s) c₁) ∩
      polyGraphSupport (polyEval (q := q) (s := s) c₂)).card ≤ d := by
  have hswap : ∀ c : Fin (d + 1) → ZMod q,
      polyGraphSupport (polyEval (q := q) (s := s) c) =
        (Cslib.rsDesign q s (d + 1) c).map ⟨Prod.swap, Prod.swap_injective⟩ := fun c => by
    ext ⟨a, b⟩
    simp only [mem_polyGraphSupport, Finset.mem_map, Function.Embedding.coeFn_mk,
      Cslib.rsDesign, Finset.mem_univ, true_and, Prod.swap, Prod.mk.injEq, exists_exists_eq_and]
    exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨_, h1, h2⟩ => h2 ▸ h1⟩
  rw [hswap c₁, hswap c₂, ← Finset.map_inter, Finset.card_map]
  exact (Cslib.isDesign_rsDesign (k := d + 1) hsq).2 c₁ c₂ hne

/-- Over a prime field `ZMod q` with `d < s ≤ q`, degree-`≤ d` polynomials are uniquely determined
by their evaluations on `Fin s`. -/
theorem polyEval_injective {d : ℕ} [Fact q.Prime] (hds : d < s) (hsq : s ≤ q) :
    Function.Injective (polyEval (q := q) (s := s) (d := d)) := by
  intro c₁ c₂ heq
  by_contra hne
  have hle := card_inter_polyGraphSupport_polyEval_le (q := q) (s := s) (d := d) hsq hne
  rw [heq, Finset.inter_self, card_polyGraphSupport] at hle
  omega

/-- The subspace `W` of matrices in `ℝ^{q × s}` whose columns all have the same sum (Equation (10)
of `arXiv:2611.23109v1`, p. 25). -/
def equalColSumSubspace (q s : ℕ) [NeZero q] : Submodule ℝ (Matrix (ZMod q) (Fin s) ℝ) where
  carrier := {M | ∃ c : ℝ, ∀ b : Fin s, ∑ a : ZMod q, M a b = c}
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
    ⟨c₁ + c₂, fun b => by simp only [Matrix.add_apply, Finset.sum_add_distrib, h₁ b, h₂ b]⟩
  zero_mem' := ⟨0, fun _ => by simp only [Matrix.zero_apply, Finset.sum_const_zero]⟩
  smul_mem' := fun r _ ⟨c, h⟩ =>
    ⟨r * c, fun b => by simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, h b]⟩

/-- Membership characterization of `equalColSumSubspace`. -/
@[simp]
theorem mem_equalColSumSubspace [NeZero q] {M : Matrix (ZMod q) (Fin s) ℝ} :
    M ∈ equalColSumSubspace q s ↔ ∃ c : ℝ, ∀ b : Fin s, ∑ a : ZMod q, M a b = c := Iff.rfl

private theorem polyGraphMatrix_mem_equalColSumSubspace [NeZero q] (f : Fin s → ZMod q) :
    polyGraphMatrix f ∈ equalColSumSubspace q s :=
  ⟨1, fun b => sum_polyGraphMatrix_col f b⟩

/-- Subspace `V = span {M_f | f : Fin s → ZMod q}` (Section 4 of `arXiv:2611.23109v1`, p. 25). -/
@[expose] def polyGraphSubspace (q s : ℕ) : Submodule ℝ (Matrix (ZMod q) (Fin s) ℝ) :=
  Submodule.span ℝ (Set.range (polyGraphMatrix (q := q) (s := s)))

/-- **Equation (10) of Lemma 4.4** (`arXiv:2611.23109v1`, p. 25): `V = equalColSumSubspace q s`
for every nonzero modulus `q` and every `s`. -/
theorem polyGraphSubspace_eq_equalColSumSubspace [NeZero q] :
    polyGraphSubspace q s = equalColSumSubspace q s := by
  refine le_antisymm
    (Submodule.span_le.mpr fun _ ⟨f, h⟩ => h ▸ polyGraphMatrix_mem_equalColSumSubspace f) ?_
  intro M hM
  rcases mem_equalColSumSubspace.mp hM with ⟨c, hc⟩
  let z : Fin s → ZMod q := fun _ => 0
  let bump : ZMod q → Fin s → Fin s → ZMod q := fun a b y => if y = b then a else 0
  have hdecomp : M = c • polyGraphMatrix z +
      ∑ b : Fin s, ∑ a : ZMod q, M a b • (polyGraphMatrix (bump a b) - polyGraphMatrix z) := by
    ext x y
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      polyGraphMatrix_apply, z, bump]
    rw [Finset.sum_eq_single y (fun b _ hb => by
        simp only [hb.symm, ↓reduceIte, sub_self, mul_zero, Finset.sum_const_zero])
      (fun h => (h (Finset.mem_univ _)).elim)]
    by_cases hx : x = 0
    · subst hx
      simp only [↓reduceIte, mul_one, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, hc y]
      ring
    · simp only [Ne.symm hx, ↓reduceIte, mul_zero, zero_add, sub_zero, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ]
  rw [hdecomp]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, rfl⟩))
    (Submodule.sum_mem _ fun b _ => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.subset_span ⟨bump a b, rfl⟩)
        (Submodule.subset_span ⟨z, rfl⟩)))

/-- Affine function `b ↦ r * b + c` on `Fin s` over `ZMod q`. -/
def affineFun (r c : ZMod q) (b : Fin s) : ZMod q :=
  r * ((b : ℕ) : ZMod q) + c

/-- Evaluation formula for `affineFun`. -/
@[simp, scoped grind =]
theorem affineFun_apply (r c : ZMod q) (b : Fin s) :
    affineFun r c b = r * ((b : ℕ) : ZMod q) + c := by rfl

private def lineThrough (a : ZMod q) (b : Fin s) (r : ZMod q) (i : Fin s) : ZMod q :=
  (((i : ℕ) : ZMod q) - ((b : ℕ) : ZMod q)) * r + a

private theorem lineThrough_eq_affineFun (a : ZMod q) (b : Fin s) (r : ZMod q) :
    lineThrough a b r = affineFun r (a - r * ((b : ℕ) : ZMod q)) :=
  funext fun _ => by
    simp only [lineThrough, affineFun_apply]
    ring

/-- The set `A = {M_l | l affine}` of affine polynomial-graph matrices. -/
@[expose] def affineMatrixSet (q s : ℕ) : Set (Matrix (ZMod q) (Fin s) ℝ) :=
  {M | ∃ r c : ZMod q, M = polyGraphMatrix (affineFun r c)}

/-- The set `B = {C_b | b ∈ Fin s}` of column-ones matrices. -/
@[expose] def colOnesSet (q s : ℕ) : Set (Matrix (ZMod q) (Fin s) ℝ) :=
  Set.range (colOnesMatrix q (s := s))

/-- The shifted affine set `A_f = {M_{f + l} | l affine}` (Lemma 4.7 of `arXiv:2611.23109v1`). -/
@[expose] def shiftedAffineMatrixSet (q s : ℕ) (f : Fin s → ZMod q) :
    Set (Matrix (ZMod q) (Fin s) ℝ) :=
  {M | ∃ r c : ZMod q, M = polyGraphMatrix (f + affineFun r c)}

private theorem colOnesMatrix_add_sum_lineThrough [Fact q.Prime] (hsq : s ≤ q)
    (a : ZMod q) (b : Fin s) :
    colOnesMatrix q b + ∑ r : ZMod q, polyGraphMatrix (lineThrough a b r) =
      (q : ℝ) • Matrix.single a b (1 : ℝ) + ∑ b' : Fin s, colOnesMatrix q b' := by
  ext x y
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    colOnesMatrix_apply, polyGraphMatrix_apply, lineThrough, Matrix.single_apply,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hyb : y = b
  · subst hyb
    simp only [sub_self, zero_mul, zero_add, and_true, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    by_cases hax : a = x <;> simp only [hax, ↓reduceIte, mul_zero] <;> ring
  · let δ : ZMod q := ((y : ℕ) : ZMod q) - ((b : ℕ) : ZMod q)
    have hδ : δ ≠ 0 := sub_ne_zero.mpr fun h => by
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      rw [Nat.mod_eq_of_lt (y.isLt.trans_le hsq), Nat.mod_eq_of_lt (b.isLt.trans_le hsq)] at hmod
      exact hyb (Fin.ext hmod)
    simp only [hyb, show ¬(a = x ∧ b = y) from fun h => hyb h.2.symm, ↓reduceIte, zero_add,
      mul_zero]
    rw [Finset.sum_eq_single (δ⁻¹ * (x - a))]
    · exact ite_eq_left_iff.mpr fun h => (h (by
        rw [← mul_assoc, mul_inv_cancel₀ hδ, one_mul, sub_add_cancel])).elim
    · exact fun r _ hr => ite_eq_right_iff.mpr fun heq => (hr (by
        have h2 := congrArg (δ⁻¹ * ·) (eq_sub_of_add_eq heq)
        rwa [← mul_assoc, inv_mul_cancel₀ hδ, one_mul] at h2)).elim
    · exact fun hmem => (hmem (Finset.mem_univ _)).elim

/-- **Lemma 4.5** (`arXiv:2611.23109v1`, p. 26): `A ∪ B` spans `Matrix (ZMod q) (Fin s) ℝ`. -/
theorem span_affine_union_colOnes_eq_top [Fact q.Prime] (hsq : s ≤ q) :
    Submodule.span ℝ (affineMatrixSet q s ∪ colOnesSet q s) = ⊤ :=
  eq_top_iff.mpr fun M _ => by
    have hsingle : ∀ (a : ZMod q) (b : Fin s),
        Matrix.single a b (1 : ℝ) ∈ Submodule.span ℝ (affineMatrixSet q s ∪ colOnesSet q s) :=
      fun a b => by
        have hqM : (q : ℝ) • Matrix.single a b (1 : ℝ) ∈
            Submodule.span ℝ (affineMatrixSet q s ∪ colOnesSet q s) := by
          rw [eq_sub_of_add_eq (colOnesMatrix_add_sum_lineThrough hsq a b).symm]
          exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.subset_span (Or.inr ⟨b, rfl⟩))
            (Submodule.sum_mem _ fun r _ => Submodule.subset_span (Or.inl
              ⟨r, a - r * ((b : ℕ) : ZMod q), by rw [lineThrough_eq_affineFun]⟩)))
            (Submodule.sum_mem _ fun b' _ => Submodule.subset_span (Or.inr ⟨b', rfl⟩))
        have hsmul := Submodule.smul_mem _ (q : ℝ)⁻¹ hqM
        rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero),
          one_smul] at hsmul
    rw [Matrix.matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    rw [show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℝ) by
      ext x y
      simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> ring]
    exact Submodule.smul_mem _ _ (hsingle a b)

/-- **Lemma 4.6** (`arXiv:2611.23109v1`, pp. 26–27): the affine graphs `A` span `V`. -/
theorem span_affine_eq_polyGraphSubspace [Fact q.Prime] (hsq : s ≤ q) :
    Submodule.span ℝ (affineMatrixSet q s) = polyGraphSubspace q s := by
  rw [polyGraphSubspace_eq_equalColSumSubspace]
  have hle : Submodule.span ℝ (affineMatrixSet q s) ≤ equalColSumSubspace q s :=
    Submodule.span_le.mpr fun _ ⟨_, _, h⟩ => h ▸ polyGraphMatrix_mem_equalColSumSubspace _
  refine le_antisymm hle fun M hM => ?_
  have hmem : M ∈ Submodule.span ℝ (affineMatrixSet q s) ⊔ Submodule.span ℝ (colOnesSet q s) :=
    ((Submodule.span_union _ _).symm.trans (span_affine_union_colOnes_eq_top hsq)).symm ▸ trivial
  rcases Submodule.mem_sup.mp hmem with ⟨M_A, hM_A, M_B, hM_B, rfl⟩
  suffices M_B ∈ Submodule.span ℝ (affineMatrixSet q s) from Submodule.add_mem _ hM_A this
  have hM_B_eq : M_B ∈ equalColSumSubspace q s :=
    (show M_B = (M_A + M_B) - M_A by abel) ▸ Submodule.sub_mem _ hM (hle hM_A)
  rcases mem_equalColSumSubspace.mp hM_B_eq with ⟨c, hc⟩
  rw [colOnesSet, Submodule.mem_span_range_iff_exists_fun] at hM_B
  rcases hM_B with ⟨α, rfl⟩
  have hα : ∀ b : Fin s, α b = c / (q : ℝ) := fun b => by
    have hsum_col :
        ∑ a : ZMod q, (∑ b' : Fin s, α b' • colOnesMatrix q b') a b = α b * (q : ℝ) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.sum_eq_single b (fun b' _ hb' => by
          rw [← Finset.mul_sum, sum_colOnesMatrix_col,
            ite_eq_right_iff.mpr fun h => (hb' h.symm).elim, mul_zero])
        (fun h => (h (Finset.mem_univ _)).elim), ← Finset.mul_sum, sum_colOnesMatrix_col,
        ite_eq_left_iff.mpr fun h => (h rfl).elim]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
      (hsum_col.symm.trans (hc b))
  rw [show ∑ b : Fin s, α b • colOnesMatrix q b =
      (c / (q : ℝ)) • ∑ a : ZMod q, polyGraphMatrix (affineFun (q := q) (s := s) 0 a) by
    rw [← show ∑ b : Fin s, colOnesMatrix q b =
        ∑ a : ZMod q, polyGraphMatrix (affineFun (q := q) (s := s) 0 a) from Matrix.ext fun _ _ =>
      by simp only [Matrix.sum_apply, colOnesMatrix_apply, polyGraphMatrix_apply, affineFun_apply,
        zero_mul, zero_add, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte],
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => congrArg (· • _) (hα b)]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨0, a, rfl⟩)

/-- Dimension of `equalColSumSubspace q s` is `(q - 1) * s + 1` for every `[NeZero q]` and
`1 ≤ s`. -/
theorem finrank_equalColSumSubspace [NeZero q] (hs : 1 ≤ s) :
    Module.finrank ℝ (equalColSumSubspace q s) = (q - 1) * s + 1 := by
  let colSumLin : Matrix (ZMod q) (Fin s) ℝ →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun M b => ∑ a : ZMod q, M a b
      map_add' := fun _ _ => funext fun _ => by
        simp only [Matrix.add_apply, Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum] }
  have hker_dim : Module.finrank ℝ (LinearMap.ker colSumLin) = (q - 1) * s := by
    have hrn := LinearMap.finrank_range_add_finrank_ker colSumLin
    have hsurj : Function.Surjective colSumLin := fun y =>
      ⟨Matrix.of fun a b => if a = 0 then y b else 0, funext fun b => by
        simp only [colSumLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]⟩
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_matrix, Fintype.card_fin, ZMod.card, Module.finrank_self, mul_one] at hrn
    zify [NeZero.one_le (n := q)] at hrn ⊢
    linarith
  let ψ := colSumLin.domRestrict (equalColSumSubspace q s)
  have hker_ψ : Module.finrank ℝ (LinearMap.ker ψ) = Module.finrank ℝ (LinearMap.ker colSumLin) :=
    ({ toFun := fun x => ⟨x.val.val, x.property⟩
       invFun := fun y => ⟨⟨y.val, ⟨0, fun b => congrFun y.property b⟩⟩, y.property⟩
       left_inv := fun _ => rfl, right_inv := fun _ => rfl,
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      LinearMap.ker ψ ≃ₗ[ℝ] LinearMap.ker colSumLin).finrank_eq
  have hrange_ψ :
      LinearMap.range ψ = Submodule.span ℝ ({fun _ : Fin s => (1 : ℝ)} : Set (Fin s → ℝ)) := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨⟨_, c, hM⟩, h⟩ => ⟨c, h ▸ funext fun b => by
        simp only [ψ, LinearMap.domRestrict_apply, colSumLin, LinearMap.coe_mk, AddHom.coe_mk,
          Pi.smul_apply, smul_eq_mul, mul_one, hM b]⟩, ?_⟩
    rintro ⟨c, rfl⟩
    exact ⟨⟨Matrix.of fun a _ => if a = 0 then c else 0, ⟨c, fun _ => by
        simp only [Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩,
      funext fun _ => by
        simp only [ψ, LinearMap.domRestrict_apply, colSumLin, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
          smul_eq_mul, mul_one]⟩
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrange_ψ, finrank_span_singleton fun h => one_ne_zero (congrFun h ⟨0, hs⟩),
    hker_ψ, hker_dim] at hrn_ψ
  omega

/-- **Lemma 4.4** (`arXiv:2611.23109v1`, p. 25): `dim(V) = (q - 1) * s + 1` for every
`[NeZero q]` and `1 ≤ s`. -/
theorem finrank_polyGraphSubspace [NeZero q] (hs : 1 ≤ s) :
    Module.finrank ℝ (polyGraphSubspace q s) = (q - 1) * s + 1 :=
  (polyGraphSubspace_eq_equalColSumSubspace (q := q) (s := s)).symm ▸ finrank_equalColSumSubspace hs

/-- Cyclic column-shift linear automorphism `π_f` on `Matrix (ZMod q) (Fin s) ℝ` (Lemma 4.7 of
`arXiv:2611.23109v1`, p. 27): `(colShiftLinearEquiv f M) a b = M (a - f b) b`. -/
def colShiftLinearEquiv (f : Fin s → ZMod q) :
    Matrix (ZMod q) (Fin s) ℝ ≃ₗ[ℝ] Matrix (ZMod q) (Fin s) ℝ where
  toFun M := Matrix.of fun a b => M (a - f b) b
  invFun M := Matrix.of fun a b => M (a + f b) b
  left_inv M := Matrix.ext fun _ _ => by simp only [Matrix.of_apply, add_sub_cancel_right]
  right_inv M := Matrix.ext fun _ _ => by simp only [Matrix.of_apply, sub_add_cancel]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Entry formula for `colShiftLinearEquiv`. -/
@[simp, scoped grind =]
theorem colShiftLinearEquiv_apply (f : Fin s → ZMod q)
    (M : Matrix (ZMod q) (Fin s) ℝ) (a : ZMod q) (b : Fin s) :
    colShiftLinearEquiv f M a b = M (a - f b) b := by rfl

/-- `π_f` sends `polyGraphMatrix g` to `polyGraphMatrix (f + g)`. -/
@[simp, scoped grind =]
theorem colShiftLinearEquiv_polyGraphMatrix (f g : Fin s → ZMod q) :
    colShiftLinearEquiv f (polyGraphMatrix g) = polyGraphMatrix (f + g) := by
  ext a b
  simp only [colShiftLinearEquiv_apply, polyGraphMatrix_apply, Pi.add_apply]
  congr 1
  exact propext ⟨fun h => eq_add_of_sub_eq' h.symm |>.symm, fun h => eq_sub_of_add_eq' h⟩

/-- Cyclic column shifts preserve membership in `polyGraphSubspace q s`. -/
theorem colShiftLinearEquiv_mem_polyGraphSubspace (f : Fin s → ZMod q)
    {M : Matrix (ZMod q) (Fin s) ℝ} (hM : M ∈ polyGraphSubspace q s) :
    colShiftLinearEquiv f M ∈ polyGraphSubspace q s := by
  refine Submodule.span_induction (fun _ ⟨g, hg⟩ => ?_) ?_ ?_ ?_ hM
  · rw [← hg, colShiftLinearEquiv_polyGraphMatrix]
    exact Submodule.subset_span ⟨f + g, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro _ _ _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c _ _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

/-- Cyclic column shifts restrict to a linear automorphism `V ≃ₗ[ℝ] V`. -/
def colShiftSubspaceEquiv (f : Fin s → ZMod q) :
    polyGraphSubspace q s ≃ₗ[ℝ] polyGraphSubspace q s where
  toFun v :=
    ⟨colShiftLinearEquiv f v.val, colShiftLinearEquiv_mem_polyGraphSubspace f v.property⟩
  invFun v :=
    ⟨colShiftLinearEquiv (-f) v.val, colShiftLinearEquiv_mem_polyGraphSubspace (-f) v.property⟩
  left_inv v := Subtype.ext (Matrix.ext fun _ _ => by
    simp only [colShiftLinearEquiv_apply, Pi.neg_apply, sub_neg_eq_add, add_sub_cancel_right])
  right_inv v := Subtype.ext (Matrix.ext fun _ _ => by
    simp only [colShiftLinearEquiv_apply, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercion of `colShiftSubspaceEquiv` agrees with `colShiftLinearEquiv`. -/
@[simp, scoped grind =]
theorem coe_colShiftSubspaceEquiv (f : Fin s → ZMod q) (v : polyGraphSubspace q s) :
    ((colShiftSubspaceEquiv f v : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      colShiftLinearEquiv f v.val := by rfl

/-- **Lemma 4.7** (`arXiv:2611.23109v1`, p. 27): for every function `f : Fin s → ZMod q`, the
shifted affine set `A_f = {M_{f + l} | l affine}` spans `V = polyGraphSubspace q s`. -/
theorem span_shiftedAffine_eq_polyGraphSubspace [Fact q.Prime] (hsq : s ≤ q)
    (f : Fin s → ZMod q) :
    Submodule.span ℝ (shiftedAffineMatrixSet q s f) = polyGraphSubspace q s := by
  have himg : shiftedAffineMatrixSet q s f =
      (colShiftLinearEquiv f).toLinearMap '' affineMatrixSet q s := by
    ext M
    simp only [shiftedAffineMatrixSet, affineMatrixSet, Set.mem_ofPred_eq, Set.mem_image,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨r, c, h⟩ => ⟨_, ⟨r, c, rfl⟩, h ▸ colShiftLinearEquiv_polyGraphMatrix f _⟩,
      fun ⟨_, ⟨r, c, h₁⟩, h₂⟩ => ⟨r, c, h₂ ▸ h₁ ▸ colShiftLinearEquiv_polyGraphMatrix f _⟩⟩
  rw [himg, ← Submodule.map_span, span_affine_eq_polyGraphSubspace hsq]
  ext M
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  exact ⟨fun ⟨_, hN, h⟩ => h ▸ colShiftLinearEquiv_mem_polyGraphSubspace f hN,
    fun hM => ⟨colShiftLinearEquiv (-f) M, colShiftLinearEquiv_mem_polyGraphSubspace (-f) hM,
      Matrix.ext fun _ _ => by
        simp only [colShiftLinearEquiv_apply, Pi.neg_apply, sub_neg_eq_add, sub_add_cancel]⟩⟩

end PolyGraph

/-! ### Section 4: Explicit Computable Basis `B₀ ⊆ A` and Shifted Bases `B_α` -/

section ExplicitBasis

variable {q s : ℕ}

/-- Explicit slope `r ∈ Fin s` for the `i`-th element of the computable basis `B₀ ⊆ A`. -/
@[expose] def baseAffineSlope (q s : ℕ) (hs : 1 ≤ s) (i : Fin ((q - 1) * s + 1)) : Fin s :=
  if _ : i.val = 0 then ⟨0, hs⟩
  else ⟨(i.val - 1) / (q - 1), Nat.div_lt_of_lt_mul (by omega)⟩

/-- Explicit intercept `c ∈ ZMod q` for the `i`-th element of the computable basis `B₀ ⊆ A`. -/
@[expose] def baseAffineIntercept (q s : ℕ) (i : Fin ((q - 1) * s + 1)) : ZMod q :=
  if i.val = 0 then 0 else (((i.val - 1) % (q - 1) + 1 : ℕ) : ZMod q)

/-- Explicit affine function `l_i(b) = r_i * b + c_i` indexing the computable basis `B₀ ⊆ A`. -/
@[expose] def baseAffineFun (q s : ℕ) (hs : 1 ≤ s) (i : Fin ((q - 1) * s + 1)) : Fin s → ZMod q :=
  affineFun ((baseAffineSlope q s hs i : ℕ) : ZMod q) (baseAffineIntercept q s i)

/-- Explicit `{0, 1}` matrix `M_{l_i}` of the computable basis `B₀ ⊆ A` of `V`. -/
@[expose] def baseAffineMatrix (q s : ℕ) (hs : 1 ≤ s) (i : Fin ((q - 1) * s + 1)) :
    Matrix (ZMod q) (Fin s) ℝ :=
  polyGraphMatrix (baseAffineFun q s hs i)

private theorem baseAffineIntercept_ne_zero [Fact q.Prime] {i : Fin ((q - 1) * s + 1)}
    (hi : i.val ≠ 0) : baseAffineIntercept q s i ≠ 0 := by
  rw [baseAffineIntercept, ite_eq_right_iff.mpr fun h => (hi h).elim]
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hmod : (i.val - 1) % (q - 1) < q - 1 := Nat.mod_lt _ (by omega)
  exact fun hzero => by
    have := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    omega

private def baseAffineIndex [Fact q.Prime]
    (p : {p : Fin s × ZMod q // p.1.val = 0 ∨ p.2 ≠ 0}) : Fin ((q - 1) * s + 1) :=
  if _ : p.val.2 = 0 then ⟨0, Nat.succ_pos _⟩
  else
    ⟨p.val.1.val * (q - 1) + (p.val.2.val - 1) + 1, by
      have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
      have hlt := p.val.2.val_lt
      have hmul : (p.val.1.val + 1) * (q - 1) ≤ (q - 1) * s :=
        Nat.mul_comm (q - 1) s ▸ Nat.mul_le_mul_right _ p.val.1.isLt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega⟩

private theorem baseAffineEquiv_left_inv [Fact q.Prime] (hs : 1 ≤ s) (i : Fin ((q - 1) * s + 1)) :
    baseAffineIndex ⟨(baseAffineSlope q s hs i, baseAffineIntercept q s i),
      if hi : i.val = 0 then Or.inl (by simp only [baseAffineSlope, hi, ↓reduceDIte])
      else Or.inr (baseAffineIntercept_ne_zero hi)⟩ = i := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  dsimp only [baseAffineIndex]
  by_cases hi : i.val = 0
  · simp only [baseAffineIntercept, hi, ↓reduceIte, ↓reduceDIte]
    exact Fin.ext hi.symm
  · have hmod := Nat.mod_lt (i.val - 1) (show 0 < q - 1 by omega)
    have hcv : (baseAffineIntercept q s i).val = (i.val - 1) % (q - 1) + 1 := by
      simp only [baseAffineIntercept, hi, ↓reduceIte]
      exact ZMod.val_natCast_of_lt (by omega)
    simp only [baseAffineIntercept_ne_zero hi, ↓reduceDIte]
    apply Fin.ext
    simp only [baseAffineSlope, hi, ↓reduceDIte, hcv, Nat.add_sub_cancel]
    have hdm := Nat.div_add_mod (i.val - 1) (q - 1)
    rw [Nat.mul_comm] at hdm
    omega

private theorem baseAffineEquiv_right_inv [Fact q.Prime] (hs : 1 ≤ s)
    (p : {p : Fin s × ZMod q // p.1.val = 0 ∨ p.2 ≠ 0}) :
    (baseAffineSlope q s hs (baseAffineIndex p), baseAffineIntercept q s (baseAffineIndex p)) =
      p.val := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  dsimp only [baseAffineIndex]
  by_cases hc : p.val.2 = 0
  · simp only [hc, ↓reduceDIte, baseAffineSlope, baseAffineIntercept, ↓reduceIte]
    exact Prod.ext (Fin.ext (p.property.resolve_right (not_not.mpr hc)).symm) hc.symm
  · have hcv : 1 ≤ p.val.2.val := Nat.pos_of_ne_zero fun h => hc ((ZMod.val_eq_zero p.val.2).mp h)
    have hlt := p.val.2.val_lt
    have hcm1 : p.val.2.val - 1 < q - 1 := by omega
    simp only [hc, ↓reduceDIte]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [baseAffineSlope, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rw [Nat.mul_comm p.val.1.val (q - 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hcm1,
        Nat.add_zero]
    · simp only [baseAffineIntercept, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hcm1]
      rw [show p.val.2.val - 1 + 1 = p.val.2.val by omega, ZMod.natCast_zmod_val]

private def baseAffineEquiv [Fact q.Prime] (hs : 1 ≤ s) :
    Fin ((q - 1) * s + 1) ≃ {p : Fin s × ZMod q // p.1.val = 0 ∨ p.2 ≠ 0} where
  toFun i := ⟨(baseAffineSlope q s hs i, baseAffineIntercept q s i),
    if hi : i.val = 0 then Or.inl (by simp only [baseAffineSlope, hi, ↓reduceDIte])
    else Or.inr (baseAffineIntercept_ne_zero hi)⟩
  invFun := baseAffineIndex
  left_inv := baseAffineEquiv_left_inv hs
  right_inv p := Subtype.ext (baseAffineEquiv_right_inv hs p)

private theorem baseAffineParams_injective [Fact q.Prime] (hs : 1 ≤ s) :
    Function.Injective fun i : Fin ((q - 1) * s + 1) =>
      (baseAffineSlope q s hs i, baseAffineIntercept q s i) := fun _ _ h =>
  (baseAffineEquiv hs).injective (Subtype.ext h)

/-- The `(q - 1) * s + 1` explicit affine matrices `baseAffineMatrix q s hs` are linearly
independent over `ℝ` for every prime `q` and `1 ≤ s ≤ q`. -/
theorem linearIndependent_baseAffineMatrix [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) :
    LinearIndependent ℝ (baseAffineMatrix q s hs) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hq_pos : 0 < q := (Fact.out : q.Prime).pos
  let e := baseAffineEquiv (q := q) (s := s) hs
  let α : Fin s → ZMod q → ℂ := fun r c =>
    if h : r.val = 0 ∨ c ≠ 0 then (w (e.symm ⟨(r, c), h⟩) : ℂ) else 0
  have hw_eq_α : ∀ i, (w i : ℂ) = α (baseAffineSlope q s hs i) (baseAffineIntercept q s i) :=
    fun i => by
      have hprop : (baseAffineSlope q s hs i).val = 0 ∨ baseAffineIntercept q s i ≠ 0 :=
        (e i).property
      simp only [α, hprop, ↓reduceDIte]
      exact congrArg (fun k => (w k : ℂ)) (e.symm_apply_apply i).symm
  have hzero : ∀ r : Fin s, r.val ≠ 0 → α r 0 = 0 := fun r hr =>
    dite_eq_right_iff.mpr fun h => h.elim (fun h1 => (hr h1).elim) (· rfl |>.elim)
  have hrel : ∀ (a : ZMod q) (b : Fin s),
      ∑ r : Fin s, α r (a - ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)) = 0 := fun a b => by
    let P : Fin s × ZMod q → Prop := fun p => p.1.val = 0 ∨ p.2 ≠ 0
    let g : Fin s × ZMod q → ℂ := fun p =>
      α p.1 p.2 * (if affineFun ((p.1 : ℕ) : ZMod q) p.2 b = a then 1 else 0)
    have h1 : ∑ r : Fin s, α r (a - ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)) = ∑ p, g p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [g, affineFun_apply, mul_ite, mul_one, mul_zero,
        show ∀ c : ZMod q, (((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q) + c = a) ↔
          (c = a - ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)) from
          fun _ => ⟨eq_sub_of_add_eq', fun h => by rw [h, add_sub_cancel]⟩,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ p, g p = ∑ i : Fin ((q - 1) * s + 1),
        (w i : ℂ) * (if baseAffineFun q s hs i b = a then 1 else 0) :=
      (Finset.sum_subset (Finset.filter_subset P _) fun p _ hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
        simp only [g, show α p.1 p.2 = 0 from dite_eq_right_iff.mpr fun h => (hp h).elim,
          zero_mul]).symm.trans (by
        rw [Finset.sum_subtype (p := P) (Finset.univ.filter P)
            (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]),
          ← Equiv.sum_comp e]
        exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (hw_eq_α i).symm)
    rw [h1, h2]
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      baseAffineMatrix, polyGraphMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_zero, apply_ite Complex.ofReal, Complex.ofReal_one] using
      congrArg Complex.ofReal (congrFun (congrFun hw a) b)
  have hζ := Complex.isPrimitiveRoot_exp q hq_pos.ne'
  let ψ : AddChar (ZMod q) ℂ := AddChar.zmodChar q hζ.pow_eq_one
  have hψ : ψ.IsPrimitive := AddChar.zmodChar_primitive_of_primitive_root q hζ
  let hat : Fin s → ZMod q → ℂ := fun r k => ∑ c : ZMod q, α r c * ψ (k * c)
  have hhat_zero : ∀ k : ZMod q, k ≠ 0 → ∀ r : Fin s, hat r k = 0 := fun k hk r =>
    congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f := fun b : Fin s => ψ (k * ((b : ℕ) : ZMod q)))
      (fun b₁ b₂ heq => by
        have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (mul_left_cancel₀ hk
          (ZMod.val_injective q (hζ.pow_inj (k * ((b₁ : ℕ) : ZMod q)).val_lt
            (k * ((b₂ : ℕ) : ZMod q)).val_lt heq)))
        rw [Nat.mod_eq_of_lt (b₁.isLt.trans_le hsq), Nat.mod_eq_of_lt (b₂.isLt.trans_le hsq)]
          at hmod
        exact Fin.ext hmod)
      fun b => by
        rw [← Finset.sum_eq_zero (s := Finset.univ) fun a _ =>
          show (∑ r : Fin s, α r (a - ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q))) * ψ (k * a) = 0 by
            rw [hrel a b, zero_mul]]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_mul,
          ← Equiv.sum_comp (Equiv.addRight (((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)))
            (fun a => α r (a - ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)) * ψ (k * a))]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        rw [show k * (c + ((r : ℕ) : ZMod q) * ((b : ℕ) : ZMod q)) =
            k * c + ((r : ℕ) : ZMod q) * (k * ((b : ℕ) : ZMod q)) by ring,
          ← nsmul_eq_mul r.val (k * ((b : ℕ) : ZMod q)), ψ.map_add_eq_mul,
          ψ.map_nsmul_eq_pow, mul_assoc]) r
  have hinv : ∀ (r : Fin s) (c₀ : ZMod q), α r c₀ * (q : ℂ) = hat r 0 := fun r c₀ => by
    have h1 : α r c₀ * (q : ℂ) = ∑ c' : ZMod q, ∑ k : ZMod q, α r c' * ψ (k * (c' - c₀)) := by
      simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
      simp only [ZMod.card, sub_eq_zero, apply_ite Nat.cast, Nat.cast_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, Finset.sum_comm, Finset.sum_eq_single 0 (fun k _ hk => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)]
    · simp only [hat, zero_mul, ψ.map_zero_eq_one, mul_one]
    · rw [show ∑ c' : ZMod q, α r c' * ψ (k * (c' - c₀)) = hat r k * ψ (-(k * c₀)) by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c' _ => by
          rw [mul_assoc, ← ψ.map_add_eq_mul, show k * c' + -(k * c₀) = k * (c' - c₀) by ring],
        hhat_zero k hk r, zero_mul]
  have hα_00 : α ⟨0, hs⟩ 0 = 0 := by
    have h0 := hrel 0 ⟨0, hs⟩
    rw [Finset.sum_eq_single ⟨0, hs⟩ (fun r _ hr => by
        simpa only [Nat.cast_zero, mul_zero, sub_zero] using hzero r (fun h => hr (Fin.ext h)))
      (fun h => (h (Finset.mem_univ _)).elim)] at h0
    simpa only [Nat.cast_zero, mul_zero, sub_zero] using h0
  intro i
  refine Complex.ofReal_eq_zero.mp ?_
  rw [hw_eq_α i, mul_right_cancel₀ (Nat.cast_ne_zero.mpr hq_pos.ne')
    ((hinv _ _).trans (hinv _ 0).symm)]
  exact if hr : (baseAffineSlope q s hs i).val = 0 then (Fin.ext hr : _ = ⟨0, hs⟩) ▸ hα_00
    else hzero _ hr

/-- `noncomputable` `Module.Basis` wrapper around the computable basis vectors `baseAffineMatrix`
of `V = polyGraphSubspace q s` (used only in the expansion proof, not in `explicitDesignMatrix`). -/
noncomputable def baseAffineBasis [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) :
    Module.Basis (Fin ((q - 1) * s + 1)) ℝ (polyGraphSubspace q s) :=
  basisOfLinearIndependentOfCardEqFinrank
    (b := fun i => ⟨baseAffineMatrix q s hs i, Submodule.subset_span ⟨_, rfl⟩⟩)
    (LinearIndependent.of_comp (polyGraphSubspace q s).subtype
      (linearIndependent_baseAffineMatrix hs hsq))
    (by rw [Fintype.card_fin, finrank_polyGraphSubspace hs])

/-- Underlying matrix of the `i`-th basis vector of `baseAffineBasis`. -/
@[simp, scoped grind =]
theorem coe_baseAffineBasis [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q)
    (i : Fin ((q - 1) * s + 1)) :
    ((baseAffineBasis hs hsq i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      baseAffineMatrix q s hs i :=
  congrArg Subtype.val (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i)

/-- `noncomputable` shifted `Module.Basis` wrapper `B_f = π_f(B₀) ⊆ A_f` of `V` (proof-only). -/
noncomputable def shiftedAffineBasis [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q)
    (f : Fin s → ZMod q) :
    Module.Basis (Fin ((q - 1) * s + 1)) ℝ (polyGraphSubspace q s) :=
  (baseAffineBasis hs hsq).map (colShiftSubspaceEquiv f)

/-- Underlying matrix of the `i`-th basis vector of `shiftedAffineBasis f`. -/
@[simp, scoped grind =]
theorem coe_shiftedAffineBasis [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q)
    (f : Fin s → ZMod q) (i : Fin ((q - 1) * s + 1)) :
    ((shiftedAffineBasis hs hsq f i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      polyGraphMatrix (f + baseAffineFun q s hs i) := by
  simp only [shiftedAffineBasis, Module.Basis.map_apply, coe_colShiftSubspaceEquiv,
    coe_baseAffineBasis, baseAffineMatrix, colShiftLinearEquiv_polyGraphMatrix]

end ExplicitBasis

/-! ### Section 5: Theorem 4.1 Explicit Design Matrix and Lemma 3.16 Specialization -/

/-- Computable base-`q` radix expansion `j ↦ (j / q^k mod q)` into `Fin m → ZMod q`. -/
@[expose] def radixTuple (q m : ℕ) (j : ℕ) : Fin m → ZMod q :=
  fun k => ((j / q ^ k.val % q : ℕ) : ZMod q)

private theorem radixTuple_injOn {q m : ℕ} (hq : 0 < q) {j₁ j₂ : ℕ}
    (h₁ : j₁ < q ^ m) (h₂ : j₂ < q ^ m) (h : radixTuple q m j₁ = radixTuple q m j₂) :
    j₁ = j₂ :=
  Nat.eq_of_div_pow_mod_eq h₁ h₂ fun i hi => by
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congrFun h ⟨i, hi⟩)
    rwa [Nat.mod_eq_of_lt (Nat.mod_lt _ hq), Nat.mod_eq_of_lt (Nat.mod_lt _ hq)] at hmod

/-- Higher-degree polynomial `F_α(b) = ∑_{k < m} α_k * b ^ (k + 2)` (Section 4, p. 27). -/
@[expose] def higherPolyFun {q s m : ℕ} (α : Fin m → ZMod q) (b : Fin s) : ZMod q :=
  ∑ k : Fin m, α k * ((b : ℕ) : ZMod q) ^ (k.val + 2)

/-- Computable function `F_{α(u)} + l_v : Fin s → ZMod q` for design column `idx`. -/
@[expose] def designColFun (q s d t : ℕ) (hs : 1 ≤ s) (idx : Fin (t * ((q - 1) * s + 1))) :
    Fin s → ZMod q :=
  higherPolyFun (radixTuple q (d - 1) idx.divNat.val) + baseAffineFun q s hs idx.modNat

/-- Computable `{0, 1}` matrix `G` of Theorem 4.1 (`arXiv:2611.23109v1`, pp. 24, 28–29) with rows
`ZMod q × Fin s` (`n = q * s`) and columns `Fin (t * ((q - 1) * s + 1)) ⊕ Fin s`. -/
def explicitDesignMatrix (q s d t : ℕ) (hs : 1 ≤ s) :
    Matrix (ZMod q × Fin s) (Fin (t * ((q - 1) * s + 1)) ⊕ Fin s) ℝ :=
  Matrix.of fun p j =>
    match j with
    | Sum.inl idx => polyGraphMatrix (designColFun q s d t hs idx) p.1 p.2
    | Sum.inr b₀ => colOnesMatrix q b₀ p.1 p.2

/-- Left-block entry formula for `explicitDesignMatrix`. -/
@[simp, scoped grind =]
theorem explicitDesignMatrix_inl (q s d t : ℕ) (hs : 1 ≤ s) (p : ZMod q × Fin s)
    (idx : Fin (t * ((q - 1) * s + 1))) :
    explicitDesignMatrix q s d t hs p (Sum.inl idx) =
      polyGraphMatrix (designColFun q s d t hs idx) p.1 p.2 := by rfl

/-- Right-block entry formula for `explicitDesignMatrix`. -/
@[simp, scoped grind =]
theorem explicitDesignMatrix_inr (q s d t : ℕ) (hs : 1 ≤ s) (p : ZMod q × Fin s) (b₀ : Fin s) :
    explicitDesignMatrix q s d t hs p (Sum.inr b₀) = colOnesMatrix q b₀ p.1 p.2 := by rfl

/-- Every entry of `explicitDesignMatrix` (in both blocks) is `0` or `1`. -/
theorem explicitDesignMatrix_zero_or_one (q s d t : ℕ) (hs : 1 ≤ s) (p : ZMod q × Fin s)
    (j : Fin (t * ((q - 1) * s + 1)) ⊕ Fin s) :
    explicitDesignMatrix q s d t hs p j = 0 ∨ explicitDesignMatrix q s d t hs p j = 1 := by
  cases j <;> grind

/-- The design column subset `C` (left block of size `t * ((q - 1) * s + 1)`). -/
def designColSet (q s t : ℕ) : Finset (Fin (t * ((q - 1) * s + 1)) ⊕ Fin s) :=
  Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Cardinality of `designColSet q s t` is `t * ((q - 1) * s + 1)`. -/
@[simp, scoped grind =]
theorem card_designColSet (q s t : ℕ) : (designColSet q s t).card = t * ((q - 1) * s + 1) := by
  rw [designColSet, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Membership in `designColSet q s t` characterizes left-block columns. -/
@[simp, scoped grind =]
theorem mem_designColSet {q s t : ℕ} {j : Fin (t * ((q - 1) * s + 1)) ⊕ Fin s} :
    j ∈ designColSet q s t ↔ ∃ idx, j = Sum.inl idx := by
  simp only [designColSet, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
    eq_comm]

/-- Linear equivalence flattening `Matrix (ZMod q) (Fin s) ℝ` to vectors in `ZMod q × Fin s → ℝ`. -/
@[expose] def uncurryMatrixEquiv (q s : ℕ) :
    Matrix (ZMod q) (Fin s) ℝ ≃ₗ[ℝ] (ZMod q × Fin s → ℝ) where
  toFun M p := M p.1 p.2
  invFun v := Matrix.of fun a b => v (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section ExplicitDesign

variable {q s d t : ℕ}

private def designCoeffVec (q s d t : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d)
    (idx : Fin (t * ((q - 1) * s + 1))) : Fin (d + 1) → ZMod q := fun k =>
  if _ : k.val = 0 then baseAffineIntercept q s idx.modNat
  else if _ : k.val = 1 then ((baseAffineSlope q s hs idx.modNat : ℕ) : ZMod q)
  else radixTuple q (d - 1) idx.divNat.val ⟨k.val - 2, by omega⟩

private theorem polyEval_designCoeffVec (hs : 1 ≤ s) (hd : 1 ≤ d)
    (idx : Fin (t * ((q - 1) * s + 1))) :
    polyEval (q := q) (s := s) (designCoeffVec q s d t hs hd idx) =
      designColFun q s d t hs idx := by
  funext b
  simp only [polyEval, designColFun, Pi.add_apply, higherPolyFun, baseAffineFun, affineFun_apply]
  rw [Fin.sum_univ_succ,
    (Equiv.sum_comp (finCongr (by omega : (d - 1) + 1 = d)) fun k : Fin d =>
      designCoeffVec q s d t hs hd idx k.succ * ((b : ℕ) : ZMod q) ^ k.succ.val).symm,
    Fin.sum_univ_succ]
  simp only [designCoeffVec, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_zero, pow_zero,
    mul_one, ↓reduceDIte, show (1 : ℕ) ≠ 0 by omega,
    show ∀ j : Fin (d - 1), j.val + 1 + 1 ≠ 0 from fun _ => by omega,
    show ∀ j : Fin (d - 1), j.val + 1 + 1 ≠ 1 from fun _ => by omega,
    show ∀ j : Fin (d - 1), j.val + 1 + 1 - 2 = j.val from fun _ => by omega, Fin.eta]
  ring

private theorem designCoeffVec_injective [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q)
    (hd : 1 ≤ d) (ht : t ≤ q ^ (d - 1)) :
    Function.Injective (designCoeffVec q s d t hs hd) := fun idx₁ idx₂ heq => by
  refine finProdFinEquiv.symm.injective ?_
  rw [finProdFinEquiv_symm_apply, finProdFinEquiv_symm_apply]
  refine Prod.ext (Fin.ext (radixTuple_injOn (Fact.out : q.Prime).pos
      (idx₁.divNat.isLt.trans_le ht) (idx₂.divNat.isLt.trans_le ht) (funext fun k => by
        simpa only [designCoeffVec, show k.val + 2 ≠ 0 by omega, show k.val + 2 ≠ 1 by omega,
          ↓reduceDIte, Nat.add_sub_cancel, Fin.eta] using congrFun heq ⟨k.val + 2, by omega⟩)))
    (baseAffineParams_injective hs (Prod.ext (Fin.ext ?_) ?_))
  · have h1 : ((baseAffineSlope q s hs idx₁.modNat : ℕ) : ZMod q) =
        ((baseAffineSlope q s hs idx₂.modNat : ℕ) : ZMod q) := by
      simpa only [designCoeffVec, one_ne_zero, ↓reduceDIte] using congrFun heq ⟨1, by omega⟩
    simpa only [ZMod.val_natCast_of_lt ((baseAffineSlope q s hs _).isLt.trans_le hsq)] using
      congrArg ZMod.val h1
  · simpa only [designCoeffVec, ↓reduceDIte] using congrFun heq ⟨0, Nat.succ_pos d⟩

private theorem colSupport_explicitDesignMatrix_inl [NeZero q] (hs : 1 ≤ s)
    (idx : Fin (t * ((q - 1) * s + 1))) :
    colSupport (explicitDesignMatrix q s d t hs) (Sum.inl idx) =
      polyGraphSupport (designColFun q s d t hs idx) := by
  ext p
  grind

/-- The design column subspace equals the image of `polyGraphSubspace q s` under
`uncurryMatrixEquiv q s`. -/
theorem colSubspace_explicitDesignMatrix [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) (ht1 : 1 ≤ t) :
    colSubspace (explicitDesignMatrix q s d t hs) (designColSet q s t) =
      (polyGraphSubspace q s).map (uncurryMatrixEquiv q s).toLinearMap := by
  refine le_antisymm (Submodule.span_le.mpr fun v ⟨j, hj, h⟩ => by
    rcases mem_designColSet.mp hj with ⟨idx, rfl⟩
    exact ⟨polyGraphMatrix (designColFun q s d t hs idx),
      Submodule.subset_span ⟨designColFun q s d t hs idx, rfl⟩, h⟩) ?_
  rintro _ ⟨M, hM, rfl⟩
  let f₀ : Fin s → ZMod q := higherPolyFun (radixTuple q (d - 1) 0)
  have hM_mem : (⟨M, hM⟩ : polyGraphSubspace q s) ∈
      Submodule.span ℝ (Set.range (shiftedAffineBasis hs hsq f₀)) :=
    (shiftedAffineBasis hs hsq f₀).span_eq.symm ▸ trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hM_mem
  rcases hM_mem with ⟨c, hc⟩
  rw [show M = ∑ v : Fin ((q - 1) * s + 1),
      c v • polyGraphMatrix (f₀ + baseAffineFun q s hs v) by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, coe_shiftedAffineBasis] using
      (congrArg Subtype.val hc).symm, map_sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  let idx : Fin (t * ((q - 1) * s + 1)) := finProdFinEquiv (⟨0, ht1⟩, v)
  have hdm := finProdFinEquiv.symm_apply_apply (⟨0, ht1⟩, v)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hdm
  rw [map_smul, show (uncurryMatrixEquiv q s).toLinearMap
      (polyGraphMatrix (f₀ + baseAffineFun q s hs v)) =
      (explicitDesignMatrix q s d t hs).col (Sum.inl idx) from funext fun p => by
    simp only [Matrix.col_apply, explicitDesignMatrix_inl, designColFun, idx, hdm.1, hdm.2, f₀]
    rfl]
  exact Submodule.smul_mem _ _ (col_mem_colSubspace _ (mem_designColSet.mpr ⟨idx, rfl⟩))

/-- `explicitDesignMatrix` has full row rank `q * s` whenever `1 ≤ s ≤ q` and `1 ≤ t`. -/
theorem explicitDesignMatrix_rank [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) (ht1 : 1 ≤ t) :
    (explicitDesignMatrix q s d t hs).rank = q * s := by
  rw [← Matrix.finrank_span_range_col]
  have htop : Submodule.span ℝ (Set.range (explicitDesignMatrix q s d t hs).col) = ⊤ :=
    eq_top_iff.mpr fun v _ => by
      have hM : (uncurryMatrixEquiv q s).symm v ∈
          Submodule.span ℝ (affineMatrixSet q s) ⊔ Submodule.span ℝ (colOnesSet q s) :=
        ((Submodule.span_union _ _).symm.trans (span_affine_union_colOnes_eq_top hsq)).symm ▸
          trivial
      rcases Submodule.mem_sup.mp hM with ⟨M_A, hM_A, M_B, hM_B, hsum⟩
      rw [show v = uncurryMatrixEquiv q s M_A + uncurryMatrixEquiv q s M_B by
        simpa only [LinearEquiv.apply_symm_apply, map_add] using
          (congrArg (uncurryMatrixEquiv q s) hsum).symm]
      have hmemC : uncurryMatrixEquiv q s M_A ∈
          colSubspace (explicitDesignMatrix q s d t hs) (designColSet q s t) :=
        (colSubspace_explicitDesignMatrix (d := d) (t := t) hs hsq ht1).symm ▸
          ⟨M_A, (span_affine_eq_polyGraphSubspace hsq) ▸ hM_A, rfl⟩
      refine Submodule.add_mem _ (Submodule.span_mono (Set.image_subset_range _ _) hmemC) ?_
      rw [colOnesSet, Submodule.mem_span_range_iff_exists_fun] at hM_B
      rcases hM_B with ⟨β, rfl⟩
      rw [map_sum]
      refine Submodule.sum_mem _ fun b₀ _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr b₀, rfl⟩)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, ZMod.card,
    Fintype.card_fin]

/-- Algebraic and combinatorial construction step for Theorem 4.1 of
[CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026] (`arXiv:2611.23109v1`, pp. 24, 28–29): for
any prime `q` and parameters `1 ≤ s ≤ q`, `1 ≤ d`, and `1 ≤ t ≤ q ^ (d - 1)`, the computable
`{0, 1}`-matrix `explicitDesignMatrix q s d t hs` of dimensions
`(q * s) × (t * ((q - 1) * s + 1) + s)` is `(designColSet q s t, s, d)`-well-behaved
(Definition 3.6) with full row rank `q * s` and `|designColSet q s t| = t * ((q - 1) * s + 1)`.
When `d < s`, all design columns are pairwise distinct (`explicitDesignMatrix_col_injOn`).
This theorem establishes the algebraic/combinatorial construction only; formal deterministic
`poly(q, s, t, d)` uniform runtime bounds are deferred downstream (Part of #20319). -/
theorem explicitDesignMatrix_isWellBehaved [Fact q.Prime]
    (hs : 1 ≤ s) (hsq : s ≤ q) (hd : 1 ≤ d) (ht1 : 1 ≤ t) (htq : t ≤ q ^ (d - 1)) :
    IsWellBehavedMatrix (explicitDesignMatrix q s d t hs) (designColSet q s t) s d := by
  classical
  have hV_eq := colSubspace_explicitDesignMatrix (d := d) (t := t) hs hsq ht1
  have hV_fin : Module.finrank ℝ (colSubspace (explicitDesignMatrix q s d t hs)
      (designColSet q s t)) = Module.finrank ℝ (polyGraphSubspace q s) :=
    hV_eq.symm ▸ LinearEquiv.finrank_map_eq _ _
  have hV_pos : 0 < Module.finrank ℝ (polyGraphSubspace q s) :=
    (finrank_polyGraphSubspace (q := q) hs).symm ▸ Nat.succ_pos _
  refine
    { fullRowRank := by
        rw [explicitDesignMatrix_rank hs hsq ht1, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      zero_or_one := fun j _ p => explicitDesignMatrix_zero_or_one q s d t hs p j
      card_colSupport := fun j hj => by
        rcases mem_designColSet.mp hj with ⟨idx, rfl⟩
        rw [colSupport_explicitDesignMatrix_inl, card_polyGraphSupport]
      card_inter_colSupport_le := fun j₁ hj₁ j₂ hj₂ hne => by
        rcases mem_designColSet.mp hj₁ with ⟨idx₁, rfl⟩
        rcases mem_designColSet.mp hj₂ with ⟨idx₂, rfl⟩
        rw [colSupport_explicitDesignMatrix_inl, colSupport_explicitDesignMatrix_inl,
          ← polyEval_designCoeffVec hs hd idx₁, ← polyEval_designCoeffVec hs hd idx₂]
        exact card_inter_polyGraphSupport_polyEval_le hsq fun hc =>
          hne (congrArg Sum.inl (designCoeffVec_injective hs hsq hd htq hc))
      colSubspace_ne_bot := fun hbot => by
        rw [hbot, finrank_bot] at hV_fin
        omega
      expansion := fun U hU => by
        let φ := uncurryMatrixEquiv q s
        let eV := (Submodule.equivMapOfInjective φ.toLinearMap φ.injective
          (polyGraphSubspace q s)).trans (LinearEquiv.ofEq _ _ hV_eq.symm)
        let U_V := U.comap (colSubspace (explicitDesignMatrix q s d t hs)
          (designColSet q s t)).subtype
        let U₀ := U_V.comap eV.toLinearMap
        have hfinU : Module.finrank ℝ U₀ = Module.finrank ℝ U := by
          rw [show U₀ = U_V.map eV.symm.toLinearMap from Submodule.comap_equiv_eq_map_symm eV U_V,
            LinearEquiv.finrank_map_eq,
            ← show U_V.map (colSubspace (explicitDesignMatrix q s d t hs)
                (designColSet q s t)).subtype = U by
              rw [Submodule.map_comap_subtype, inf_eq_right.mpr hU]]
          exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
        let b : Fin t → Module.Basis (Fin ((q - 1) * s + 1)) ℝ (polyGraphSubspace q s) :=
          fun u => shiftedAffineBasis hs hsq (higherPolyFun (radixTuple q (d - 1) u.val))
        have : Nonempty (Fin t) := ⟨⟨0, ht1⟩⟩
        have hcard_eq :
            ((designColSet q s t).filter fun j =>
              (explicitDesignMatrix q s d t hs).col j ∈ U).card =
            (Finset.univ.filter fun p : Fin t × Fin ((q - 1) * s + 1) => b p.1 p.2 ∈ U₀).card := by
          rw [designColSet, Finset.filter_map, Finset.card_map]
          refine Finset.card_equiv finProdFinEquiv.symm fun idx => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            Function.Embedding.coeFn_mk, finProdFinEquiv_symm_apply, U₀, U_V, eV,
            Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
            Submodule.coe_subtype, LinearEquiv.coe_ofEq_apply,
            Submodule.coe_equivMapOfInjective_apply, b, coe_shiftedAffineBasis]
          exact iff_of_eq (congrArg (· ∈ U) (funext fun p => by
            simp only [Matrix.col_apply, explicitDesignMatrix_inl, designColFun]
            rfl))
        rw [hcard_eq, show (designColSet q s t).card =
            Fintype.card (Fin t × Fin ((q - 1) * s + 1)) by
            rw [card_designColSet, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin],
          hV_fin, ← hfinU]
        exact linear_algebraic_expansion_family_of_bases hV_pos b U₀ }

/-- Under the sharp condition `d < s ≤ q`, all `t * ((q - 1) * s + 1)` design columns of
`explicitDesignMatrix` are pairwise distinct. -/
theorem explicitDesignMatrix_col_injOn [Fact q.Prime]
    (hsq : s ≤ q) (hd : 1 ≤ d) (hds : d < s) (htq : t ≤ q ^ (d - 1)) :
    Set.InjOn (explicitDesignMatrix q s d t (by omega)).col (designColSet q s t : Set _) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht1
  · intro j hj
    rcases mem_designColSet.mp hj with ⟨idx, -⟩
    exact (Nat.not_lt_zero _ (by simpa only [Nat.zero_mul] using idx.isLt)).elim
  · exact (explicitDesignMatrix_isWellBehaved (by omega) hsq hd ht1 htq).col_injOn hds

/-- Under `d < s ≤ q`, the `t` shifted affine basis sets `B_α` (`u : Fin t`) in
`polyGraphSubspace q s` are pairwise disjoint (Section 4 of `arXiv:2611.23109v1`, p. 28). -/
theorem shiftedAffineBasis_pairwiseDisjoint [Fact q.Prime]
    (hsq : s ≤ q) (hd : 1 ≤ d) (hds : d < s) (htq : t ≤ q ^ (d - 1)) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin t)) : Set (Fin t)) fun u =>
      Finset.univ.image
        (shiftedAffineBasis (by omega) hsq (higherPolyFun (radixTuple q (d - 1) u.val))) := by
  have hs : 1 ≤ s := by omega
  intro u₁ _ u₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases Finset.mem_image.mp hx₁ with ⟨v₁, -, rfl⟩
  rcases Finset.mem_image.mp hx₂ with ⟨v₂, -, heq⟩
  have hcol : (explicitDesignMatrix q s d t hs).col (Sum.inl (finProdFinEquiv (u₁, v₁))) =
      (explicitDesignMatrix q s d t hs).col (Sum.inl (finProdFinEquiv (u₂, v₂))) := by
    funext p
    have h1 := congrFun (congrFun (congrArg Subtype.val heq) p.1) p.2
    have hdm₁ := finProdFinEquiv.symm_apply_apply (u₁, v₁)
    have hdm₂ := finProdFinEquiv.symm_apply_apply (u₂, v₂)
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at hdm₁ hdm₂
    simp only [Matrix.col_apply, explicitDesignMatrix_inl, designColFun, hdm₁.1, hdm₁.2, hdm₂.1,
      hdm₂.2]
    simpa only [coe_shiftedAffineBasis] using h1.symm
  have hinj := explicitDesignMatrix_col_injOn hsq hd hds htq
    (mem_designColSet.mpr ⟨_, rfl⟩) (mem_designColSet.mpr ⟨_, rfl⟩) hcol
  exact hne (Prod.ext_iff.mp (finProdFinEquiv.injective (Sum.inl.inj hinj))).1

/-- Algebraic and combinatorial `d = 2`, even-weight (`s = 2 * r ≥ 4`), `Fin`-indexed
construction step toward Lemma 3.16 of [CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026]
(`arXiv:2611.23109v1`, pp. 23–24): for prime `q`, `r ≥ 2` with `2 * r ≤ q`, and `1 ≤ t ≤ q`,
there exists a `{0, 1}`-matrix `M ∈ ℝ^{(q * (2 * r)) × (t * ((q - 1) * (2 * r) + 1) + 2 * r)}`
and column set `C` of size `t * ((q - 1) * (2 * r) + 1)` such that `M` is
`(C, 2 * r, 2)`-well-behaved with distinct `C`-columns. This theorem establishes the fixed-prime
combinatorial construction only; asymptotic prime selection (`m = Θ(n^{3/2})`, `s = Θ(√n)`) and
formal `poly(m)` uniform runtime bounds are deferred downstream (Part of #20319). -/
theorem exists_wellBehavedMatrix_quadratic {r : ℕ} [Fact q.Prime]
    (hr : 2 ≤ r) (hrq : 2 * r ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q) :
    ∃ (M : Matrix (Fin (q * (2 * r))) (Fin (t * ((q - 1) * (2 * r) + 1) + 2 * r)) ℝ)
      (C : Finset (Fin (t * ((q - 1) * (2 * r) + 1) + 2 * r))),
      IsWellBehavedMatrix M C (2 * r) 2 ∧
      C.card = t * ((q - 1) * (2 * r) + 1) ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      Set.InjOn M.col (C : Set _) := by
  let e₁ : ZMod q × Fin (2 * r) ≃ Fin (q * (2 * r)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin])
  have hwb := (explicitDesignMatrix_isWellBehaved (q := q) (s := 2 * r) (d := 2) (t := t)
    (by omega) hrq (by omega) ht1 (by simpa using htq)).reindex e₁ finSumFinEquiv
  exact ⟨_, _, hwb, by rw [Finset.card_map, card_designColSet],
    fun i j => explicitDesignMatrix_zero_or_one q (2 * r) 2 t (by omega)
      (e₁.symm i) (finSumFinEquiv.symm j),
    hwb.col_injOn (by omega)⟩

end ExplicitDesign

/-! ### Section 6: Non-Vacuity, Boundary, and Automation Witnesses -/

section Witnesses

open scoped Cslib.Combinatorics.Design

-- Concrete explicitDesignMatrix witness at (q, s, d, t) = (5, 4, 2, 3), including a strict proper
-- 1-dimensional subspace U < V of the 17-dimensional column subspace containing at most 3 columns.
private example :
    let G := explicitDesignMatrix 5 4 2 3 (by omega)
    let C := designColSet 5 4 3
    let V := colSubspace G C
    let U := Submodule.span ℝ ({G.col (Sum.inl 0)} : Set (ZMod 5 × Fin 4 → ℝ))
    IsWellBehavedMatrix G C 4 2 ∧
    G.rank = 20 ∧
    C.card = 51 ∧
    Set.InjOn G.col (C : Set _) ∧
    Cslib.IsDesign (fun j : C => colSupport G j.val) 4 2 ∧
    U < V ∧
    Module.finrank ℝ U = 1 ∧
    Module.finrank ℝ V = 17 ∧
    (∀ [DecidablePred fun j => G.col j ∈ U],
      ((C.filter fun j => G.col j ∈ U).card : ℝ) / (51 : ℝ) ≤ (1 : ℝ) / (17 : ℝ) ∧
      (C.filter fun j => G.col j ∈ U).card ≤ 3) := by
  intro G C V U
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hwb : IsWellBehavedMatrix G C 4 2 :=
    explicitDesignMatrix_isWellBehaved (q := 5) (s := 4) (d := 2) (t := 3)
      (by omega) (by omega) (by omega) (by omega) (by norm_num)
  have hinj := explicitDesignMatrix_col_injOn (q := 5) (s := 4) (d := 2) (t := 3)
    (by omega) (by omega) (by omega) (by norm_num)
  have hU_le : U ≤ V := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (col_mem_colSubspace G (mem_designColSet.mpr ⟨0, rfl⟩)))
  have hcol_ne : G.col (Sum.inl 0) ≠ 0 := fun h0 => by
    have h1 := congrFun h0 (designColFun 5 4 2 3 (by omega) 0 0, 0)
    simp only [G, Matrix.col_apply, explicitDesignMatrix_inl, polyGraphMatrix_apply,
      ↓reduceIte, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hdimU : Module.finrank ℝ U = 1 := finrank_span_singleton hcol_ne
  have hdimV : Module.finrank ℝ V = 17 := by
    rw [show V = (polyGraphSubspace 5 4).map (uncurryMatrixEquiv 5 4).toLinearMap from
      colSubspace_explicitDesignMatrix (d := 2) (t := 3) (by omega) (by omega) (by omega),
      LinearEquiv.finrank_map_eq, finrank_polyGraphSubspace (by omega)]
  have hU_lt : U < V := lt_of_le_of_ne hU_le fun heq => by
    rw [heq, hdimV] at hdimU
    omega
  refine ⟨hwb, by simpa only [Fintype.card_prod, ZMod.card, Fintype.card_fin] using hwb.fullRowRank,
    by simp only [C, card_designColSet], hinj, hwb.isDesign_colSupport, hU_lt, hdimU, hdimV, ?_⟩
  intro _
  have hexp := hwb.expansion_le U hU_le
  have hmul := hwb.card_filter_mem_mul_le U hU_le
  have hC : C.card = 51 := by simp only [C, card_designColSet]
  rw [hC, hdimU, hdimV] at hexp hmul
  exact ⟨by simpa only [Nat.cast_ofNat, Nat.cast_one] using hexp, by omega⟩

-- Concrete Lemma 4.8 disjoint-union basis witness at (q, s, d, t) = (5, 4, 2, 3).
private example :
    ∃ (h5 : Fact (Nat.Prime 5))
      (b : Fin 3 → Module.Basis (Fin 17) ℝ (polyGraphSubspace 5 4))
      (C' : Finset (polyGraphSubspace 5 4))
      (U₀ : Submodule ℝ (polyGraphSubspace 5 4)),
      b = (fun u => @shiftedAffineBasis 5 4 h5 (by omega) (by omega)
        (higherPolyFun (radixTuple 5 1 u.val))) ∧
      C' = Finset.univ.biUnion (fun u => Finset.univ.image (b u)) ∧
      U₀ = Submodule.span ℝ ({b 0 0} : Set _) ∧
      C'.card = 51 ∧
      (∀ [DecidablePred (· ∈ U₀)],
        ((C'.filter (· ∈ U₀)).card : ℝ) / (C'.card : ℝ) ≤ (1 : ℝ) / (17 : ℝ)) := by
  classical
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let b : Fin 3 → Module.Basis (Fin 17) ℝ (polyGraphSubspace 5 4) :=
    fun u => shiftedAffineBasis (q := 5) (s := 4) (by omega) (by omega)
      (higherPolyFun (radixTuple 5 1 u.val))
  let C' : Finset (polyGraphSubspace 5 4) := Finset.univ.biUnion fun u => Finset.univ.image (b u)
  let U₀ : Submodule ℝ (polyGraphSubspace 5 4) := Submodule.span ℝ ({b 0 0} : Set _)
  have hdisj := shiftedAffineBasis_pairwiseDisjoint (q := 5) (s := 4) (d := 2) (t := 3)
    (by omega) (by omega) (by omega) (by norm_num)
  have hdimV : Module.finrank ℝ (polyGraphSubspace 5 4) = 17 := finrank_polyGraphSubspace (by omega)
  have hVpos : 0 < Module.finrank ℝ (polyGraphSubspace 5 4) := by omega
  have hdimU₀ : Module.finrank ℝ U₀ = 1 := finrank_span_singleton ((b 0).ne_zero 0)
  refine ⟨h5, b, C', U₀, rfl, rfl, rfl, ?_, ?_⟩
  · have hcard := (linear_algebraic_expansion_biUnion_bases hVpos Finset.univ
      Finset.univ_nonempty b hdisj U₀).1
    rw [hcard, Finset.card_univ, Fintype.card_fin, hdimV]
  · intro _
    have hexp := (linear_algebraic_expansion_biUnion_bases hVpos Finset.univ
      Finset.univ_nonempty b hdisj U₀).2
    rw [hdimU₀, hdimV] at hexp
    simpa only [Nat.cast_ofNat, Nat.cast_one] using hexp

-- Infinite prime-parameterized witnesses for explicitDesignMatrix and quadratic construction.
private example (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) :
    let G := explicitDesignMatrix q 4 2 3 (by omega)
    let C := designColSet q 4 3
    IsWellBehavedMatrix G C 4 2 ∧
    G.rank = q * 4 ∧
    C.card = 3 * ((q - 1) * 4 + 1) ∧
    Set.InjOn G.col (C : Set _) ∧
    Module.finrank ℝ (colSubspace G C) = (q - 1) * 4 + 1 := by
  have hwb := explicitDesignMatrix_isWellBehaved (q := q) (s := 4) (d := 2) (t := 3)
    (by omega) (by omega) (by omega) (by omega) (by simpa using (by omega : 3 ≤ q))
  have hinj := explicitDesignMatrix_col_injOn (q := q) (s := 4) (d := 2) (t := 3)
    (by omega) (by omega) (by omega) (by simpa using (by omega : 3 ≤ q))
  refine ⟨hwb, explicitDesignMatrix_rank (by omega) (by omega) (by omega), card_designColSet q 4 3,
    hinj, ?_⟩
  rw [colSubspace_explicitDesignMatrix (by omega) (by omega) (by omega), LinearEquiv.finrank_map_eq,
    finrank_polyGraphSubspace (by omega)]

private example (q r t : ℕ) [Fact q.Prime] (hr : 2 ≤ r) (hrq : 2 * r ≤ q) (ht1 : 1 ≤ t)
    (htq : t ≤ q) :
    ∃ (M : Matrix (Fin (q * (2 * r))) (Fin (t * ((q - 1) * (2 * r) + 1) + 2 * r)) ℝ)
      (C : Finset (Fin (t * ((q - 1) * (2 * r) + 1) + 2 * r))),
      IsWellBehavedMatrix M C (2 * r) 2 ∧ M.rank = q * (2 * r) ∧
      C.card = t * ((q - 1) * (2 * r) + 1) ∧ Set.InjOn M.col (C : Set _) := by
  obtain ⟨M, C, hwb, hcard, -, hinj⟩ := exists_wellBehavedMatrix_quadratic hr hrq ht1 htq
  exact ⟨M, C, hwb, by simpa only [Fintype.card_fin] using hwb.fullRowRank, hcard, hinj⟩

-- Direct entry evaluation of computable `explicitDesignMatrix` and boundary/failing witnesses:
-- the zero matrix fails `IsWellBehavedMatrix`, and `d < s` is sharp for `polyEval_injective`.
private example :
    explicitDesignMatrix 5 4 2 3 (by omega) (0, 0) (Sum.inl 0) = 1 ∧
    explicitDesignMatrix 5 4 2 3 (by omega) (0, 0) (Sum.inr 0) = 1 := by
  constructor
  · simp only [explicitDesignMatrix_inl, polyGraphMatrix_apply, designColFun, Pi.add_apply,
      higherPolyFun, baseAffineFun, affineFun_apply, baseAffineSlope, baseAffineIntercept,
      radixTuple, Fin.divNat, Fin.modNat, Fin.val_zero, Nat.zero_div, Nat.zero_mod,
      Nat.cast_zero, zero_mul, add_zero, Finset.sum_const_zero, ↓reduceDIte, ↓reduceIte]
  · simp only [explicitDesignMatrix_inr, colOnesMatrix_apply, ↓reduceIte]

private example :
    ¬ IsWellBehavedMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) Finset.univ 1 0 := fun h => by
  have hrank := h.fullRowRank
  simp only [Matrix.rank_zero, Fintype.card_fin] at hrank
  omega

private example : ¬ Function.Injective (polyEval (q := 2) (s := 1) (d := 1)) := fun hinj => by
  have heq : polyEval (q := 2) (s := 1) (d := 1) (fun _ => 0) =
      polyEval (q := 2) (s := 1) (d := 1) (fun i => if i.val = 1 then 1 else 0) :=
    funext fun b => by
      have hb : b = 0 := Fin.ext (by omega)
      subst hb
      decide
  exact zero_ne_one (congrFun (hinj heq) ⟨1, by omega⟩)

-- Automation API witnesses (`simp` and `scoped grind`).
private example {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : κ) (i : ι) :
    i ∈ colSupport M j ↔ M i j ≠ 0 := by simp

private example {q s : ℕ} [NeZero q] (f : Fin s → ZMod q) (a : ZMod q) (b b₀ : Fin s)
    (p : ZMod q × Fin s) (M : Matrix (ZMod q) (Fin s) ℝ) (r c : ZMod q) :
    (polyGraphMatrix f a b = if f b = a then 1 else 0) ∧
    (colOnesMatrix q b₀ a b = if b = b₀ then 1 else 0) ∧
    (p ∈ polyGraphSupport f ↔ f p.2 = p.1) ∧
    (polyGraphSupport f).card = s ∧
    (M ∈ equalColSumSubspace q s ↔ ∃ c₀ : ℝ, ∀ x : Fin s, ∑ y : ZMod q, M y x = c₀) ∧
    affineFun r c b = r * ((b : ℕ) : ZMod q) + c := by simp

private example {q s : ℕ} [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) (f g : Fin s → ZMod q)
    (M : Matrix (ZMod q) (Fin s) ℝ) (a : ZMod q) (b : Fin s)
    (v : polyGraphSubspace q s) (i : Fin ((q - 1) * s + 1)) :
    colShiftLinearEquiv f M a b = M (a - f b) b ∧
    colShiftLinearEquiv f (polyGraphMatrix g) = polyGraphMatrix (f + g) ∧
    ((colShiftSubspaceEquiv f v : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      colShiftLinearEquiv f v.val ∧
    ((baseAffineBasis hs hsq i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      baseAffineMatrix q s hs i ∧
    ((shiftedAffineBasis hs hsq f i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      polyGraphMatrix (f + baseAffineFun q s hs i) := by simp

private example (q s d t : ℕ) (hs : 1 ≤ s) (p : ZMod q × Fin s)
    (idx : Fin (t * ((q - 1) * s + 1))) (b₀ : Fin s)
    (j : Fin (t * ((q - 1) * s + 1)) ⊕ Fin s) :
    explicitDesignMatrix q s d t hs p (Sum.inl idx) =
      polyGraphMatrix (designColFun q s d t hs idx) p.1 p.2 ∧
    explicitDesignMatrix q s d t hs p (Sum.inr b₀) = colOnesMatrix q b₀ p.1 p.2 ∧
    (designColSet q s t).card = t * ((q - 1) * s + 1) ∧
    (j ∈ designColSet q s t ↔ ∃ k, j = Sum.inl k) := by simp

private example {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {M : Matrix ι κ ℝ} {C : Finset κ} {s d : ℕ} (hM : IsWellBehavedMatrix M C s d) :
    0 < C.card ∧ 0 < Module.finrank ℝ (colSubspace M C) := by grind

private example {ι κ : Type*} [Fintype ι] (M : Matrix ι κ ℝ) (j : κ) (i : ι) (h : M i j = 1) :
    i ∈ colSupport M j := by grind

private example {q s : ℕ} (f : Fin s → ZMod q) (p : ZMod q × Fin s)
    (h : polyGraphMatrix f p.1 p.2 = 1) : p ∈ polyGraphSupport f := by grind

private example {q s : ℕ} (f : Fin s → ZMod q) (h : s = 4) : (polyGraphSupport f).card = 4 := by
  grind

private example {q s : ℕ} (r c : ZMod q) (b : Fin s) :
    affineFun r c b = r * ((b : ℕ) : ZMod q) + c := by grind

private example {q s : ℕ} (f : Fin s → ZMod q) (b₀ : Fin s) (a : ZMod q) (b : Fin s) :
    colShiftLinearEquiv f (colOnesMatrix q b₀) a b = if b = b₀ then 1 else 0 := by grind

private example {q s : ℕ} (f g h : Fin s → ZMod q) :
    colShiftLinearEquiv f (colShiftLinearEquiv g (polyGraphMatrix h)) =
      polyGraphMatrix (f + (g + h)) := by grind

private example {q s : ℕ} [Fact q.Prime] (hs : 1 ≤ s) (hsq : s ≤ q) (f : Fin s → ZMod q)
    (v : polyGraphSubspace q s) (i : Fin ((q - 1) * s + 1)) :
    ((colShiftSubspaceEquiv f v : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      colShiftLinearEquiv f v.val ∧
    ((baseAffineBasis hs hsq i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      baseAffineMatrix q s hs i ∧
    ((shiftedAffineBasis hs hsq f i : polyGraphSubspace q s) : Matrix (ZMod q) (Fin s) ℝ) =
      polyGraphMatrix (f + baseAffineFun q s hs i) := by grind

private example (q s d t : ℕ) (hs : 1 ≤ s) (p : ZMod q × Fin s) (b₀ : Fin s) :
    explicitDesignMatrix q s d t hs p (Sum.inr b₀) = 0 ∨
      explicitDesignMatrix q s d t hs p (Sum.inr b₀) = 1 := by grind

private example (q s d t : ℕ) (hs : 1 ≤ s) (idx : Fin (t * ((q - 1) * s + 1))) (b : Fin s) :
    explicitDesignMatrix q s d t hs (designColFun q s d t hs idx b, b) (Sum.inl idx) = 1 := by
  grind

private example (q s t : ℕ) (idx : Fin (t * ((q - 1) * s + 1))) (ht : 1 ≤ t) :
    Sum.inl idx ∈ designColSet q s t ∧ 0 < (designColSet q s t).card := by grind

end Witnesses

end Cslib.Combinatorics.Design
