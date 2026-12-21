/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.Reduced
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet

import CslibFrontier.Tactic.LinarithCast

/-!
# LLL-reduced bounds on normalized lattice determinants

This module connects `3/4`-LLL-reduced bases (`Cslib.Algorithms.LatticeReduction.IsReduced`) to the
minimum normalized determinant `Cslib.ForMathlib.ZLattice.minNormalizedDet` defined in
`CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet`.

## Main results

* `ZLattice.rpow_mul_minNormalizedDet_le_norm_gramSchmidt`: second part of Lemma 2.4(d) — every
  Gram–Schmidt vector of a `3/4`-LLL-reduced `ℤ`-basis `b : Fin r → L` satisfies
  `2^{-(r-1)/4} · nd_min(L) ≤ ‖gramSchmidt ℝ b i‖`.
* `ZLattice.norm_zero_le_mul_minNormalizedDet`: the first vector of a `3/4`-LLL-reduced `ℤ`-basis
  `b : Fin (n + 1) → L` satisfies `‖b 0‖ ≤ (√2)ⁿ · √(n + 1) · nd_min(L)`.

## References

* The fourth paper of the `anthropics/formal-math/lattices` collection, *Public-key encryption
  from GapSVP within Õ(n), classically* (Lemma 2.4(d), p. 9), and its Lean statements
  [P04.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/PaperDefs/P04.lean)
  (Apache-2.0).
* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982] for LLL-reduced bases.
-/

public section

open Module InnerProductSpace
open Cslib.ForMathlib.ZLattice (latticeDet latticeDet_eq_prod_norm_gramSchmidt latticeDet_nonneg
  minNormalizedDet minNormalizedDet_le_minNormalizedDet_map minNormalizedDet_le_normalizedDet
  minimum_div_sqrt_finrank_le_minNormalizedDet normalizedDet normalizedDet_eq)

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_sub_div_two (k : ℕ) :
    ∑ j : Fin (k + 1), (((k - j.val : ℕ) : ℝ) / 2) = (k + 1 : ℕ) * ((k : ℝ) / 4) := by
  have hrev : ∑ j : Fin (k + 1), (k - j.val) = ∑ j : Fin (k + 1), j.val := by
    simpa [Fin.revPerm] using Equiv.sum_comp (Fin.revPerm (n := k + 1)) fun j => j.val
  have hnat : 2 * ∑ j : Fin (k + 1), (k - j.val) = k * (k + 1) := by
    rw [hrev, Fin.sum_univ_eq_sum_range (fun t => t), mul_comm, Finset.sum_range_id_mul_two,
      Nat.add_sub_cancel, mul_comm]
  have h2 : (2 : ℝ) * ∑ j : Fin (k + 1), ((k - j.val : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hnat
  rw [← Finset.sum_div]
  cast_linarith

/-- In a `3/4`-LLL-reduced family `b : Fin r → E`, Gram–Schmidt norms satisfy
`‖b*ⱼ‖ ≤ 2^{(i - j)/2} · ‖b*ᵢ‖` for `j ≤ i`. -/
private theorem norm_gramSchmidt_le_two_rpow_mul {r : ℕ} {b : Fin r → E}
    (hb : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) b) {j i : Fin r} (hji : j ≤ i) :
    ‖gramSchmidt ℝ b j‖ ≤ (2 : ℝ) ^ (((i.val - j.val : ℕ) : ℝ) / 2) * ‖gramSchmidt ℝ b i‖ := by
  have hlt : j.val + (i.val - j.val) < r := by
    have := i.isLt
    have : j.val ≤ i.val := hji
    omega
  have hsq := hb.norm_sq_gramSchmidt_chain (by norm_num) j (i.val - j.val) hlt
  have hidx : (⟨j.val + (i.val - j.val), hlt⟩ : Fin r) = i :=
    Fin.ext (Nat.add_sub_of_le hji)
  rw [hidx, show (4 : ℝ) / (4 * (3 / 4) - 1) = 2 by norm_num] at hsq
  have hrhs_sq :
      ((2 : ℝ) ^ (((i.val - j.val : ℕ) : ℝ) / 2) * ‖gramSchmidt ℝ b i‖) ^ 2 =
        2 ^ (i.val - j.val) * ‖gramSchmidt ℝ b i‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← hrhs_sq] at hsq
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)) two_ne_zero).mp hsq

/-- Second part of Lemma 2.4(d): for a `3/4`-LLL-reduced `ℤ`-basis `b : Fin r → L`, every
Gram–Schmidt vector satisfies `2^{-(r-1)/4} · nd_min(L) ≤ ‖gramSchmidt ℝ b i‖`. -/
theorem rpow_mul_minNormalizedDet_le_norm_gramSchmidt {L : Submodule ℤ E} {r : ℕ}
    (b : Basis (Fin r) ℤ L)
    (hb : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) (fun j => (b j : E))) (i : Fin r) :
    (2 : ℝ) ^ (-((r : ℝ) - 1) / 4) * minNormalizedDet L ≤
      ‖gramSchmidt ℝ (fun j => (b j : E)) i‖ := by
  let emb : Fin (i.val + 1) → Fin r := fun j => ⟨j.val, by omega⟩
  set U : Submodule ℤ E := Submodule.span ℤ (Set.range fun j : Fin (i.val + 1) => (b (emb j) : E))
  have hUle : U ≤ L :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => (b (emb j)).property)
  have hU0 : U ≠ ⊥ := fun h =>
    b.ne_zero (emb 0)
      (Subtype.ext ((Submodule.mem_bot ℤ).mp (h ▸ Submodule.subset_span ⟨0, rfl⟩)))
  have hli : LinearIndependent ℤ (fun j : Fin (i.val + 1) => (b (emb j) : E)) :=
    (b.linearIndependent.comp emb fun _ _ h =>
      Fin.ext (by simpa [emb] using congrArg Fin.val h)).map' L.subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let bU : Basis (Fin (i.val + 1)) ℤ U := Basis.span hli
  have hgs (j : Fin (i.val + 1)) :
      gramSchmidt ℝ (fun t => (bU t : E)) j = gramSchmidt ℝ (fun k => (b k : E)) (emb j) := by
    have hf : (fun t => (bU t : E)) = (fun k => (b k : E)) ∘ emb :=
      funext fun t => congrArg Subtype.val (Basis.span_apply hli t)
    rw [hf]
    refine gramSchmidt_comp (fun k => (b k : E)) (show StrictMono emb from fun _ _ h => h) ?_ j
    rintro a b hle ⟨t, rfl⟩
    exact ⟨⟨b.val, lt_of_le_of_lt hle t.isLt⟩, rfl⟩
  have hdet_le : latticeDet U ≤
      ((2 : ℝ) ^ ((i.val : ℝ) / 4) * ‖gramSchmidt ℝ (fun k => (b k : E)) i‖) ^ (i.val + 1) := by
    rw [latticeDet_eq_prod_norm_gramSchmidt bU]
    calc ∏ j : Fin (i.val + 1), ‖gramSchmidt ℝ (fun t => (bU t : E)) j‖
        = ∏ j : Fin (i.val + 1), ‖gramSchmidt ℝ (fun k => (b k : E)) (emb j)‖ :=
            Finset.prod_congr rfl fun j _ => by rw [hgs j]
      _ ≤ ∏ j : Fin (i.val + 1),
            ((2 : ℝ) ^ (((i.val - j.val : ℕ) : ℝ) / 2) *
              ‖gramSchmidt ℝ (fun k => (b k : E)) i‖) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
              norm_gramSchmidt_le_two_rpow_mul hb (Fin.le_def.mpr (Nat.le_of_lt_succ j.isLt))
      _ = (∏ j : Fin (i.val + 1), (2 : ℝ) ^ (((i.val - j.val : ℕ) : ℝ) / 2)) *
            ‖gramSchmidt ℝ (fun k => (b k : E)) i‖ ^ (i.val + 1) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      _ = ((2 : ℝ) ^ ((i.val : ℝ) / 4) * ‖gramSchmidt ℝ (fun k => (b k : E)) i‖) ^ (i.val + 1) := by
            rw [← Real.rpow_sum_of_pos (by norm_num), sum_sub_div_two, mul_pow,
              ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
              mul_comm ((i.val : ℝ) / 4)]
  have hnd_le : normalizedDet U ≤
      (2 : ℝ) ^ ((i.val : ℝ) / 4) * ‖gramSchmidt ℝ (fun k => (b k : E)) i‖ := by
    rw [normalizedDet_eq, finrank_eq_card_basis bU, Fintype.card_fin]
    have hr := Real.rpow_le_rpow (latticeDet_nonneg U) hdet_le
      (inv_nonneg.mpr (Nat.cast_nonneg (i.val + 1)))
    rwa [← Real.rpow_natCast,
      ← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)),
      mul_inv_cancel₀ (by positivity), Real.rpow_one] at hr
  have hir : (i.val : ℝ) / 4 ≤ ((r : ℝ) - 1) / 4 := by
    have := i.isLt
    cast_linarith
  have hle : minNormalizedDet L ≤
      (2 : ℝ) ^ (((r : ℝ) - 1) / 4) * ‖gramSchmidt ℝ (fun k => (b k : E)) i‖ := by
    refine (minNormalizedDet_le_normalizedDet hUle hU0).trans (hnd_le.trans ?_)
    gcongr
    norm_num
  rw [neg_div, Real.rpow_neg (by norm_num)]
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mpr hle

/-- The first vector of a `3/4`-LLL-reduced family `b : Fin (n + 1) → E` satisfies
`‖b 0‖ ≤ (√2)ⁿ · λ₁(span ℤ b)`. -/
private theorem norm_zero_le_sqrt_two_pow_mul_minimum {n : ℕ} {b : Fin (n + 1) → E}
    (hb : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) b) :
    ‖b 0‖ ≤ √2 ^ n * minimum (Submodule.span ℤ (Set.range b)) := by
  by_cases h0 : b 0 = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (minimum_nonneg _)
  · have hne : Submodule.span ℤ (Set.range b) ≠ ⊥ := fun h =>
      h0 ((Submodule.mem_bot ℤ).mp (h ▸ Submodule.subset_span ⟨0, rfl⟩))
    have hpos : 0 < √2 ^ n := pow_pos (Real.sqrt_pos.mpr (by norm_num)) _
    rw [← div_le_iff₀' hpos, le_minimum_iff hne]
    intro v hv hv0
    exact (div_le_iff₀' hpos).mpr (hb.norm_le_sqrt_two_pow_mul hv hv0)

/-- The first vector of a `3/4`-LLL-reduced `ℤ`-basis `b : Fin (n + 1) → L` satisfies
`‖b 0‖ ≤ (√2)ⁿ · √(n + 1) · nd_min(L)`. -/
theorem norm_zero_le_mul_minNormalizedDet {L : Submodule ℤ E} {n : ℕ}
    (b : Basis (Fin (n + 1)) ℤ L)
    (hb : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) (fun j => (b j : E))) :
    ‖(b 0 : E)‖ ≤ √2 ^ n * √(n + 1) * minNormalizedDet L := by
  set f : Fin (n + 1) → E := fun j => (b j : E)
  have hf0 : 0 < ‖gramSchmidt ℝ f 0‖ :=
    (gramSchmidt_bot ℝ f).symm ▸ norm_pos_iff.mpr fun h => b.ne_zero 0 (Subtype.ext h)
  have hdet : 0 < (Matrix.gram ℝ f).det := by
    rw [det_gram_eq_prod_norm_gramSchmidt_sq]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact Finset.prod_pos fun i _ => sq_pos_of_pos <| pos_of_mul_pos_right
      (hf0.trans_le (norm_gramSchmidt_le_two_rpow_mul hb (Fin.zero_le i)))
      (Real.rpow_nonneg (by norm_num) _)
  have hli : LinearIndependent ℝ f := Matrix.linearIndependent_of_det_gram_ne_zero hdet.ne'
  have hspanZ : Submodule.span ℤ (Set.range f) = L := by
    refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => (b j).property))
      fun x hx => ?_
    have hx' : x = ∑ j, b.repr ⟨x, hx⟩ j • f j := by
      simpa only [map_sum, map_zsmul, Submodule.coe_subtype] using
        congrArg L.subtype (b.sum_repr ⟨x, hx⟩).symm
    exact hx' ▸ Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set V := Submodule.span ℝ (L : Set E)
  have hspanR : Submodule.span ℝ (Set.range f) = V := by
    dsimp only [V]
    rw [← hspanZ]
    exact (Submodule.span_span_of_tower ℤ ℝ (Set.range f)).symm
  let bV : Basis (Fin (n + 1)) ℝ V := (Basis.span hli).map (LinearEquiv.ofEq _ _ hspanR)
  have : FiniteDimensional ℝ V := Module.Finite.of_basis bV
  have : Nontrivial V := ⟨⟨bV 0, 0, bV.ne_zero 0⟩⟩
  set M : Submodule ℤ V := Submodule.span ℤ (Set.range bV)
  have hmapM : M.map (V.subtype.restrictScalars ℤ) = L := by
    rw [Submodule.map_span, ← Set.range_comp, ← hspanZ]
    exact congrArg (Submodule.span ℤ) (congrArg Set.range (funext fun j => by simp [bV, f]))
  have hM0 : M ≠ ⊥ := ZLattice.ne_bot M
  have hrank : finrank ℤ M = n + 1 :=
    (ZLattice.rank ℝ M).trans ((finrank_eq_card_basis bV).trans (Fintype.card_fin _))
  have hnd := minimum_div_sqrt_finrank_le_minNormalizedDet hM0
  rw [hrank, Nat.cast_add, Nat.cast_one,
    div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))] at hnd
  calc ‖(b 0 : E)‖ ≤ √2 ^ n * minimum L :=
        (norm_zero_le_sqrt_two_pow_mul_minimum hb).trans_eq (by rw [hspanZ])
    _ ≤ √2 ^ n * minimum M := mul_le_mul_of_nonneg_left ((le_minimum_iff hM0).mpr fun w hw hw0 =>
        minimum_le_norm (hmapM ▸ Submodule.mem_map_of_mem hw) (by simpa using hw0)) (by positivity)
    _ ≤ √2 ^ n * (minNormalizedDet M * √(n + 1)) := mul_le_mul_of_nonneg_left hnd (by positivity)
    _ ≤ √2 ^ n * (minNormalizedDet L * √(n + 1)) := by
        gcongr
        exact (minNormalizedDet_le_minNormalizedDet_map hM0 V.subtype fun _ _ => le_rfl).trans_eq
          (congrArg minNormalizedDet hmapM)
    _ = √2 ^ n * √(n + 1) * minNormalizedDet L := by ring

/-- Non-vacuity witness on the standard `3/4`-LLL-reduced orthonormal basis of `ℤ²`. -/
private example :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let L := Submodule.span ℤ (Set.range e)
    ∃ b : Basis (Fin 2) ℤ L,
      Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)
        (fun j => (b j : EuclideanSpace ℝ (Fin 2))) ∧
      (2 : ℝ) ^ (-((2 : ℝ) - 1) / 4) * minNormalizedDet L ≤
        ‖gramSchmidt ℝ (fun j => (b j : EuclideanSpace ℝ (Fin 2))) 0‖ ∧
      ‖(b 0 : EuclideanSpace ℝ (Fin 2))‖ ≤ √2 ^ 1 * √(1 + 1) * minNormalizedDet L := by
  intro e L
  let b : Basis (Fin 2) ℤ L := Basis.span (e.linearIndependent.restrict_scalars' ℤ)
  have hb_eq (j : Fin 2) : (b j : EuclideanSpace ℝ (Fin 2)) = e j :=
    congrArg Subtype.val (Basis.span_apply _ j)
  have horth : Pairwise fun i j : Fin 2 =>
      ⟪(b i : EuclideanSpace ℝ (Fin 2)), (b j : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    intro i j hij
    rw [hb_eq, hb_eq]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 hij
  have he_norm (i : Fin 2) : ‖e i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i
  have he_orth {i j : Fin 2} (h : i ≠ j) : ⟪e i, e j⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 h
  have hgs (i : Fin 2) : gramSchmidt ℝ (fun j => (b j : EuclideanSpace ℝ (Fin 2))) i = e i := by
    rw [gramSchmidt_of_orthogonal ℝ horth]
    exact hb_eq i
  have hmu (i j : Fin 2) (hne : j ≠ i) :
      gramSchmidtCoeff ℝ (fun k => (b k : EuclideanSpace ℝ (Fin 2))) i j = 0 := by
    rw [gramSchmidtCoeff, hgs, hb_eq, he_orth hne, zero_div]
  have hred : Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)
      (fun j => (b j : EuclideanSpace ℝ (Fin 2))) := by
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · rw [hmu i j hij.ne, abs_zero]
      norm_num
    · rw [Cslib.Algorithms.LatticeReduction.ExchangeCondAt, hmu j i (by omega), zero_smul,
        add_zero, hgs, hgs, he_norm, he_norm]
      norm_num
  exact ⟨b, hred, rpow_mul_minNormalizedDet_le_norm_gramSchmidt b hred 0,
    by simpa using norm_zero_le_mul_minNormalizedDet b hred⟩

end ZLattice
