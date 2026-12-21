/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.WolfeGramProjection

import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Radon
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ordered-Field Wolfe, Kirchberger, Colorful Carathéodory, Tverberg, and Rado Theorems

Purely algebraic, zero-`Real` (`assert_not_exists Real`) proofs of five classical theorems of
discrete convex geometry over every linearly ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`):

1. Wolfe's (1976) minimum squared-distance simplex theorem (`exists_simplex_min_sqDist`),
2. Kirchberger's (1903) strict hyperplane separation theorem (`kirchberger_separation`),
3. Bárány's (1982) Colorful Carathéodory theorem (`colorful_caratheodory`),
4. Tverberg's theorem (1966/1981) for all `r ≥ 1` and `d ≥ 0` via Sarkaria's tensor-product
   reduction and Bárány–Onn's colorful Carathéodory argument (`tverberg_partition`), paired with a
   strictly injective `(r - 1)(d + 1)` sharpness counterexample
   (`exists_injective_no_tverberg_partition`), and
5. Rado's (1946) centerpoint theorem (`exists_rado_centerpoint`).

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.exists_simplex_min_sqDist`: Wolfe's rational
  minimum squared-distance simplex theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.kirchberger_separation`: Kirchberger's strict
  hyperplane separation theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.colorful_caratheodory`: Bárány's Colorful
  Carathéodory theorem over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.tverberg_partition`: Tverberg's theorem for every
  `r ≥ 1` and `d ≥ 0` over every ordered field `K`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_injective_no_tverberg_partition`: strictly
  injective `(r - 1)(d + 1)` sharpness counterexample for all `d, r ≥ 1`.
* `Cslib.Combinatorics.OrderedFieldConvexity.exists_rado_centerpoint`: Rado's centerpoint theorem
  with exact threshold `(n + d) / (d + 1)`.

## Implementation notes

The five primary headline theorems share this single defining module so that the results registry
entry `ordered-field-tverberg-barany-rado-kirchberger` records a single defining module. Heavy
Gram-matrix projection and hyperplane-separation primitives live in `WolfeGramProjection`.

## References

* P. Kirchberger, *Über Tschebyschefsche Annäherungsmethoden*, Math. Ann. 57:509–540, 1903
  [Kirchberger1903].
* E. Helly, *Über Mengen konvexer Körper mit gemeinschaftlichen Punkten*, Jahresber. DMV
  32:175–176, 1923.
* R. Rado, *A theorem on general measure*, J. London Math. Soc. 21:291–300, 1946 [Rado1946].
* H. Tverberg, *A generalization of Radon's theorem*, J. London Math. Soc. 41:123–128, 1966
  [Tverberg1966]; H. Tverberg, *A generalization of Radon's theorem II*, Bull. Austral. Math. Soc.
  24(3):321–325, 1981 [Tverberg1981].
* P. Wolfe, *Finding the nearest point in a polytope*, Math. Programming 11:128–149, 1976
  [Wolfe1976].
* I. Bárány, *A generalization of Carathéodory's theorem*, Discrete Math. 40:141–152, 1982
  [Barany1982].
* K. S. Sarkaria, *Tverberg's theorem via number fields*, Israel J. Math. 79:317–320, 1992
  [Sarkaria1992].
* I. Bárány and S. Onn, *Colourful linear programming and its relatives*, Math. Oper. Res.
  22:550–567, 1997 [BaranyOnn1997].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

universe u

section OrderedFieldHeadlines

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {d : ℕ}

/-! ### Shared Ordered-Field Convex-Combination Helpers -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Translating a convex combination by a constant vector `p` distributes over the weights. -/
private theorem sum_smul_sub_const {ι : Type*} {s : Finset ι} {w : ι → K} {v : ι → Fin d → K}
    (hsum : ∑ i ∈ s, w i = 1) (p : Fin d → K) :
    (∑ i ∈ s, w i • (v i - p)) = (∑ i ∈ s, w i • v i) - p := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Inner product with a weighted sum of vectors equals the weighted sum of inner products. -/
private theorem dotProduct_sum_smul {ι : Type*} {s : Finset ι} (a : Fin d → K)
    (w : ι → K) (v : ι → Fin d → K) :
    dotProduct a (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i * dotProduct a (v i) := by
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [dotProduct_smul, smul_eq_mul]

/-- Convex-combination lower bound: if `c ≤ f i` on `s`, then `c ≤ ∑ w i * f i`. -/
private theorem le_sum_mul_of_forall_le {ι : Type*} {s : Finset ι} {w f : ι → K} {c : K}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hle : ∀ i ∈ s, c ≤ f i) :
    c ≤ ∑ i ∈ s, w i * f i := by
  calc c = ∑ i ∈ s, w i * c := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ i ∈ s, w i * f i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hw_nn i hi)

/-- Convex-combination upper bound: if `f i ≤ c` on `s`, then `∑ w i * f i ≤ c`. -/
private theorem sum_mul_le_of_forall_le {ι : Type*} {s : Finset ι} {w f : ι → K} {c : K}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hle : ∀ i ∈ s, f i ≤ c) :
    ∑ i ∈ s, w i * f i ≤ c := by
  calc ∑ i ∈ s, w i * f i ≤ ∑ i ∈ s, w i * c :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hle i hi) (hw_nn i hi)
    _ = c := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Strict convexity monotonicity: if `c < f i` on all of `s`, then `c < ∑ w i * f i` for any
probability weight vector `w` on `s`. -/
private theorem lt_sum_mul_of_forall_lt {ι : Type*} {s : Finset ι} {w f : ι → K} {c : K}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1) (hgt : ∀ i ∈ s, c < f i) :
    c < ∑ i ∈ s, w i * f i := by
  have hpos_ex : ∃ i ∈ s, 0 < w i := by
    by_contra hall
    push Not at hall
    exact zero_ne_one ((Finset.sum_eq_zero fun i hi =>
      le_antisymm (hall i hi) (hw_nn i hi)).symm.trans hw_sum)
  calc c = ∑ i ∈ s, w i * c := by rw [← Finset.sum_mul, hw_sum, one_mul]
    _ < ∑ i ∈ s, w i * f i := by
        obtain ⟨i₀, hi₀, hw₀⟩ := hpos_ex
        exact Finset.sum_lt_sum
          (fun i hi => mul_le_mul_of_nonneg_left (hgt i hi).le (hw_nn i hi))
          ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hgt i₀ hi₀) hw₀⟩

/-- Every point of `convexHull K S` in `K^d` is a convex combination of `d + 1` points of `S`. -/
private theorem caratheodory_fin_of_mem_convexHull {S : Set (Fin d → K)} {x : Fin d → K}
    (hx : x ∈ convexHull K S) :
    ∃ (p : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, p i ∈ S) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ x = ∑ i, w i • p i := by
  obtain ⟨ι, _, z, w, hrest⟩ := eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨hz_range, h_aff, hw_pos, hw_sum, hw_eq⟩ := hrest
  have hcard_le : Fintype.card ι ≤ d + 1 := by
    calc Fintype.card ι
        ≤ Module.finrank K (vectorSpan K (Set.range z)) + 1 := h_aff.card_le_finrank_succ
      _ ≤ Module.finrank K (Fin d → K) + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = d + 1 := by rw [Module.finrank_fin_fun]
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hw_sum
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pPad : Fin (d + 1) → Fin d → K := fun i =>
    if h : i.val < Fintype.card ι then z (e ⟨i.val, h⟩) else z (e ⟨0, hcard_pos⟩)
  let wPad : Fin (d + 1) → K := fun i =>
    if h : i.val < Fintype.card ι then w (e ⟨i.val, h⟩) else 0
  have hpad {M : Type u} [AddCommMonoid M] (f : ι → M) :
      ∑ i : Fin (d + 1), (if h : i.val < Fintype.card ι then f (e ⟨i.val, h⟩) else 0) =
        ∑ a : ι, f a := by
    rw [← e.sum_comp f]
    refine (Finset.sum_of_injOn (fun j : Fin (Fintype.card ι) => Fin.castLE hcard_le j)
      (fun _ _ _ _ h => Fin.castLE_injective hcard_le h) (fun _ _ => mem_univ _)
      (fun i _ hi => dite_eq_right fun hlt => hi ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp [j.isLt])).symm
  refine ⟨pPad, wPad, fun i => ?_, fun i => ?_, (hpad w).trans hw_sum, ?_⟩
  · dsimp only [pPad]
    split_ifs <;> exact hz_range ⟨_, rfl⟩
  · dsimp only [wPad]
    split_ifs
    · exact (hw_pos _).le
    · exact le_rfl
  · rw [← hw_eq, ← hpad (fun a => w a • z a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [wPad, pPad]
    split_ifs <;> simp

/-! ### Wolfe's Theorem and Kirchberger's Separation Theorem -/

/-- Wolfe's (1976) rational Gram-matrix minimum squared-distance simplex theorem over every
linearly ordered field `K`. -/
theorem exists_simplex_min_sqDist {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → Fin d → K) (p : Fin d → K) :
    ∃ (q : Fin d → K), InIndexedHull v univ q ∧
      (∀ i : Fin k, dotProduct (q - p) (q - p) ≤ dotProduct (q - p) (v i - p)) ∧
      ∀ y : Fin d → K, InIndexedHull v univ y →
        dotProduct (q - p) (q - p) ≤ dotProduct (y - p) (y - p) := by
  let v' : Fin k → Fin d → K := fun i => v i - p
  obtain ⟨q', hq', hvar⟩ := exists_simplex_min_sqDist_origin hk v'
  obtain ⟨w, hw_nn, hw_sum, hq'_eq⟩ := hq'
  let q : Fin d → K := q' + p
  have hqp : q - p = q' := add_sub_cancel_right q' p
  refine ⟨q, ⟨w, hw_nn, hw_sum, ?_⟩, fun i => hqp.symm ▸ hvar i, ?_⟩
  · dsimp only [q, v'] at hq'_eq ⊢
    rw [hq'_eq, sum_smul_sub_const hw_sum p, sub_add_cancel]
  · intro y ⟨wy, hwy_nn, hwy_sum, hy_eq⟩
    rw [hqp]
    have hdot_ge : sqNorm q' ≤ dotProduct q' (y - p) := by
      rw [hy_eq, ← sum_smul_sub_const hwy_sum p, dotProduct_sum_smul]
      exact le_sum_mul_of_forall_le hwy_nn hwy_sum fun i _ => hvar i
    have hsq_exp : sqNorm (y - p) =
        sqNorm q' + 2 * (dotProduct q' (y - p) - sqNorm q') + sqNorm ((y - p) - q') := by
      sum_ring [sqNorm, dotProduct, Pi.sub_apply]
    have hnn : 0 ≤ sqNorm ((y - p) - q') := by
      unfold sqNorm dotProduct
      exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact (by linarith : sqNorm q' ≤ sqNorm (y - p))

/-- Rescaling a strict separating hyperplane `(a, γ)` for `(A ∩ T, B ∩ T)` to a unit-margin
point in the dual Helly halfspaces `{v : K^{d+1} | ⟨a', x⟩ + 1 ≤ γ'}` / `{γ' + 1 ≤ ⟨a', y⟩}`. -/
private theorem kirchberger_dual_witness {n : ℕ} {A B : Finset (Fin d → K)}
    (e : Fin n ≃ ↥(A ∪ B)) {S : Finset (Fin n)} (hSne : S.Nonempty)
    (hsep : StrictlySeparated (A ∩ S.image fun i => (e i).val) (B ∩ S.image fun i => (e i).val)) :
    ∃ v : Fin (d + 1) → K, ∀ i ∈ S,
      if (e i).val ∈ A then
        dotProduct (fun j : Fin d => v j.castSucc) (e i).val + 1 ≤ v (Fin.last d)
      else
        v (Fin.last d) + 1 ≤ dotProduct (fun j : Fin d => v j.castSucc) (e i).val := by
  let T : Finset (Fin d → K) := S.image fun i => (e i).val
  obtain ⟨a, γ, hAsep, hBsep⟩ := hsep
  let gap (i : Fin n) : K :=
    if (e i).val ∈ A then γ - dotProduct a (e i).val else dotProduct a (e i).val - γ
  obtain ⟨δ, hδ_mem, hδ_min⟩ := Finset.exists_min_image (S.image gap) id (hSne.image _)
  have hδ_pos : 0 < δ := by
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hδ_mem
    have hiT : (e i).val ∈ T := mem_image_of_mem _ hiS
    dsimp only [gap]
    split_ifs with hiA
    · exact sub_pos.mpr (hAsep _ (mem_inter.mpr ⟨hiA, hiT⟩))
    · exact sub_pos.mpr
        (hBsep _ (mem_inter.mpr ⟨(mem_union.mp (e i).property).resolve_left hiA, hiT⟩))
  let v : Fin (d + 1) → K := Fin.snoc (δ⁻¹ • a) (δ⁻¹ * γ)
  have hscale {x y : K} (h : δ ≤ x - y) : δ⁻¹ * y + 1 ≤ δ⁻¹ * x := by
    have hm := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ_pos.le)
    rw [inv_mul_cancel₀ hδ_pos.ne', mul_sub] at hm
    linarith
  refine ⟨v, fun i hiS => ?_⟩
  have hle_gap : δ ≤ gap i := hδ_min _ (mem_image_of_mem _ hiS)
  have hdot_v : dotProduct (fun j : Fin d => v j.castSucc) (e i).val =
      δ⁻¹ * dotProduct a (e i).val := by
    rw [show (fun j : Fin d => v j.castSucc) = δ⁻¹ • a from funext fun j => Fin.snoc_castSucc _ _ j,
      smul_dotProduct, smul_eq_mul]
  have hvlast : v (Fin.last d) = δ⁻¹ * γ := Fin.snoc_last _ _
  dsimp only [gap] at hle_gap
  split_ifs at hle_gap ⊢ <;> rw [hdot_v, hvlast] <;> exact hscale hle_gap

/-- Kirchberger's (1903) Strict Hyperplane Separation Theorem over every linearly ordered field. -/
theorem kirchberger_separation (A B : Finset (Fin d → K)) :
    (Disjoint (convexHull K (A : Set (Fin d → K))) (convexHull K (B : Set (Fin d → K))) ↔
      StrictlySeparated A B) ∧
    (StrictlySeparated A B ↔
      ∀ S ⊆ A ∪ B, S.card ≤ d + 2 → StrictlySeparated (A ∩ S) (B ∩ S)) := by
  refine ⟨strictlySeparated_iff_disjoint_hull A B, ⟨?_, ?_⟩⟩
  · rintro ⟨a, γ, hA, hB⟩ S _ _
    exact ⟨a, γ, fun x hx => hA x (mem_inter.mp hx).1, fun y hy => hB y (mem_inter.mp hy).1⟩
  · intro hsub
    by_cases hAB_le : (A ∪ B).card ≤ d + 2
    · simpa only [inter_eq_left.mpr subset_union_left, inter_eq_left.mpr subset_union_right] using
        hsub (A ∪ B) Subset.rfl hAB_le
    · have hAdisjB : Disjoint A B := disjoint_left.mpr fun x hxA hxB => by
        obtain ⟨a, γ, h1, h2⟩ := hsub {x} (singleton_subset_iff.mpr (mem_union_left B hxA))
          (by simp)
        linarith [h1 x (mem_inter.mpr ⟨hxA, mem_singleton_self x⟩),
          h2 x (mem_inter.mpr ⟨hxB, mem_singleton_self x⟩)]
      let U := A ∪ B
      let n := U.card
      have hn : Module.finrank K (Fin (d + 1) → K) + 1 ≤ (univ : Finset (Fin n)).card := by
        rw [Module.finrank_fin_fun, card_univ, Fintype.card_fin]
        dsimp only [n, U]
        omega
      let e : Fin n ≃ U := (Fintype.equivFinOfCardEq (by simp [n])).symm
      let F : Fin n → Set (Fin (d + 1) → K) := fun i =>
        if (e i).val ∈ A then
          {v | dotProduct (fun j : Fin d => v j.castSucc) (e i).val + 1 ≤ v (Fin.last d)}
        else
          {v | v (Fin.last d) + 1 ≤ dotProduct (fun j : Fin d => v j.castSucc) (e i).val}
      have hconv : ∀ i ∈ (univ : Finset (Fin n)), Convex K (F i) := fun i _ v₁ hv₁ v₂ hv₂ t₁ t₂ ht₁
          ht₂ hsum => by
        dsimp only [F] at hv₁ hv₂ ⊢
        have hdot : dotProduct (fun j : Fin d => (t₁ • v₁ + t₂ • v₂) j.castSucc) (e i).val =
            t₁ * dotProduct (fun j : Fin d => v₁ j.castSucc) (e i).val +
              t₂ * dotProduct (fun j : Fin d => v₂ j.castSucc) (e i).val := by
          sum_ring [dotProduct, Pi.add_apply, Pi.smul_apply]
        split_ifs at hv₁ hv₂ ⊢ <;>
        · simp only [Set.mem_ofPred_eq] at hv₁ hv₂ ⊢
          rw [hdot, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          nlinarith
      have hhelly_sub : ∀ S ⊆ (univ : Finset (Fin n)),
          S.card = Module.finrank K (Fin (d + 1) → K) + 1 → (⋂ i ∈ S, F i).Nonempty := by
        intro S _ hScard
        rw [Module.finrank_fin_fun] at hScard
        have hTU : S.image (fun i => (e i).val) ⊆ U := fun _ hx => by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx
          exact (e i).property
        obtain ⟨v, hv⟩ := kirchberger_dual_witness e (card_pos.mp (by omega))
          (hsub _ hTU (card_image_le.trans (by omega)))
        exact ⟨v, Set.mem_iInter₂.mpr fun i hiS => by
          have hvi := hv i hiS
          dsimp only [F]
          split_ifs with hA <;> simpa only [hA, ↓reduceIte, Set.mem_ofPred_eq] using hvi⟩
      obtain ⟨v, hv⟩ := Convex.helly_theorem hn hconv hhelly_sub
      refine ⟨fun j : Fin d => v j.castSucc, v (Fin.last d), fun x hxA => ?_, fun y hyB => ?_⟩
      · have hvi := Set.mem_iInter₂.mp hv (e.symm ⟨x, mem_union_left B hxA⟩) (mem_univ _)
        simp only [F, e.apply_symm_apply, hxA, ↓reduceIte, Set.mem_ofPred_eq] at hvi
        linarith
      · have hvi := Set.mem_iInter₂.mp hv (e.symm ⟨y, mem_union_right A hyB⟩) (mem_univ _)
        simp only [F, e.apply_symm_apply, disjoint_right.mp hAdisjB hyB, ↓reduceIte,
          Set.mem_ofPred_eq] at hvi
        linarith

/-! ### Bárány's Colorful Carathéodory Theorem -/

/-- On a `(d + 1)`-point simplex in `K^d` whose minimum-norm point `q` is nonzero, `q` lies in a
proper facet: some vertex receives weight `0`. -/
private theorem exists_zero_weight_of_min_simplex {v : Fin (d + 1) → Fin d → K} {q : Fin d → K}
    (hq_ne : q ≠ 0) (hq_hull : InIndexedHull v univ q)
    (hq_var : ∀ i : Fin (d + 1), sqNorm q ≤ dotProduct q (v i)) :
    ∃ (i₀ : Fin (d + 1)) (w₁ : Fin (d + 1) → K),
      w₁ i₀ = 0 ∧ (∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = 1) ∧ q = ∑ i, w₁ i • v i := by
  have hq_pos : 0 < sqNorm q := sqNorm_pos_of_ne_zero hq_ne
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hw₀_eq⟩ := hq_hull
  by_cases h0 : ∃ i₀, w₀ i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := h0
    exact ⟨i₀, w₀, hi₀, fun i => hw₀_nn i (mem_univ i), hw₀_sum, hw₀_eq⟩
  · push Not at h0
    have hall_eq : ∀ i : Fin (d + 1), dotProduct q (v i) = sqNorm q := fun i => by_contra fun hne =>
      lt_irrefl (sqNorm q) <| by
        calc sqNorm q = ∑ j : Fin (d + 1), w₀ j * sqNorm q := by
              rw [← Finset.sum_mul, hw₀_sum, one_mul]
          _ < ∑ j : Fin (d + 1), w₀ j * dotProduct q (v j) :=
              Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hq_var j)
                (hw₀_nn j (mem_univ j)))
                ⟨i, mem_univ _, mul_lt_mul_of_pos_left
                  (lt_of_le_of_ne (hq_var i) (Ne.symm hne))
                  (lt_of_le_of_ne (hw₀_nn i (mem_univ i)) (Ne.symm (h0 i)))⟩
          _ = sqNorm q := by rw [← dotProduct_sum_smul, ← hw₀_eq, sqNorm]
    let φ : (Fin d → K) →ₗ[K] K :=
      { toFun := dotProduct q, map_add' := dotProduct_add q, map_smul' := fun _ _ => by simp }
    let H : Submodule K (Fin d → K) := LinearMap.ker φ
    have hrank_lt : Module.finrank K H < Module.finrank K (Fin d → K) :=
      Submodule.finrank_lt fun htop => hq_pos.ne' (LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top))
    let L : (Fin d → K) →ₗ[K] H :=
      { toFun := fun c => ⟨∑ j : Fin d, c j • (v j.succ - v 0), by
          simp only [H, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sum]
          exact Finset.sum_eq_zero fun j _ => by
            rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hall_eq j.succ, hall_eq 0,
              sub_self, mul_zero]⟩
        map_add' := fun _ _ => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun _ _ => Subtype.ext (by simp [mul_smul, Finset.smul_sum]) }
    obtain ⟨c, hc_mem, hc_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank_lt)
    have hc_vec : ∑ j : Fin d, c j • (v j.succ - v 0) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hc_mem)
    let cFull : Fin (d + 1) → K := Fin.cons (-(∑ j : Fin d, c j)) c
    have hcFull_sum : ∑ i : Fin (d + 1), cFull i = 0 := by
      simp [Fin.sum_univ_succ, cFull]
    have hcFull_vec : ∑ i : Fin (d + 1), cFull i • v i = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_neg_add] at hc_vec
      simpa only [Fin.sum_univ_succ, cFull, Fin.cons_zero, Fin.cons_succ, neg_smul] using hc_vec
    have hcFull_ne : ∃ i ∈ (univ : Finset (Fin (d + 1))), cFull i ≠ 0 := by_contra fun hall =>
      hc_ne (funext fun j => not_not.mp fun hj => hall ⟨j.succ, mem_univ _, hj⟩)
    obtain ⟨i₀, w₁, _, hw₁_i₀, hrest⟩ :=
      exists_caratheodory_drop hw₀_nn hw₀_sum hcFull_sum hcFull_vec hcFull_ne
    obtain ⟨hw₁_nn, hw₁_sum, hw₁_vec⟩ := hrest
    exact ⟨i₀, w₁, hw₁_i₀, fun i => hw₁_nn i (mem_univ i), hw₁_sum, hw₀_eq.trans hw₁_vec.symm⟩

/-- Origin case (`p = 0`) of Bárány's Colorful Carathéodory theorem over every ordered field `K`. -/
private theorem colorful_caratheodory_origin (C' : Fin (d + 1) → Set (Fin d → K))
    (hC' : ∀ i, (0 : Fin d → K) ∈ convexHull K (C' i)) :
    ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, c i ∈ C' i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (0 : Fin d → K) = ∑ i, w i • c i := by
  choose pts wt hpts_mem hwt_nn hwt_sum hwt_zero using
    fun i => caratheodory_fin_of_mem_convexHull (hC' i)
  let σType := Fin (d + 1) → Fin (d + 1)
  let vOf (σ : σType) : Fin (d + 1) → Fin d → K := fun i => pts i (σ i)
  choose qOf hq_hull hq_var hq_min using fun σ : σType => by
    simpa only [sub_zero] using exists_simplex_min_sqDist (Nat.succ_pos d) (vOf σ) 0
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image (univ : Finset σType)
    (fun σ => sqNorm (qOf σ)) ⟨fun _ => 0, mem_univ _⟩
  have hq₀_zero : qOf σ₀ = 0 := by
    by_contra hq_ne
    have hq_pos : 0 < sqNorm (qOf σ₀) := sqNorm_pos_of_ne_zero hq_ne
    obtain ⟨i₀, w₁, hw₁_i₀, hw₁_nn, hrest⟩ :=
      exists_zero_weight_of_min_simplex hq_ne (hq_hull σ₀) (hq_var σ₀)
    obtain ⟨hw₁_sum, hw₁_eq⟩ := hrest
    have hex_neg : ∃ j₀ : Fin (d + 1), dotProduct (qOf σ₀) (pts i₀ j₀) < sqNorm (qOf σ₀) := by
      by_contra hall
      push Not at hall
      have hle : sqNorm (qOf σ₀) ≤ dotProduct (qOf σ₀) (∑ j, wt i₀ j • pts i₀ j) := by
        rw [dotProduct_sum_smul]
        exact le_sum_mul_of_forall_le (fun j _ => hwt_nn i₀ j) (hwt_sum i₀) fun j _ => hall j
      rw [← hwt_zero i₀, dotProduct_zero] at hle
      linarith
    obtain ⟨j₀, hj₀⟩ := hex_neg
    let σ₁ : σType := Function.update σ₀ i₀ j₀
    obtain ⟨t₀, ht₀_pos, ht₀_le, hy_sq⟩ := exists_lineSearch_sqNorm_lt hj₀
    have hq_σ₁ : qOf σ₀ = ∑ i, w₁ i • vOf σ₁ i := hw₁_eq.trans <|
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i = i₀
        · simp [hi, hw₁_i₀]
        · simp [vOf, σ₁, Function.update_of_ne hi]
    have hy_hull : InIndexedHull (vOf σ₁) univ ((1 - t₀) • qOf σ₀ + t₀ • pts i₀ j₀) := by
      rw [show pts i₀ j₀ = vOf σ₁ i₀ by simp [vOf, σ₁]]
      exact inIndexedHull_lineSegment ⟨w₁, fun i _ => hw₁_nn i, hw₁_sum, hq_σ₁⟩
        ht₀_pos.le (by linarith)
    have hle1 : sqNorm (qOf σ₁) ≤ sqNorm ((1 - t₀) • qOf σ₀ + t₀ • pts i₀ j₀) :=
      hq_min σ₁ _ hy_hull
    linarith [hσ₀_min σ₁ (mem_univ σ₁)]
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hq_hull σ₀
  exact ⟨vOf σ₀, w, fun i => hpts_mem i (σ₀ i), fun i => hw_nn i (mem_univ i), hw_sum,
    hq₀_zero ▸ hw_eq⟩

/-- Bárány's (1982) Colorful Carathéodory Theorem over every linearly ordered field `K`. -/
theorem colorful_caratheodory (C : Fin (d + 1) → Set (Fin d → K)) (p : Fin d → K)
    (hp : ∀ i : Fin (d + 1), p ∈ convexHull K (C i)) :
    ∃ (c : Fin (d + 1) → Fin d → K) (w : Fin (d + 1) → K),
      (∀ i, c i ∈ C i) ∧ (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ p = ∑ i, w i • c i := by
  let C' : Fin (d + 1) → Set (Fin d → K) := fun i => (fun x => x - p) '' C i
  have hC' : ∀ i, (0 : Fin d → K) ∈ convexHull K (C' i) := fun i => by
    obtain ⟨q, w, hq, hw_nn, hw⟩ := caratheodory_fin_of_mem_convexHull (hp i)
    rw [show (0 : Fin d → K) = ∑ j : Fin (d + 1), w j • (q j - p) by
      rw [sum_smul_sub_const hw.1 p, ← hw.2, sub_self]]
    exact sum_smul_mem_convexHull (fun j _ => ⟨q j, hq j, rfl⟩) (fun j _ => hw_nn j) hw.1
  obtain ⟨c', w, hc'_mem, hw_nn, hw⟩ := colorful_caratheodory_origin C' hC'
  choose c hc_mem hc_eq using hc'_mem
  refine ⟨c, w, hc_mem, hw_nn, hw.1, ?_⟩
  have hc'_sum : ∑ i, w i • c' i = (∑ i, w i • c i) - p := by
    rw [Finset.sum_congr rfl fun i _ => by rw [← hc_eq i], sum_smul_sub_const hw.1 p]
  exact (sub_eq_zero.mp (hc'_sum ▸ hw.2.symm)).symm

/-! ### Sarkaria–Bárány–Onn Tverberg Theorem, Sharpness, and Rado's Centerpoint -/

/-- Centered simplex vectors `v : Fin r → Fin (r - 1) → K` for Sarkaria's tensor-product proof of
Tverberg's theorem. -/
private def sarkariaSimplexVec (K : Type u) [Field K] (r : ℕ) (k : Fin r) (a : Fin (r - 1)) : K :=
  if k.val < r - 1 then (if a.val = k.val then 1 else 0) else -1

/-- The centered simplex vectors `sarkariaSimplexVec K r` have vanishing coordinate sums and only
constant linear dependencies. -/
private theorem sarkaria_simplex_sum_and_ker {r : ℕ} (hr : 2 ≤ r) :
    (∀ a : Fin (r - 1), ∑ k : Fin r, sarkariaSimplexVec K r k a = 0) ∧
    (∀ α : Fin r → K, (∀ a : Fin (r - 1), ∑ k : Fin r, α k * sarkariaSimplexVec K r k a = 0) →
      ∀ k : Fin r, α k = α ⟨r - 1, by omega⟩) := by
  have hpair_eval (α : Fin r → K) (a : Fin (r - 1)) :
      ∑ k : Fin r, α k * sarkariaSimplexVec K r k a =
        α ⟨a.val, by omega⟩ - α ⟨r - 1, by omega⟩ := by
    let ka : Fin r := ⟨a.val, by omega⟩
    let kl : Fin r := ⟨r - 1, by omega⟩
    have hne : ka ≠ kl := fun h => (Nat.ne_of_lt a.isLt) (congrArg Fin.val h)
    rw [show ∑ k : Fin r, α k * sarkariaSimplexVec K r k a =
        α ka * sarkariaSimplexVec K r ka a + α kl * sarkariaSimplexVec K r kl a by
      rw [← Finset.sum_pair (f := fun k => α k * sarkariaSimplexVec K r k a) hne]
      refine (Finset.sum_subset (subset_univ _) fun k _ hnot => ?_).symm
      simp only [mem_insert, mem_singleton, not_or] at hnot
      have hk_lt : k.val < r - 1 := by
        have := k.isLt
        have : k.val ≠ r - 1 := fun h => hnot.2 (Fin.ext h)
        omega
      simp [sarkariaSimplexVec, hk_lt, show a.val ≠ k.val from fun h => hnot.1 (Fin.ext h.symm)]]
    simp [sarkariaSimplexVec, ka, kl, a.isLt]
    ring
  refine ⟨fun a => by simpa using hpair_eval (fun _ => 1) a, fun α hα k => ?_⟩
  by_cases hkm : k.val < r - 1
  · linarith [hpair_eval α ⟨k.val, hkm⟩ ▸ hα ⟨k.val, hkm⟩]
  · have := k.isLt
    exact congrArg α (Fin.ext (show k.val = r - 1 by omega))

/-- Tverberg's Theorem (1966/1981; Sarkaria 1992; Bárány–Onn 1997) over every linearly ordered
field `K`, for every `r ≥ 1` (prime powers and composites alike) and every `d ≥ 0`. -/
theorem tverberg_partition {r : ℕ} (hr : 1 ≤ r)
    (p : Fin ((r - 1) * (d + 1) + 1) → Fin d → K) :
    ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1))) (z : Fin d → K),
      (∀ k : Fin r, (P k).Nonempty) ∧
      (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
      ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨fun _ => univ, p ⟨0, by omega⟩, fun _ => ⟨⟨0, by omega⟩, mem_univ _⟩,
      fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne, fun _ =>
        ⟨fun _ => 1, fun _ _ => zero_le_one, by simp, ?_⟩⟩
    exact ((Finset.sum_eq_single ⟨0, by omega⟩
      (fun i _ hi => absurd (Fin.ext (Nat.lt_one_iff.mp (by simpa using i.isLt))) hi)
      (fun h => absurd (mem_univ _) h)).trans (one_smul K (p ⟨0, by omega⟩))).symm
  · have hr2 : 2 ≤ r := by omega
    let m := r - 1
    let D := m * (d + 1)
    let N := D + 1
    let v : Fin r → Fin m → K := sarkariaSimplexVec K r
    obtain ⟨hv_sum, hv_ker⟩ := sarkaria_simplex_sum_and_ker (K := K) hr2
    let pHat : Fin N → Fin (d + 1) → K := fun i => Fin.cons 1 (p i)
    let ten (k : Fin r) (i : Fin N) : Fin D → K := fun idx =>
      v k (finProdFinEquiv.symm idx).1 * pHat i (finProdFinEquiv.symm idx).2
    let C : Fin N → Set (Fin D → K) := fun i => Set.range fun k : Fin r => ten k i
    have hr_pos : (0 : K) < (r : K) := Nat.cast_pos.mpr (by omega)
    have h0_mem : ∀ i : Fin N, (0 : Fin D → K) ∈ convexHull K (C i) := fun i => by
      rw [show (0 : Fin D → K) = ∑ k : Fin r, ((1 : K) / (r : K)) • ten k i from funext fun idx =>
        by
          simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ten]
          rw [show ∑ k : Fin r, (1 : K) / (r : K) * (v k (finProdFinEquiv.symm idx).1 *
              pHat i (finProdFinEquiv.symm idx).2) =
              ((1 : K) / (r : K) * pHat i (finProdFinEquiv.symm idx).2) *
                ∑ k : Fin r, v k (finProdFinEquiv.symm idx).1 by sum_ring, hv_sum, mul_zero]]
      exact sum_smul_mem_convexHull (fun k _ => ⟨k, rfl⟩)
        (fun _ _ => div_nonneg zero_le_one hr_pos.le)
        (by rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one_div_cancel hr_pos.ne'])
    obtain ⟨c, w, hc_mem, hw_nn, hw⟩ := colorful_caratheodory C 0 h0_mem
    choose col hcol using hc_mem
    let P : Fin r → Finset (Fin N) := fun k => univ.filter fun i => col i = k
    have hcoord (b : Fin (d + 1)) (k : Fin r) :
        ∑ i ∈ P k, w i * pHat i b = ∑ i ∈ P ⟨m, by omega⟩, w i * pHat i b :=
      hv_ker (fun k => ∑ i ∈ P k, w i * pHat i b) (fun a => by
        have hidx := congrFun hw.2 (finProdFinEquiv (a, b))
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hidx
        calc ∑ k : Fin r, (∑ i ∈ P k, w i * pHat i b) * v k a
            = ∑ k : Fin r, ∑ i ∈ P k, w i * (v (col i) a * pHat i b) :=
              (by sum_ring : _ = ∑ k : Fin r, ∑ i ∈ P k, w i * (v k a * pHat i b)).trans
                (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ hi => by
                  rw [(mem_filter.mp hi).2])
          _ = ∑ i : Fin N, w i * c i (finProdFinEquiv (a, b)) :=
              (Finset.sum_fiberwise_of_maps_to (g := col) (t := univ) (fun _ _ => mem_univ _) _)
                |>.trans (Finset.sum_congr rfl fun i _ => by
                  rw [← hcol i]
                  simp only [ten, Equiv.symm_apply_apply])
          _ = 0 := hidx.symm) k
    have hS_eq (k : Fin r) : ∑ i ∈ P k, w i = (1 : K) / (r : K) := by
      have hall (k' : Fin r) : ∑ i ∈ P k', w i = ∑ i ∈ P ⟨m, by omega⟩, w i := by
        simpa [pHat] using hcoord 0 k'
      have htot := (Finset.sum_fiberwise_of_maps_to (g := col) (t := univ)
        (fun _ _ => mem_univ _) w).trans hw.1
      rw [hall k, eq_div_iff hr_pos.ne', mul_comm]
      simpa [Finset.sum_const, card_univ, nsmul_eq_mul] using
        (Finset.sum_congr rfl fun k' _ => (hall k').symm).trans htot
    refine ⟨P, ∑ i ∈ P ⟨m, by omega⟩, ((r : K) * w i) • p i, fun k => by_contra fun hemp =>
        (div_pos zero_lt_one hr_pos).ne (by
          simpa only [not_nonempty_iff_eq_empty.mp hemp, sum_empty] using hS_eq k),
      fun k₁ k₂ hne => disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2), fun k =>
        ⟨fun i => (r : K) * w i, fun i _ => mul_nonneg hr_pos.le (hw_nn i),
          by rw [← Finset.mul_sum, hS_eq k, mul_one_div_cancel hr_pos.ne'], funext fun j => by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
            exact congrArg ((r : K) * ·) (by simpa [pHat] using (hcoord j.succ k).symm)⟩⟩

/-- Small distinct perturbation `ε c = (c + 1) / (2 r (d + 1))` for the Tverberg sharpness
construction. -/
private def tverbergSharpEps (K : Type u) [Field K] (d r : ℕ) (c : Fin (r - 1)) : K :=
  ((c.val + 1 : ℕ) : K) / ((2 * r * (d + 1) : ℕ) : K)

/-- Point `(c, cl)` in the `(d + 1)`-cluster Tverberg sharpness family near `0` and the `d`
standard basis vectors. -/
private def tverbergSharpClusterPt (K : Type u) [Field K] (d r : ℕ)
    (c : Fin (r - 1)) (cl : Fin (d + 1)) : Fin d → K :=
  Fin.cases (fun _ => tverbergSharpEps K d r c)
    (fun j₀ t => if t = j₀ then 1 + tverbergSharpEps K d r c else 0) cl

/-- Flattened `(r - 1)(d + 1)`-point family witnessing Tverberg sharpness. -/
private def tverbergSharpFamily (K : Type u) [Field K] (d r : ℕ) :
    Fin ((r - 1) * (d + 1)) → Fin d → K := fun idx =>
  tverbergSharpClusterPt K d r (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Perturbed `(d + 1)`-cluster point family of size `(r - 1)(d + 1)` witnessing Tverberg sharpness:
distinct perturbations near the origin and the `d` standard basis vectors are injective and bounded
inside `(0, 1 / (2 (d + 1)))`. -/
private theorem tverberg_sharp_clusters_spec (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) :
    (∀ c : Fin (r - 1), 0 < tverbergSharpEps K d r c) ∧
    (∀ c : Fin (r - 1), tverbergSharpEps K d r c < (1 : K) / ((2 * (d + 1) : ℕ) : K)) ∧
    Function.Injective (tverbergSharpFamily K d r) := by
  let D : K := ((2 * r * (d + 1) : ℕ) : K)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (by nlinarith)
  have hε_pos (c : Fin (r - 1)) : 0 < tverbergSharpEps K d r c :=
    div_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hD_pos
  have hε_lt (c : Fin (r - 1)) :
      tverbergSharpEps K d r c < (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
    rw [tverbergSharpEps, div_lt_div_iff₀ hD_pos (Nat.cast_pos.mpr (by omega)), one_mul]
    have hnat : (c.val + 1) * (2 * (d + 1)) < 2 * r * (d + 1) := by
      have : c.val + 1 < r := by
        have := c.isLt
        omega
      nlinarith
    dsimp only [D]
    exact_mod_cast hnat
  have hε_lt1 (c : Fin (r - 1)) : tverbergSharpEps K d r c < 1 :=
    (hε_lt c).trans <| (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega :
      1 < 2 * (d + 1)))
  have hε_inj : Function.Injective (tverbergSharpEps K d r) := fun c₁ c₂ h =>
    Fin.ext <| Nat.succ.inj <| Nat.cast_injective (R := K) <|
      mul_right_cancel₀ hD_pos.ne' ((div_eq_div_iff hD_pos.ne' hD_pos.ne').mp h)
  have hpt_inj (c₁ c₂ : Fin (r - 1)) (cl₁ cl₂ : Fin (d + 1)) :
      tverbergSharpClusterPt K d r c₁ cl₁ = tverbergSharpClusterPt K d r c₂ cl₂ →
        c₁ = c₂ ∧ cl₁ = cl₂ := by
    refine Fin.cases ?_ (fun j₁ => ?_) cl₁ <;> refine Fin.cases ?_ (fun j₂ => ?_) cl₂ <;> intro h
    · exact ⟨hε_inj (by simpa [tverbergSharpClusterPt] using congrFun h ⟨0, hd⟩), rfl⟩
    · have hc := congrFun h j₂
      simp only [tverbergSharpClusterPt, Fin.cases_zero, Fin.cases_succ, ↓reduceIte] at hc
      linarith [hε_lt1 c₁, hε_pos c₂]
    · have hc := congrFun h j₁
      simp only [tverbergSharpClusterPt, Fin.cases_zero, Fin.cases_succ, ↓reduceIte] at hc
      linarith [hε_lt1 c₂, hε_pos c₁]
    · by_cases hj : j₁ = j₂
      · subst hj
        have hc := congrFun h j₁
        simp only [tverbergSharpClusterPt, Fin.cases_succ, ↓reduceIte] at hc
        exact ⟨hε_inj (add_left_cancel hc), rfl⟩
      · have hc := congrFun h j₁
        simp only [tverbergSharpClusterPt, Fin.cases_succ, ↓reduceIte, ite_eq_right hj] at hc
        linarith [hε_pos c₁]
  exact ⟨hε_pos, hε_lt, fun _ _ h =>
    let ⟨hc, hcl⟩ := hpt_inj _ _ _ _ h
    finProdFinEquiv.symm.injective (Prod.ext hc hcl)⟩

/-- Pigeonhole obstruction on `(r - 1)`-element clusters: `r` pairwise disjoint subsets of
`Fin ((r - 1) * (d + 1))` cannot all intersect the same cluster `cl : Fin (d + 1)`. -/
private theorem tverberg_cluster_pigeonhole {d r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → Finset (Fin ((r - 1) * (d + 1)))}
    (hPdisj : ∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) (cl : Fin (d + 1))
    (hall : ∀ k : Fin r, ∃ idx ∈ P k, (finProdFinEquiv.symm idx).2 = cl) : False := by
  let m := r - 1
  have heq : (univ.filter fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).2 = cl) =
      univ.image (fun c : Fin m => finProdFinEquiv (c, cl)) := by
    ext idx
    simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h => ⟨(finProdFinEquiv.symm idx).1, by rw [← h, Equiv.apply_symm_apply]⟩,
      fun ⟨_, hc⟩ => by rw [← hc, Equiv.symm_apply_apply]⟩
  choose f hfP hfcl using hall
  have hfinj : Function.Injective f := fun k₁ k₂ h => by_contra fun hne =>
    disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (h ▸ hfP k₂)
  have hle := card_le_card (s := univ.image f)
    (t := univ.filter fun idx : Fin (m * (d + 1)) => (finProdFinEquiv.symm idx).2 = cl) fun _ hi =>
      let ⟨k, _, hk⟩ := mem_image.mp hi
      mem_filter.mpr ⟨mem_univ _, hk ▸ hfcl k⟩
  rw [heq, card_image_of_injective _ hfinj,
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).1,
    card_fin, card_fin] at hle
  omega

/-- Unit-sharp strictly injective counterexample to Tverberg's theorem at `(r - 1) * (d + 1)`
points for all `d ≥ 1` and `r ≥ 1`. -/
theorem exists_injective_no_tverberg_partition (K : Type u) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ∃ p : Fin ((r - 1) * (d + 1)) → Fin d → K, Function.Injective p ∧
      ¬ ∃ (P : Fin r → Finset (Fin ((r - 1) * (d + 1)))) (z : Fin d → K),
        (∀ k : Fin r, (P k).Nonempty) ∧
        (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂)) ∧
        ∀ k : Fin r, InIndexedHull p (P k) z := by
  by_cases hr1 : r = 1
  · subst hr1
    have h0 : (1 - 1) * (d + 1) = 0 := by omega
    exact ⟨fun i => Fin.elim0 (i.cast h0), fun i => Fin.elim0 (i.cast h0),
      fun ⟨_, _, hne, _, _⟩ =>
        let ⟨i, _⟩ := hne 0
        Fin.elim0 (i.cast h0)⟩
  · have hr2 : 2 ≤ r := by omega
    let p := tverbergSharpFamily K d r
    obtain ⟨hε_pos, hε_lt, hp_inj⟩ := tverberg_sharp_clusters_spec K hd hr2
    refine ⟨p, hp_inj, fun ⟨P, z, _, hPdisj, hPhull⟩ => ?_⟩
    by_cases hsum_le : ∑ t : Fin d, z t ≤ 1
    · refine tverberg_cluster_pigeonhole hr hPdisj 0 fun k => by_contra fun hno0 => ?_
      push Not at hno0
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hgt1 (idx) (hidx : idx ∈ P k) : 1 < ∑ t : Fin d, p idx t := by
        have hne0 := hno0 idx hidx
        dsimp only [p, tverbergSharpFamily]
        generalize (finProdFinEquiv.symm idx).2 = cl at hne0 ⊢
        refine Fin.cases (fun h => absurd rfl h) (fun j₀ _ => ?_) cl hne0
        simp only [tverbergSharpClusterPt, Fin.cases_succ, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        linarith [hε_pos (finProdFinEquiv.symm idx).1]
      have hsum_gt : 1 < ∑ t : Fin d, z t := by
        rw [hz_eq]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum]
        exact lt_sum_mul_of_forall_lt hw_nn hw_sum hgt1
      linarith
    · push Not at hsum_le
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_lt_of_card_mul_lt_sum (s := univ) (f := z)
        (c := (1 : K) / ((2 * (d + 1) : ℕ) : K)) <| by
          have hlt1 : (d : K) * ((1 : K) / ((2 * (d + 1) : ℕ) : K)) < 1 := by
            rw [mul_one_div, div_lt_one (Nat.cast_pos.mpr (by omega))]
            exact_mod_cast (by omega : d < 2 * (d + 1))
          rw [card_univ, Fintype.card_fin]
          linarith
      refine tverberg_cluster_pigeonhole hr hPdisj j₀.succ fun k => by_contra fun hno => ?_
      push Not at hno
      obtain ⟨w, hw_nn, hw_sum, hz_eq⟩ := hPhull k
      have hcoord_lt (idx) (hidx : idx ∈ P k) : p idx j₀ < (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        have hne := hno idx hidx
        dsimp only [p, tverbergSharpFamily]
        generalize (finProdFinEquiv.symm idx).2 = cl at hne ⊢
        refine Fin.cases (fun _ => hε_lt _) (fun j hne' => ?_) cl hne
        simp only [tverbergSharpClusterPt, Fin.cases_succ]
        rw [ite_eq_right (fun h => hne' (congrArg Fin.succ h.symm))]
        exact div_pos zero_lt_one (Nat.cast_pos.mpr (Nat.mul_pos (by decide) (Nat.succ_pos d)))
      have hz_le : z j₀ ≤ (1 : K) / ((2 * (d + 1) : ℕ) : K) := by
        have hz := congrFun hz_eq j₀
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hz
        exact hz ▸ sum_mul_le_of_forall_le hw_nn hw_sum fun idx hidx => (hcoord_lt idx hidx).le
      linarith

/-- Rado's (1946) Centerpoint Theorem over every linearly ordered field `K` with exact threshold
`(n + d) / (d + 1)`. -/
theorem exists_rado_centerpoint {n : ℕ} (p : Fin n → Fin d → K) :
    ∃ c : Fin d → K, ∀ (a : Fin d → K) (γ : K), dotProduct a c ≤ γ →
      (n + d) / (d + 1) ≤ (univ.filter fun i : Fin n => dotProduct a (p i) ≤ γ).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun _ _ _ => ?_⟩
    rw [zero_add, Nat.div_eq_of_lt (Nat.lt_succ_self d)]
    exact Nat.zero_le _
  let r := (n + d) / (d + 1)
  have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
  have hNle : (r - 1) * (d + 1) + 1 ≤ n := by
    have hmul : r * (d + 1) ≤ n + d := Nat.div_mul_le_self (n + d) (d + 1)
    have : (r - 1) * (d + 1) + (d + 1) = r * (d + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hr1]
    omega
  let emb : Fin ((r - 1) * (d + 1) + 1) → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hNle⟩
  have hemb_inj : Function.Injective emb :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  obtain ⟨P, c, _, hPdisj, hPhull⟩ := tverberg_partition hr1 (p ∘ emb)
  refine ⟨c, fun a γ hac => ?_⟩
  have hex (k : Fin r) : ∃ idx ∈ P k, dotProduct a (p (emb idx)) ≤ γ := by_contra fun hall => by
    push Not at hall
    obtain ⟨w, hw_nn, hw_sum, hc_eq⟩ := hPhull k
    have hgt : γ < dotProduct a c := by
      rw [hc_eq, dotProduct_sum_smul]
      exact lt_sum_mul_of_forall_lt hw_nn hw_sum hall
    linarith
  choose f hfP hfdot using hex
  have hfinj : Function.Injective (fun k : Fin r => emb (f k)) := fun k₁ k₂ h =>
    by_contra fun hne => disjoint_left.mp (hPdisj k₁ k₂ hne) (hfP k₁) (hemb_inj h ▸ hfP k₂)
  have hcard := card_le_card (s := univ.image fun k : Fin r => emb (f k))
    (t := univ.filter fun i : Fin n => dotProduct a (p i) ≤ γ) fun _ hi =>
      let ⟨k, _, hk⟩ := mem_image.mp hi
      mem_filter.mpr ⟨mem_univ _, hk ▸ hfdot k⟩
  rwa [card_image_of_injective _ hfinj, card_fin] at hcard

end OrderedFieldHeadlines

end Cslib.Combinatorics.OrderedFieldConvexity
