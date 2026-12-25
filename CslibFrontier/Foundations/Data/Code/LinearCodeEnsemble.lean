/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Linear
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The ensemble of linear codes of a given dimension

Over a finite field `F`, the linear `[n, k]` codes are the row spaces of the `k × n` matrices with
linearly independent rows. Every such code has the same number of generator matrices, namely the
number of ordered bases of `F ^ k` [Roth2006], Problem 2.2 (p. 36). Averaging a quantity over
the codes therefore equals averaging it over the full-rank generator matrices, which is how
Roth averages over random linear codes in §4.3 and §4.7.

## Main definitions

* `Cslib.Code.linearCodes F n k`: the linear `[n, k]` codes over `F`.

## Main results

* `Cslib.Code.mem_linearCodes`: membership is exactly dimension `k`.
* `Cslib.Code.sum_linearCodes_nsmul_eq_sum`: the sum over codes, weighted by the number of ordered
  bases of `F ^ k`, is the sum over full-rank generator matrices. Its proof shows that every
  linear `[n, k]` code has that many generator matrices [Roth2006], Problem 2.2.
* `Cslib.Code.sum_linearCodes_mul_le_sum_mul`: averages over linear codes are at most averages
  over all generator matrices, for weights at least as large on rank-deficient matrices as
  anywhere else.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Problem 2.2][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Module Matrix

variable (F : Type*) [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- The linear `[n, k]` codes over `F`: the row spaces of the `k × n` matrices whose rows are
linearly independent. -/
noncomputable def linearCodes (n k : ℕ) : Finset (Submodule F (Fin n → F)) :=
  (univ.filter fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row).image
    fun G => LinearMap.range G.vecMulLinear

variable {F} {n k : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- For a code of dimension `k`, a `k × n` matrix generates it exactly when its rows lie in the
code and are linearly independent. -/
private theorem range_vecMulLinear_eq_iff {C : Submodule F (Fin n → F)} (hC : finrank F C = k)
    (G : Matrix (Fin k) (Fin n) F) :
    LinearMap.range G.vecMulLinear = C ↔ (∀ i, G i ∈ C) ∧ LinearIndependent F G.row := by
  rw [range_vecMulLinear]
  constructor
  · rintro h
    refine ⟨fun i => h ▸ Submodule.subset_span ⟨i, rfl⟩, ?_⟩
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, h, hC, Fintype.card_fin]
  · rintro ⟨hmem, hind⟩
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact hmem i
    · rw [finrank_span_eq_card hind, Fintype.card_fin, hC]

omit [DecidableEq F] in
theorem mem_linearCodes {C : Submodule F (Fin n → F)} :
    C ∈ linearCodes F n k ↔ finrank F C = k := by
  classical
  simp only [linearCodes, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨G, hG, rfl⟩
    rw [range_vecMulLinear, finrank_span_eq_card hG, Fintype.card_fin]
  · intro hC
    let b := Module.finBasisOfFinrankEq F C hC
    let G : Matrix (Fin k) (Fin n) F := fun i => (b i : Fin n → F)
    have hG := (range_vecMulLinear_eq_iff hC G).2
      ⟨fun i => (b i).property, b.linearIndependent.map' C.subtype C.ker_subtype⟩
    exact ⟨G, ((range_vecMulLinear_eq_iff hC G).1 hG).2, hG⟩

omit [Fintype F] [DecidableEq F] in
/-- A `k × n` matrix with linearly dependent rows maps some nonzero message to zero. -/
theorem exists_ne_zero_vecMul_eq_zero {G : Matrix (Fin k) (Fin n) F}
    (hG : ¬LinearIndependent F G.row) : ∃ u ≠ 0, u ᵥ* G = 0 := by
  obtain ⟨u, hu, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hG
  exact ⟨u, fun h => hi (congrFun h i), by rw [vecMul_eq_sum]; exact hu⟩

omit [DecidableEq F] in
/-- There are linear `[n, k]` codes for every `k ≤ n`. -/
theorem linearCodes_nonempty (hk : k ≤ n) : (linearCodes F n k).Nonempty := by
  classical
  refine ⟨_, mem_image.2 ⟨fun i => Pi.single (Fin.castLE hk i) 1, mem_filter.2 ⟨mem_univ _, ?_⟩,
    rfl⟩⟩
  convert (Pi.basisFun F (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hk) using 1
  funext i
  simp [Matrix.row]

omit [DecidableEq F] in
open Classical in
/-- **Every linear `[n, k]` code has the same number of generator matrices** [Roth2006],
Problem 2.2 (p. 36): the number of ordered bases of `F ^ k`. -/
private theorem card_filter_range_vecMulLinear_eq {C : Submodule F (Fin n → F)}
    (hC : finrank F C = k) :
    #{G : Matrix (Fin k) (Fin n) F | LinearMap.range G.vecMulLinear = C} =
      #{v : Fin k → Fin k → F | LinearIndependent F v} := by
  classical
  let e : C ≃ₗ[F] (Fin k → F) := LinearEquiv.ofFinrankEq _ _ (by rw [hC, finrank_fin_fun])
  have hmem (G : Matrix (Fin k) (Fin n) F) (hG : G ∈ univ.filter
      fun G : Matrix (Fin k) (Fin n) F => LinearMap.range G.vecMulLinear = C) (i : Fin k) :
      G i ∈ C :=
    ((range_vecMulLinear_eq_iff hC G).1 (mem_filter.1 hG).2).1 i
  refine card_bij (fun G hG i => e ⟨G i, hmem G hG i⟩) (fun G hG => ?_) (fun G hG G' hG' h => ?_)
    fun v hv => ?_
  · have hind := ((range_vecMulLinear_eq_iff hC G).1 (mem_filter.1 hG).2).2
    simp only [mem_filter, mem_univ, true_and]
    exact (LinearIndependent.of_comp C.subtype (by
      convert hind using 1; rfl)).map' e.toLinearMap e.ker
  · funext i
    exact congrArg Subtype.val (e.injective (congrFun h i))
  · refine ⟨fun i => (e.symm (v i) : Fin n → F), ?_, ?_⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      refine (range_vecMulLinear_eq_iff hC _).2 ⟨fun i => (e.symm (v i)).property, ?_⟩
      exact ((mem_filter.1 hv).2.map' e.symm.toLinearMap e.symm.ker).map' C.subtype C.ker_subtype
    · funext i
      simp

omit [DecidableEq F] in
open Classical in
/-- **Averaging over linear codes.** The sum of `g` over the linear `[n, k]` codes, each counted
once for every one of its generator matrices, is the sum of `g` over the row spaces of the
full-rank `k × n` matrices. -/
theorem sum_linearCodes_nsmul_eq_sum {M : Type*} [AddCommMonoid M]
    (g : Submodule F (Fin n → F) → M) :
    #{v : Fin k → Fin k → F | LinearIndependent F v} • ∑ C ∈ linearCodes F n k, g C =
      ∑ G ∈ univ.filter (fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row),
        g (LinearMap.range G.vecMulLinear) := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun G : Matrix (Fin k) (Fin n) F =>
    LinearMap.range G.vecMulLinear) (t := linearCodes F n k) fun G hG => by
      simp only [linearCodes, mem_image]
      exact ⟨G, hG, rfl⟩, smul_sum]
  refine sum_congr rfl fun C hC => ?_
  have hCk := mem_linearCodes.1 hC
  rw [sum_congr rfl fun G hG => by rw [(mem_filter.1 hG).2], sum_const, filter_filter,
    ← card_filter_range_vecMulLinear_eq hCk]
  congr 2
  ext G
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨((range_vecMulLinear_eq_iff hCk G).1 h).2, h⟩, And.right⟩

omit [DecidableEq F] in
/-- **Averages over linear codes are at most averages over matrices.** Let `f` be a weight on
`k × n` matrices with `f ≤ s` on the full-rank ones and `s ≤ f` on the others, and let `g` be a
weight on codes with `g (rowspace G) ≤ f G` for full-rank `G`. Then the average of `g` over the
linear `[n, k]` codes is at most the average of `f` over all `q ^ (k n)` matrices, stated with
denominators cleared. [Roth2006] passes from random matrices to random codes this way in
Theorem 4.5. -/
theorem sum_linearCodes_mul_le_sum_mul {g : Submodule F (Fin n → F) → ℝ}
    {f : Matrix (Fin k) (Fin n) F → ℝ} {s : ℝ}
    (hg : ∀ G : Matrix (Fin k) (Fin n) F, LinearIndependent F G.row →
      g (LinearMap.range G.vecMulLinear) ≤ f G)
    (hfs : ∀ G : Matrix (Fin k) (Fin n) F, LinearIndependent F G.row → f G ≤ s)
    (hdep : ∀ G : Matrix (Fin k) (Fin n) F, ¬LinearIndependent F G.row → s ≤ f G) :
    (∑ C ∈ linearCodes F n k, g C) * (Fintype.card F : ℝ) ^ (k * n) ≤
      (∑ G, f G) * #(linearCodes F n k) := by
  classical
  set FR := univ.filter fun G : Matrix (Fin k) (Fin n) F => LinearIndependent F G.row
  set c : ℝ := (#(univ.filter fun G : Matrix (Fin k) (Fin n) F =>
    ¬LinearIndependent F G.row) : ℝ)
  set A := ∑ G ∈ FR, f G
  set B := #{v : Fin k → Fin k → F | LinearIndependent F v}
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hsplit : A + c * s ≤ ∑ G, f G := by
    rw [← sum_filter_add_sum_filter_not univ fun G : Matrix (Fin k) (Fin n) F =>
      LinearIndependent F G.row]
    have := card_nsmul_le_sum (univ.filter fun G : Matrix (Fin k) (Fin n) F =>
      ¬LinearIndependent F G.row) f s fun G hG => hdep G (mem_filter.1 hG).2
    rw [nsmul_eq_mul] at this
    linarith
  have htot : (#FR : ℝ) + c = (Fintype.card F : ℝ) ^ (k * n) := by
    rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ]
    change ((Fintype.card (Fin k → Fin n → F) : ℕ) : ℝ) = _
    simp [← pow_mul, mul_comm]
  have hA : A ≤ #FR * s := by
    simpa [A] using sum_le_card_nsmul FR f s fun G hG => hfs G (mem_filter.1 hG).2
  have hB : (0 : ℝ) < B := by
    exact_mod_cast card_pos.2 ⟨⇑(Pi.basisFun F (Fin k)),
      mem_filter.2 ⟨mem_univ _, (Pi.basisFun F (Fin k)).linearIndependent⟩⟩
  have hmain : (B : ℝ) * ∑ C ∈ linearCodes F n k, g C ≤ A := by
    rw [← nsmul_eq_mul, sum_linearCodes_nsmul_eq_sum]
    exact sum_le_sum fun G hG => hg G (mem_filter.1 hG).2
  have hcount := sum_linearCodes_nsmul_eq_sum (F := F) (n := n) (k := k) fun _ => (1 : ℝ)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hcount
  have hN : (0 : ℝ) ≤ #(linearCodes F n k) := Nat.cast_nonneg _
  rw [← htot]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsplit hN)
  refine le_of_mul_le_mul_left ?_ hB
  calc (B : ℝ) * ((∑ C ∈ linearCodes F n k, g C) * (#FR + c))
      = (B * ∑ C ∈ linearCodes F n k, g C) * (#FR + c) := by ring
    _ ≤ A * (#FR + c) := mul_le_mul_of_nonneg_right hmain (by positivity)
    _ ≤ #FR * (A + c * s) := by nlinarith [mul_le_mul_of_nonneg_right hA hc]
    _ = B * ((A + c * s) * #(linearCodes F n k)) := by rw [← hcount]; ring

end Cslib.Code
