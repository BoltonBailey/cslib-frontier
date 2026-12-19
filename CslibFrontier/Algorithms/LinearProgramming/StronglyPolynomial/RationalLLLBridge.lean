/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.LLL
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SignRoundingProgram
public import CslibFrontier.Init
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rational LLL Reduction Bridge and Simultaneous-Approximation Selector

This module unifies the rational lattice reduction backend of Appendix A of
[OpenAI2026StronglyPolynomialLP] directly onto `Cslib.Algorithms.LatticeReduction.lll`
(`CslibFrontier.Algorithms.LatticeReduction.LLL`), eliminating any duplicate LLL implementation:

1. **Dirichlet graph lattice** (`graphVector`, `graph_short_witness`,
   `graphGenerators`, `graphGenerators_independent`, `mem_graphLattice_iff`,
   `graph_reduced_first_short`): relates any `(3 / 4)`-LLL-reduced
   basis (`Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)`) of the Dirichlet graph lattice to
   simultaneous rational approximation within `1 / (8 p M)`.
2. **Rational-to-integer scaling and `Cslib` LLL backend** (`gramSchmidt_scale`,
   `gramSchmidtCoeff_scale`, `isReduced_scale`, `euclideanRow`, `euclideanIntegerRow`,
   `independent_of_same_integer_row_lattice`, `reduceInteger`, `reduceInteger_spec`,
   `reduceRational`, `reduceRational_spec`): clears a common positive denominator via
   `matrixDenominator`, runs `Cslib.Algorithms.LatticeReduction.lll`, and transfers `isReduced_lll`
   and `span_lll` back to rational row lattices.
3. **Executable LLL short selector** (`rationalGraphMatrix`, `decodeGraphRow`, `shortSelectorWith`,
   `lllShortSelector`, `lllShortSelector_correct`): supplies the deterministic LLL-backed selector
   for `roundingProgramWith`.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.graphVector`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.graphGenerators`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rationalGraphMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.decodeGraphRow`: Dirichlet graph lattice
  generators and first-row denominator/numerator decoder.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.euclideanRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.euclideanIntegerRow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.reduceInteger`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.reduceRational`: rational row-lattice
  LLL reduction unified onto `Cslib.Algorithms.LatticeReduction.lll`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.shortSelectorWith`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.lllShortSelector`: LLL-backed
  simultaneous rational approximation selector.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.graph_short_witness`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.graph_reduced_first_short`: short-vector
  approximation from any `Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4)` graph basis.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.reduceInteger_spec`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.reduceRational_spec`: `(3 / 4)`-LLL
  reduction and lattice-span preservation for rational matrices via `isReduced_lll` and `span_lll`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.lllShortSelector_correct`: exact
  denominator and `1 / (8 p M)` error guarantee for `lllShortSelector`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Appendix A
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Lattice.{DirichletGraph,DirichletReduction}`,
  `OAI.Optimization.LinearProgramming.Lattice.{LLLScale,LLLRational,LLLReduction}`, and
  `OAI.Optimization.LinearProgramming.Lattice.{ShortSelectorCore,ShortSelector}`,
  rebased directly onto `CslibFrontier.Algorithms.LatticeReduction.LLL`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Cslib.Algorithms.LatticeReduction Finset InnerProductSpace Matrix Submodule WithLp
open scoped BigOperators RealInnerProductSpace

section DirichletGraphLattice

/-- Graph lattice vector `(α q, q u₀ - z₀, …, q u_{p-1} - z_{p-1})` in `ℝ^{p+1}`. -/
@[expose] noncomputable def graphVector {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (q : ℤ) (z : Fin p → ℤ) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  toLp 2 (Fin.cons (α * q) fun i => q * u i - z i)

@[simp, scoped grind =]
theorem graphVector_zero_coord {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (q : ℤ) (z : Fin p → ℤ) :
    graphVector α u q z 0 = α * q := rfl

@[simp, scoped grind =]
theorem graphVector_succ_coord {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (q : ℤ) (z : Fin p → ℤ) (i : Fin p) :
    graphVector α u q z i.succ = q * u i - z i := rfl

/-- Any nonzero graph lattice point with Euclidean norm `< 1` has `q ≠ 0`. -/
theorem graphVector_q_ne_zero_of_norm_lt_one {p : ℕ} {α : ℝ} {u : Fin p → ℝ}
    {q : ℤ} {z : Fin p → ℤ} (hne : graphVector α u q z ≠ 0)
    (hn : ‖graphVector α u q z‖ < 1) : q ≠ 0 := by
  intro hq
  subst q
  apply hne
  ext j
  refine Fin.cases (by simp) (fun i => ?_) j
  have h : |((z i : ℤ) : ℝ)| < 1 := by
    simpa using (PiLp.norm_apply_le (graphVector α u 0 z) i.succ).trans_lt hn
  have h' : |z i| < (1 : ℤ) := by exact_mod_cast h
  have hz : z i = 0 := by rw [abs_lt] at h'; omega
  simp [hz]

/-- Pigeonhole witness of Euclidean norm at most `√(p + 1) / Q` in the Dirichlet graph lattice. -/
theorem graph_short_witness {p Q : ℕ} (hQ : 0 < Q) (u : Fin p → ℝ) :
    let α := 1 / (Q : ℝ) ^ (p + 1)
    ∃ (q : ℕ) (z : Fin p → ℤ), 0 < q ∧ q ≤ Q ^ p ∧ graphVector α u q z ≠ 0 ∧
      ‖graphVector α u q z‖ ≤ Real.sqrt (p + 1) / Q := by
  intro α
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨q, hq, hbound, z, hz⟩ := simultaneous_dirichlet hQ u
  have hqr : (q : ℝ) ≤ (Q : ℝ) ^ p := by exact_mod_cast hbound
  have hfirst : α * q ≤ 1 / (Q : ℝ) := calc
    α * q ≤ α * (Q : ℝ) ^ p := mul_le_mul_of_nonneg_left hqr hα.le
    _ = _ := by dsimp [α]; rw [pow_succ]; field_simp
  refine ⟨q, z, hq, hbound, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (p + 1)) => x 0) h
    have hg : 0 < α * (q : ℝ) := mul_pos hα (Nat.cast_pos.mpr hq)
    have h0' : α * (q : ℝ) = 0 := by simpa [graphVector_zero_coord] using h0
    exact hg.ne' h0'
  · let g := graphVector α u q z
    have hcoord (j : Fin (p + 1)) : ‖g j‖ ≤ 1 / (Q : ℝ) := by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [g, Real.norm_eq_abs, abs_of_pos hα] using hfirst
      · simpa [g, Real.norm_eq_abs] using hz i
    rw [EuclideanSpace.norm_eq]
    calc
      _ ≤ Real.sqrt (∑ _ : Fin (p + 1), (1 / (Q : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hcoord j) 2)
      _ = _ := by
        simp [nsmul_eq_mul, Real.sqrt_mul (show (0 : ℝ) ≤ p + 1 by positivity), div_eq_mul_inv]

/-- Standard basis generators of the Dirichlet graph lattice. -/
@[expose] noncomputable def graphGenerators {p : ℕ} (α : ℝ) (u : Fin p → ℝ) :
    Fin (p + 1) → EuclideanSpace ℝ (Fin (p + 1)) :=
  Fin.cons (graphVector α u 1 0) fun i => graphVector α u 0 fun j => if i = j then 1 else 0

private theorem graphGenerators_sum_apply {p : ℕ} (α : ℝ) (u : Fin p → ℝ)
    (a : Fin (p + 1) → ℝ) (j : Fin (p + 1)) :
    (∑ i, a i • graphGenerators α u i) j = ∑ i, a i * graphGenerators α u i j := by
  let proj := PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin (p + 1) => ℝ) j
  change proj (∑ i, a i • graphGenerators α u i) = _
  simp [proj, map_sum]

private theorem graphGenerators_sum_zero {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (a : Fin (p + 1) → ℝ) :
    (∑ i, a i • graphGenerators α u i) 0 = a 0 * α := by
  rw [graphGenerators_sum_apply, Fin.sum_univ_succ]
  simp [graphGenerators]

private theorem graphGenerators_sum_succ {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (a : Fin (p + 1) → ℝ)
    (j : Fin p) : (∑ i, a i • graphGenerators α u i) j.succ = a 0 * u j - a j.succ := by
  rw [graphGenerators_sum_apply, Fin.sum_univ_succ]
  simp [graphGenerators, apply_ite, sub_eq_add_neg]

/-- `graphGenerators α u` is linearly independent for every `α ≠ 0`. -/
theorem graphGenerators_independent {p : ℕ} {α : ℝ} (ha : α ≠ 0) (u : Fin p → ℝ) :
    LinearIndependent ℝ (graphGenerators α u) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have h0 : a 0 = 0 := by
    have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin (p + 1)) => y 0) h
    rw [graphGenerators_sum_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right ha
  refine Fin.cases h0 (fun j => ?_) i
  have hj := congrArg (fun y : EuclideanSpace ℝ (Fin (p + 1)) => y j.succ) h
  simpa [graphGenerators_sum_succ, h0] using hj

/-- Integer combinations of `graphGenerators` equal `graphVector`. -/
theorem graphVector_combination {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (a : Fin (p + 1) → ℤ) :
    (∑ i, a i • graphGenerators α u i) = graphVector α u (a 0) (fun i => a i.succ) := by
  simp_rw [← Int.cast_smul_eq_zsmul ℝ]
  ext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [graphGenerators_sum_zero, graphVector_zero_coord, mul_comm]
  · rw [graphGenerators_sum_succ, graphVector_succ_coord]

/-- Characterization of integer span of `graphGenerators`. -/
theorem mem_graphLattice_iff {p : ℕ} (α : ℝ) (u : Fin p → ℝ) (x : EuclideanSpace ℝ (Fin (p + 1))) :
    x ∈ Submodule.span ℤ (Set.range (graphGenerators α u)) ↔ ∃ q z, x = graphVector α u q z := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a 0, fun i => a i.succ, graphVector_combination α u a⟩
  · rintro ⟨q, z, rfl⟩
    exact ⟨Fin.cons q z, graphVector_combination α u (Fin.cons q z)⟩

/-- First vector norm bound for any `IsReduced (3 / 4)` basis of the Dirichlet graph lattice. -/
theorem graph_reduced_first_short {p Q : ℕ} (hQ : 0 < Q) (u : Fin p → ℝ)
    (b : Fin (p + 1) → EuclideanSpace ℝ (Fin (p + 1))) (hr : IsReduced (3 / 4) b)
    (hs : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ (Set.range (graphGenerators (1 / (Q : ℝ) ^ (p + 1)) u))) :
    ‖b 0‖ ≤ (2 : ℝ) ^ (p + 1) * Real.sqrt (p + 1) / Q := by
  let α : ℝ := 1 / (Q : ℝ) ^ (p + 1)
  obtain ⟨q, z, _, _, hne, hn⟩ := graph_short_witness hQ u
  let g := graphVector α u q z
  have hm : g ∈ Submodule.span ℤ (Set.range b) := by
    rw [hs]
    exact (mem_graphLattice_iff α u g).mpr ⟨q, z, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  have hrep : g = ∑ i, (a i : ℝ) • b i := by simpa only [Int.cast_smul_eq_zsmul] using ha.symm
  obtain ⟨j, _, hb⟩ := lll_short_prefix_of_coefficients hr a hrep hne
  calc
    _ ≤ (2 : ℝ) ^ (p + 1) * ‖g‖ := hb 0 (Fin.zero_le j)
    _ ≤ (2 : ℝ) ^ (p + 1) * (Real.sqrt (p + 1) / Q) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

end DirichletGraphLattice

section RationalLLLUnification

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p n : ℕ}

/-- Uniform nonzero scaling commutes with `gramSchmidt`. -/
theorem gramSchmidt_scale (b : Fin (p + 1) → E) {c : ℝ} (hc : c ≠ 0) (i : Fin (p + 1)) :
    gramSchmidt ℝ (fun j => c • b j) i = c • gramSchmidt ℝ b i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [gramSchmidt_def ℝ (fun j => c • b j) i, gramSchmidt_def ℝ b i, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ih j (Finset.mem_Iio.mp hj)]
    have he : (ℝ ∙ c • gramSchmidt ℝ b j) = (ℝ ∙ gramSchmidt ℝ b j) :=
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc) _
    simp only [he, map_smul]

/-- Uniform nonzero scaling preserves `gramSchmidtCoeff`. -/
theorem gramSchmidtCoeff_scale (b : Fin (p + 1) → E) {c : ℝ} (hc : c ≠ 0) (i j : Fin (p + 1)) :
    gramSchmidtCoeff ℝ (fun k => c • b k) i j = gramSchmidtCoeff ℝ b i j := by
  simp only [gramSchmidtCoeff, gramSchmidt_scale b hc, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs]
  by_cases hn : ‖gramSchmidt ℝ b j‖ = 0
  · simp [hn]
  · field_simp
    simp only [RCLike.ofReal_real_eq_id, id_eq, mul_pow, sq_abs]
    ring

/-- Uniform nonzero scaling preserves `Cslib.Algorithms.LatticeReduction.IsReduced δ`. -/
theorem isReduced_scale {δ : ℝ} {b : Fin (p + 1) → E} (hb : IsReduced δ b) {c : ℝ} (hc : c ≠ 0) :
    IsReduced δ (fun i => c • b i) := by
  refine ⟨fun i j hji => ?_, fun i j hij => ?_⟩
  · simpa only [gramSchmidtCoeff_scale b hc] using hb.sizeReduced i j hji
  · have hex := hb.exchange i j hij
    unfold ExchangeCondAt at hex ⊢
    rw [gramSchmidt_scale b hc, gramSchmidt_scale b hc, gramSchmidtCoeff_scale b hc,
      smul_comm (gramSchmidtCoeff ℝ b j i) c, ← smul_add, norm_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hex (sq_nonneg c)]

/-- Embed a rational row vector into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclideanRow (b : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun i => (b i : ℝ)

/-- Embed an integer row vector into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def euclideanIntegerRow (b : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  toLp 2 fun j => (b j : ℝ)

/-- Real linear independence of rational rows equals rational linear independence. -/
theorem euclideanRow_linearIndependent_iff {ι : Type*} (A : ι → Fin n → ℚ) :
    LinearIndependent ℝ (fun i => euclideanRow (A i)) ↔ LinearIndependent ℚ A := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have he := e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)
    (v := fun i => algebraMap ℚ ℝ ∘ A i)
  exact he.trans linearIndependent_algebraMap_comp_iff

/-- `euclideanRow` commutes with integer linear combinations. -/
theorem euclideanRow_sum {ι : Type*} [Fintype ι] (a : ι → ℤ) (f : ι → Fin n → ℚ) :
    euclideanRow (∑ i, a i • f i) = ∑ i, (a i : ℝ) • euclideanRow (f i) := by
  apply PiLp.ext
  intro k
  change ((∑ i, a i • f i) k : ℝ) = _
  rw [Finset.sum_apply]
  simp [euclideanRow, zsmul_eq_mul, Pi.smul_apply]

/-- Equal integer row-lattices preserve real linear independence for equal-cardinality bases. -/
theorem independent_of_same_integer_row_lattice {ι : Type*} [Finite ι]
    {f g : ι → Fin n → ℚ} (hf : LinearIndependent ℝ (fun i => euclideanRow (f i)))
    (hspan : Submodule.span ℤ (Set.range g) = Submodule.span ℤ (Set.range f)) :
    LinearIndependent ℝ (fun i => euclideanRow (g i)) := by
  have := Fintype.ofFinite ι
  have contain {r s : ι → Fin n → ℚ}
      (h : Submodule.span ℤ (Set.range r) ≤ Submodule.span ℤ (Set.range s)) :
      Submodule.span ℝ (Set.range fun i => euclideanRow (r i)) ≤
      Submodule.span ℝ (Set.range fun i => euclideanRow (s i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : r i ∈ Submodule.span ℤ (Set.range s) :=
      h (Submodule.subset_span (Set.mem_range_self i))
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp hm
    change euclideanRow (r i) ∈ _
    rw [← ha, euclideanRow_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have heq := le_antisymm (contain hspan.le) (contain hspan.ge)
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, heq]
  exact linearIndependent_iff_card_eq_finrank_span.mp hf

/-- Every entry denominator divides `matrixDenominator A`. -/
theorem denominator_dvd_matrixDenominator (A : Matrix (Fin p) (Fin n) ℚ) (i : Fin p) (j : Fin n) :
    (A i j).den ∣ matrixDenominator A :=
  (Finset.dvd_prod_of_mem (fun k => (A i k).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun l => ∏ k, (A l k).den) (Finset.mem_univ i))

/-- Clearing denominators satisfies `(integralRows A i j : ℚ) = matrixDenominator A * A i j`. -/
theorem integralRows_spec (A : Matrix (Fin p) (Fin n) ℚ) (i : Fin p) (j : Fin n) :
    (integralRows A i j : ℚ) = (matrixDenominator A : ℚ) * A i j := by
  have hdiv := Nat.div_mul_cancel (denominator_dvd_matrixDenominator A i j)
  have hq : (A i j).den ≠ 0 := (A i j).den_nz
  rw [← Rat.num_div_den (A i j)]
  unfold integralRows
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hq)]
  have h : ((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ) =
      matrixDenominator A := by exact_mod_cast hdiv
  calc
    _ = (A i j).num * (((matrixDenominator A / (A i j).den : ℕ) : ℚ) * ((A i j).den : ℚ)) := by
      ring
    _ = _ := by rw [h, mul_comm]

/-- Integer-linear unscaling map `x ↦ x / d`. -/
@[expose] def unscaleIntegerRow (d : ℕ) : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun x j := (x j : ℚ) / d
  map_add' x y := by ext j; simp [add_div]
  map_smul' a x := by ext j; simp [zsmul_eq_mul, mul_div_assoc]

private theorem euclideanRow_unscale (d : ℕ) (v : Fin n → ℤ) :
    euclideanRow (unscaleIntegerRow d v) = (d : ℝ)⁻¹ • euclideanIntegerRow v := by
  ext j
  simp [euclideanRow, euclideanIntegerRow, unscaleIntegerRow, div_eq_mul_inv, mul_comm]

private theorem unscale_integralRows (A : Matrix (Fin p) (Fin n) ℚ) (i : Fin p) :
    unscaleIntegerRow (matrixDenominator A) (integralRows A i) = A i := by
  ext j
  change (integralRows A i j : ℚ) / (matrixDenominator A : ℚ) = A i j
  rw [integralRows_spec, mul_div_cancel_left₀ _ (by exact_mod_cast (matrixDenominator_pos A).ne')]

private theorem euclidean_integralRows (A : Matrix (Fin p) (Fin n) ℚ) (i : Fin p) :
    euclideanIntegerRow (integralRows A i) = (matrixDenominator A : ℝ) • euclideanRow (A i) := by
  ext j
  change (integralRows A i j : ℝ) = (matrixDenominator A : ℝ) * (A i j : ℝ)
  exact_mod_cast integralRows_spec A i j

/-- Clearing denominators preserves real linear independence of rows. -/
theorem integralRows_linearIndependent (A : Matrix (Fin p) (Fin n) ℚ)
    (hA : LinearIndependent ℝ (fun i => euclideanRow (A i))) :
    LinearIndependent ℝ (fun i => euclideanIntegerRow (integralRows A i)) := by
  have hd : (matrixDenominator A : ℝ) ≠ 0 := by exact_mod_cast (matrixDenominator_pos A).ne'
  simp_rw [euclidean_integralRows]
  exact hA.units_smul fun _ => Units.mk0 (matrixDenominator A : ℝ) hd

/-- Clear denominators, apply an integer reducer, and scale rows back. -/
@[expose] def reduceRationalWith (red : Matrix (Fin p) (Fin n) ℤ → Matrix (Fin p) (Fin n) ℤ)
    (A : Matrix (Fin p) (Fin n) ℚ) : Matrix (Fin p) (Fin n) ℚ :=
  fun i => unscaleIntegerRow (matrixDenominator A) (red (integralRows A) i)

/-- Correctness of `reduceRationalWith` for any `(3 / 4)`-LLL integer reducer. -/
theorem reduceRationalWith_spec
    (red : Matrix (Fin (p + 1)) (Fin n) ℤ → Matrix (Fin (p + 1)) (Fin n) ℤ)
    (hred : ∀ B, LinearIndependent ℝ (fun i => euclideanIntegerRow (B i)) →
      IsReduced (3 / 4) (fun i => euclideanIntegerRow (red B i)) ∧
      Submodule.span ℤ (Set.range (red B)) = Submodule.span ℤ (Set.range B))
    (A : Matrix (Fin (p + 1)) (Fin n) ℚ)
    (hA : LinearIndependent ℝ (fun i => euclideanRow (A i))) :
    IsReduced (3 / 4) (fun i => euclideanRow (reduceRationalWith red A i)) ∧
      Submodule.span ℤ (Set.range (reduceRationalWith red A)) = Submodule.span ℤ (Set.range A) := by
  have hd : (matrixDenominator A : ℝ) ≠ 0 := by exact_mod_cast (matrixDenominator_pos A).ne'
  obtain ⟨hlll, hspan⟩ := hred (integralRows A) (integralRows_linearIndependent A hA)
  refine ⟨?_, ?_⟩
  · simpa only [reduceRationalWith, euclideanRow_unscale] using
      isReduced_scale hlll (inv_ne_zero hd)
  · let f := unscaleIntegerRow (n := n) (matrixDenominator A)
    have hout : Set.range (reduceRationalWith red A) = f '' Set.range (red (integralRows A)) :=
      Set.range_comp' f (red (integralRows A))
    have hin : (fun i => f (integralRows A i)) = A := funext (unscale_integralRows A)
    have hm := congrArg (Submodule.map f) hspan
    rw [Submodule.map_span, Submodule.map_span] at hm
    have hin' : f '' Set.range (integralRows A) = Set.range A :=
      (Set.range_comp' f (integralRows A)).symm.trans (congrArg Set.range hin)
    exact (congrArg (Submodule.span ℤ) hout).trans (hm.trans (congrArg (Submodule.span ℤ) hin'))

/-- Exact integer LLL reducer unified directly onto `Cslib.Algorithms.LatticeReduction.lll`. -/
@[expose] def reduceInteger {p n : ℕ} (B : Matrix (Fin (p + 1)) (Fin n) ℤ) :
    Matrix (Fin (p + 1)) (Fin n) ℤ :=
  rows (lll (Vector.ofFn fun i => Vector.ofFn fun j => B i j))

/-- Soundness of `reduceInteger` via `isReduced_lll` and `span_lll`. -/
theorem reduceInteger_spec {p n : ℕ} (B : Matrix (Fin (p + 1)) (Fin n) ℤ)
    (hB : LinearIndependent ℝ (fun i => euclideanIntegerRow (B i))) :
    IsReduced (3 / 4) (fun i => euclideanIntegerRow (reduceInteger B i)) ∧
      Submodule.span ℤ (Set.range (reduceInteger B)) = Submodule.span ℤ (Set.range B) := by
  let V : Vector (Vector ℤ n) (p + 1) := Vector.ofFn fun i => Vector.ofFn fun j => B i j
  have hrowsV : rows V = B := by ext i j; simp [V]
  have hrealV : realRows V = fun i => euclideanIntegerRow (B i) := by
    funext i; ext j; simp [realRows_apply, euclideanIntegerRow, V]
  have hrealRed : (fun i => euclideanIntegerRow (reduceInteger B i)) = realRows (lll V) := by
    funext i; ext j; simp [realRows_apply, euclideanIntegerRow, reduceInteger, V]
  refine ⟨?_, ?_⟩
  · rw [hrealRed]
    exact (isReduced_lll V (hrealV.symm ▸ hB)).1
  · simpa only [reduceInteger, hrowsV] using span_lll V

/-- Computable rational row-lattice `(3 / 4)`-LLL reduction backed by
`Cslib.Algorithms.LatticeReduction.lll`. -/
@[expose] def reduceRational {p n : ℕ} (A : Matrix (Fin (p + 1)) (Fin n) ℚ) :
    Matrix (Fin (p + 1)) (Fin n) ℚ :=
  reduceRationalWith reduceInteger A

/-- Soundness of `reduceRational`: `(3 / 4)`-LLL reduction and exact lattice preservation. -/
theorem reduceRational_spec {p n : ℕ} (A : Matrix (Fin (p + 1)) (Fin n) ℚ)
    (hA : LinearIndependent ℝ (fun i => euclideanRow (A i))) :
    IsReduced (3 / 4) (fun i => euclideanRow (reduceRational A i)) ∧
      Submodule.span ℤ (Set.range (reduceRational A)) = Submodule.span ℤ (Set.range A) :=
  reduceRationalWith_spec reduceInteger reduceInteger_spec A hA

end RationalLLLUnification

section LLLShortSelector

/-- Rational Dirichlet graph matrix with first row `(α, u)` and negative identity rows below. -/
@[expose] def rationalGraphMatrix {p : ℕ} (α : ℚ) (u : Fin p → ℚ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ :=
  Fin.cons (Fin.cons α u) fun i => Fin.cons 0 fun j => if i = j then -1 else 0

/-- Euclidean images of `rationalGraphMatrix α u` equal `graphGenerators α u`. -/
theorem rationalGraphMatrix_rows {p : ℕ} (α : ℚ) (u : Fin p → ℚ) :
    (fun i => euclideanRow (rationalGraphMatrix α u i)) =
      graphGenerators (α : ℝ) (fun i => (u i : ℝ)) := by
  funext i
  ext j
  refine Fin.cases ?_ (fun t => ?_) i <;> refine Fin.cases ?_ (fun s => ?_) j
  all_goals simp [rationalGraphMatrix, euclideanRow, graphGenerators, PiLp.toLp_apply, apply_ite]

/-- Decode `(q, z)` with positive denominator `q` from a short graph-lattice row. -/
@[expose] def decodeGraphRow {p : ℕ} (α : ℚ) (u : Fin p → ℚ) (r : Fin (p + 1) → ℚ) :
    ℕ × (Fin p → ℤ) :=
  let q := (r 0 / α).num
  let z := fun i => ((q : ℚ) * u i - r i.succ).num
  (q.natAbs, fun i => if 0 ≤ q then z i else -z i)

private theorem decodeGraphRow_eq {p : ℕ} (α : ℚ) (ha : α ≠ 0) (u : Fin p → ℚ)
    (r : Fin (p + 1) → ℚ) (q : ℤ) (z : Fin p → ℤ) (h0 : r 0 = α * q)
    (hs : ∀ i, r i.succ = q * u i - z i) :
    decodeGraphRow α u r = (q.natAbs, fun i => if 0 ≤ q then z i else -z i) := by
  simp [decodeGraphRow, h0, hs, ha, mul_div_cancel_left₀]

/-- `searchDenominator p M` dominates the LLL factor `2 ^ (p + 1) * (p + 1) * (8 p M)`. -/
theorem searchDenominator_ge_short_grid (p M : ℕ) :
    2 ^ (p + 1) * (p + 1) * (8 * p * M) ≤ searchDenominator p M := calc
  _ ≤ 2 ^ (p + 1) * 2 ^ (p + 1) * (2 ^ 3 * 2 ^ p * 2 ^ M.size) := Nat.mul_le_mul
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 8 Nat.lt_two_pow_self.le) (Nat.lt_size_self M).le)
  _ = 2 ^ (p + 1 + (p + 1) + (3 + p + M.size)) := by simp only [pow_add]
  _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold precisionExponent; omega)

private theorem searchDenominator_graph_norm {p M : ℕ} (hp : 0 < p) (hM : 0 < M) :
    (2 : ℝ) ^ (p + 1) * Real.sqrt (p + 1) / searchDenominator p M ≤ 1 / (8 * (p : ℝ) * M) := by
  have h' : (2 : ℝ) ^ (p + 1) * (p + 1) * (8 * (p : ℝ) * M) ≤ searchDenominator p M := by
    exact_mod_cast searchDenominator_ge_short_grid p M
  have hroot : Real.sqrt ((p : ℝ) + 1) ≤ p + 1 := (Real.sqrt_le_left (by positivity)).mpr
    (by nlinarith [sq_nonneg (p : ℝ), Nat.cast_nonneg (α := ℝ) p])
  apply (div_le_div_iff₀ (by exact_mod_cast searchDenominator_pos p M) (by positivity)).mpr
  rw [one_mul]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot (by positivity)) (by positivity)).trans h'

private theorem euclideanRow_span_le {m n : ℕ} (B A : Matrix (Fin m) (Fin n) ℚ)
    (hs : Submodule.span ℤ (Set.range B) ≤ Submodule.span ℤ (Set.range A)) :
    Submodule.span ℤ (Set.range fun i => euclideanRow (B i)) ≤
      Submodule.span ℤ (Set.range fun i => euclideanRow (A i)) := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hs (Submodule.subset_span (Set.mem_range_self i)))
  change euclideanRow (B i) ∈ _
  rw [← ha, euclideanRow_sum a (fun k : Fin m => (A k : Fin n → ℚ))]
  simp only [Int.cast_smul_eq_zsmul]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self k))

/-- Simultaneous approximation selector built from any rational row-lattice reducer. -/
@[expose] def shortSelectorWith {p : ℕ}
    (reduce : Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ)
    (M : ℕ) (u : Fin p → ℚ) : ℕ × (Fin p → ℤ) :=
  let α := 1 / (searchDenominator p M : ℚ) ^ (p + 1)
  decodeGraphRow α u (reduce (rationalGraphMatrix α u) 0)

/-- Soundness of `shortSelectorWith` for any `(3 / 4)`-LLL rational reducer. -/
theorem shortSelectorWith_correct {p M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (reduce : Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ → Matrix (Fin (p + 1)) (Fin (p + 1)) ℚ)
    (hReduce : ∀ A, LinearIndependent ℝ (fun i => euclideanRow (A i)) →
      IsReduced (3 / 4) (fun i => euclideanRow (reduce A i)) ∧
      Submodule.span ℤ (Set.range (reduce A)) = Submodule.span ℤ (Set.range A))
    (u : Fin p → ℚ) :
    0 < (shortSelectorWith reduce M u).1 ∧
    (shortSelectorWith reduce M u).1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |((shortSelectorWith reduce M u).1 : ℚ) * u i - (shortSelectorWith reduce M u).2 i| ≤
        1 / (8 * (p : ℚ) * M) := by
  let Q := searchDenominator p M
  let α : ℚ := 1 / (Q : ℚ) ^ (p + 1)
  let A := rationalGraphMatrix α u
  let B := reduce A
  let b := fun i => euclideanRow (B i)
  have hQ : 0 < Q := searchDenominator_pos p M
  have hQr : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hα : 0 < α := by dsimp [α]; positivity
  have hαr : (α : ℝ) = 1 / (Q : ℝ) ^ (p + 1) := by simp [α]
  have hA := rationalGraphMatrix_rows α u
  have hi : LinearIndependent ℝ (fun i => euclideanRow (A i)) := by
    rw [hA]; exact graphGenerators_independent (by exact_mod_cast hα.ne') _
  obtain ⟨hr, hs⟩ := hReduce A hi
  have hbi : LinearIndependent ℝ b := independent_of_same_integer_row_lattice hi hs
  have hspan : Submodule.span ℤ (Set.range b) =
      Submodule.span ℤ
        (Set.range (graphGenerators (1 / (Q : ℝ) ^ (p + 1)) (fun i => (u i : ℝ)))) := by
    rw [← hαr, ← hA]
    exact le_antisymm (euclideanRow_span_le B A hs.le) (euclideanRow_span_le A B hs.ge)
  have hvec := (mem_graphLattice_iff _ _ (b 0)).mp
    (hspan ▸ Submodule.subset_span (Set.mem_range_self 0))
  obtain ⟨q, z, hvec⟩ := hvec
  have hnorm := (graph_reduced_first_short hQ (fun i => (u i : ℝ)) b hr hspan).trans
    (searchDenominator_graph_norm hp hM)
  have hne := hbi.ne_zero 0
  have hthreshold : 1 / (8 * (p : ℝ) * M) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [mul_le_mul hp' hM' (by positivity) (by positivity)]
  rw [hvec] at hnorm hne
  have hqn := graphVector_q_ne_zero_of_norm_lt_one hne (hnorm.trans_lt hthreshold)
  have h0 : B 0 0 = α * q := by
    have hg := congrArg (fun x : EuclideanSpace ℝ (Fin (p + 1)) => x 0) hvec
    change ((B 0 0 : ℚ) : ℝ) = _ at hg
    rw [graphVector_zero_coord, ← hαr] at hg
    exact Rat.cast_injective (α := ℝ) (by simpa using hg)
  have hcoord (i : Fin p) : B 0 i.succ = q * u i - z i := by
    have hg := congrArg (fun x : EuclideanSpace ℝ (Fin (p + 1)) => x i.succ) hvec
    change ((B 0 i.succ : ℚ) : ℝ) = _ at hg
    rw [graphVector_succ_coord] at hg
    exact Rat.cast_injective (α := ℝ) (by simpa using hg)
  change 0 < (decodeGraphRow α u (B 0)).1 ∧ (decodeGraphRow α u (B 0)).1 ≤ Q ^ (p + 1) ∧
    ∀ i, |((decodeGraphRow α u (B 0)).1 : ℚ) * u i - (decodeGraphRow α u (B 0)).2 i| ≤ _
  rw [decodeGraphRow_eq α hα.ne' u _ q z h0 hcoord]
  refine ⟨Int.natAbs_pos.mpr hqn, ?_, ?_⟩
  · have hh := (PiLp.norm_apply_le
      (graphVector (1 / (Q : ℝ) ^ (p + 1)) (fun i => (u i : ℝ)) q z) 0).trans hnorm
    have hg : |(q : ℝ)| / (Q : ℝ) ^ (p + 1) ≤ 1 := by
      apply le_trans _ hthreshold.le
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hQr, div_eq_mul_inv, mul_comm] using hh
    have hn : (q.natAbs : ℝ) ≤ (Q : ℝ) ^ (p + 1) := by
      simpa [Nat.cast_natAbs, Int.cast_abs] using (div_le_iff₀ (by positivity)).mp hg
    exact_mod_cast hn
  · intro i
    have hh := (PiLp.norm_apply_le
      (graphVector (1 / (Q : ℝ) ^ (p + 1)) (fun t => (u t : ℝ)) q z) i.succ).trans hnorm
    have hrat : |(q : ℚ) * u i - z i| ≤ 1 / (8 * (p : ℚ) * M) := by
      apply (Rat.cast_le (K := ℝ)).mp
      simpa [Real.norm_eq_abs] using hh
    change |(q.natAbs : ℚ) * u i - ((if 0 ≤ q then z i else -z i : ℤ) : ℚ)| ≤ _
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases h : 0 ≤ q
    · simpa [h, abs_of_nonneg (show 0 ≤ (q : ℚ) by exact_mod_cast h)] using hrat
    · simpa only [h, ite_false, Int.cast_neg,
        abs_of_neg (show (q : ℚ) < 0 by exact_mod_cast lt_of_not_ge h),
        neg_mul, neg_sub_neg, abs_sub_comm (z i : ℚ)] using hrat

/-- Executable simultaneous rational approximator backed by
`Cslib.Algorithms.LatticeReduction.lll`. -/
@[expose] def lllShortSelector {p : ℕ} (M : ℕ) (u : Fin p → ℚ) : ℕ × (Fin p → ℤ) :=
  shortSelectorWith reduceRational M u

/-- Soundness of `lllShortSelector` via `reduceRational_spec`. -/
theorem lllShortSelector_correct {p M : ℕ} (hp : 0 < p) (hM : 0 < M) (u : Fin p → ℚ) :
    0 < (lllShortSelector M u).1 ∧
    (lllShortSelector M u).1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |((lllShortSelector M u).1 : ℚ) * u i - (lllShortSelector M u).2 i| ≤
        1 / (8 * (p : ℚ) * M) :=
  shortSelectorWith_correct hp hM reduceRational reduceRational_spec u

end LLLShortSelector

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
