/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance
public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Tactic.Ring

/-!
# Sparse Farkas Certificates and Marked-Coordinate Subspace Dichotomy

This module builds the sparse Carathéodory conic reduction, sparse normalized Farkas certificates,
the marked-coordinate subspace dichotomy on `dotOrthogonal`, and the homogeneous slack-space
encoding (`slackMap`) used in Section 2 of [OpenAI2026StronglyPolynomialLP].

It reuses `Matrix.not_exists_mulVec_le_iff` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas` and
`Cslib.LinearAlgebra.CircuitImbalance.dotOrthogonal` from
`CslibFrontier.Foundations.LinearAlgebra.Matrix.CircuitImbalance` rather than duplicating
Fourier–Motzkin elimination or orthogonal-complement definitions.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.SparseCertificate`: verified sparse Farkas
  infeasibility certificate (`0 ≤ y`, `Aᵀ *ᵥ y = 0`, `b ⬝ᵥ y < 0`, `|supp y| ≤ A.rank + 1`).
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slackMap`: homogeneous slack embedding
  `(β, u) ↦ (β, β • b - A *ᵥ u)`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.independent_nonneg_sum_supported`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.sparse_nonneg_sum_supported`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.convex_sparse_min`: conic Carathéodory
  support compression over arbitrary linearly ordered fields.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.sparse_certificate_supported`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.sparse_certificate`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.sparse_alternative`: normalized Farkas
  certificates with `b ⬝ᵥ z = -1` and support size at most `A.rank + 1`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.subspace_coordinate_alternative`:
  exactly one of `W` and `dotOrthogonal W` contains a nonnegative vector positive at `i`.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_primal_iff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_orthogonal_iff`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.slack_dual_iff`: equivalence between
  LP feasibility / Farkas certificates and marked-coordinate witnesses in `range (slackMap A b)`
  and its `dotOrthogonal`.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 2.1
* [A. Schrijver, *Theory of Linear and Integer Programming*][Schrijver1986], Section 7.3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Farkas.{Basic,Sparse,Subspace}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix Module Cslib.LinearAlgebra.CircuitImbalance
open scoped BigOperators Matrix

section ConicCaratheodory

variable {K ι E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem exists_pos_of_sum_zero_of_ne_zero {s : Finset ι} (u : ι → K)
    (hsum : ∑ i ∈ s, u i = 0) (hne : ∃ j ∈ s, u j ≠ 0) : ∃ k ∈ s, 0 < u k := by
  by_contra hno
  push Not at hno
  obtain ⟨j, hjs, hjne⟩ := hne
  have hjlt : u j < 0 := lt_of_le_of_ne (hno j hjs) hjne
  have hlt : ∑ i ∈ s, u i < 0 := sum_neg' (fun i hi => hno i hi) ⟨j, hjs, hjlt⟩
  exact hlt.ne hsum

/-- Eliminate a linear dependence among the active generators of a nonnegative sum without
increasing a linear objective `c`. -/
private theorem reduce_nonneg_sum [AddCommGroup E] [Module K E]
    (v : ι → E) (c : ι → K)
    (hdir : ∀ (s : Finset ι), ¬LinearIndepOn K v (s : Set ι) →
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧ 0 ≤ ∑ i ∈ s, g i * c i ∧
        ∃ k ∈ s, 0 < g k)
    (s : Finset ι) (w : ι → K) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), t ⊆ s ∧ LinearIndepOn K v (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • v i) = ∑ i ∈ s, w i • v i ∧
      ∑ i ∈ t, z i * c i ≤ ∑ i ∈ s, w i * c i := by
  classical
  induction s using Finset.strongInductionOn generalizing w with | _ s ih =>
  by_cases hind : LinearIndepOn K v (s : Set ι)
  · exact ⟨s, w, Subset.rfl, hind, hw, rfl, le_rfl⟩
  obtain ⟨g, hgz, hgc, k, hks, hk⟩ := hdir s hind
  let pos := s.filter fun i => 0 < g i
  obtain ⟨p, hp, hpmin⟩ := pos.exists_min_image (fun i => w i / g i)
    ⟨k, mem_filter.mpr ⟨hks, hk⟩⟩
  obtain ⟨hps, hpg⟩ := mem_filter.mp hp
  let a := w p / g p
  let w' := fun i => w i - a * g i
  have ha : 0 ≤ a := div_nonneg (hw p hps) hpg.le
  have hw' : ∀ i ∈ s, 0 ≤ w' i := by
    intro i hi
    apply sub_nonneg.mpr
    by_cases hgi : 0 < g i
    · exact (le_div_iff₀ hgi).mp (hpmin i (mem_filter.mpr ⟨hi, hgi⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_gt hgi)).trans (hw i hi)
  have hpzero : w' p = 0 := by simp [w', a, hpg.ne']
  have heq : ∑ i ∈ s.erase p, w' i • v i = ∑ i ∈ s, w i • v i := by
    rw [sum_erase (f := fun i => w' i • v i) s (by simp [hpzero])]
    simp only [w', sub_smul, sum_sub_distrib, mul_smul, ← smul_sum, hgz, smul_zero, sub_zero]
  have hcost : ∑ i ∈ s.erase p, w' i * c i ≤ ∑ i ∈ s, w i * c i := by
    rw [sum_erase (f := fun i => w' i * c i) s (by simp [hpzero])]
    simp only [w', sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
    exact sub_le_self _ (mul_nonneg ha hgc)
  obtain ⟨t, z, ht, hi, hz, hrep, hle⟩ := ih (s.erase p) (erase_ssubset hps) w'
    (fun i hi => hw' i (mem_of_mem_erase hi))
  exact ⟨t, z, ht.trans (erase_subset p s), hi, hz, hrep.trans heq, hle.trans hcost⟩

/-- Preserve a nonnegative linear combination on a linearly independent subset of its original
support. -/
theorem independent_nonneg_sum_supported [Fintype ι] [AddCommGroup E] [Module K E]
    (v : ι → E) (w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ι → K, (∀ i, 0 ≤ z i) ∧ (∑ i, z i • v i) = ∑ i, w i • v i ∧
      LinearIndepOn K v (Function.support z) ∧ Function.support z ⊆ Function.support w := by
  classical
  have dir (s : Finset ι) (h : ¬LinearIndepOn K v (s : Set ι)) :
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧
        0 ≤ (∑ i ∈ s, g i * (0 : K)) ∧ ∃ k ∈ s, 0 < g k := by
    obtain ⟨u, hu, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨fun i => -u i, by simp [neg_smul, hu], by simp, j, hj, neg_pos.mpr hneg⟩
    · exact ⟨u, hu, by simp, j, hj, hpos⟩
  let S := univ.filter fun i => w i ≠ 0
  obtain ⟨t, z, htS, hind, hz, hrep, _⟩ := reduce_nonneg_sum v (fun _ => 0) dir S w
    (fun i _ => hw i)
  have hfull : (∑ i ∈ S, w i • v i) = ∑ i, w i • v i :=
    sum_filter_of_ne fun i _ hi hwz => hi (by simp [hwz])
  let z' := fun i => if i ∈ t then z i else 0
  have hsum : (∑ i, z' i • v i) = ∑ i ∈ t, z i • v i := by
    simp [z', ite_smul]
  have hsub : Function.support z' ⊆ (t : Set ι) := by
    intro i hi
    by_contra hnt
    change i ∉ t at hnt
    exact hi (by simp [z', hnt])
  exact ⟨z', fun i => by dsimp [z']; split_ifs with hi; exacts [hz i hi, le_rfl],
    hsum.trans (hrep.trans hfull), hind.mono hsub,
    fun _ hi => (mem_filter.mp (htS (hsub hi))).2⟩

/-- Conic Carathéodory theorem with support inclusion: a nonnegative combination in finite
dimension uses at most `finrank K E` generators from the original support. -/
theorem sparse_nonneg_sum_supported [Fintype ι] [AddCommGroup E] [Module K E] [Module.Finite K E]
    (v : ι → E) (w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ z : ι → K, (∀ i, 0 ≤ z i) ∧ (∑ i, z i • v i) = ∑ i, w i • v i ∧
      (univ.filter fun i => z i ≠ 0).card ≤ finrank K E ∧
      Function.support z ⊆ Function.support w := by
  classical
  obtain ⟨z, hz, hsum, hind, hsup⟩ := independent_nonneg_sum_supported v w hw
  let t := univ.filter fun i => z i ≠ 0
  have h : LinearIndepOn K v (t : Set ι) := by simpa [t, Function.support] using hind
  exact ⟨z, hz, hsum, by simpa using h.fintype_card_le_finrank, hsup⟩

/-- Compress nonnegative weights without increasing a linear objective while preserving the
total weight and keeping augmented rows `(H i, 1)` linearly independent on the retained support. -/
theorem convex_sparse_min [Fintype ι] [AddCommGroup E] [Module K E]
    (H : ι → E) (c w : ι → K) (hw : ∀ i, 0 ≤ w i) :
    ∃ (t : Finset ι) (z : ι → K), LinearIndepOn K (fun i => (H i, (1 : K))) (t : Set ι) ∧
      (∀ i ∈ t, 0 ≤ z i) ∧ (∑ i ∈ t, z i • H i) = ∑ i, w i • H i ∧
      (∑ i ∈ t, z i) = ∑ i, w i ∧ (∑ i ∈ t, z i * c i) ≤ ∑ i, w i * c i := by
  classical
  let v := fun i => (H i, (1 : K))
  have dir (s : Finset ι) (h : ¬LinearIndepOn K v (s : Set ι)) :
      ∃ g : ι → K, (∑ i ∈ s, g i • v i) = 0 ∧
        0 ≤ (∑ i ∈ s, g i * c i) ∧ ∃ k ∈ s, 0 < g k := by
    obtain ⟨u, hu, j, hj, hne⟩ := not_linearIndepOn_finset_iff.mp h
    have hu0 : ∑ i ∈ s, u i = 0 := by
      simpa [v, Prod.snd_sum] using congrArg Prod.snd hu
    by_cases hc : 0 ≤ ∑ i ∈ s, u i * c i
    · exact ⟨u, hu, hc, exists_pos_of_sum_zero_of_ne_zero u hu0 ⟨j, hj, hne⟩⟩
    · refine ⟨fun i => -u i, by simp [neg_smul, hu],
        by simpa using (neg_nonneg.mpr (le_of_not_ge hc)), ?_⟩
      exact exists_pos_of_sum_zero_of_ne_zero (fun i => -u i) (by simp [hu0])
        ⟨j, hj, neg_ne_zero.mpr hne⟩
  obtain ⟨t, z, _, hind, hz, hrep, hle⟩ := reduce_nonneg_sum v c dir univ w (fun i _ => hw i)
  exact ⟨t, z, hind, hz, by simpa [v, Prod.fst_sum] using congrArg Prod.fst hrep,
    by simpa [v, Prod.snd_sum] using congrArg Prod.snd hrep, hle⟩

/-- A Farkas certificate can be normalized to `b ⬝ᵥ z = -1` and supported on at most `A.rank + 1`
rows inside the support of the original certificate. -/
theorem sparse_certificate_supported {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K)
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) :
    ∃ z : Fin m → K, 0 ≤ z ∧ Aᵀ *ᵥ z = 0 ∧ b ⬝ᵥ z = -1 ∧
      (univ.filter fun i => z i ≠ 0).card ≤ A.rank + 1 ∧
      Function.support z ⊆ Function.support y := by
  classical
  let W := Submodule.span K (Set.range A.row)
  let row (i : Fin m) : W := ⟨A.row i, Submodule.subset_span ⟨i, rfl⟩⟩
  let v (i : Fin m) := (row i, b i)
  let scale := (-(b ⬝ᵥ y))⁻¹
  have hscale : 0 ≤ scale := (inv_pos.mpr (neg_pos.mpr hb)).le
  let w : Fin m → K := scale • y
  have hw (i : Fin m) : 0 ≤ w i := mul_nonneg hscale (hy i)
  have hAw : Aᵀ *ᵥ w = 0 := by simp [w, Matrix.mulVec_smul, hA]
  have hbw : b ⬝ᵥ w = -1 := by
    rw [show w = scale • y from rfl, dotProduct_smul]
    simp [scale, hb.ne]
  obtain ⟨z, hz, hrep, hcard, hsupp⟩ := sparse_nonneg_sum_supported v w hw
  refine ⟨z, hz, ?_, ?_, ?_, ?_⟩
  · funext j
    let f : W × K →ₗ[K] K := (LinearMap.proj j).comp (W.subtype.comp (LinearMap.fst K W K))
    have h := congrArg f hrep
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z i * A i j) = ∑ i, w i * A i j at h
    simpa [Matrix.mulVec, dotProduct, mul_comm] using h.trans (by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hAw j)
  · have h := congrArg (LinearMap.snd K W K) hrep
    simp only [map_sum, map_smul, smul_eq_mul] at h
    change (∑ i, z i * b i) = ∑ i, w i * b i at h
    simpa [dotProduct, mul_comm] using h.trans (by simpa [dotProduct, mul_comm] using hbw)
  · simpa [Module.finrank_prod, W, Matrix.finrank_span_range_row] using hcard
  · intro i hi hzero
    exact hsupp hi (by simp [w, hzero])

/-- Sparse normalized Farkas certificate without support-inclusion tracking. -/
theorem sparse_certificate {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b y : Fin m → K)
    (hy : 0 ≤ y) (hA : Aᵀ *ᵥ y = 0) (hb : b ⬝ᵥ y < 0) :
    ∃ z : Fin m → K, 0 ≤ z ∧ Aᵀ *ᵥ z = 0 ∧ b ⬝ᵥ z = -1 ∧
      (univ.filter fun i => z i ≠ 0).card ≤ A.rank + 1 := by
  obtain ⟨z, hz, hA', hb', hc, _⟩ := sparse_certificate_supported A b y hy hA hb
  exact ⟨z, hz, hA', hb', hc⟩

/-- Finite-dimensional Farkas alternative over any linearly ordered field, returning either a
primal feasible point or a normalized sparse multiplier (`b ⬝ᵥ y = -1`,
`|supp y| ≤ A.rank + 1`), built directly on `Matrix.not_exists_mulVec_le_iff`. -/
theorem sparse_alternative {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ x, A *ᵥ x ≤ b) ∨
    (∃ y : Fin m → K, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -1 ∧
      (univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1) := by
  by_cases h : ∃ x, A *ᵥ x ≤ b
  · exact Or.inl h
  · obtain ⟨y, hy, hyA, hyb⟩ := (Matrix.not_exists_mulVec_le_iff A b).mp h
    rw [← Matrix.mulVec_transpose] at hyA
    rw [dotProduct_comm] at hyb
    exact Or.inr (sparse_certificate A b y hy hyA hyb)

end ConicCaratheodory

section SubspaceAlternative

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Marked-coordinate subspace dichotomy** ([OpenAI2026StronglyPolynomialLP], Section 2.1):
for every subspace `W ≤ (Fin n → K)` and coordinate `i`, exactly one of `W` and
`dotOrthogonal W` contains a nonnegative vector strictly positive at `i`. -/
theorem subspace_coordinate_alternative {n : ℕ} (W : Submodule K (Fin n → K)) (i : Fin n) :
    (∃ x ∈ W, 0 ≤ x ∧ 0 < x i) ↔
      ¬ ∃ y ∈ dotOrthogonal W, 0 ≤ y ∧ 0 < y i := by
  constructor
  · rintro ⟨x, hx, hx₀, hxi⟩ ⟨y, hy, hy₀, hyi⟩
    have hxy : 0 < y ⬝ᵥ x := Finset.sum_pos' (fun j _ => mul_nonneg (hy₀ j) (hx₀ j))
      ⟨i, Finset.mem_univ _, mul_pos hyi hxi⟩
    exact hxy.ne' (hy x hx)
  · intro hno
    let e := (Module.finBasis K W).equivFun
    let f := W.subtype.comp e.symm.toLinearMap
    let M := LinearMap.toMatrix' f
    let u : Fin n → K := Pi.single i 1
    by_cases hfeas : ∃ z, (-M) *ᵥ z ≤ -u
    · obtain ⟨z, hz⟩ := hfeas
      have hdom : u ≤ M *ᵥ z := fun j => by
        simpa only [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz j
      have hm : M *ᵥ z ∈ W := by
        rw [LinearMap.toMatrix'_mulVec]
        exact (e.symm z).property
      have hu₀ : 0 ≤ u := Pi.single_nonneg.mpr zero_le_one
      have hui : (1 : K) ≤ (M *ᵥ z) i := by simpa [u] using hdom i
      exact ⟨_, hm, hu₀.trans hdom, zero_lt_one.trans_le hui⟩
    · obtain ⟨y, hy, hM, hu⟩ := (Matrix.not_exists_mulVec_le_iff (-M) (-u)).mp hfeas
      apply False.elim ∘ hno
      have hM₀ : y ᵥ* M = 0 := by simpa [Matrix.vecMul_neg] using hM
      have hyi : 0 < y i := by
        have : -(y i) < 0 := by simpa [u] using hu
        linarith
      refine ⟨y, fun x hx => ?_, hy, hyi⟩
      have heq : M *ᵥ e ⟨x, hx⟩ = x := by simp [M, f]
      rw [← heq, Matrix.dotProduct_mulVec, hM₀, zero_dotProduct]

variable {m d : ℕ}

/-- Homogeneous slack parametrization `(β, u) ↦ (β, β • b - A *ᵥ u)` embedding LP feasibility
into the nonnegative orthant of a subspace of `K ^ (m + 1)`. -/
@[expose] def slackMap (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (K × (Fin d → K)) →ₗ[K] (Fin (m + 1) → K) where
  toFun z := Fin.cons z.1 (z.1 • b - A *ᵥ z.2)
  map_add' z w := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [Matrix.mulVec_add, add_smul]
    ring
  map_smul' r z := by
    ext i
    refine Fin.cases rfl (fun j => ?_) i
    simp [Matrix.mulVec_smul, mul_sub, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp, scoped grind =]
theorem slackMap_zero (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β : K) (u : Fin d → K) :
    slackMap A b (β, u) 0 = β := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp, scoped grind =]
theorem slackMap_succ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β : K) (u : Fin d → K)
    (j : Fin m) : slackMap A b (β, u) j.succ = β * b j - (A *ᵥ u) j := rfl

/-- A nonnegative vector in `range (slackMap A b)` positive at coordinate `0` is equivalent to a
primal feasible point `A *ᵥ x ≤ b` over the same ordered field `K`. -/
theorem slack_primal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ LinearMap.range (slackMap A b), 0 ≤ w ∧ 0 < w 0) ↔ ∃ x, A *ᵥ x ≤ b := by
  constructor
  · rintro ⟨_, ⟨⟨β, u⟩, rfl⟩, hn, hp⟩
    change 0 < β at hp
    refine ⟨β⁻¹ • u, fun i => ?_⟩
    rw [Matrix.mulVec_smul]
    change β⁻¹ * (A *ᵥ u) i ≤ b i
    have hi : 0 ≤ β * b i - (A *ᵥ u) i := hn i.succ
    simpa only [div_eq_inv_mul] using
      (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using sub_nonneg.mp hi)
  · rintro ⟨x, hx⟩
    refine ⟨slackMap A b (1, x), ⟨_, rfl⟩, fun i => ?_, zero_lt_one⟩
    refine Fin.cases zero_le_one (fun j => ?_) i
    change 0 ≤ 1 * b j - (A *ᵥ x) j
    simpa only [one_mul, sub_nonneg] using hx j

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem slack_pairing (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (β q : K)
    (u : Fin d → K) (y : Fin m → K) :
    (Fin.cons q y : Fin (m + 1) → K) ⬝ᵥ slackMap A b (β, u) =
      β * (q + b ⬝ᵥ y) - (Aᵀ *ᵥ y) ⬝ᵥ u := by
  have hdot : (Fin.cons q y : Fin (m + 1) → K) ⬝ᵥ slackMap A b (β, u) =
      q * β + y ⬝ᵥ (β • b - A *ᵥ u) := by
    simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, slackMap_zero,
      slackMap_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdot, dotProduct_sub, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm y b, smul_eq_mul]
  ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Membership in `dotOrthogonal (range (slackMap A b))` is equivalent to the two homogeneous
Farkas equations `Aᵀ *ᵥ y = 0` and `b ⬝ᵥ y = -q`. -/
theorem slack_orthogonal_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) (q : K)
    (y : Fin m → K) :
    (Fin.cons q y : Fin (m + 1) → K) ∈ dotOrthogonal (LinearMap.range (slackMap A b)) ↔
      Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y = -q := by
  constructor
  · intro h
    have hh (β : K) (u : Fin d → K) : β * (q + b ⬝ᵥ y) - (Aᵀ *ᵥ y) ⬝ᵥ u = 0 :=
      (slack_pairing A b β q u y).symm.trans (h _ ⟨(β, u), rfl⟩)
    refine ⟨dotProduct_eq_zero _ (fun u => ?_), ?_⟩
    · simpa using hh 0 u
    · have hsum : q + b ⬝ᵥ y = 0 := by simpa using hh 1 0
      exact eq_neg_of_add_eq_zero_right hsum
  · rintro ⟨hne, heq⟩ _ ⟨⟨β, u⟩, rfl⟩
    simp [slack_pairing, hne, heq]

/-- A nonnegative vector in `dotOrthogonal (range (slackMap A b))` positive at coordinate `0` is
equivalent to a Farkas infeasibility certificate for `A *ᵥ x ≤ b`. -/
theorem slack_dual_iff (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    (∃ w ∈ dotOrthogonal (LinearMap.range (slackMap A b)), 0 ≤ w ∧ 0 < w 0) ↔
      ∃ y : Fin m → K, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b ⬝ᵥ y < 0 := by
  constructor
  · rintro ⟨w, hw, hn, hp⟩
    have ho := (slack_orthogonal_iff A b (w 0) (Fin.tail w)).mp (by simpa using hw)
    exact ⟨Fin.tail w, fun i => hn i.succ, ho.1, ho.2.trans_lt (neg_neg_of_pos hp)⟩
  · rintro ⟨y, hn, hA, hneg⟩
    refine ⟨Fin.cons (-(b ⬝ᵥ y)) y, (slack_orthogonal_iff _ _ _ _).mpr ⟨hA, by simp⟩,
      fun i => Fin.cases (neg_pos.mpr hneg).le hn i, neg_pos.mpr hneg⟩

end SubspaceAlternative

/-- Verified sparse Farkas infeasibility certificate for `A *ᵥ x ≤ b`. -/
structure SparseCertificate {K : Type*} [Field K] [LinearOrder K]
    {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J K) (b y : I → K) : Prop where
  /-- Nonnegativity of the row multipliers. -/
  nonnegative : 0 ≤ y
  /-- Row combination annihilates all columns of `A`. -/
  annihilates : Aᵀ *ᵥ y = 0
  /-- Strict contradiction on the right-hand side. -/
  negative : b ⬝ᵥ y < 0
  /-- Support cardinality is at most `A.rank + 1`. -/
  sparse : (Finset.univ.filter fun i => y i ≠ 0).card ≤ A.rank + 1

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
