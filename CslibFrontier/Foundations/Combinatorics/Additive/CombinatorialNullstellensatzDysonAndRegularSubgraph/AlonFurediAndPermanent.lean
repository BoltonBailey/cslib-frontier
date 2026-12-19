/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent

import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.GridNullstellensatz
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.Data.MvPolynomial.TopDegreeProd
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Alon–Füredi Punctured-Grid Hyperplane Covering and Alon's Permanent Lemma

Strictly zero-`Real` and zero-`Complex` formalization of:

* `alon_furedi_punctured_grid_le`: Alon–Füredi (1993) lower bound `∑ (|S_i| - 1) ≤ m` for affine
  hyperplanes covering `(∏ S_i) \ {b}` while missing `b` [AlonFuredi1993].
* `exists_puncturedGridHyperplaneCover_iff`: exact `iff` characterization of valid cover sizes
  together with pairwise-distinct coordinate-hyperplane attainment at equality.
* `alon_permanent_lemma`: Alon's (1999) Permanent Lemma over every integral domain [Alon1999],
  proved via Mathlib's computable `Matrix.permanent` and top-degree product stability.

## Main definitions

* `Cslib.Combinatorics.CombinatorialNullstellensatz.IsPuncturedGridHyperplaneCover`

## Main results

* `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_furedi_punctured_grid_le`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.exists_puncturedGridHyperplaneCover_iff`
* `Cslib.Combinatorics.CombinatorialNullstellensatz.alon_permanent_lemma`

## References

* [N. Alon, Z. Füredi, *Covering the cube by affine hyperplanes*][AlonFuredi1993]
* [N. Alon, *Combinatorial Nullstellensatz*][Alon1999]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.CombinatorialNullstellensatz

open scoped BigOperators

universe u

/-- `m` genuine affine hyperplanes `{x | ∑_i ℓ_r i * x_i + c_r = 0}` (each with nonzero normal
`ℓ_r ≠ 0`) cover `(∏ S_i) \ {b}` while all missing `b`. -/
@[expose] def IsPuncturedGridHyperplaneCover {K : Type u} [CommRing K] {n m : ℕ}
    (S : Fin n → Finset K) (b : Fin n → K) (ℓ : Fin m → Fin n → K) (c : Fin m → K) : Prop :=
  (∀ r : Fin m, ℓ r ≠ 0) ∧
    (∀ r : Fin m, (∑ i : Fin n, ℓ r i * b i) + c r ≠ 0) ∧
    ∀ x : Fin n → K, (∀ i : Fin n, x i ∈ S i) → x ≠ b →
      ∃ r : Fin m, (∑ i : Fin n, ℓ r i * x i) + c r = 0

/-- N. Alon and Z. Füredi's (1993) punctured finite-grid affine hyperplane-covering lower bound
[AlonFuredi1993]. -/
theorem alon_furedi_punctured_grid_le {K : Type u} [Field K] {n m : ℕ}
    (S : Fin n → Finset K) {b : Fin n → K} (hb : ∀ i : Fin n, b i ∈ S i)
    {ℓ : Fin m → Fin n → K} {c : Fin m → K}
    (hcov : IsPuncturedGridHyperplaneCover S b ℓ c) :
    ∑ i : Fin n, ((S i).card - 1) ≤ m := by
  classical
  by_contra hlt
  have hm : m < ∑ i : Fin n, ((S i).card - 1) := Nat.lt_of_not_ge hlt
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (S i).card - 1
  have hd_deg : d.degree = ∑ i : Fin n, ((S i).card - 1) := Finsupp.degree_eq_sum d
  have hcard : ∀ i : Fin n, (S i).card = d i + 1 := fun i =>
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b i, hb i⟩)).symm
  let P : MvPolynomial (Fin n) K :=
    ∏ r : Fin m, ((∑ i : Fin n, MvPolynomial.C (ℓ r i) * MvPolynomial.X i) + MvPolynomial.C (c r))
  have hP_deg : P.totalDegree ≤ m := by total_degree
  have hcoeff0 : P.coeff d = 0 := MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by
    rw [← Finsupp.degree_apply, hd_deg]
    exact hP_deg.trans_lt hm)
  have hmax : ∀ q ∈ P.support, d ≤ q → q = d := fun q hq hdq => by
    have hsum : d.degree ≤ q.degree := by
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      exact Finset.sum_le_sum fun i _ => hdq i
    have hq_le : q.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hq
    omega
  have hlm := schauz_lason_grid_coeff P d S hmax hcard
  rw [hcoeff0, Finset.sum_eq_single b
    (fun x hx hxb => by
      obtain ⟨r, hr⟩ := hcov.right.right x (Fintype.mem_piFinset.mp hx) hxb
      have hx0 : MvPolynomial.eval x P = 0 := by
        simp only [P, map_prod, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ r) hr
      rw [hx0, zero_div])
    (fun h => absurd (Fintype.mem_piFinset.mpr hb) h)] at hlm
  have heval_b : MvPolynomial.eval b P ≠ 0 := by
    simp only [P, map_prod, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => hcov.right.left r
  have hden_ne : (∏ i : Fin n, ∏ s ∈ (S i).erase (b i), (b i - s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun s hs =>
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  exact div_ne_zero heval_b hden_ne hlm.symm

@[local simp]
private theorem coordHyperplane_eval {K : Type u} [CommRing K] {n : ℕ}
    (i : Fin n) (s : K) (x : Fin n → K) :
    (∑ j : Fin n, (if j = i then (1 : K) else 0) * x j) + (-s) = x i - s := by
  simp [sub_eq_add_neg]

private theorem coordHyperplane_eq_iff {K : Type u} [Ring K] [Nontrivial K] {n : ℕ}
    {i₁ i₂ : Fin n} {s₁ s₂ : K}
    (hset : {x : Fin n → K | x i₁ = s₁} = {x : Fin n → K | x i₂ = s₂}) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  have hmem : ∀ x : Fin n → K, x i₁ = s₁ ↔ x i₂ = s₂ := Set.ext_iff.mp hset
  have hi : i₁ = i₂ := by
    by_contra hne
    have h := (hmem (Function.update (fun _ => s₂ + 1) i₁ s₁)).mp (Function.update_self ..)
    rw [Function.update_of_ne (Ne.symm hne)] at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero s₂).symm))
  exact ⟨hi, (hmem (fun _ => s₁)).mp rfl⟩

private theorem coordHyperplaneCover_exact {K : Type u} [Field K] {n : ℕ}
    (S : Fin n → Finset K) {b : Fin n → K} (hb : ∀ i : Fin n, b i ∈ S i) :
    let N : ℕ := ∑ i : Fin n, ((S i).card - 1)
    ∃ (ℓ₀ : Fin N → Fin n → K) (c₀ : Fin N → K),
      IsPuncturedGridHyperplaneCover S b ℓ₀ c₀ ∧
      Function.Injective (fun r : Fin N =>
        {x : Fin n → K | (∑ i : Fin n, ℓ₀ r i * x i) + c₀ r = 0}) ∧
      ∀ r : Fin N, ∃ (i : Fin n) (s : K),
        s ∈ S i ∧ s ≠ b i ∧ ℓ₀ r = (fun j => if j = i then 1 else 0) ∧ c₀ r = -s := by
  classical
  let N : ℕ := ∑ i : Fin n, ((S i).card - 1)
  let σ : Finset (Σ _ : Fin n, K) := Finset.univ.sigma fun i => (S i).erase (b i)
  have hσ_card : Fintype.card {p // p ∈ σ} = N := by
    rw [Fintype.card_coe, Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.card_erase_of_mem (hb i)
  let e : Fin N ≃ {p // p ∈ σ} := (Fintype.equivFinOfCardEq hσ_card).symm
  let ℓ₀ : Fin N → Fin n → K := fun r j => if j = (e r).val.fst then 1 else 0
  let c₀ : Fin N → K := fun r => -(e r).val.snd
  have hmem_e : ∀ r : Fin N, (e r).val.snd ≠ b (e r).val.fst ∧ (e r).val.snd ∈ S (e r).val.fst :=
    fun r => Finset.mem_erase.mp (Finset.mem_sigma.mp (e r).property).right
  refine ⟨ℓ₀, c₀, ⟨fun r h0 => one_ne_zero (α := K) (by simpa [ℓ₀] using congrFun h0 (e r).val.fst),
    fun r => by
      rw [coordHyperplane_eval]
      exact sub_ne_zero.mpr (hmem_e r).left.symm,
    fun x hx hxb => ?_⟩,
    fun r₁ r₂ hset => ?_,
    fun r => ⟨(e r).val.fst, (e r).val.snd, (hmem_e r).right, (hmem_e r).left, rfl, rfl⟩⟩
  · have ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ b i := Function.ne_iff.mp hxb
    have hmem : (⟨i, x i⟩ : Σ _ : Fin n, K) ∈ σ :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hi, hx i⟩⟩
    refine ⟨e.symm ⟨⟨i, x i⟩, hmem⟩, ?_⟩
    simp [ℓ₀, c₀]
  · have hset' : {x : Fin n → K | x (e r₁).val.fst = (e r₁).val.snd} =
        {x : Fin n → K | x (e r₂).val.fst = (e r₂).val.snd} := by
      ext x
      have hx := Set.ext_iff.mp hset x
      simpa [ℓ₀, c₀, ← sub_eq_add_neg, sub_eq_zero] using hx
    obtain ⟨hi, hs⟩ := coordHyperplane_eq_iff hset'
    exact e.injective (Subtype.ext (Sigma.ext hi (heq_of_eq hs)))

/-- Exact `iff` characterization of punctured-grid affine hyperplane cover sizes over every field
`K` (`∑ (|S_i| - 1) ≤ m` and `m = 0 ∨ 1 ≤ n`, since `K ^ 0` admits no affine hyperplane; `m > N`
allows repeated hyperplanes in the indexed family), with pairwise-distinct coordinate-hyperplane
attainment `X_i - s = 0` (`s ∈ S_i \ {b_i}`) at equality `m = ∑ (|S_i| - 1)` [AlonFuredi1993]. -/
theorem exists_puncturedGridHyperplaneCover_iff {K : Type u} [Field K] {n m : ℕ}
    (S : Fin n → Finset K) {b : Fin n → K} (hb : ∀ i : Fin n, b i ∈ S i) :
    ((∃ (ℓ : Fin m → Fin n → K) (c : Fin m → K), IsPuncturedGridHyperplaneCover S b ℓ c) ↔
      ∑ i : Fin n, ((S i).card - 1) ≤ m ∧ (m = 0 ∨ 1 ≤ n)) ∧
    (m = ∑ i : Fin n, ((S i).card - 1) →
      ∃ (ℓ : Fin m → Fin n → K) (c : Fin m → K),
        IsPuncturedGridHyperplaneCover S b ℓ c ∧
        Function.Injective (fun r : Fin m =>
          {x : Fin n → K | (∑ i : Fin n, ℓ r i * x i) + c r = 0}) ∧
        ∀ r : Fin m, ∃ (i : Fin n) (s : K),
          s ∈ S i ∧ s ≠ b i ∧ ℓ r = (fun j => if j = i then 1 else 0) ∧ c r = -s) := by
  let N : ℕ := ∑ i : Fin n, ((S i).card - 1)
  obtain ⟨ℓ₀, c₀, hcov₀, hinj₀, hform₀⟩ := coordHyperplaneCover_exact S hb
  refine ⟨⟨?_, ?_⟩, fun hm => hm ▸ ⟨ℓ₀, c₀, hcov₀, hinj₀, hform₀⟩⟩
  · rintro ⟨ℓ, c, hcov⟩
    refine ⟨alon_furedi_punctured_grid_le S hb hcov, ?_⟩
    by_cases hm : m = 0
    · exact Or.inl hm
    · right
      by_contra hn
      have hn0 : n = 0 := by omega
      subst hn0
      exact hcov.left ⟨0, Nat.pos_of_ne_zero hm⟩ (funext fun i => Fin.elim0 i)
  · rintro ⟨hNm, rfl | hn⟩
    · have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNm
      refine ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
        fun x hx hxb => Fin.elim0 (hN0 ▸ (hcov₀.right.right x hx hxb).choose)⟩
    · let i₀ : Fin n := ⟨0, hn⟩
      let ℓ : Fin m → Fin n → K := fun r =>
        if h : r.val < N then ℓ₀ ⟨r.val, h⟩ else fun j => if j = i₀ then 1 else 0
      let c : Fin m → K := fun r =>
        if h : r.val < N then c₀ ⟨r.val, h⟩ else -(b i₀ - 1)
      refine ⟨ℓ, c, fun r => ?_, fun r => ?_, fun x hx hxb => ?_⟩
      · dsimp only [ℓ]
        split_ifs with hr
        · exact hcov₀.left ⟨r.val, hr⟩
        · intro h0
          exact one_ne_zero (α := K) (by simpa using congrFun h0 i₀)
      · dsimp only [ℓ, c]
        split_ifs with hr
        · exact hcov₀.right.left ⟨r.val, hr⟩
        · simp
      · obtain ⟨r₀, hr₀⟩ := hcov₀.right.right x hx hxb
        have hrlt : r₀.val < N := r₀.isLt
        refine ⟨⟨r₀.val, lt_of_lt_of_le hrlt hNm⟩, ?_⟩
        simp only [ℓ, c, hrlt, ↓reduceDIte]
        exact hr₀

private theorem coeff_prod_linear_eq_ite_bijective {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (τ : Fin n → Fin n) :
    (∏ j : Fin n, (MvPolynomial.C (A j (τ j)) * MvPolynomial.X (τ j))).coeff
        (Finsupp.equivFunOnFinite.symm fun _ => 1) =
      if Function.Bijective τ then ∏ j : Fin n, A j (τ j) else 0 := by
  set d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.prod_X_eq_monomial_count,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have hiff : (Finsupp.equivFunOnFinite.symm fun i : Fin n =>
      (Finset.univ.filter fun j => τ j = i).card) = d ↔ Function.Bijective τ := by
    rw [Equiv.apply_eq_iff_eq, funext_iff]
    constructor
    · intro h
      have hsurj : Function.Surjective τ := fun i => by
        obtain ⟨j, hj⟩ := Finset.card_pos.mp ((h i).symm ▸ Nat.one_pos)
        exact ⟨j, (Finset.mem_filter.mp hj).right⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    · intro hbij i
      obtain ⟨j₀, hj₀⟩ := hbij.right i
      have hfilt : (Finset.univ.filter fun j => τ j = i) = {j₀} := by
        ext j
        simp [← hj₀, hbij.left.eq_iff]
      rw [hfilt, Finset.card_singleton]
  by_cases hbij : Function.Bijective τ
  · simp only [hbij, (hiff.mpr hbij).symm, ↓reduceIte, mul_one]
  · have hne : (Finsupp.equivFunOnFinite.symm fun i : Fin n =>
        (Finset.univ.filter fun j => τ j = i).card) ≠ d := fun h => hbij (hiff.mp h)
    simp only [hbij, hne.symm, ↓reduceIte, mul_zero]

private theorem coeff_prod_affine_eq_permanent {R : Type u} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R) :
    (∏ j : Fin n,
      ((∑ i : Fin n, MvPolynomial.C (A j i) * MvPolynomial.X i) -
        MvPolynomial.C (b j))).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.permanent := by
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  have hd_deg : d.degree = n := by
    rw [Finsupp.degree_eq_sum]
    simp [d]
  have htop := Cslib.ForMathlib.MvPolynomial.coeff_prod_eq_of_top_degree_eq Finset.univ
    (fun j => (∑ i : Fin n, MvPolynomial.C (A j i) * MvPolynomial.X i) - MvPolynomial.C (b j))
    (fun j => ∑ i : Fin n, MvPolynomial.C (A j i) * MvPolynomial.X i)
    (fun _ => 1) (fun _ _ => by total_degree)
    (fun j _ m hm => Cslib.ForMathlib.MvPolynomial.coeff_eq_of_totalDegree_sub_lt (by simp) hm)
    d (by simp [hd_deg])
  rw [htop, Finset.prod_univ_sum, MvPolynomial.coeff_sum,
    Finset.sum_congr rfl fun τ _ => coeff_prod_linear_eq_ite_bijective A τ,
    ← Finset.sum_filter, ← Matrix.permanent_transpose A, Matrix.permanent]
  symm
  exact Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩)
    (fun _ _ _ _ h => Equiv.ext (congrFun h))
    (fun τ hτ => ⟨Equiv.ofBijective τ (Finset.mem_filter.mp hτ).right, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- N. Alon's (1999) Permanent Lemma over every integral domain `R` (covering `|S_i| = 2` and all
`|S_i| ≥ 2`) [Alon1999]. -/
theorem alon_permanent_lemma {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hperm : A.permanent ≠ 0) (b : Fin n → R)
    (S : Fin n → Finset R) (hS : ∀ i : Fin n, 2 ≤ (S i).card) :
    ∃ x : Fin n → R, (∀ i : Fin n, x i ∈ S i) ∧ ∀ j : Fin n, A.mulVec x j ≠ b j := by
  let f : MvPolynomial (Fin n) R :=
    ∏ j : Fin n, ((∑ i : Fin n, MvPolynomial.C (A j i) * MvPolynomial.X i) - MvPolynomial.C (b j))
  let d : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1
  have hcoeff_d : f.coeff d = A.permanent := coeff_prod_affine_eq_permanent A b
  have hf_deg_le : f.totalDegree ≤ n := by total_degree
  have hd_deg : d.degree = n := by
    rw [Finsupp.degree_eq_sum]
    simp [d]
  have hf_deg : f.totalDegree = d.degree :=
    le_antisymm (hf_deg_le.trans_eq hd_deg.symm)
      (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (hcoeff_d ▸ hperm)))
  obtain ⟨x, hxS, hxf⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero f d
    (hcoeff_d ▸ hperm) hf_deg S fun i => by
      change 1 < (S i).card
      have := hS i
      omega
  refine ⟨x, hxS, fun j hmul => hxf ?_⟩
  simp only [f, map_prod, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  exact sub_eq_zero.mpr hmul

end Cslib.Combinatorics.CombinatorialNullstellensatz
