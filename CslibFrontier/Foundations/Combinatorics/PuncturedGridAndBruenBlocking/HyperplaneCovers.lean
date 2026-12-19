/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridMinProd
public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.BallSerra
import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.GridNonzeroLocus
import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.Internal
import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.SchauzLason
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.TotalDegree

/-!
# Multiplicity Hyperplane Covers on Grids, the Boolean Cube, and Punctured `AG(n, q)`

Applies `gridMinProd_le_card_not_vanishesToOrder` and `ballSerra_punctured_grid_totalDegree` to
families of affine hyperplanes over an arbitrary field:

* `alonFuredi_multiplicity_hyperplane_cover`: all-field `t`-fold hyperplane grid uncovered-point
  lower bound (handling trivial `0 = 0` hyperplanes cleanly).
* `two_pow_le_card_booleanCube_uncovered`: all-field `t`-fold hyperplane Boolean-cube bound
  `2 ^ (n - (m - (t - 1))) ≤ #U`.
* `bruen_punctured_hyperplane_cover`: Jamison (1977) / Brouwer–Schrijver (1978) / Bruen (1992)
  punctured-origin `AG(n, q)` affine hyperplane `t`-cover bound `(n + t - 1) * (q - 1) ≤ m`.

## Main results

* `Cslib.CombinatorialNullstellensatz.alonFuredi_multiplicity_hyperplane_cover`: multiplicity
  hyperplane-cover lower bound on finite grids.
* `Cslib.CombinatorialNullstellensatz.two_pow_le_card_booleanCube_uncovered`: multiplicity
  hyperplane-cover lower bound on the Boolean cube.
* `Cslib.CombinatorialNullstellensatz.bruen_punctured_hyperplane_cover`: punctured-origin affine
  hyperplane `t`-cover bound over `AG(n, q)`.
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open Cslib.CombinatorialNullstellensatz.Internal
open scoped BigOperators

private theorem not_vanishesToOrder_mul_exact {σ R : Type*} [CommRing R] [IsDomain R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m₁ m₂ : ℕ}
    (hP1 : VanishesToOrder P a m₁) (hP2 : ¬ VanishesToOrder P a (m₁ + 1))
    (hQ1 : VanishesToOrder Q a m₂) (hQ2 : ¬ VanishesToOrder Q a (m₂ + 1)) :
    ¬ VanishesToOrder (P * Q) a (m₁ + m₂ + 1) := by
  have hP := (vanishesToOrder_iff_homogeneousComponent_shift P a m₁).mp hP1
  have hQ := (vanishesToOrder_iff_homogeneousComponent_shift Q a m₂).mp hQ1
  have hcomp_ne : ∀ (F : MvPolynomial σ R) (k : ℕ),
      VanishesToOrder F a k → ¬ VanishesToOrder F a (k + 1) →
      MvPolynomial.homogeneousComponent k (MvPolynomial.shift a F) ≠ 0 := by
    intro F k hF1 hF2 h0
    apply hF2
    rw [vanishesToOrder_iff_homogeneousComponent_shift]
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (vanishesToOrder_iff_homogeneousComponent_shift F a k).mp hF1 j hlt
    · exact h0
  have hprod_eq : MvPolynomial.homogeneousComponent (m₁ + m₂) (MvPolynomial.shift a (P * Q)) =
      MvPolynomial.homogeneousComponent m₁ (MvPolynomial.shift a P) *
        MvPolynomial.homogeneousComponent m₂ (MvPolynomial.shift a Q) := by
    rw [map_mul, MvPolynomial.homogeneousComponent_mul_eq_sum, Finset.sum_eq_single (m₁, m₂)]
    · intro x hx hne
      have hsum := Finset.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < m₁
      · rw [hP x.1 h1, zero_mul]
      · have h2 : x.2 < m₂ := by
          have : x.1 ≠ m₁ := fun heq => hne (Prod.ext heq (by omega))
          omega
        rw [hQ x.2 h2, mul_zero]
    · exact fun hnot => absurd (Finset.mem_antidiagonal.mpr (rfl : m₁ + m₂ = m₁ + m₂)) hnot
  intro hvan
  have h0 := (vanishesToOrder_iff_homogeneousComponent_shift (P * Q) a (m₁ + m₂ + 1)).mp hvan
    (m₁ + m₂) (Nat.lt_succ_self _)
  rw [hprod_eq] at h0
  exact mul_ne_zero (hcomp_ne P m₁ hP1 hP2) (hcomp_ne Q m₂ hQ1 hQ2) h0

private noncomputable def affinePoly {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (r : K) : MvPolynomial (Fin n) K :=
  (∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C r

private theorem totalDegree_affinePoly_le_one {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (r : K) : (affinePoly c r).totalDegree ≤ 1 := by
  unfold affinePoly
  total_degree

private theorem not_vanishesToOrder_two_affinePoly {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (r : K) (u : Fin n → K) (hc : c ≠ 0) :
    ¬ VanishesToOrder (affinePoly c r) u 2 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  intro hvan
  have h0 := hvan (Finsupp.single i₀ 1) (by simp)
  rw [← coeff_shift_eq_eval_mvHasseDeriv, affinePoly, map_sub, map_sum, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), sub_zero, MvPolynomial.coeff_sum,
    Finset.sum_eq_single i₀] at h0
  · exact hi₀ (by
      simpa [MvPolynomial.shift_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        MvPolynomial.coeff_C] using h0)
  · intro i _ hne
    simp [MvPolynomial.shift_X, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      MvPolynomial.coeff_C, Finsupp.single_eq_single_iff, hne.symm]
  · exact fun hnot => absurd (Finset.mem_univ i₀) hnot

private theorem exact_vanishing_prod_affine {K : Type*} [Field K] [DecidableEq K]
    {n m : ℕ} (J : Finset (Fin m)) (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hnontriv : ∀ j ∈ J, coeff j ≠ 0 ∨ rhs j ≠ 0) (u : Fin n → K) :
    let k := (J.filter (fun j => (∑ i : Fin n, coeff j i * u i) = rhs j)).card
    VanishesToOrder (∏ j ∈ J, affinePoly (coeff j) (rhs j)) u k ∧
      ¬ VanishesToOrder (∏ j ∈ J, affinePoly (coeff j) (rhs j)) u (k + 1) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    refine ⟨vanishesToOrder_zero 1 u, fun h => ?_⟩
    have h0 := h 0 (by simp)
    rw [mvHasseDeriv_zero_order, map_one] at h0
    exact one_ne_zero h0
  | insert j s hj ih =>
    dsimp only
    obtain ⟨ih1, ih2⟩ := ih fun j' hj' => hnontriv j' (Finset.mem_insert_of_mem hj')
    have heval : MvPolynomial.eval u (affinePoly (coeff j) (rhs j)) =
        (∑ i : Fin n, coeff j i * u i) - rhs j := by
      simp [affinePoly]
    rw [Finset.prod_insert hj, Finset.filter_insert]
    by_cases hhit : (∑ i : Fin n, coeff j i * u i) = rhs j
    · rw [ite_eq_left hhit,
        Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1)]
      have hlj1 : VanishesToOrder (affinePoly (coeff j) (rhs j)) u 1 :=
        vanishesToOrder_one_of_eval_eq_zero (by rw [heval, hhit, sub_self])
      have hcne : coeff j ≠ 0 := by
        rcases hnontriv j (Finset.mem_insert_self j s) with h | hr
        · exact h
        · intro hc0
          rw [hc0] at hhit
          simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hhit
          exact hr hhit.symm
      have hlj2 := not_vanishesToOrder_two_affinePoly (coeff j) (rhs j) u hcne
      refine ⟨?_, ?_⟩
      · rw [add_comm]
        exact vanishesToOrder_mul hlj1 ih1
      · simpa only [add_comm 1] using not_vanishesToOrder_mul_exact hlj1 hlj2 ih1 ih2
    · rw [ite_eq_right hhit]
      have hlj0 := vanishesToOrder_zero (affinePoly (coeff j) (rhs j)) u
      have hlj1 : ¬ VanishesToOrder (affinePoly (coeff j) (rhs j)) u 1 := fun h => by
        have h0 := h 0 (by simp)
        rw [mvHasseDeriv_zero_order, heval] at h0
        exact hhit (sub_eq_zero.mp h0)
      refine ⟨by simpa only [zero_add] using vanishesToOrder_mul hlj0 ih1, ?_⟩
      simpa only [zero_add] using not_vanishesToOrder_mul_exact hlj0 hlj1 ih1 ih2

/-- All-field `t`-fold hyperplane grid uncovered-point lower bound. -/
theorem alonFuredi_multiplicity_hyperplane_cover {K : Type*} [Field K] [DecidableEq K]
    {n m t : ℕ} (S : Fin n → Finset K) (U : Finset (Fin n → K))
    (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hcov : ∀ a ∈ Fintype.piFinset S, a ∉ U →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card)
    (hmiss : ∃ u ∈ Fintype.piFinset S ∩ U,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * u i) = rhs j).card < t) :
    gridMinProd (fun i => (S i).card) (m - (t - 1)) ≤ (Fintype.piFinset S ∩ U).card := by
  classical
  obtain ⟨u, hu_inter, hu_lt⟩ := hmiss
  have huS : u ∈ Fintype.piFinset S := (Finset.mem_inter.mp hu_inter).1
  let J₀ : Finset (Fin m) := univ.filter (fun j => coeff j = 0 ∧ rhs j = 0)
  let J₁ : Finset (Fin m) := univ \ J₀
  have hsplit_card : ∀ a : Fin n → K,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card =
        J₀.card + (J₁.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card := fun a => by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun j hj0 hj1 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj1).1).2 hj0)]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, Finset.mem_sdiff, J₀]
    by_cases hj : coeff j = 0 ∧ rhs j = 0 <;> simp [hj]
  have hJ₀_lt : J₀.card < t := by
    have := hsplit_card u
    omega
  let t' := t - J₀.card
  let P : MvPolynomial (Fin n) K := ∏ j ∈ J₁, affinePoly (coeff j) (rhs j)
  have hP_deg : P.totalDegree ≤ J₁.card := by
    simpa only [mul_one] using MvPolynomial.totalDegree_finsetProd_le_card_mul (s := J₁) (d := 1)
      fun j _ => totalDegree_affinePoly_le_one (coeff j) (rhs j)
  have hJ₁_card : J₁.card = m - J₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J₀), Finset.card_univ, Fintype.card_fin]
  have hP_u : ¬ VanishesToOrder P u t' := by
    obtain ⟨_, hnot_exact⟩ := exact_vanishing_prod_affine J₁ coeff rhs
      (fun j hj => by
        simpa only [J₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] using
          (Finset.mem_sdiff.mp hj).2) u
    have hk_lt : (J₁.filter fun j => (∑ i, coeff j i * u i) = rhs j).card < t' := by
      have := hsplit_card u
      omega
    exact fun hvan => hnot_exact (vanishesToOrder_mono (Nat.succ_le_of_lt hk_lt) hvan)
  have hlb := gridMinProd_le_card_not_vanishesToOrder S P ⟨u, huS, hP_u⟩
  have hS_pos : ∀ i : Fin n, 1 ≤ (S i).card := fun i =>
    Finset.one_le_card.mpr ⟨u i, Fintype.mem_piFinset.mp huS i⟩
  have hanti : gridMinProd (fun i => (S i).card) (m - (t - 1)) ≤
      gridMinProd (fun i => (S i).card) (P.totalDegree - (t' - 1)) :=
    gridMinProd_antitone_of_pos hS_pos (by omega)
  have hsub : (Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t') ⊆
      Fintype.piFinset S ∩ U := fun a ha => by
    rw [Finset.mem_filter] at ha
    refine Finset.mem_inter.mpr ⟨ha.1, by_contra fun haU => ha.2 ?_⟩
    have heq_f : J₁.filter (fun j => MvPolynomial.eval a (affinePoly (coeff j) (rhs j)) = 0) =
        J₁.filter (fun j => (∑ i, coeff j i * a i) = rhs j) :=
      Finset.filter_congr fun j _ => by simp [affinePoly, sub_eq_zero]
    have hJ₁_ge : t' ≤
        (J₁.filter fun j => MvPolynomial.eval a (affinePoly (coeff j) (rhs j)) = 0).card := by
      rw [heq_f]
      have := hcov a ha.1 haU
      have := hsplit_card a
      omega
    exact vanishesToOrder_mono hJ₁_ge (vanishesToOrder_prod_ge J₁ _ a)
  exact hanti.trans (hlb.trans (Finset.card_le_card hsub))

/-- All-field `t`-fold hyperplane Boolean-cube uncovered-point bound
`2 ^ (n - (m - (t - 1))) ≤ #U`. -/
theorem two_pow_le_card_booleanCube_uncovered {K : Type*} [Field K] [DecidableEq K]
    {n m t : ℕ} (U : Finset (Fin n → Bool))
    (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hcov : ∀ x : Fin n → Bool, x ∉ U →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * ((x i).toNat : K)) = rhs j).card)
    (hmiss : ∃ u ∈ U,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * ((u i).toNat : K)) = rhs j).card < t) :
    2 ^ (n - (m - (t - 1))) ≤ U.card := by
  let S : Fin n → Finset K := fun _ => {0, 1}
  let emb : (Fin n → Bool) → (Fin n → K) := fun x i => ((x i).toNat : K)
  have hemb_inj : Function.Injective emb := fun x₁ x₂ h => funext fun i => by
    have hi := congrFun h i
    cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all [emb]
  have hemb_mem : ∀ x : Fin n → Bool, emb x ∈ Fintype.piFinset S := fun x =>
    Fintype.mem_piFinset.mpr fun i => by cases hx : x i <;> simp [emb, S, hx]
  have hpi_surj : ∀ a ∈ Fintype.piFinset S, ∃ x : Fin n → Bool, emb x = a := fun a ha =>
    ⟨fun i => decide (a i = 1), funext fun i => by
      rcases Finset.mem_insert.mp (Fintype.mem_piFinset.mp ha i) with h0 | h1
      · simp [emb, h0, zero_ne_one]
      · simp [emb, Finset.mem_singleton.mp h1]⟩
  let U' : Finset (Fin n → K) := U.image emb
  have hU'_inter : Fintype.piFinset S ∩ U' = U' := Finset.inter_eq_right.mpr fun a ha => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    exact hemb_mem x
  have hcov' : ∀ a ∈ Fintype.piFinset S, a ∉ U' →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card := by
    intro a ha haU'
    obtain ⟨x, rfl⟩ := hpi_surj a ha
    exact hcov x fun hxU => haU' (Finset.mem_image_of_mem emb hxU)
  obtain ⟨u, huU, hu_lt⟩ := hmiss
  have hlb := alonFuredi_multiplicity_hyperplane_cover S U' coeff rhs hcov'
    ⟨emb u, Finset.mem_inter.mpr ⟨hemb_mem u, Finset.mem_image_of_mem emb huU⟩, hu_lt⟩
  have hScard : (fun i : Fin n => (S i).card) = fun _ => 2 :=
    funext fun _ => Finset.card_pair zero_ne_one
  rw [hU'_inter, Finset.card_image_of_injective U hemb_inj, hScard,
    gridMinProd_const (by decide : 2 ≤ 2)] at hlb
  by_cases hlt : m - (t - 1) < n * (2 - 1)
  · rw [ite_eq_left hlt] at hlb
    have hpow : (2 - (m - (t - 1)) % (2 - 1)) * 2 ^ (n - 1 - (m - (t - 1)) / (2 - 1)) =
        2 ^ (n - (m - (t - 1))) := by
      simp only [Nat.reduceSub, Nat.mod_one, tsub_zero, Nat.div_one]
      rw [← pow_succ']
      congr 1
      omega
    rwa [hpow] at hlb
  · rw [ite_eq_right hlt] at hlb
    rwa [show n - (m - (t - 1)) = 0 by omega, pow_zero]

/-- Punctured-origin affine hyperplane `t`-cover lower bound over `AG(n, q)` (Jamison 1977;
Brouwer–Schrijver 1978; Bruen 1992): any family of `m` affine hyperplanes missing `0` that covers
every nonzero point `x ∈ F^n \ {0}` at least `t` times satisfies
`(n + t - 1) * (Fintype.card F - 1) ≤ m`. -/
theorem bruen_punctured_hyperplane_cover {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (coeff : Fin m → Fin n → F) (rhs : Fin m → F)
    (hzero : ∀ j : Fin m, rhs j ≠ 0)
    (hcov : ∀ x : Fin n → F, x ≠ 0 →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * x i) = rhs j).card) :
    (n + t - 1) * (Fintype.card F - 1) ≤ m := by
  let P : MvPolynomial (Fin n) F := ∏ j : Fin m, affinePoly (coeff j) (rhs j)
  have hP_deg : P.totalDegree ≤ m := by
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one] using
      MvPolynomial.totalDegree_finsetProd_le_card_mul (s := (Finset.univ : Finset (Fin m))) (d := 1)
        fun j _ => totalDegree_affinePoly_le_one (coeff j) (rhs j)
  have hvan : ∀ a : Fin n → F, (∀ i, a i ∈ (Finset.univ : Finset F)) →
      (∃ i, a i ∉ ({0} : Finset F)) → VanishesToOrder P a t := by
    intro a _ ⟨i₀, hi₀⟩
    have ha0 : a ≠ 0 := fun h => hi₀ (by rw [h]; exact Finset.mem_singleton_self 0)
    have heq_f : univ.filter
          (fun j : Fin m => MvPolynomial.eval a (affinePoly (coeff j) (rhs j)) = 0) =
        univ.filter (fun j : Fin m => (∑ i, coeff j i * a i) = rhs j) :=
      Finset.filter_congr fun j _ => by simp [affinePoly, sub_eq_zero]
    exact vanishesToOrder_mono (heq_f ▸ hcov a ha0) (vanishesToOrder_prod_ge Finset.univ _ a)
  have hun : ¬ VanishesToOrder P 0 1 := fun h0 => by
    have hev0 := h0 0 (by simp)
    rw [mvHasseDeriv_zero_order] at hev0
    have hevP : MvPolynomial.eval (0 : Fin n → F) P = ∏ j : Fin m, (-rhs j) := by
      simp [P, affinePoly]
    rw [hevP] at hev0
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hzero j)) hev0
  have hlb := ballSerra_punctured_grid_totalDegree (fun _ : Fin n => (Finset.univ : Finset F))
    (fun _ : Fin n => ({0} : Finset F)) (fun _ => Finset.subset_univ _)
    (u := 0) (fun _ => Finset.mem_singleton_self 0) (by omega : 0 < t) hvan
    (vanishesToOrder_zero P 0) hun ⟨0, hn⟩
  simp only [Finset.card_univ, Finset.card_singleton, Finset.sum_const, Fintype.card_fin,
    smul_eq_mul, tsub_zero, add_zero] at hlb
  have hlhs : (n + t - 1) * (Fintype.card F - 1) =
      n * (Fintype.card F - 1) + (t - 1) * (Fintype.card F - 1) := by
    rw [← add_mul]
    congr 1
    omega
  omega

end Cslib.CombinatorialNullstellensatz
