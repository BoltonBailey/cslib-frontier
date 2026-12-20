/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.ShiftedPartial.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees

/-!
# Shifted partial derivative upper bounds for sums of powers and depth-four formulas

This module proves characteristic-free upper bounds on the shifted partial derivative dimension
`shiftedPartialDim` (defined via Hasse derivatives `mvHasseDeriv` rather than ordinary iterated
partial derivatives) for products and powers of bounded-degree polynomials, greedy factor grouping
at a fixed degree sum `D`, and unbounded-fan-in depth-four `ΣΠΣΠ^{[t]}` arithmetic formulas
(`SPFormula`) and their Laurent-series border approximations (`Approximates`), following
[KayalSaptharishi2014, §9.2 Lemmas 44–45 & Cor. 46, p. 28] and
[Saptharishi2026Survey, `chap_d4botfanin.tex`, Cor. `cor:dimSPD-upper-bound`].

For `SPFormula`, `SPFormula.formalDegree` is a syntactic formal-degree bound (not semantic
homogeneity), and `SPFormula.HasBottomProdFanInLe t` constrains every `productDepth = 1` product
gate to have fan-in at most `t` (so a bare `ΣΠΣ` summand without unary `mul 1` wrappers has
`productDepth = 1`).

## Main definitions

* `Cslib.Circuits.Arithmetic.SPFormula.formalDegree`: syntactic formal degree of an `SPFormula`.
* `Cslib.Circuits.Arithmetic.SPFormula.HasBottomProdFanInLe`: predicate asserting that every
  product-depth-`1` product gate has fan-in at most `t`.

## Main results

* `Cslib.Circuits.Arithmetic.mvHasseDeriv_prod_mem_span`: generalized Hasse–Leibniz rule over a
  `Finset`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_prod_le_min`: product-of-low-degree upper bound on
  `Γ_{k, ℓ}` ([KayalSaptharishi2014, §9.2 Lemma 45, p. 28]).
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_pow_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_pow_le`: Kayal's upper bound for powers and
  sums of powers of degree-`≤ t` polynomials (generalizing [KayalSaptharishi2014, §9.2 Lemma 44,
  p. 28]).
* `Cslib.Circuits.Arithmetic.exists_grouped_prod_le_deg`: greedy factor grouping reducing factor
  count to at most `2 * D / (t + 1) + 1`.
* `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_prod_le`,
  `Cslib.Circuits.Arithmetic.shiftedPartialDim_sum_prod_deg_le`,
  `Cslib.Circuits.Arithmetic.SPFormula.border_shiftedPartialDim_le`, and
  `Cslib.Circuits.Arithmetic.SPFormula.shiftedPartialDim_le_depth4`:
  depth-four `ΣΠΣΠ^{[t]}` upper bounds for explicit formulas and border approximations
  ([KayalSaptharishi2014, §9.2 Cor. 46, p. 28]).

## References

* [N. Kayal, R. Saptharishi, *A Selection of Lower Bounds for Arithmetic
  Circuits*][KayalSaptharishi2014]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.Combinatorics.Kakeya
open scoped LaurentSeries

/-! ### 1. Generalized Hasse–Leibniz rule and product bounds -/

section ProductBounds

/-- **Generalized Hasse–Leibniz product rule**: `mvHasseDeriv α (∏ j ∈ s, Q j)` lies in the
`R`-span of `∏ j ∈ s, mvHasseDeriv (β j) (Q j)` over tuples `β` supported on `s` summing to `α`. -/
theorem mvHasseDeriv_prod_mem_span {R : Type*} [CommSemiring R] {σ ι : Type*}
    (s : Finset ι) (Q : ι → MvPolynomial σ R) (α : σ →₀ ℕ) :
    mvHasseDeriv α (∏ j ∈ s, Q j) ∈
      Submodule.span R
        ((fun β : ι → (σ →₀ ℕ) => ∏ j ∈ s, mvHasseDeriv (β j) (Q j)) ''
          { β : ι → (σ →₀ ℕ) | (∀ j ∉ s, β j = 0) ∧ ∑ j ∈ s, β j = α }) := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    rcases eq_or_ne α 0 with rfl | hα
    · simp only [Finset.prod_empty, mvHasseDeriv_zero_order]
      exact Submodule.subset_span ⟨0, by simp⟩
    · rw [Finset.prod_empty, mvHasseDeriv_eq_zero_of_totalDegree_lt (by
        rw [MvPolynomial.totalDegree_one]
        exact Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff α).mp hα))]
      exact Submodule.zero_mem _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, mvHasseDeriv_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    refine (Submodule.span_le (p := (Submodule.span R _).comap
      (LinearMap.mulLeft R (mvHasseDeriv p.1 (Q a))))).mpr ?_ (ih p.2)
    rintro _ ⟨β, ⟨hβout, hβsum⟩, rfl⟩
    refine Submodule.subset_span ⟨Function.update β a p.1, ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      simp only [Finset.mem_insert, not_or] at hj
      simp [Function.update_of_ne hj.1, hβout j hj.2]
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj ha) _ _,
        hβsum, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
    · dsimp only [LinearMap.mulLeft_apply]
      rw [Finset.prod_insert ha, Function.update_self,
        Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]

private theorem shiftedPartialSpace_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {a t : ℕ} {Q : Fin a → MvPolynomial σ F}
    (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t) (k ℓ : ℕ) :
    shiftedPartialSpace F k ℓ (∏ j : Fin a, Q j) ≤
      Submodule.span F
        (Set.range fun p :
            ((Finset.univ : Finset (Fin a)).powersetCard (min a k) ×
              monomialExponentsLe σ (ℓ + k * (t - 1))) =>
          MvPolynomial.monomial p.2.val (1 : F) *
            ∏ j ∈ (Finset.univ : Finset (Fin a)) \ p.1.val, Q j) := by
  classical
  rw [shiftedPartialSpace, Submodule.span_le]
  rintro _ ⟨α, γ, hα, hγ, rfl⟩
  refine (Submodule.span_le (p := (Submodule.span F _).comap
    (LinearMap.mulLeft F (MvPolynomial.monomial γ (1 : F))))).mpr ?_
    (mvHasseDeriv_prod_mem_span Finset.univ Q α)
  rintro _ ⟨β, ⟨_, hβsum⟩, rfl⟩
  let S₀ : Finset (Fin a) := Finset.univ.filter fun j => β j ≠ 0
  have hS₀_k : S₀.card ≤ k := by
    rw [← hα, ← hβsum, map_sum]
    exact (by simp : S₀.card = ∑ _ ∈ S₀, 1).trans_le <| (Finset.sum_le_sum fun j hj =>
      Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp (Finset.mem_filter.mp hj).2)).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ S₀))
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq
    (le_min ((Finset.card_le_univ S₀).trans_eq (Fintype.card_fin a)) hS₀_k)
    (by rw [Fintype.card_fin a]; exact min_le_left a k)
  have hβ_out : ∀ j ∉ S, β j = 0 := fun j hj =>
    not_ne_iff.mp fun h => hj (hS₀S (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulLeft_apply]
  rw [← Finset.prod_sdiff (Finset.subset_univ S),
    Finset.prod_congr rfl fun j hj => by
      rw [hβ_out j (Finset.mem_sdiff.mp hj).2, mvHasseDeriv_zero_order],
    mul_comm (∏ j ∈ Finset.univ \ S, _), ← mul_assoc]
  by_cases hkill : ∃ j ∈ S, (Q j).totalDegree < (β j).degree
  · obtain ⟨j, hjS, hjlt⟩ := hkill
    rw [Finset.prod_eq_zero hjS (mvHasseDeriv_eq_zero_of_totalDegree_lt hjlt), mul_zero, zero_mul]
    exact Submodule.zero_mem _
  · push Not at hkill
    let H : MvPolynomial σ F := MvPolynomial.monomial γ (1 : F) * ∏ j ∈ S, mvHasseDeriv (β j) (Q j)
    have hsum_add : ∑ j ∈ S, (t - (β j).degree) + k = min a k * t := by
      rw [← hScard, ← smul_eq_mul, ← Finset.sum_const,
        ← Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel ((hkill j hj).trans (hQ j)),
        Finset.sum_add_distrib, ← hα, ← hβsum, map_sum,
        Finset.sum_subset (Finset.subset_univ S) (f := fun j => (β j).degree)
          fun j _ hj => by simp [hβ_out j hj]]
    have hHdeg : H.totalDegree ≤ ℓ + k * (t - 1) := by
      have h1 : H.totalDegree ≤ ℓ + ∑ j ∈ S, (t - (β j).degree) :=
        (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
          ((MvPolynomial.totalDegree_monomial_le γ (1 : F)).trans hγ)
          ((MvPolynomial.totalDegree_finsetProd S _).trans (Finset.sum_le_sum fun j _ =>
            (totalDegree_mvHasseDeriv_le (β j) (Q j)).trans (Nat.sub_le_sub_right (hQ j) _))))
      have h2 := Nat.mul_le_mul_right t (min_le_right a k)
      have h3 : k * t - k = k * (t - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    change H * _ ∈ _
    rw [H.as_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun δ hδ => ?_
    rw [show MvPolynomial.monomial δ (H.coeff δ) = H.coeff δ • MvPolynomial.monomial δ 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨(⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩,
        ⟨δ, mem_monomialExponentsLe.mpr ((MvPolynomial.le_totalDegree hδ).trans hHdeg)⟩), rfl⟩)

private theorem shiftedPartialDim_le_card_of_le_span {F : Type*} [Field F] {σ ι : Type*}
    [Fintype ι] {k ℓ : ℕ} {P : MvPolynomial σ F} (g : ι → MvPolynomial σ F)
    (h : shiftedPartialSpace F k ℓ P ≤ Submodule.span F (Set.range g)) :
    shiftedPartialDim F k ℓ P ≤ Fintype.card ι := by
  classical
  let G : Finset (MvPolynomial σ F) := Finset.univ.image g
  have hsub : shiftedPartialSpace F k ℓ P ≤ Submodule.span F (G : Set (MvPolynomial σ F)) := by
    simpa only [G, Finset.coe_image, Finset.coe_univ, Set.image_univ] using h
  have hcard : Module.finrank F (Submodule.span F (G : Set (MvPolynomial σ F))) ≤ G.card := by
    simpa using finrank_span_le_card (R := F) (G : Set (MvPolynomial σ F))
  exact (Submodule.finrank_mono hsub).trans
    (hcard.trans (by simpa [G] using Finset.card_image_le (s := Finset.univ) (f := g)))

/-- **Product-of-low-degree upper bound on `Γ_{k, ℓ}`**
([KayalSaptharishi2014, §9.2 Lemma 45, p. 28]): if `Q₀, …, Q_{a-1} ∈ F[σ]` each have total degree
at most `t`, then
`Γ_{k, ℓ}(∏ j, Q j) ≤ choose a (min a k) * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_prod_le_min {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {a t : ℕ} {Q : Fin a → MvPolynomial σ F} (hQ : ∀ j : Fin a, (Q j).totalDegree ≤ t)
    (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∏ j : Fin a, Q j) ≤
      Nat.choose a (min a k) *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  simpa [card_monomialExponentsLe] using
    shiftedPartialDim_le_card_of_le_span _ (shiftedPartialSpace_prod_le hQ k ℓ)

end ProductBounds

/-! ### 2. Kayal's power and sum-of-powers upper bounds -/

section PowerBounds

/-- **Kayal's power upper bound** (generalizing [KayalSaptharishi2014, §9.2 Lemma 44, p. 28]):
for any `Q ∈ F[σ]` of total degree at most `t` and any `m, k, ℓ ∈ ℕ`,
`Γ_{k, ℓ}(Q^m) ≤ choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {t : ℕ} {Q : MvPolynomial σ F} (hQ : Q.totalDegree ≤ t) (m k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (Q ^ m) ≤
      Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  refine (shiftedPartialDim_le_card_of_le_span
    (fun δ : monomialExponentsLe σ (ℓ + k * (t - 1)) =>
      MvPolynomial.monomial δ.val (1 : F) * Q ^ (m - min m k)) ?_).trans_eq (by
    simp [card_monomialExponentsLe])
  rw [show Q ^ m = ∏ _j : Fin m, Q by simp]
  refine (shiftedPartialSpace_prod_le (fun _ : Fin m => hQ) k ℓ).trans (Submodule.span_mono ?_)
  rintro _ ⟨⟨S, δ⟩, rfl⟩
  exact ⟨δ, by simp [Finset.card_sdiff, (Finset.mem_powersetCard.mp S.property).2]⟩

/-- **Kayal's sum-of-powers upper bound**:
`Γ_{k, ℓ}(∑ i ∈ s, c i • Q i ^ m i) ≤ s.card * choose (|σ| + ℓ + k * (t - 1)) |σ|`. -/
theorem shiftedPartialDim_sum_pow_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (Q : ι → MvPolynomial σ F) (m : ι → ℕ)
    {t : ℕ} (hQ : ∀ i ∈ s, (Q i).totalDegree ≤ t) (k ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • Q i ^ m i) ≤
      s.card * Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) :=
  (shiftedPartialDim_sum_le s k ℓ _).trans <|
    (Finset.sum_le_sum fun i hi =>
      (Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ _ _)).trans
        (shiftedPartialDim_pow_le (hQ i hi) (m i) k ℓ)).trans_eq (by simp)

end PowerBounds

/-! ### 3. Greedy factor grouping and sum-of-products bounds -/

section GreedyGrouping

private theorem exists_grouped_multiset_prod_le_deg {R : Type*} [CommSemiring R] {σ : Type*}
    {t D : ℕ} (M : Multiset (MvPolynomial σ R))
    (hM : ∀ Q ∈ M, Q.totalDegree ≤ t)
    (hD : (M.map MvPolynomial.totalDegree).sum ≤ D) :
    ∃ M' : Multiset (MvPolynomial σ R),
      M'.prod = M.prod ∧
      (∀ Q ∈ M', Q.totalDegree ≤ t) ∧
      M'.card ≤ 2 * D / (t + 1) + 1 := by
  classical
  by_cases hex : ∃ a ∈ M, ∃ b ∈ M.erase a, a.totalDegree + b.totalDegree ≤ t
  · obtain ⟨a, ha, b, hb, hab⟩ := hex
    have hM_eq : a ::ₘ b ::ₘ (M.erase a).erase b = M := by
      rw [Multiset.cons_erase hb, Multiset.cons_erase ha]
    let M₁ := (a * b) ::ₘ (M.erase a).erase b
    have hcard : M₁.card < M.card := by rw [← hM_eq]; simp [M₁]
    have hM₁_deg : ∀ Q ∈ M₁, Q.totalDegree ≤ t := fun Q hQ => by
      rcases Multiset.mem_cons.mp hQ with rfl | hQr
      · exact (MvPolynomial.totalDegree_mul a b).trans hab
      · exact hM Q (hM_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hQr))
    have hM₁_sum : (M₁.map MvPolynomial.totalDegree).sum ≤ D := by
      rw [← hM_eq] at hD
      simp only [M₁, Multiset.map_cons, Multiset.sum_cons] at hD ⊢
      have := MvPolynomial.totalDegree_mul a b
      omega
    obtain ⟨M', hprod, hdeg, hlen⟩ := exists_grouped_multiset_prod_le_deg M₁ hM₁_deg hM₁_sum
    exact ⟨M', by rw [hprod, ← hM_eq]; simp [M₁, mul_assoc], hdeg, hlen⟩
  · push Not at hex
    rcases le_or_gt M.card 1 with hlen | hlen
    · exact ⟨M, rfl, hM, hlen.trans (Nat.le_add_left 1 _)⟩
    · obtain ⟨a, ha, hmin⟩ := M.toFinset.exists_min_image MvPolynomial.totalDegree
        (Multiset.toFinset_nonempty.mpr (Multiset.card_pos.mp (by omega)))
      rw [Multiset.mem_toFinset] at ha
      have h1 := Multiset.card_nsmul_le_sum
        (s := (M.erase a).map ((2 * ·) ∘ MvPolynomial.totalDegree)) (a := t + 1) (by
          simp only [Multiset.mem_map, Function.comp_apply]
          rintro _ ⟨b, hb, rfl⟩
          have := hex a ha b hb
          have := hmin b (Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase hb))
          omega)
      rw [Multiset.card_map, Multiset.card_erase_of_mem ha, ← Multiset.map_map,
        Multiset.sum_map_mul_left, Multiset.map_id', smul_eq_mul, Nat.pred_eq_sub_one] at h1
      rw [← Multiset.cons_erase ha] at hD
      simp only [Multiset.map_cons, Multiset.sum_cons] at hD
      have hdiv := (Nat.le_div_iff_mul_le (by omega)).mpr
        (show (M.card - 1) * (t + 1) ≤ 2 * D by omega)
      exact ⟨M, rfl, hM, by omega⟩
termination_by M.card
decreasing_by exact hcard

/-- **Greedy factor grouping**: given a list `L` of polynomials of degree `≤ t` with degree sum
`≤ D`, greedily merging pairs whose degree sum is `≤ t` yields `L'` with `L'.prod = L.prod`,
every element of degree `≤ t`, and `L'.length ≤ 2 * D / (t + 1) + 1`. -/
theorem exists_grouped_prod_le_deg {R : Type*} [CommSemiring R] {σ : Type*}
    {t D : ℕ} (L : List (MvPolynomial σ R))
    (hL : ∀ Q ∈ L, Q.totalDegree ≤ t)
    (hD : (L.map MvPolynomial.totalDegree).sum ≤ D) :
    ∃ L' : List (MvPolynomial σ R),
      L'.prod = L.prod ∧
      (∀ Q ∈ L', Q.totalDegree ≤ t) ∧
      L'.length ≤ 2 * D / (t + 1) + 1 := by
  obtain ⟨M', hprod, hdeg, hcard⟩ := exists_grouped_multiset_prod_le_deg (L : Multiset _)
    (fun Q hQ => hL Q (Multiset.mem_coe.mp hQ)) (by simpa using hD)
  exact ⟨M'.toList, by simpa using hprod, fun Q hQ => hdeg Q (Multiset.mem_toList.mp hQ),
    by simpa using hcard⟩

/-- **Sum-of-products shifted partial derivative bound** with uniform factor-count bound `a`
([KayalSaptharishi2014, §9.2 Cor. 46, p. 28]). -/
theorem shiftedPartialDim_sum_prod_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {a t k : ℕ} (ha : ∀ i ∈ s, (L i).length ≤ a)
    (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t) (hk : k ≤ a) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  refine (shiftedPartialDim_sum_le s k ℓ _).trans <|
    (Finset.sum_le_sum
      (g := fun _ => Nat.choose a k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ))
      fun i hi => ?_).trans_eq (by simp [mul_assoc])
  refine (Submodule.finrank_mono (shiftedPartialSpace_smul_le k ℓ _ _)).trans ?_
  rw [← Fin.prod_univ_getElem (L i)]
  refine (shiftedPartialDim_prod_le_min (fun j => hdeg i hi _ (List.getElem_mem _)) k ℓ).trans
    (Nat.mul_le_mul_right _ ?_)
  rcases le_total k (L i).length with h | h
  · simpa [min_eq_right h] using Nat.choose_le_choose k (ha i hi)
  · simpa [min_eq_left h] using Nat.succ_le_of_lt (Nat.choose_pos hk)

/-- **Sum-of-products shifted partial derivative bound** via greedy grouping at degree sum `D`. -/
theorem shiftedPartialDim_sum_prod_deg_le {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    {ι : Type*} (s : Finset ι) (c : ι → F) (L : ι → List (MvPolynomial σ F))
    {D t k : ℕ} (hdeg : ∀ i ∈ s, ∀ Q ∈ L i, Q.totalDegree ≤ t)
    (hD : ∀ i ∈ s, ((L i).map MvPolynomial.totalDegree).sum ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) (ℓ : ℕ) :
    shiftedPartialDim F k ℓ (∑ i ∈ s, c i • (L i).prod) ≤
      s.card * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (Fintype.card σ + (ℓ + k * (t - 1))) (Fintype.card σ) := by
  classical
  choose L' hL' using fun i =>
    if hi : i ∈ s then
      (exists_grouped_prod_le_deg (L i) (hdeg i hi) (hD i hi)).imp fun _ h _ => h
    else ⟨[], fun h => (hi h).elim⟩
  rw [show (∑ i ∈ s, c i • (L i).prod) = ∑ i ∈ s, c i • (L' i).prod from
    Finset.sum_congr rfl fun i hi => by rw [(hL' i hi).1]]
  exact shiftedPartialDim_sum_prod_le s c L' (fun i hi => (hL' i hi).2.2)
    (fun i hi => (hL' i hi).2.1) hk ℓ

end GreedyGrouping

/-! ### 4. Depth-four `SPFormula` and border approximation bounds -/

namespace SPFormula

open Cslib.Circuits

/-- Syntactic formal degree of an unbounded-fan-in `SPFormula`: `1` at input variables, `0` at
constants, maximum over children at sum gates, and sum over children at product gates. This is a
syntactic upper bound on `totalDegree` rather than semantic homogeneity. -/
@[expose] def formalDegree {K : Type*} {n : ℕ} : SPFormula K n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 0
  | .gate (.add m _) G => (Finset.univ : Finset (Fin m)).sup fun j => formalDegree (G j)
  | .gate (.mul m) G => ∑ j : Fin m, formalDegree (G j)

/-- Predicate asserting that every product-depth-`1` product gate inside `F` has arity at most `t`.
Note that a bare `ΣΠΣ` summand without unary `mul 1` wrappers has `productDepth = 1`. -/
@[expose] def HasBottomProdFanInLe {K : Type*} {n : ℕ} (t : ℕ) : SPFormula K n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate (.add _ _) G => ∀ j, HasBottomProdFanInLe t (G j)
  | .gate (.mul m) G =>
      ((SPFormula.mul G).productDepth = 1 → m ≤ t) ∧ ∀ j, HasBottomProdFanInLe t (G j)

/-- Total degree of the polynomial computed by an `SPFormula` is at most its `formalDegree`. -/
theorem totalDegree_polynomial_le_formalDegree {K : Type*} [CommSemiring K]
    {n : ℕ} : ∀ (F : SPFormula K n), (SPFormula.polynomial F).totalDegree ≤ formalDegree F
  | .input i => MvPolynomial.totalDegree_X_le i
  | .gate (.const _) _ => (MvPolynomial.totalDegree_C _).le
  | .gate (.add _ c) G => MvPolynomial.totalDegree_finsetSum_le (s := Finset.univ)
      (f := fun j => MvPolynomial.C (c j) * SPFormula.polynomial (G j)) fun j _ =>
      ((MvPolynomial.totalDegree_C_mul_le _ _).trans
        (totalDegree_polynomial_le_formalDegree (G j))).trans
        (Finset.le_sup (f := fun j => formalDegree (G j)) (Finset.mem_univ j))
  | .gate (.mul _) G => (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans <|
      Finset.sum_le_sum fun j _ => totalDegree_polynomial_le_formalDegree (G j)

private theorem formalDegree_le_one_of_productDepth_zero {K : Type*} {n : ℕ} :
    ∀ (F : SPFormula K n), SPFormula.productDepth F = 0 → formalDegree F ≤ 1
  | .input _, _ => le_rfl
  | .gate (.const _) _, _ => Nat.zero_le 1
  | .gate (.add _ _) G, hd => Finset.sup_le fun j _ =>
      formalDegree_le_one_of_productDepth_zero (G j)
        (Nat.eq_zero_of_le_zero ((Finset.le_sup (Finset.mem_univ j)).trans hd.le))
  | .gate (.mul _) _, hd => absurd hd (Nat.succ_ne_zero _)

private theorem formalDegree_le_of_productDepth_le_one {K : Type*} {n t : ℕ} (ht : 1 ≤ t) :
    ∀ (F : SPFormula K n), SPFormula.productDepth F ≤ 1 →
      HasBottomProdFanInLe t F → formalDegree F ≤ t
  | .input _, _, _ => ht
  | .gate (.const _) _, _, _ => Nat.zero_le t
  | .gate (.add _ _) G, hd, hf => Finset.sup_le fun j _ =>
      formalDegree_le_of_productDepth_le_one ht (G j)
        ((Finset.le_sup (Finset.mem_univ j)).trans hd) (hf j)
  | .gate (.mul _) G, hd, hf =>
      (Finset.sum_le_sum fun j _ => formalDegree_le_one_of_productDepth_zero (G j)
        (Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ
          ((Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j))).trans hd)))).trans
        (by simpa using hf.1 (le_antisymm hd (Nat.succ_le_succ (Nat.zero_le _))))

/-- Every `SPFormula` of product-depth at most `2` and bottom product fan-in at most `t ≥ 1`
computes a sum of at most `F.nodeCount` scalar-weighted products of polynomials of degree `≤ t`,
whose degree sums are at most `F.formalDegree`. -/
theorem exists_sum_prod_of_productDepth_le_two {K : Type*} [CommSemiring K]
    {n t : ℕ} (ht : 1 ≤ t) :
    ∀ (F : SPFormula K n), SPFormula.productDepth F ≤ 2 → HasBottomProdFanInLe t F →
      ∃ (N : ℕ) (c : Fin N → K) (L : Fin N → List (MvPolynomial (Fin n) K)),
        N ≤ F.nodeCount ∧
        SPFormula.polynomial F = ∑ i : Fin N, c i • (L i).prod ∧
        (∀ i : Fin N, ∀ Q ∈ L i, Q.totalDegree ≤ t) ∧
        (∀ i : Fin N, ((L i).map MvPolynomial.totalDegree).sum ≤ formalDegree F)
  | .input idx, _, _ =>
    ⟨1, fun _ => 1, fun _ => [MvPolynomial.X idx], by simp, by simp,
      fun _ Q hQ => by
        simpa [List.mem_singleton.mp hQ] using (MvPolynomial.totalDegree_X_le idx).trans ht,
      fun _ => by simpa [formalDegree] using MvPolynomial.totalDegree_X_le (R := K) idx⟩
  | .gate (.const x) _, _, _ =>
    ⟨1, fun _ => x, fun _ => [], by simp,
      by change MvPolynomial.C x = _; simp [MvPolynomial.smul_eq_C_mul], by simp, by simp⟩
  | .gate (.add m c) G, hd, hf => by
    choose Nj cj Lj hN_le hpoly hdeg hsumdeg using fun j =>
      exists_sum_prod_of_productDepth_le_two ht (G j)
        ((Finset.le_sup (f := fun i => SPFormula.productDepth (G i)) (Finset.mem_univ j)).trans hd)
        (hf j)
    let eIdx : Fin (∑ j : Fin m, Nj j) ≃ Σ j : Fin m, Fin (Nj j) := finSigmaFinEquiv.symm
    refine ⟨∑ j : Fin m, Nj j, fun idx => c (eIdx idx).1 * cj (eIdx idx).1 (eIdx idx).2,
      fun idx => Lj (eIdx idx).1 (eIdx idx).2,
      by
        rw [Formula.nodeCount_gate]
        exact (Finset.sum_le_sum fun j _ => hN_le j).trans (Nat.le_succ _),
      ?_, fun idx Q hQ => hdeg (eIdx idx).1 (eIdx idx).2 Q hQ,
      fun idx => (hsumdeg (eIdx idx).1 (eIdx idx).2).trans
        (Finset.le_sup (f := fun j => formalDegree (G j)) (Finset.mem_univ (eIdx idx).1))⟩
    change ∑ j, MvPolynomial.C (c j) * SPFormula.polynomial (G j) = _
    rw [Fintype.sum_equiv eIdx _ (fun p => (c p.1 * cj p.1 p.2) • (Lj p.1 p.2).prod) fun _ => rfl,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => by
      simp [hpoly j, ← MvPolynomial.smul_eq_C_mul, Finset.smul_sum, smul_smul]
  | .gate (.mul m) G, hd, hf =>
    ⟨1, fun _ => 1, fun _ => List.ofFn fun j => SPFormula.polynomial (G j),
      Formula.nodeCount_pos _,
      by change ∏ j, SPFormula.polynomial (G j) = _; simp [List.prod_ofFn],
      fun _ Q hQ => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hQ
        exact (totalDegree_polynomial_le_formalDegree (G j)).trans
          (formalDegree_le_of_productDepth_le_one ht (G j)
            (Nat.le_of_succ_le_succ
              ((Nat.succ_le_succ (Finset.le_sup (Finset.mem_univ j))).trans hd)) (hf.2 j)),
      fun _ => by
        simpa [List.map_ofFn, List.sum_ofFn, formalDegree] using
          Finset.sum_le_sum fun j _ => totalDegree_polynomial_le_formalDegree (G j)⟩

/-- **Depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound** for formulas of formal
degree at most `D`, using greedy grouping to reduce top fan-in to `2 * D / (t + 1) + 1`
([KayalSaptharishi2014, §9.2 Cor. 46, p. 28]). -/
theorem shiftedPartialDim_le_depth4
    {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : SPFormula K n}
    (hd : SPFormula.productDepth F ≤ 2) (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) :
    shiftedPartialDim K k ℓ (SPFormula.polynomial F) ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n := by
  obtain ⟨N, c, L, hN, hpoly, hdeg, hsum⟩ := exists_sum_prod_of_productDepth_le_two ht F hd hf
  rw [hpoly]
  have hbound := shiftedPartialDim_sum_prod_deg_le Finset.univ c L
    (fun i _ => hdeg i) (fun i _ => (hsum i).trans hD) hk ℓ
  simp only [Finset.card_univ, Fintype.card_fin] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN))

/-- **Border depth-four `ΣΠΣΠ^{[t]}` shifted partial derivative upper bound**: if an `SPFormula`
over `K⸨X⸩` of product-depth `≤ 2`, bottom product fan-in `≤ t`, and formal degree `≤ D`
border-approximates `P ∈ K[x₀, …, x_{n-1}]`, then `Γ_{k, ℓ}^K(P)` satisfies the same bound. -/
theorem border_shiftedPartialDim_le {K : Type*} [Field K] {n t D k ℓ : ℕ}
    (ht : 1 ≤ t) {F : SPFormula K⸨X⸩ n}
    (hd : SPFormula.productDepth F ≤ 2) (hf : HasBottomProdFanInLe t F) (hD : formalDegree F ≤ D)
    (hk : k ≤ 2 * D / (t + 1) + 1) {P : MvPolynomial (Fin n) K}
    (happrox : Approximates (SPFormula.polynomial F) P) :
    shiftedPartialDim K k ℓ P ≤
      F.nodeCount * Nat.choose (2 * D / (t + 1) + 1) k *
        Nat.choose (n + (ℓ + k * (t - 1))) n :=
  (Approximates.shiftedPartialDim_le k ℓ happrox).trans
    (shiftedPartialDim_le_depth4 ht hd hf hD hk)

end SPFormula

end Cslib.Circuits.Arithmetic
